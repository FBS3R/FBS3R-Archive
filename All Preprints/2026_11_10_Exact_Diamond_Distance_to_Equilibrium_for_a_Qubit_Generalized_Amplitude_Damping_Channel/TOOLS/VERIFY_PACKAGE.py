#!/usr/bin/env python3
"""Check packaged bytes and local Lean imports; do not run Lean or certify proofs."""
from pathlib import Path
import csv
import hashlib
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
EXPECTED_FINAL = '6586b54bd2588357b580bd21c5444f19e6dd36c5fb2a7d87fe22c4a8d21456f2'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def safe_path(relative):
    p = (ROOT / relative).resolve()
    if not p.is_relative_to(ROOT) or p == ROOT:
        raise ValueError('Unsafe inventory path: ' + relative)
    return p


def main():
    failures = []
    manifest = ROOT / 'MANIFEST_SHA256.csv'
    with manifest.open(newline='', encoding='utf-8') as f:
        rows = list(csv.DictReader(f))
    names = [row['relative_path'] for row in rows]
    if len(set(names)) != len(names):
        failures.append('Duplicate manifest paths')
    for row in rows:
        p = safe_path(row['relative_path'])
        if not p.is_file() or sha(p) != row['sha256']:
            failures.append('Inventory mismatch: ' + row['relative_path'])

    def generated(p):
        rel = p.relative_to(ROOT)
        return ('__pycache__' in rel.parts or
                str(rel).startswith('CERTIFICATION/REPLAY_RESULTS/'))

    actual = {str(p.relative_to(ROOT)) for p in ROOT.rglob('*')
              if p.is_file() and p != manifest and not generated(p)}
    for name in sorted(actual - set(names)):
        failures.append('Unlisted package file: ' + name)

    with (ROOT / 'CERTIFICATION/DEPENDENCY_SHA256.csv').open(
            newline='', encoding='utf-8') as f:
        deps = list(csv.DictReader(f))
    if len(deps) != 53:
        failures.append('Expected 53 original dependency rows')
    for row in deps:
        p = safe_path('PROOFS/' + row['current_relative_path'])
        if not p.is_file() or sha(p) != row['sha256']:
            failures.append('Original dependency mismatch: ' + row['current_relative_path'])
    final = ROOT / 'LEAN/PhysicalExactDiamond.LEAN_VERIFIED.lean'
    if not final.is_file() or sha(final) != EXPECTED_FINAL:
        failures.append('Final accepted proof source mismatch')

    modules = list((ROOT / 'PROOFS/BinduEventInterface').glob('*.lean'))
    if len(modules) != 53:
        failures.append('Expected 53 project modules')
    import_count = 0
    external = set()
    for p in modules + [final]:
        if not p.is_file():
            continue
        for name in re.findall(r'^import\s+(\S+)', p.read_text(encoding='utf-8'), re.M):
            if name.startswith('BinduEventInterface.'):
                import_count += 1
                if not (ROOT / 'PROOFS' / (name.replace('.', '/') + '.lean')).is_file():
                    failures.append('Missing local Lean import: ' + name)
            else:
                external.add(name)
    if failures:
        for message in failures:
            print('FAIL: ' + message, file=sys.stderr)
        print('PACKAGE_INTEGRITY=FAILED', file=sys.stderr)
        return 1
    print('PACKAGE_INTEGRITY=PASSED')
    print('MANIFEST_FILES=' + str(len(rows)))
    print('ORIGINAL_DEPENDENCY_HASHES_MATCHED=' + str(len(deps)))
    print('FINAL_PROOF_SOURCE_HASH_MATCHED=True')
    print('LOCAL_PROJECT_IMPORTS_RESOLVED=' + str(import_count))
    print('EXTERNAL_MODULES=' + ', '.join(sorted(external)))
    print('KERNEL_REPLAY=NOT_PERFORMED_BY_THIS_CHECK')
    print('PUBLICATION_COMPLETENESS=UNRESOLVED; see AUDIT/PACKAGE_COMPLETENESS.md')
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, csv.Error) as exc:
        print('PACKAGE_INTEGRITY=FAILED: ' + str(exc), file=sys.stderr)
        sys.exit(2)
