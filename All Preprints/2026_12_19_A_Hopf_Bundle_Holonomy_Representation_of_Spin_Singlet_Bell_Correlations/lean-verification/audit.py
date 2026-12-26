"""Generate audit requests and a declaration inventory from this project's source."""
import json,re
from pathlib import Path
decls=[]
for path in sorted(Path('HopfBell').glob('*.lean')):
    scopes=[]
    for n,line in enumerate(path.read_text().splitlines(),1):
        m=re.match(r'(namespace|section|end)\s*(\w+(?:\.\w+)*)?\s*$',line.strip())
        if m:
            label=m[2] or ''
            if m[1]=='namespace': scopes.append((label,True))
            elif m[1]=='section': scopes.append((label,False))
            elif scopes and (not label or scopes[-1][0]==label): scopes.pop()
        m=re.match(r'^\s*(?:@[\[\] A-Za-z]+\s+)?(?:theorem|lemma)\s+(\w+[\w\d\u2080-\u209f\']*)',line)
        if m:
            name='.'.join([s for s,v in scopes if v]+[m[1]])
            decls.append(dict(name=name, file=str(path), line=n))
assert decls and len({d['name'] for d in decls}) == len(decls)
Path('declarations.json').write_text(json.dumps(decls,ensure_ascii=False,indent=2)+'\n')
Path('Audit.lean').write_text('import HopfBell\n\n'+''.join('#print axioms '+d['name']+'\n' for d in decls))
