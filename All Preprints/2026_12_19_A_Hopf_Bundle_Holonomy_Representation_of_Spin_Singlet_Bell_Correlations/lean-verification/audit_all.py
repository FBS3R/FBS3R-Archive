"""Generate theorem and explicit public definition dependency audit."""
import json,re,runpy
from pathlib import Path
runpy.run_path('audit.py',run_name='__main__')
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
        m=re.match(r"^\s*(?:@\[[^\]]+\]\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|class|inductive|instance|axiom)\s+(\w+[\w\d\u2080-\u209f']*)",line)
        if m:
            name='.'.join([s for s,v in scopes if v]+[m[1]])
            decls.append(dict(name=name,file=str(path),line=n))
assert decls and len({d['name'] for d in decls}) == len(decls)
Path('definitions.json').write_text(json.dumps(decls,ensure_ascii=False,indent=2)+'\n')
with Path('Audit.lean').open('a') as f:
    f.write('\n'+''.join('#print axioms '+d['name']+'\n' for d in decls))
