import collections, hashlib, json, re
from pathlib import Path
r=lambda p: json.loads(Path(p).read_text())
def w(p,x):Path(p).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
prior=r('phase_i_manifest.json')
assert sha('source.tex')==prior['source_sha256']
assert sha('task.json')==prior['task_json_sha256']
assert sha('phase_i_root.lean')==prior['source_hashes']['HopfBell.lean']
for p,h in prior['source_hashes'].items():
    if p!='HopfBell.lean': assert sha(p)==h,(p,'changed baseline module')
old={x['name'] for x in r('phase_i_declarations.json')}
ds=r('declarations.json')
new={x['name'] for x in ds}
assert old<=new,(old-new)
log=Path('axiom_audit.txt').read_text()
assert 'sorryAx' not in log and 'error:' not in log
ax=sorted({a.strip() for grp in re.findall(r'depends on axioms: \[([^\]]*)\]',log) for a in grp.split(',')})
assert set(ax)<={'propext','Classical.choice','Quot.sound'},ax
seen={m[1] for l in log.splitlines() if (m:=re.match(r"'(.+?)' (?:depends on axioms:|does not depend on any axioms)",l))}
defs={x['name'] for x in r('definitions.json')}
assert seen==new|defs,(seen-(new|defs),(new|defs)-seen)
for f in ['phase_i_replay.log','phase_ii_integrated.log','build.log']:
    assert 'Build completed successfully.' in Path(f).read_text(),f
c=r('phase_i_claims.json')
rows={x['id']:x for x in c['claims']}
def amend(r, add=(), limitation=None, status=None):
    names=['HopfBell.'+x for x in add]
    if names and not set(names)<=new:return
    rows[r]['lean_declarations']=list(dict.fromkeys(rows[r]['lean_declarations']+names))
    if limitation: rows[r]['scope_or_gap']=limitation
    if status: rows[r]['status']=status
amend('ALG-02',['Pauli.observable_product','Pauli.observable_characteristic_det','Pauli.observable_dichotomic_spectrum'],
      'Full arbitrary-vector Pauli product and exact dichotomic characteristic determinant, with cyclic Pauli commutators.', 'KERNEL_VERIFIED')
amend('TOP-01',['GlobalHopf.continuous_project','GlobalHopf.project_surjective','GlobalHopf.circle_fiber_iff'],
      'Continuous onto projection; equal-image spinors are exactly unit-circle orbits.', 'KERNEL_VERIFIED')
amend('TOP-02',['GlobalHopf.project_quotient','GlobalHopf.north_circle_chart_projection','GlobalHopf.south_circle_chart_projection'],
      'Open quotient and explicit north/south product charts. Unverified: identification with imported projectivization, smooth structure and homotopy groups.', 'PARTIALLY_FORMALIZED')
amend('TOP-02',['GlobalHopf.compact_spinors','GlobalHopf.compact_directions'])
amend('TOP-02',['GlobalHopf.rayHomeomorph_mk','GlobalHopf.ray_equivalent_iff'], 'Open quotient, compact total/base spaces, explicit north/south equivariant product homeomorphisms, and a homeomorphism of normalized phase-orbits to the base. Unverified: equivalence with a separately defined projective space, smooth manifold structure, simple connectedness and fundamental groups.')
amend('BER-01',['BerryCharts.south_transition','BerryCharts.south_pullback_phi','BerryCharts.south_pullback_theta','BerryCharts.south_curvature','BerryCharts.gauge_shift'],
      'Both chart pullbacks and transitions checked, with common curvature coefficient. Abstract smooth-manifold connection object not constructed.')
amend('BER-01',['Geometry.berry_vertical_generator','Geometry.berry_constant_phase_invariant','Geometry.berry_horizontal_split'])
amend('BER-02',['ScalarTransport.scalarTransport_gauge','ScalarTransport.scalarTransport_gauge_winding','ScalarTransport.scalarTransport_unique'],
      'Local scalar ODE and gauge law with composition, reversal and integer-period invariance. No general patched holonomy or arbitrary-loop surface comparison.')
amend('CHERN-01',['Clutching.circleTransition_winding_iff','Clutching.coordinate_flux_eq_circle_winding','Clutching.north_curvature','Clutching.south_curvature'],
      'Circle transition winding is computed and equals normalized coordinate curvature flux. General cohomological first Chern class and tensor/dual bundle equivalences are not constructed.')
amend('LUNE-01',['MeridianTransport.loop_closed','MeridianTransport.loop_continuous','MeridianTransport.oriented_area_jacobian','MeridianTransport.chart_interior_injective'],
      'Actual closed two-meridian path; oriented area pullback and injective interior parameter chart; not a canonical geometric loop selected from the measurement vectors.')
amend('HOL-01',['MeridianTransport.loopLift_continuous','MeridianTransport.loopLift_horizontal','MeridianTransport.loop_projects','MeridianTransport.endpoint_multiplier','singlet_equals_meridian_endpoint'],
      'Actual continuous piecewise horizontal lift across the pole and exact inverse endpoint phase give the kernel for this path. Arbitrary-loop global Stokes and choice of spanning surface not formalized.')
amend('HOL-01',['meridian_equal_settings','meridian_opposite_settings','meridian_horizontal_real','singlet_equals_horizontal_meridian','regularized_lune_converges_to_meridian'])
amend('RIG-01',['meridian_endpoint_power_eq_flux','meridian_endpoint_power_rigidity'],
      'Both scalar proofs carry to integer powers of the inverse meridian endpoint. Full tensor-bundle construction is not inferred.')
c['status_evidence']='Clean Phase II build, fresh Phase I replay, public-declaration axiom audit; checked components only in partial rows.'
for q in c['claims']:
    assert set(q['lean_declarations'])<=new,q['id']
w('claims.json',c)
lines=['# Source-to-Lean traceability: Phase II','','Source is the unchanged confirmed TeX (2). Partial rows list exact component proofs, not substitutes for the missing result.','','| ID | Source lines | Claim | Coverage | Lean declarations and limits |','|---|---|---|---|---|']
for row in c['claims']:
    decls=', '.join('`'+n.removeprefix('HopfBell.')+'`' for n in row['lean_declarations'])
    lines.append(f"| {row['id']} | {row['source_lines']} | {row['claim']} | {row['status']} | {decls+': ' if decls else ''}{row['scope_or_gap']} |")
Path('TRACEABILITY.md').write_text('\n'.join(lines)+'\n')
counts=dict(collections.Counter(q['status'] for q in c['claims']))
summary={'project_status':'PARTIALLY_VERIFIED','claim_status_counts':counts,'phase_i_audited_public_declarations':len(old),
    'phase_ii_audited_public_theorems':len(new),'additional_public_theorems':len(new-old),
    'audited_public_definitions_and_abbreviations':len(defs),'phase_ii_audited_public_declarations':len(seen),
    'source_and_existing_module_hashes':'UNCHANGED','phase_i_replay':'PASS','phase_ii_clean_build':'PASS',
    'phase_ii_full_axiom_audit':'PASS','axioms':ax}
w('coverage_audit_v2.json',summary)
files=[Path('HopfBell.lean')]+sorted(Path('HopfBell').glob('*.lean'))
w('dependency_graph.json',{'module_imports':{str(x.with_suffix('')).replace('/','.'):re.findall(r'^import (HopfBell[\w.]*)$',x.read_text(),re.M) for x in files},
    'geometric_obligations':'phase_ii_dependency_graph.json'})
w('verification_manifest.json',{**summary,'source_sha256':sha('source.tex'),'task_json_sha256':sha('task.json'),
    'phase_ii_task_sha256':sha('task_phase_ii.json'),'mathlib_commit':prior['mathlib_commit'],'lean_toolchain':prior['lean_toolchain'],
    'build_log_sha256':sha('build.log'),'phase_i_replay_log_sha256':sha('phase_i_replay.log'),
    'axiom_audit_sha256':sha('axiom_audit.txt'),'source_hashes':{str(x):sha(x) for x in files}})
print(json.dumps(summary,indent=2))
