import json
from pathlib import Path
decls={x['name'] for x in json.loads(Path('declarations.json').read_text())}
p=Path('remaining_obligations.json'); o=json.loads(p.read_text())
o['status']='PARTIALLY_VERIFIED'
data={
'REPLAY':('KERNEL_VERIFIED',[],'Pin retained; fresh replay and clean extension logs included.'),
'ORBIT':('KERNEL_VERIFIED',['GlobalHopf.continuous_project','GlobalHopf.project_surjective','GlobalHopf.circle_fiber_iff'],'Concrete normalized-spinor model.'),
'BUNDLE':('PARTIALLY_FORMALIZED',['GlobalHopf.project_quotient','GlobalHopf.north_circle_chart_projection','GlobalHopf.south_circle_chart_projection','GlobalHopf.rayHomeomorph_mk'],'Topological principal-circle data and normalized-ray space proved. Residual: equivalence with a separately defined projective space and smooth bundle instance.'),
'TOPOLOGY':('PARTIALLY_FORMALIZED',['GlobalHopf.compact_spinors','GlobalHopf.compact_directions'],'Compactness checked. Need manifold boundary, simple connectedness and specific π₁ statements for these spaces.'),
'CONNECTION':('PARTIALLY_FORMALIZED',['Geometry.berry_vertical_generator','Geometry.berry_constant_phase_invariant','Geometry.berry_horizontal_split','BerryCharts.south_transition','BerryCharts.south_curvature'],'Ambient Berry form and compatible chart coefficients proved. Need intrinsic smooth differential form/connection and curvature integration framework.'),
'LUNE':('KERNEL_VERIFIED',['MeridianTransport.loop_closed','MeridianTransport.loop_continuous','MeridianTransport.oriented_area_jacobian','MeridianTransport.chart_interior_injective','Geometry.bell_lune_area'],'Concrete oriented meridian model with coordinate area. No canonical choice of loop for each pair asserted.'),
'LIFT':('PARTIALLY_FORMALIZED',['MeridianTransport.loopLift_continuous','MeridianTransport.loopLift_horizontal','MeridianTransport.loop_projects','MeridianTransport.endpoint_multiplier','ScalarTransport.scalarTransport_unique'],'Explicit global-by-pieces meridian lift and scalar uniqueness in one chart. Need regularity of phase comparing arbitrary competing lifts, constancy on open arms, and gluing at the poles.'),
'LUNE_REP':('KERNEL_VERIFIED',['singlet_equals_meridian_endpoint','singlet_equals_horizontal_meridian','regularized_lune_converges_to_meridian','meridian_equal_settings','meridian_opposite_settings'],'Endpoint of the displayed actual horizontal lift, and its inverse under the manuscript convention. Not an arbitrary-loop theorem.'),
'SOLID_ANGLE':('NOT_FORMALIZED',[],'Construct oriented admissible spanning surfaces or chains and prove that the difference of area integrals is 4π times an integer. Periodicity of scalar exponentials alone cannot do this.'),
'GLOBAL_STOKES':('PARTIALLY_FORMALIZED',['Geometry.chart_rectangle_stokes','ScalarTransport.scalarTransport_gauge','ScalarTransport.scalarTransport_gauge_winding','ScalarTransport.scalarTransport_comp','ScalarTransport.scalarTransport_reverse'],'For arbitrary admissible curves: define patchwise parallel transport, prove subdivision and gauge independence, then Stokes with compatible local curvature and overlap winding.'),
'CHERN':('PARTIALLY_FORMALIZED',['Clutching.circleTransition_winding_iff','Clutching.coordinate_flux_eq_circle_winding'],'Identify the winding with an independently defined c₁ of the associated complex line bundle, with orientation.'),
'CHARGE':('PARTIALLY_FORMALIZED',['Clutching.circleTransition_tensor','Clutching.circleTransition_dual','Clutching.north_curvature','Clutching.south_curvature','meridian_endpoint_power_eq_flux','meridian_endpoint_power_rigidity'],'Construct global clutching line bundles, tensor/dual isomorphisms and induced transport. Powers of a proved multiplier and transition laws are not those constructions.'),
'PAULI':('KERNEL_VERIFIED',['Pauli.observable_product','Pauli.observable_dichotomic_spectrum'],'Characteristic determinant certifies both roots precisely.'),
'FS':('PARTIALLY_FORMALIZED',['FubiniStudy.overlap_norm_sq','FubiniStudy.fs_half_angle'],'Construct the intrinsic projective metric and prove its relation to the normalized-ray quotient.'),
}
for x in o['obligations']:
    st,ns,scope=data[x['id']]
    q=['HopfBell.'+n for n in ns]; assert set(q)<=decls,(x['id'],set(q)-decls)
    x.update(status=st,checked_declarations=q,scope_or_next_step=scope)
p.write_text(json.dumps(o,ensure_ascii=False,indent=2)+'\n')
