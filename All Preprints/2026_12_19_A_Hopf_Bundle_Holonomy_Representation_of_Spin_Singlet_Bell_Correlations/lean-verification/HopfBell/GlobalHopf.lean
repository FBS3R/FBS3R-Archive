import HopfBell.GeometryFibers

/-! Concrete global topological Hopf bundle. Total space is the unit sphere in
(ℂ²), base the unit sphere in (ℝ³), and the free structure group is Mathlib's
unit circle. The two chart inverses use positive square-root gauges. This
module asserts no smooth-bundle or connection claims. -/
noncomputable section
set_option maxHeartbeats 800000
namespace HopfBell.GlobalHopf
open Complex Geometry Topology Set

abbrev Spinors := {p : ℂ × ℂ // normSq p.1 + normSq p.2 = 1}
abbrev Directions := {n : ℝ × ℝ × ℝ // n.1^2 + n.2.1^2 + n.2.2^2 = 1}
abbrev Phases := {u : ℂ // normSq u = 1}

def project (p : Spinors) : Directions :=
  ⟨(hopfX p.val.1.re p.val.1.im p.val.2.re p.val.2.im,
    hopfY p.val.1.re p.val.1.im p.val.2.re p.val.2.im,
    hopfZ p.val.1.re p.val.1.im p.val.2.re p.val.2.im),
    hopf_maps_unit_sphere _ _ _ _ (by have h := p.property; simp only [normSq_apply] at h; nlinarith)⟩

def act (u : Phases) (p : Spinors) : Spinors :=
  ⟨(u.val*p.val.1,u.val*p.val.2), by
    simp [normSq_mul, u.property, p.property]⟩

theorem continuous_project : Continuous project := by
  unfold project
  apply Continuous.subtype_mk
  unfold hopfX hopfY hopfZ
  fun_prop

theorem continuous_act : Continuous (fun p : Phases × Spinors => act p.1 p.2) := by
  unfold act
  apply Continuous.subtype_mk
  fun_prop

theorem fiber_iff (p q : Spinors) : project p = project q ↔ ∃ u : Phases, act u p = q := by
  have he := hopf_fiber_iff _ _ _ _ p.property q.property
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    obtain ⟨u, hu, h₁, h₂⟩ := he.mp
      ⟨congrArg Prod.fst hv, congrArg (fun x => x.2.1) hv, congrArg (fun x => x.2.2) hv⟩
    exact ⟨⟨u,hu⟩, Subtype.ext (Prod.ext h₁.symm h₂.symm)⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨hx,hy,hz⟩ := he.mpr ⟨u.val,u.property,rfl,rfl⟩
    exact Subtype.ext (Prod.ext hx (Prod.ext hy hz))

theorem free (p : Spinors) (u v : Phases) (h : act u p = act v p) : u = v := by
  apply Subtype.ext
  have hv := congrArg Subtype.val h
  by_cases hp : p.val.1 = 0
  · have hn : p.val.2 ≠ 0 := by
      intro hq
      have hh := p.property
      simp [hp,hq] at hh
    exact mul_right_cancel₀ hn (congrArg Prod.snd hv)
  · exact mul_right_cancel₀ hp (congrArg Prod.fst hv)

abbrev North := {n : Directions // -1 < n.val.2.2}
def radius (n : North) := Real.sqrt ((1+n.val.val.2.2)/2)

theorem radius_pos (n : North) : 0 < radius n := by
  unfold radius
  apply Real.sqrt_pos.2
  have h := n.property
  linarith

theorem radius_sq (n : North) : radius n ^ 2 = (1+n.val.val.2.2)/2 := by
  unfold radius
  apply Real.sq_sqrt
  have h := n.property
  linarith

theorem north_other_sq (n : North) :
    (n.val.val.1/(2*radius n))^2 + (n.val.val.2.1/(2*radius n))^2 =
      (1-n.val.val.2.2)/2 := by
  have hr := ne_of_gt (radius_pos n)
  rw [div_pow, div_pow, ← add_div]
  apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) hr))).2
  have hs := n.val.property
  have he := radius_sq n
  linear_combination hs - (2-2*n.val.val.2.2)*he

def northSection (n : North) : Spinors :=
  ⟨((radius n : ℂ), ⟨n.val.val.1/(2*radius n),n.val.val.2.1/(2*radius n)⟩), by
    have hr := radius_sq n
    have hs := north_other_sq n
    simp only [normSq_apply,ofReal_re,ofReal_im, zero_mul, add_zero]
    nlinarith⟩

theorem northSection_projects (n : North) : project (northSection n) = n.val := by
  apply Subtype.ext
  apply Prod.ext
  · have hr := ne_of_gt (radius_pos n)
    change 2*(radius n*(n.val.val.1/(2*radius n))+0*(n.val.val.2.1/(2*radius n))) = _
    field_simp [hr] <;> ring
  · apply Prod.ext
    · have hr := ne_of_gt (radius_pos n)
      change 2*(radius n*(n.val.val.2.1/(2*radius n))-0*(n.val.val.1/(2*radius n))) = _
      field_simp [hr] <;> ring
    · change radius n^2+0^2-(n.val.val.1/(2*radius n))^2-(n.val.val.2.1/(2*radius n))^2 = _
      have hr := radius_sq n
      have hs := north_other_sq n
      nlinarith

theorem continuous_radius : Continuous radius := by
  unfold radius
  apply Real.continuous_sqrt.comp
  fun_prop

theorem continuous_northSection : Continuous northSection := by
  unfold northSection
  apply Continuous.subtype_mk
  show Continuous (fun n : North => ((radius n : ℂ),
    Complex.mk (n.val.val.1/(2*radius n)) (n.val.val.2.1/(2*radius n))))
  have hd : Continuous (fun n : North => 2 * radius n) := continuous_const.mul continuous_radius
  have hx : Continuous (fun n : North => n.val.val.1) := by fun_prop
  have hy : Continuous (fun n : North => n.val.val.2.1) := by fun_prop
  have hx' := hx.div hd (fun n => mul_ne_zero (by norm_num) (ne_of_gt (radius_pos n)))
  have hy' := hy.div hd (fun n => mul_ne_zero (by norm_num) (ne_of_gt (radius_pos n)))
  exact (continuous_ofReal.comp continuous_radius).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp (hx'.prodMk hy'))

def flipDirection (n : Directions) : Directions :=
  ⟨(n.val.1,-n.val.2.1,-n.val.2.2), by simpa using n.property⟩

def flipSpinor (p : Spinors) : Spinors :=
  ⟨(p.val.2,p.val.1), by simpa [add_comm] using p.property⟩

theorem project_flip (p : Spinors) : project (flipSpinor p) = flipDirection (project p) := by
  apply Subtype.ext
  apply Prod.ext
  · change hopfX _ _ _ _ = hopfX _ _ _ _
    unfold hopfX flipSpinor
    ring
  · apply Prod.ext
    · change hopfY _ _ _ _ = -hopfY _ _ _ _
      unfold hopfY flipSpinor
      ring
    · change hopfZ _ _ _ _ = -hopfZ _ _ _ _
      unfold hopfZ flipSpinor
      ring

theorem project_surjective : Function.Surjective project := by
  intro n
  by_cases hn : -1 < n.val.2.2
  · exact ⟨northSection ⟨n,hn⟩, northSection_projects _⟩
  · have hm : -1 < (flipDirection n).val.2.2 := by
      change -1 < -n.val.2.2
      linarith
    refine ⟨flipSpinor (northSection ⟨flipDirection n, hm⟩), ?_⟩
    rw [project_flip, northSection_projects]
    apply Subtype.ext
    simp [flipDirection]

abbrev OverNorth := {p : Spinors // -1 < (project p).val.2.2}
def northBase (p : OverNorth) : North := ⟨project p.val,p.property⟩

theorem northPhase_exists (p : OverNorth) :
    ∃ u : Phases, act u (northSection (northBase p)) = p.val :=
  (fiber_iff _ _).mp (northSection_projects _)

def northPhase (p : OverNorth) : Phases :=
  ⟨p.val.val.1 / (radius (northBase p) : ℂ), by
    obtain ⟨u,hu⟩ := northPhase_exists p
    have hu1 : u.val * (radius (northBase p) : ℂ) = p.val.val.1 :=
      congrArg (fun q : Spinors => q.val.1) hu
    have hr : (radius (northBase p) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (radius_pos (northBase p))
    rw [← hu1, mul_div_cancel_right₀ _ hr]
    exact u.property⟩

theorem north_decode (p : OverNorth) : act (northPhase p) (northSection (northBase p)) = p.val := by
  obtain ⟨u,hu⟩ := northPhase_exists p
  have he : northPhase p = u := by
    apply Subtype.ext
    change p.val.val.1 / (radius (northBase p) : ℂ) = u.val
    have hu1 : u.val * (radius (northBase p) : ℂ) = p.val.val.1 :=
      congrArg (fun q : Spinors => q.val.1) hu
    rw [← hu1, mul_div_cancel_right₀]
    exact_mod_cast ne_of_gt (radius_pos (northBase p))
  rw [he]
  exact hu

theorem project_act (u : Phases) (p : Spinors) : project (act u p) = project p :=
  ((fiber_iff p (act u p)).mpr ⟨u,rfl⟩).symm

def northEncode (x : North × Phases) : OverNorth :=
  ⟨act x.2 (northSection x.1), by
    rw [project_act,northSection_projects]
    exact x.1.property⟩

theorem continuous_northBase : Continuous northBase :=
  (continuous_project.comp continuous_subtype_val).subtype_mk _

theorem continuous_northPhase : Continuous northPhase := by
  unfold northPhase
  apply Continuous.subtype_mk
  show Continuous (fun p : OverNorth => p.val.val.1 / (radius (northBase p) : ℂ))
  apply Continuous.div
  · fun_prop
  · exact continuous_ofReal.comp (continuous_radius.comp continuous_northBase)
  · intro p
    exact_mod_cast ne_of_gt (radius_pos (northBase p))

def northTrivialization : OverNorth ≃ₜ North × Phases where
  toFun p := (northBase p,northPhase p)
  invFun := northEncode
  left_inv p := Subtype.ext (north_decode p)
  right_inv x := by
    rcases x with ⟨n,u⟩
    have hb : northBase (northEncode (n,u)) = n := by
      apply Subtype.ext
      change project (act u (northSection n)) = n.val
      rw [project_act,northSection_projects]
    apply Prod.ext hb
    apply free (northSection n)
    have h := north_decode (northEncode (n,u))
    rw [hb] at h
    exact h
  continuous_toFun := continuous_northBase.prodMk continuous_northPhase
  continuous_invFun := by
    unfold northEncode
    apply Continuous.subtype_mk
    exact continuous_act.comp (continuous_snd.prodMk (continuous_northSection.comp continuous_fst))

abbrev South := {n : Directions // n.val.2.2 < 1}
abbrev OverSouth := {p : Spinors // (project p).val.2.2 < 1}

theorem continuous_flipDirection : Continuous flipDirection := by
  unfold flipDirection
  apply Continuous.subtype_mk
  fun_prop

theorem continuous_flipSpinor : Continuous flipSpinor := by
  unfold flipSpinor
  apply Continuous.subtype_mk
  fun_prop

def flipBase : North ≃ₜ South where
  toFun n := ⟨flipDirection n.val, by
    change -n.val.val.2.2 < 1
    have := n.property
    linarith⟩
  invFun n := ⟨flipDirection n.val, by
    change -1 < -n.val.val.2.2
    have := n.property
    linarith⟩
  left_inv n := Subtype.ext (Subtype.ext (by simp [flipDirection]))
  right_inv n := Subtype.ext (Subtype.ext (by simp [flipDirection]))
  continuous_toFun := (continuous_flipDirection.comp continuous_subtype_val).subtype_mk (fun x => by
    change -x.val.val.2.2 < 1
    have := x.property
    linarith)
  continuous_invFun := (continuous_flipDirection.comp continuous_subtype_val).subtype_mk (fun x => by
    change -1 < -x.val.val.2.2
    have := x.property
    linarith)

def flipTotal : OverSouth ≃ₜ OverNorth where
  toFun p := ⟨flipSpinor p.val, by
    rw [project_flip]
    change -1 < -(project p.val).val.2.2
    have := p.property
    linarith⟩
  invFun p := ⟨flipSpinor p.val, by
    rw [project_flip]
    change -(project p.val).val.2.2 < 1
    have := p.property
    linarith⟩
  left_inv p := Subtype.ext (Subtype.ext rfl)
  right_inv p := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := (continuous_flipSpinor.comp continuous_subtype_val).subtype_mk (fun x => by
    change -1 < (project (flipSpinor x.val)).val.2.2
    rw [project_flip]
    change -1 < -(project x.val).val.2.2
    have := x.property
    linarith)
  continuous_invFun := (continuous_flipSpinor.comp continuous_subtype_val).subtype_mk (fun x => by
    change (project (flipSpinor x.val)).val.2.2 < 1
    rw [project_flip]
    change -(project x.val).val.2.2 < 1
    have := x.property
    linarith)

def southTrivialization : OverSouth ≃ₜ South × Phases :=
  flipTotal.trans (northTrivialization.trans (flipBase.prodCongr (Homeomorph.refl Phases)))

theorem north_projection (p : OverNorth) : (northTrivialization p).1.val = project p.val := rfl
theorem south_projection (p : OverSouth) : (southTrivialization p).1.val = project p.val := by
  change flipDirection (project (flipSpinor p.val)) = project p.val
  rw [project_flip]
  apply Subtype.ext
  simp [flipDirection]

def phaseMul (u v : Phases) : Phases :=
  ⟨u.val*v.val, by simp [normSq_mul,u.property,v.property]⟩
def phaseOne : Phases := ⟨1,by simp⟩

theorem act_one (p : Spinors) : act phaseOne p = p := by
  apply Subtype.ext
  simp [act, phaseOne]

theorem act_mul (u v : Phases) (p : Spinors) :
    act (phaseMul u v) p = act u (act v p) := by
  apply Subtype.ext
  simp [act,phaseMul,mul_assoc]

theorem phase_chart_equivariant (u v : Phases) (n : North) :
    (northEncode (n,phaseMul u v)).val = act u (northEncode (n,v)).val :=
  act_mul u v (northSection n)

theorem charts_cover (n : Directions) : -1 < n.val.2.2 ∨ n.val.2.2 < 1 := by
  by_cases h : -1 < n.val.2.2
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem north_open : IsOpen {n : Directions | -1 < n.val.2.2} := by
  apply isOpen_lt continuous_const
  fun_prop

theorem south_open : IsOpen {n : Directions | n.val.2.2 < 1} := by
  apply isOpen_lt _ continuous_const
  fun_prop

theorem project_open : IsOpenMap project := by
  intro s hs
  have hn : IsOpen ((fun p : OverNorth => project p.val) '' (Subtype.val ⁻¹' s)) := by
    have hm : IsOpenMap (fun p : OverNorth => project p.val) := by
      exact north_open.isOpenMap_subtype_val.comp (isOpenMap_fst.comp northTrivialization.isOpenMap)
    exact hm _ (hs.preimage continuous_subtype_val)
  have ht : IsOpen ((fun p : OverSouth => project p.val) '' (Subtype.val ⁻¹' s)) := by
    have hm : IsOpenMap (fun p : OverSouth => project p.val) := by
      have he : (fun p : OverSouth => project p.val) =
          (fun p : OverSouth => (southTrivialization p).1.val) :=
        funext (fun p => (south_projection p).symm)
      rw [he]
      exact south_open.isOpenMap_subtype_val.comp (isOpenMap_fst.comp southTrivialization.isOpenMap)
    exact hm _ (hs.preimage continuous_subtype_val)
  convert hn.union ht using 1
  ext n
  constructor
  · rintro ⟨p,hp,rfl⟩
    rcases charts_cover (project p) with h | h
    · exact Or.inl ⟨⟨p,h⟩,hp,rfl⟩
    · exact Or.inr ⟨⟨p,h⟩,hp,rfl⟩
  · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact ⟨p.val,hp,rfl⟩
    · exact ⟨p.val,hp,rfl⟩

theorem project_quotient : IsQuotientMap project :=
  project_open.isQuotientMap continuous_project project_surjective

theorem phase_mem_sphere (u : Phases) : u.val ∈ Submonoid.unitSphere ℂ := by
  have hu := u.property
  rw [normSq_eq_norm_sq] at hu
  change dist u.val 0 = 1
  rw [dist_zero_right]
  exact (sq_eq_sq₀ (norm_nonneg u.val) (by norm_num)).mp (by simpa using hu)

def phaseCircle : Phases ≃ₜ Circle where
  toFun u := ⟨u.val, phase_mem_sphere u⟩
  invFun u := ⟨(u : ℂ), Circle.normSq_coe u⟩
  left_inv u := Subtype.ext rfl
  right_inv u := Circle.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk phase_mem_sphere
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val

theorem phaseCircle_mul (u v : Phases) :
    phaseCircle (phaseMul u v) = phaseCircle u * phaseCircle v := Circle.ext rfl

theorem flip_act (u : Phases) (p : Spinors) :
    flipSpinor (act u p) = act u (flipSpinor p) := Subtype.ext rfl

theorem south_encode_equivariant (u v : Phases) (n : South) :
    (southTrivialization.symm (n,phaseMul u v)).val =
      act u (southTrivialization.symm (n,v)).val := by
  change flipSpinor (act (phaseMul u v) (northSection (flipBase.symm n))) =
    act u (flipSpinor (act v (northSection (flipBase.symm n))))
  rw [act_mul,flip_act]

theorem z_bounds (n : Directions) : -1 ≤ n.val.2.2 ∧ n.val.2.2 ≤ 1 := by
  have hn := n.property
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg n.val.1,sq_nonneg n.val.2.1]) (by norm_num)

theorem north_iff (n : Directions) : -1 < n.val.2.2 ↔ n.val.2.2 ≠ -1 := by
  have h := (z_bounds n).1
  exact ⟨ne_of_gt, fun k => lt_of_le_of_ne h (Ne.symm k)⟩

theorem south_iff (n : Directions) : n.val.2.2 < 1 ↔ n.val.2.2 ≠ 1 := by
  have h := (z_bounds n).2
  exact ⟨ne_of_lt, fun k => lt_of_le_of_ne h k⟩

def circleAct (u : Circle) (p : Spinors) : Spinors := act (phaseCircle.symm u) p

theorem continuous_circleAct : Continuous (fun p : Circle × Spinors => circleAct p.1 p.2) :=
  continuous_act.comp ((phaseCircle.symm.continuous.comp continuous_fst).prodMk continuous_snd)

theorem circleAct_one (p : Spinors) : circleAct 1 p = p := act_one p

theorem circleAct_mul (u v : Circle) (p : Spinors) :
    circleAct (u*v) p = circleAct u (circleAct v p) := by
  change act (phaseMul (phaseCircle.symm u) (phaseCircle.symm v)) p =
    act (phaseCircle.symm u) (act (phaseCircle.symm v) p)
  exact act_mul _ _ _

theorem circleAct_free (p : Spinors) (u v : Circle)
    (h : circleAct u p = circleAct v p) : u = v :=
  phaseCircle.symm.injective (free p _ _ h)

theorem circle_fiber_iff (p q : Spinors) :
    project p = project q ↔ ∃ u : Circle, circleAct u p = q := by
  rw [fiber_iff]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨phaseCircle u,by simpa [circleAct] using hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨phaseCircle.symm u,hu⟩

def northCircleChart : OverNorth ≃ₜ North × Circle :=
  northTrivialization.trans ((Homeomorph.refl North).prodCongr phaseCircle)

def southCircleChart : OverSouth ≃ₜ South × Circle :=
  southTrivialization.trans ((Homeomorph.refl South).prodCongr phaseCircle)

theorem north_circle_chart_projection (p : OverNorth) :
    (northCircleChart p).1.val = project p.val := north_projection p

theorem south_circle_chart_projection (p : OverSouth) :
    (southCircleChart p).1.val = project p.val := south_projection p

theorem north_chart_phase (p : OverNorth) :
    (northTrivialization p).2.val = p.val.val.1 / (radius (northBase p) : ℂ) := rfl

theorem south_chart_phase (p : OverSouth) :
    (southTrivialization p).2.val = p.val.val.2 / (radius (northBase (flipTotal p)) : ℂ) := rfl

theorem north_circle_chart_equivariant (u v : Circle) (n : North) :
    (northCircleChart.symm (n,u*v)).val = circleAct u (northCircleChart.symm (n,v)).val :=
  phase_chart_equivariant (phaseCircle.symm u) (phaseCircle.symm v) n

theorem south_circle_chart_equivariant (u v : Circle) (n : South) :
    (southCircleChart.symm (n,u*v)).val = circleAct u (southCircleChart.symm (n,v)).val :=
  south_encode_equivariant (phaseCircle.symm u) (phaseCircle.symm v) n

end HopfBell.GlobalHopf
