import Mathlib

/-! CHSH statements for the singlet kernel, independent of the geometric representation.
The upper bound below is a bound for singlet correlations, not a proof of the
separate operator-norm theorem for arbitrary observables. -/
noncomputable section
namespace HopfBell.CHSH

abbrev Vec3 := Fin 3 → ℝ

def dot (a b : Vec3) : ℝ := a 0*b 0 + a 1*b 1 + a 2*b 2

def unit (a : Vec3) : Prop := dot a a = 1

def singlet (a b : Vec3) : ℝ := -dot a b

def value (a a' b b' : Vec3) : ℝ :=
  singlet a b + singlet a b' + singlet a' b - singlet a' b'

/-- Singlet Tsirelson upper bound for arbitrary four unit vectors in real 3-space. -/
theorem singlet_tsirelson (a a' b b' : Vec3)
    (ha : unit a) (ha' : unit a') (hb : unit b) (hb' : unit b') :
    |value a a' b b'| ≤ 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  unfold unit dot at ha ha' hb hb'
  unfold value singlet dot
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_left hp).mp
    have hsum : 0 ≤
        (Real.sqrt 2 * a 0 - (b 0 + b' 0))^2 +
        (Real.sqrt 2 * a 1 - (b 1 + b' 1))^2 +
        (Real.sqrt 2 * a 2 - (b 2 + b' 2))^2 +
        (Real.sqrt 2 * a' 0 - (b 0 - b' 0))^2 +
        (Real.sqrt 2 * a' 1 - (b 1 - b' 1))^2 +
        (Real.sqrt 2 * a' 2 - (b 2 - b' 2))^2 := by positivity
    simp only [sub_sq, add_sq, mul_pow, hs] at hsum
    nlinarith only [hsum, ha, ha', hb, hb', hs]
  · apply (mul_le_mul_left hp).mp
    have hsum : 0 ≤
        (Real.sqrt 2 * a 0 + (b 0 + b' 0))^2 +
        (Real.sqrt 2 * a 1 + (b 1 + b' 1))^2 +
        (Real.sqrt 2 * a 2 + (b 2 + b' 2))^2 +
        (Real.sqrt 2 * a' 0 + (b 0 - b' 0))^2 +
        (Real.sqrt 2 * a' 1 + (b 1 - b' 1))^2 +
        (Real.sqrt 2 * a' 2 + (b 2 - b' 2))^2 := by positivity
    simp only [sub_sq, add_sq, mul_pow, hs] at hsum
    nlinarith only [hsum, ha, ha', hb, hb', hs]

def aMax : Vec3 := ![1, 0, 0]
def aMax' : Vec3 := ![0, 1, 0]
def bMax : Vec3 := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
def bMax' : Vec3 := ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]

 theorem maximizing_settings_unit :
    unit aMax ∧ unit aMax' ∧ unit bMax ∧ unit bMax' := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  refine ⟨by norm_num [unit, dot, aMax, Matrix.cons_val_two], by norm_num [unit, dot, aMax', Matrix.cons_val_two], ?_, ?_⟩
  all_goals
    norm_num [unit, dot, bMax, bMax', Matrix.cons_val_two]
    field_simp

 theorem maximizing_value : value aMax aMax' bMax bMax' = -2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  norm_num [value, singlet, dot, aMax, aMax', bMax, bMax', Matrix.cons_val_two]
  field_simp
  nlinarith

 theorem maximizing_magnitude : |value aMax aMax' bMax bMax'| = 2 * Real.sqrt 2 := by
  rw [maximizing_value]
  rw [abs_of_nonpos (by nlinarith [Real.sqrt_nonneg (2 : ℝ)])]
  ring

 theorem maximizing_violation : 2 < |value aMax aMax' bMax bMax'| := by
  rw [maximizing_magnitude]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

/-- The pointwise deterministic local inequality. -/
theorem deterministic_bound (a a' b b' : ℝ)
    (ha : a = -1 ∨ a = 1) (ha' : a' = -1 ∨ a' = 1)
    (hb : b = -1 ∨ b = 1) (hb' : b' = -1 ∨ b' = 1) :
    |a*b + a*b' + a'*b - a'*b'| ≤ 2 := by
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> norm_num

/-- Algebraic CHSH-square identity for commuting subsystems, with dichotomic
observables encoded as involutions. Tensor-product observables satisfy the
cross-commutation assumptions. This is separate from the norm estimate. -/
theorem operator_square {R : Type*} [Ring R] (a a' b b' : R)
    (ha : a*a = 1) (ha' : a'*a' = 1) (hb : b*b = 1) (hb' : b'*b' = 1)
    (hab : Commute a b) (hab' : Commute a b')
    (ha'b : Commute a' b) (ha'b' : Commute a' b') :
    (a*(b+b') + a'*(b-b'))^2 =
      4 - (a*a' - a'*a)*(b*b' - b'*b) := by
  have haa (x : R) : a*(a*x) = x := by rw [← mul_assoc, ha, one_mul]
  have haa' (x : R) : a'*(a'*x) = x := by rw [← mul_assoc, ha', one_mul]
  noncomm_ring [hab.symm.left_comm, hab'.symm.left_comm,
    ha'b.symm.left_comm, ha'b'.symm.left_comm, haa, haa', ha, ha', hb, hb']
  simp only [zsmul_one, Int.cast_ofNat] 
  abel

/-- The pointwise CHSH inequality also holds for bounded conditional means,
so stochastic local response probabilities are covered without determinization. -/
theorem stochastic_pointwise_bound (a a' b b' : ℝ)
    (ha : |a| ≤ 1) (ha' : |a'| ≤ 1) (hb : |b| ≤ 1) (hb' : |b'| ≤ 1) :
    |a*b + a*b' + a'*b - a'*b'| ≤ 2 := by
  have hsum : |b+b'| + |b-b'| ≤ 2 := by
    rcases abs_le.mp hb with ⟨hb0, hb1⟩
    rcases abs_le.mp hb' with ⟨hb'0, hb'1⟩
    by_cases hplus : 0 ≤ b+b' <;> by_cases hminus : 0 ≤ b-b'
    · rw [abs_of_nonneg hplus, abs_of_nonneg hminus]; linarith
    · rw [abs_of_nonneg hplus, abs_of_neg (lt_of_not_ge hminus)]; linarith
    · rw [abs_of_neg (lt_of_not_ge hplus), abs_of_nonneg hminus]; linarith
    · rw [abs_of_neg (lt_of_not_ge hplus), abs_of_neg (lt_of_not_ge hminus)]; linarith
  calc
    |a*b + a*b' + a'*b - a'*b'| = |a*(b+b') + a'*(b-b')| := by congr 1; ring
    _ ≤ |a*(b+b')| + |a'*(b-b')| := abs_add _ _
    _ = |a| *|b+b'| + |a'| *|b-b'| := by rw [abs_mul, abs_mul]
    _ ≤ 1*|b+b'| + 1*|b-b'| := add_le_add
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ha' (abs_nonneg _))
    _ ≤ 2 := by simpa using hsum

open MeasureTheory

/-- Bell-local CHSH bound on an arbitrary probability space. Integrability of the
four products is explicit; it follows from measurability and boundedness. -/
theorem bell_local_stochastic_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A A' B B' : Ω → ℝ)
    (hA : ∀ x, |A x| ≤ 1) (hA' : ∀ x, |A' x| ≤ 1)
    (hB : ∀ x, |B x| ≤ 1) (hB' : ∀ x, |B' x| ≤ 1)
    (h1 : Integrable (fun x => A x * B x) μ)
    (h2 : Integrable (fun x => A x * B' x) μ)
    (h3 : Integrable (fun x => A' x * B x) μ)
    (h4 : Integrable (fun x => A' x * B' x) μ) :
    |(∫ x, A x * B x ∂μ) + (∫ x, A x * B' x ∂μ) +
      (∫ x, A' x * B x ∂μ) - (∫ x, A' x * B' x ∂μ)| ≤ 2 := by
  let f : Ω → ℝ := fun x => A x*B x + A x*B' x + A' x*B x - A' x*B' x
  have hf : Integrable f μ := ((h1.add h2).add h3).sub h4
  have hp : ∀ x, |f x| ≤ 2 := fun x => stochastic_pointwise_bound _ _ _ _ (hA x) (hA' x) (hB x) (hB' x)
  have hu : (∫ x, f x ∂μ) ≤ 2 := by
    have := integral_mono hf (integrable_const (2 : ℝ)) (fun x => (abs_le.mp (hp x)).2)
    simpa using this
  have hl : -2 ≤ (∫ x, f x ∂μ) := by
    have := integral_mono (integrable_const (-2 : ℝ)) hf (fun x => (abs_le.mp (hp x)).1)
    simpa using this
  have he : (∫ x, f x ∂μ) = (∫ x, A x * B x ∂μ) + (∫ x, A x * B' x ∂μ) +
      (∫ x, A' x * B x ∂μ) - (∫ x, A' x * B' x ∂μ) := by
    have h12 : Integrable (fun x => A x*B x + A x*B' x) μ := h1.add h2
    have h123 : Integrable (fun x => A x*B x + A x*B' x + A' x*B x) μ := h12.add h3
    dsimp only [f]
    rw [integral_sub h123 h4, integral_add h12 h3, integral_add h1 h2]
  rw [← he]
  exact abs_le.mpr ⟨hl, hu⟩

theorem bell_local_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A A' B B' : Ω → ℝ)
    (hA : ∀ x, A x = -1 ∨ A x = 1) (hA' : ∀ x, A' x = -1 ∨ A' x = 1)
    (hB : ∀ x, B x = -1 ∨ B x = 1) (hB' : ∀ x, B' x = -1 ∨ B' x = 1)
    (h1 : Integrable (fun x => A x * B x) μ)
    (h2 : Integrable (fun x => A x * B' x) μ)
    (h3 : Integrable (fun x => A' x * B x) μ)
    (h4 : Integrable (fun x => A' x * B' x) μ) :
    |(∫ x, A x * B x ∂μ) + (∫ x, A x * B' x ∂μ) +
      (∫ x, A' x * B x ∂μ) - (∫ x, A' x * B' x ∂μ)| ≤ 2 := by
  apply bell_local_stochastic_bound μ A A' B B'
  · intro x; rcases hA x with h | h <;> simp [h]
  · intro x; rcases hA' x with h | h <;> simp [h]
  · intro x; rcases hB x with h | h <;> simp [h]
  · intro x; rcases hB' x with h | h <;> simp [h]
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- No deterministic Bell-local model on a probability space reproduces even
these four singlet values (hence none reproduces the complete singlet kernel). -/
theorem no_local_factorization {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A A' B B' : Ω → ℝ)
    (hA : ∀ x, A x = -1 ∨ A x = 1) (hA' : ∀ x, A' x = -1 ∨ A' x = 1)
    (hB : ∀ x, B x = -1 ∨ B x = 1) (hB' : ∀ x, B' x = -1 ∨ B' x = 1)
    (h1 : Integrable (fun x => A x * B x) μ)
    (h2 : Integrable (fun x => A x * B' x) μ)
    (h3 : Integrable (fun x => A' x * B x) μ)
    (h4 : Integrable (fun x => A' x * B' x) μ) :
    ¬ ((∫ x, A x * B x ∂μ) = singlet aMax bMax ∧
       (∫ x, A x * B' x ∂μ) = singlet aMax bMax' ∧
       (∫ x, A' x * B x ∂μ) = singlet aMax' bMax ∧
       (∫ x, A' x * B' x ∂μ) = singlet aMax' bMax') := by
  rintro ⟨e1, e2, e3, e4⟩
  have h := bell_local_bound μ A A' B B' hA hA' hB hB' h1 h2 h3 h4
  rw [e1, e2, e3, e4] at h
  exact (not_le_of_gt maximizing_violation) h

/-- The obstruction also rules out stochastic Bell-local responses, represented
by their conditional means in [-1,1]. -/
theorem no_stochastic_local_factorization {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A A' B B' : Ω → ℝ)
    (hA : ∀ x, |A x| ≤ 1) (hA' : ∀ x, |A' x| ≤ 1)
    (hB : ∀ x, |B x| ≤ 1) (hB' : ∀ x, |B' x| ≤ 1)
    (h1 : Integrable (fun x => A x * B x) μ)
    (h2 : Integrable (fun x => A x * B' x) μ)
    (h3 : Integrable (fun x => A' x * B x) μ)
    (h4 : Integrable (fun x => A' x * B' x) μ) :
    ¬ ((∫ x, A x * B x ∂μ) = singlet aMax bMax ∧
       (∫ x, A x * B' x ∂μ) = singlet aMax bMax' ∧
       (∫ x, A' x * B x ∂μ) = singlet aMax' bMax ∧
       (∫ x, A' x * B' x ∂μ) = singlet aMax' bMax') := by
  rintro ⟨e1, e2, e3, e4⟩
  have h := bell_local_stochastic_bound μ A A' B B' hA hA' hB hB' h1 h2 h3 h4
  rw [e1, e2, e3, e4] at h
  exact (not_le_of_gt maximizing_violation) h

end HopfBell.CHSH
