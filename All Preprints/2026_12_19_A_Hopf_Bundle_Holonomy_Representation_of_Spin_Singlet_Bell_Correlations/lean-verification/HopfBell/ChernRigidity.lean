import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

namespace HopfBell

/-- Analytic charged lune kernel; no assertion of geometric realizability here. -/
noncomputable def chargedLuneKernel (q : ℤ) (θ : ℝ) : ℝ :=
  Real.cos ((q : ℝ) * (Real.pi - θ))

private theorem cos_reflect (t : ℝ) : Real.cos (Real.pi - t) = -Real.cos t := by
  rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]
  ring

private theorem abs_cast_cos (q : ℤ) (x : ℝ) :
    Real.cos (|(q : ℝ)| * x) = Real.cos ((q : ℝ) * x) := by
  by_cases h : 0 ≤ (q : ℝ)
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h), neg_mul, Real.cos_neg]

/-- Exact rigidity of the analytic kernel on the full angle interval.
The witness argument tests the first minimum of the high-frequency cosine. -/
theorem chern_charge_rigidity_analytic (q : ℤ) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      chargedLuneKernel q θ = -Real.cos θ) ↔ q = 1 ∨ q = -1 := by
  constructor
  · intro h
    have H (t : ℝ) (ht : 0 ≤ t) (hπ : t ≤ Real.pi) :
        Real.cos (|(q : ℝ)| * t) = Real.cos t := by
      have hh := h (Real.pi - t) (by linarith) (by linarith)
      unfold chargedLuneKernel at hh
      rw [show Real.pi - (Real.pi - t) = t by ring, cos_reflect, neg_neg] at hh
      rwa [abs_cast_cos]
    have hnz : q ≠ 0 := by
      intro hq
      have hh := H Real.pi Real.pi_pos.le le_rfl
      norm_num [hq, Real.cos_pi] at hh
    by_cases hq : q = 1 ∨ q = -1
    · exact hq
    exfalso
    have hi : q ≤ -2 ∨ 2 ≤ q := by omega
    let m : ℝ := |(q : ℝ)|
    have hm : 1 < m := by
      rcases hi with hneg | hpos
      · have hh : (q : ℝ) ≤ -2 := by exact_mod_cast hneg
        dsimp [m]
        rw [abs_of_nonpos (by linarith : (q : ℝ) ≤ 0)]
        linarith
      · have hh : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpos
        dsimp [m]
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ))]
        linarith
    have hm0 : 0 < m := by linarith
    let t := Real.pi / m
    have ht : 0 ≤ t := div_nonneg Real.pi_pos.le hm0.le
    have hlt : t < Real.pi := (div_lt_iff₀ hm0).mpr (by nlinarith [Real.pi_pos])
    have hh := H t ht hlt.le
    change Real.cos (m * t) = Real.cos t at hh
    have hmt : m * t = Real.pi := by dsimp [t]; field_simp
    rw [hmt] at hh
    have hstrict : Real.cos Real.pi < Real.cos t :=
      Real.strictAntiOn_cos ⟨ht, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
    exact (ne_of_lt hstrict) hh
  · rintro (rfl | rfl) θ _ _
    · simp [chargedLuneKernel, cos_reflect]
    · simp [chargedLuneKernel, cos_reflect, Real.cos_neg]

theorem odd_charge_of_anticorrelation (q : ℤ)
    (h : chargedLuneKernel q 0 = -1) : Odd q := by
  by_contra hn
  have he := Int.not_odd_iff_even.mp hn
  have hz : ((-1 : ℝ) ^ q) = 1 := by
    rw [← Int.cast_negOnePow ℝ, Int.negOnePow_even q he]
    norm_num
  have hc := Real.cos_int_mul_pi_sub 0 q
  rw [sub_zero, Real.cos_zero, mul_one, hz] at hc
  unfold chargedLuneKernel at h
  rw [sub_zero, hc] at h
  norm_num at h

theorem charged_kernel_of_odd (q : ℤ) (hq : Odd q) (θ : ℝ) :
    chargedLuneKernel q θ = -Real.cos ((q : ℝ) * θ) := by
  have hz : ((-1 : ℝ) ^ q) = -1 := by
    rw [← Int.cast_negOnePow ℝ, Int.negOnePow_odd q hq]
    norm_num
  unfold chargedLuneKernel
  rw [mul_sub, Real.cos_int_mul_pi_sub, hz, neg_one_mul]

open Polynomial
open Polynomial.Chebyshev

private theorem T_degree_lead (n : ℕ) :
    (T ℝ n).natDegree = n ∧ (T ℝ n).leadingCoeff = 2 ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have ⟨hd0, _⟩ := ih n (by omega)
      have ⟨hd1, hl1⟩ := ih (n + 1) (by omega)
      have hA : ((2 : ℝ[X]) * X).natDegree = 1 := by
        simp [natDegree_C_mul (p := (X : ℝ[X])) (a := (2 : ℝ)), show (2 : ℝ[X]) = Polynomial.C 2 by exact (map_ofNat (Polynomial.C : ℝ →+* ℝ[X]) 2).symm]
      have hA' : ((2 : ℝ[X]) * X).leadingCoeff = 2 := by
        rw [show (2 : ℝ[X]) = Polynomial.C 2 by exact (map_ofNat (Polynomial.C : ℝ →+* ℝ[X]) 2).symm, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
      have hB : T ℝ ((n : ℤ) + 1) ≠ 0 := by
        intro he
        have hd : (T ℝ ((n : ℤ) + 1)).natDegree = n + 1 := by simpa using hd1
        rw [he, natDegree_zero] at hd
        omega
      have hC : ((2 : ℝ[X]) * X) ≠ 0 := by
        intro he
        rw [he, natDegree_zero] at hA
        contradiction
      have hd : ((2 : ℝ[X]) * X * T ℝ ((n : ℤ) + 1)).natDegree = n + 2 := by
        rw [natDegree_mul hC hB, hA, show (T ℝ ((n : ℤ) + 1)).natDegree = n + 1 by simpa using hd1]
        omega
      have hlt : (T ℝ n).natDegree < ((2 : ℝ[X]) * X * T ℝ ((n : ℤ) + 1)).natDegree := by
        rw [hd0, hd]; omega
      push_cast
      rw [T_add_two]
      constructor
      · rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hd]
      · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), leadingCoeff_mul, hA']
        have hl : (T ℝ ((n : ℤ) + 1)).leadingCoeff = (2 : ℝ) ^ n := by simpa using hl1
        rw [hl, pow_succ]
        ring

/-- Independent Chebyshev proof of necessity, by equality on an infinite interval. -/
theorem chern_charge_necessity_chebyshev (q : ℤ)
    (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      chargedLuneKernel q θ = -Real.cos θ) : q = 1 ∨ q = -1 := by
  let p : ℝ[X] := T ℝ q - X
  have hroot : Set.Icc (-1 : ℝ) 1 ⊆ { x | IsRoot p x } := by
    intro x hx
    let t := Real.arccos x
    have hc : Real.cos t = x := Real.cos_arccos hx.1 hx.2
    have hh := h (Real.pi - t) (sub_nonneg.mpr (Real.arccos_le_pi x))
      (sub_le_self _ (Real.arccos_nonneg x))
    unfold chargedLuneKernel at hh
    rw [show Real.pi - (Real.pi - t) = t by ring, cos_reflect, neg_neg] at hh
    change p.eval x = 0
    rw [show x = Real.cos t from hc.symm]
    simp only [p, eval_sub, eval_X, T_real_cos, hh, sub_self]
  have hp := eq_zero_of_infinite_isRoot p ((Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono hroot)
  have he : T ℝ q = X := sub_eq_zero.mp hp
  have hd := (T_degree_lead q.natAbs).1
  rw [T_natAbs, he, natDegree_X] at hd
  exact Int.natAbs_eq_iff.mp hd.symm

/-- The manuscript's full scalar rigidity statement, independently of the
analytic witness proof. -/
theorem chern_charge_rigidity (q : ℤ) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      chargedLuneKernel q θ = -Real.cos θ) ↔ q = 1 ∨ q = -1 := by
  constructor
  · exact chern_charge_necessity_chebyshev q
  · rintro (rfl | rfl) θ _ _
    · simp [chargedLuneKernel, cos_reflect]
    · simp [chargedLuneKernel, cos_reflect, Real.cos_neg]

end HopfBell
