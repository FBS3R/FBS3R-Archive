import Mathlib
set_option maxHeartbeats 800000

/-! Concrete two-qubit matrix verification of source.tex §§2,8 and Appendices.
The Hilbert space indices are pairs of bits, without an abstract tensor-product axiom. -/
noncomputable section
namespace HopfBell.Pauli
open Matrix
abbrev Q := Fin 2
abbrev M := Matrix Q Q ℂ
abbrev Bipartite := Matrix (Q × Q) (Q × Q) ℂ

def σ : Fin 3 → M
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

def tensor (A B : M) : Bipartite := fun i j => A i.1 j.1 * B i.2 j.2

def observable (a : Fin 3 → ℝ) : M :=
  !![(a 2 : ℂ), (a 0 : ℂ) - (a 1 : ℂ) * Complex.I;
     (a 0 : ℂ) + (a 1 : ℂ) * Complex.I, -(a 2 : ℂ)]

def dot (a b : Fin 3 → ℝ) : ℝ := a 0*b 0+a 1*b 1+a 2*b 2

-- Unnormalized antisymmetric ket; its squared norm is two.
def singletNumerator (i : Q × Q) : ℂ :=
  if i.1 = 0 ∧ i.2 = 1 then 1 else if i.1 = 1 ∧ i.2 = 0 then -1 else 0

def density : Bipartite := fun i j =>
  (1/2 : ℂ) * singletNumerator i * star (singletNumerator j)

/-- Normalized ket (|01⟩-|10⟩)/√2 from the manuscript. -/
def singlet (i : Q × Q) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * singletNumerator i

theorem singlet_outer_product (i j : Q × Q) :
    singlet i * star (singlet j) = density i j := by
  have hr : (1 / Real.sqrt 2 : ℝ)^2 = 1/2 := by
    norm_num [div_pow, Real.sq_sqrt]
  have hc : (((1 / Real.sqrt 2 : ℝ) : ℂ))^2 = (1/2 : ℂ) := by
    calc
      _ = (((1 / Real.sqrt 2 : ℝ)^2 : ℝ) : ℂ) := by push_cast; rfl
      _ = _ := by rw [hr]; norm_num
  simp only [singlet, density, StarMul.star_mul, Complex.star_def, map_mul,
    Complex.conj_ofReal]
  calc
    _ = (((1 / Real.sqrt 2 : ℝ) : ℂ))^2 *
        singletNumerator i * star (singletNumerator j) := by
      simp only [Complex.star_def]; ring
    _ = _ := by rw [hc]; rfl

def partialTraceB (R : Bipartite) : M := fun i j => ∑ k : Q, R (i,k) (j,k)
def partialTraceA (R : Bipartite) : M := fun i j => ∑ k : Q, R (k,i) (k,j)

theorem pauli_trace (i : Fin 3) : Matrix.trace (σ i) = 0 := by
  fin_cases i <;> norm_num [σ, Matrix.trace, Fin.sum_univ_two]

theorem pauli_trace_mul (i j : Fin 3) :
    Matrix.trace (σ i * σ j) = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [σ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]

theorem density_pauli_expansion : density = (1/4 : ℂ) •
    (tensor 1 1 - ∑ i : Fin 3, tensor (σ i) (σ i)) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    norm_num [density, singletNumerator, tensor, σ, Fin.sum_univ_succ,
      Matrix.one_apply, Complex.I_sq]

theorem density_trace : Matrix.trace density = 1 := by
  norm_num [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two,
    density, singletNumerator]

theorem singlet_normalized : (∑ i : Q × Q, star (singlet i) * singlet i) = 1 := by
  calc
    _ = Matrix.trace density := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm, singlet_outer_product]
      rfl
    _ = 1 := density_trace

theorem reduced_A : partialTraceB density = (1/2 : ℂ) • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [partialTraceB, density, singletNumerator, Fin.sum_univ_two,
      Matrix.one_apply]

theorem reduced_B : partialTraceA density = (1/2 : ℂ) • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [partialTraceA, density, singletNumerator, Fin.sum_univ_two,
      Matrix.one_apply]

theorem local_expectation_A (a : Fin 3 → ℝ) :
    Matrix.trace (partialTraceB density * observable a) = 0 := by
  rw [reduced_A]
  simp [observable, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply]

theorem local_expectation_B (b : Fin 3 → ℝ) :
    Matrix.trace (partialTraceA density * observable b) = 0 := by
  rw [reduced_B]
  simp [observable, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply]

theorem singlet_correlation (a b : Fin 3 → ℝ) :
    Matrix.trace (density * tensor (observable a) (observable b)) = -(dot a b : ℂ) := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, density, singletNumerator, tensor, observable, dot]
  ring_nf <;> simp [Complex.I_sq] <;> ring

theorem expectation_as_trace (O : Bipartite) :
    (∑ i : Q × Q, ∑ j : Q × Q, star (singlet i) * O i j * singlet j) =
      Matrix.trace (density * O) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← singlet_outer_product]
  ring

theorem singlet_bra_ket_correlation (a b : Fin 3 → ℝ) :
    (∑ i : Q × Q, ∑ j : Q × Q,
      star (singlet i) * tensor (observable a) (observable b) i j * singlet j) =
      -(dot a b : ℂ) := by
  rw [expectation_as_trace, singlet_correlation]

theorem observable_square (a : Fin 3 → ℝ) :
    observable a * observable a = (dot a a : ℂ) • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [observable, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, dot] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem observable_hermitian (a : Fin 3 → ℝ) :
    (observable a).conjTranspose = observable a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [observable, Matrix.conjTranspose_apply, map_sub, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I] <;> ring

/-- All three total-spin generators annihilate the singlet numerator. -/
theorem total_spin_annihilates_numerator (axis : Fin 3) (i : Q × Q) :
    ∑ j : Q × Q, (tensor (σ axis) 1 i j + tensor 1 (σ axis) i j) *
      singletNumerator j = 0 := by
  rcases i with ⟨i,k⟩
  fin_cases axis <;> fin_cases i <;> fin_cases k <;>
    norm_num [tensor, σ, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, singletNumerator]

theorem total_spin_annihilates (axis : Fin 3) (i : Q × Q) :
    ∑ j : Q × Q, (tensor (σ axis) 1 i j + tensor 1 (σ axis) i j) *
      singlet j = 0 := by
  simp only [singlet]
  simp_rw [mul_left_comm _ (((1 / Real.sqrt 2 : ℝ) : ℂ))]
  rw [← Finset.mul_sum, total_spin_annihilates_numerator, mul_zero]

/-- The diagonal two-spinor action on the antisymmetric state is its determinant.
In particular every SU(2) matrix (indeed every determinant-one matrix) fixes it. -/
theorem diagonal_action_singlet (U : M) (i : Q × Q) :
    (∑ j : Q × Q, tensor U U i j * singlet j) = Matrix.det U * singlet i := by
  rcases i with ⟨i,k⟩
  fin_cases i <;> fin_cases k <;>
    simp [tensor, singlet, singletNumerator, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem singlet_invariant (U : M) (hU : Matrix.det U = 1) (i : Q × Q) :
    (∑ j : Q × Q, tensor U U i j * singlet j) = singlet i := by
  rw [diagonal_action_singlet, hU, one_mul]

/-- Pauli matrices square to the identity (the dichotomic observable condition). -/
theorem pauli_square (i : Fin 3) : σ i * σ i = 1 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [σ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.I_sq]

/-- The noncommuting Pauli relations, with orientation x,y,z. -/
theorem pauli_xy : σ 0 * σ 1 - σ 1 * σ 0 = (2 * Complex.I) • σ 2 := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [σ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pauli_yz : σ 1 * σ 2 - σ 2 * σ 1 = (2 * Complex.I) • σ 0 := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [σ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pauli_zx : σ 2 * σ 0 - σ 0 * σ 2 = (2 * Complex.I) • σ 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [σ, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq] <;>
      ring_nf <;> norm_num [Complex.I_sq]

end HopfBell.Pauli
