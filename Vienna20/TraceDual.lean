module

public import Vienna20.EffectDistance
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section


/-! Finite-dimensional spectral form of the unitary-dual trace norm. -/
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset
variable {d : Dim}

def IsUnitary (U : Sq d) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1

theorem gram_conj {I J : Type*} [Fintype J]
    (A : Matrix I J ℂ) {X : Matrix J J ℂ} (h : Quantum.GramPositive X) :
    Quantum.GramPositive (A * X * Aᴴ) := by
  obtain ⟨r,V,rfl⟩ := h
  refine ⟨r,A*V,?_⟩
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem adjoint_unitary {U : Sq d} (h : IsUnitary U) : IsUnitary Uᴴ := by
  simpa only [IsUnitary, conjTranspose_conjTranspose] using And.comm.mp h

theorem mul_unitary {U V : Sq d} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U*V) := by
  obtain ⟨h₁,h₂⟩ := hU
  obtain ⟨h₃,h₄⟩ := hV
  constructor
  · rw [conjTranspose_mul]
    calc
      _ = Vᴴ * ((Uᴴ*U)*V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁, one_mul, h₃]
  · rw [conjTranspose_mul]
    calc
      _ = U*((V*Vᴴ)*Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₄, one_mul, h₂]

theorem conjugate_effect {U F : Sq d} (hU : IsUnitary U) (hF : Effect F) :
    Effect (U * F * Uᴴ) := by
  refine ⟨gram_conj _ hF.1,?_⟩
  have h : 1 - U*F*Uᴴ = U*(1-F)*Uᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hU.2]
  rw [h]
  exact gram_conj _ hF.2

theorem trace_conjugate (U A F : Sq d) :
    trace (F * (U * A * Uᴴ)) = trace ((Uᴴ * F * U) * A) := by
  calc
    _ = trace ((F * U * A) * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = trace (Uᴴ * (F * U * A)) := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem unitary_column_sum {U : Sq d} (hU : IsUnitary U) (j : Wire d) :
    (∑ i, Complex.normSq (U i j)) = 1 := by
  have he := congrArg (fun H : Sq d => (H j j).re) hU.1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Matrix.one_apply_eq,
    Complex.one_re] at he
  have hc (z : ℂ) : (star z * z).re = Complex.normSq z := by
    rw [mul_comm]
    change (z * (starRingEnd ℂ) z).re = _
    rw [Complex.mul_conj, Complex.ofReal_re]
  simpa only [hc] using he

theorem unitary_entry_norm_le {U : Sq d} (hU : IsUnitary U) (i j : Wire d) :
    ‖U i j‖ ≤ 1 := by
  have he := single_le_sum (f := fun a => Complex.normSq (U a j))
    (fun a _ => Complex.normSq_nonneg (U a j)) (mem_univ i)
  change Complex.normSq (U i j) ≤ ∑ a, Complex.normSq (U a j) at he
  rw [unitary_column_sum hU, Complex.normSq_eq_norm_sq] at he
  nlinarith [norm_nonneg (U i j)]

theorem gram_diagonal {X : Sq d} (h : Quantum.GramPositive X) (i : Wire d) :
    0 ≤ (X i i).re := by
  obtain ⟨r,V,rfl⟩ := h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  apply sum_nonneg
  intro k _
  change 0 ≤ (V i k * (starRingEnd ℂ) (V i k)).re
  rw [Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem effect_diagonal {F : Sq d} (h : Effect F) (i : Wire d) :
    0 ≤ (F i i).re ∧ (F i i).re ≤ 1 := by
  have hi := gram_diagonal h.2 i
  exact ⟨gram_diagonal h.1 i, by simpa [Matrix.sub_apply, Complex.sub_re] using hi⟩

theorem trace_mul_diagonal (A : Sq d) (x : Wire d → ℂ) :
    trace (A * diagonal x) = ∑ i, A i i * x i := by
  simp [trace, Matrix.diag, Matrix.mul_diagonal]

theorem gram_hermitian {X : Sq d} (h : Quantum.GramPositive X) : X.IsHermitian := by
  obtain ⟨r,V,rfl⟩ := h
  simp [Matrix.IsHermitian,conjTranspose_mul]

theorem density_diff_spectral (X Y : Density d) :
    ∃ W : Sq d, ∃ ev : Wire d → ℝ, IsUnitary W ∧ (∑ i, ev i) = 0 ∧
      X.mat - Y.mat = W * diagonal (fun i => (ev i : ℂ)) * Wᴴ := by
  have hA : (X.mat - Y.mat).IsHermitian :=
    (gram_hermitian X.positive).sub (gram_hermitian Y.positive)
  let W : Sq d := hA.eigenvectorUnitary
  let ev := hA.eigenvalues
  have hU : IsUnitary W := by
    constructor
    · exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
    · exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hQ : X.mat - Y.mat = W * diagonal (fun i => (ev i : ℂ)) * Wᴴ := hA.spectral_theorem
  refine ⟨W,ev,hU,?_ ,hQ⟩
  have hz : trace (X.mat - Y.mat) = 0 := by
    rw [Matrix.trace_sub, X.normed, Y.normed, sub_self]
  rw [hQ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU.1, Matrix.one_mul, Matrix.trace_diagonal] at hz
  exact_mod_cast hz

end Vienna20.Operational
