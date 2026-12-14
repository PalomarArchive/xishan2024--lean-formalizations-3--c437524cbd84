module

public import Vienna20.ProtocolTheory
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

open scoped ComplexOrder

theorem gram_posSemidef {I : Type*} [Fintype I] {X : Matrix I I ℂ}
    (h : Quantum.GramPositive X) : X.PosSemidef := by
  obtain ⟨r,V,rfl⟩ := h
  exact posSemidef_self_mul_conjTranspose V

structure SpectralData (d : Dim) where
  vec : Sq d
  val : Wire d → ℝ
  orth : IsUnitary vec
  pos : ∀ a, 0 ≤ val a

def SpectralData.op (A : SpectralData d) : Sq d :=
  A.vec * diagonal (fun j => (A.val j : ℂ)) * A.vecᴴ

def spectrum (X : Density d) : SpectralData d where
  vec := (gram_hermitian X.positive).eigenvectorUnitary
  val := (gram_hermitian X.positive).eigenvalues
  orth := ⟨Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩
  pos := (gram_posSemidef X.positive).eigenvalues_nonneg

theorem spectrum_op (X : Density d) : (spectrum X).op = X.mat :=
  (gram_hermitian X.positive).spectral_theorem.symm

theorem SpectralData.mass (A : SpectralData d) : (∑ a, A.val a) = (trace A.op).re := by
  rw [op,trace_mul_comm,← Matrix.mul_assoc,A.orth.1,one_mul,trace_diagonal]
  simp only [Complex.re_sum,Complex.ofReal_re]

theorem spectrum_mass (X : Density d) : ∑ a, (spectrum X).val a = 1 := by
  rw [SpectralData.mass,spectrum_op,X.normed,Complex.one_re]

def partialTranspose (A : Sq d) : Sq d := fun a b => A (a.1,b.2) (b.1,a.2)

def RainsBudget (A : Sq d) : Prop :=
  ∀ U : Sq d, IsUnitary U → ‖trace (U * partialTranspose A)‖ ≤ 1

theorem RainsBudget.mass {A : SpectralData d} (h : RainsBudget A.op) :
    ∑ a, A.val a ≤ 1 := by
  have ht := h 1 (by simp [IsUnitary])
  rw [one_mul] at ht
  rw [A.mass]
  exact (Complex.re_le_norm _).trans ht

theorem density_unitary_bound (X : Density d) {U : Sq d} (hu : IsUnitary U) :
    ‖trace (U * X.mat)‖ ≤ 1 := by
  let A := spectrum X
  have hw := mul_unitary (mul_unitary (adjoint_unitary A.orth) hu) A.orth
  rw [← spectrum_op X, SpectralData.op, trace_conjugate, trace_mul_diagonal]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) (spectrum_mass X).le)
  intro j _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (A.pos j)]
  exact mul_le_of_le_one_left (A.pos j) (unitary_entry_norm_le hw j j)

theorem ppt_budget (X : Density d) (hp : Quantum.GramPositive (partialTranspose X.mat)) :
    RainsBudget X.mat :=
  fun _ hu => density_unitary_bound ⟨_,hp,X.normed⟩ hu

def overlaps (A B : SpectralData d) (a b : Wire d) : ℝ :=
  Complex.normSq ((A.vecᴴ * B.vec) a b)

theorem overlaps_nonneg (A B : SpectralData d) (a b : Wire d) : 0 ≤ overlaps A B a b :=
  Complex.normSq_nonneg _

theorem overlaps_column (A B : SpectralData d) (b : Wire d) :
    ∑ a, overlaps A B a b = 1 :=
  unitary_column_sum (mul_unitary (adjoint_unitary A.orth) B.orth) b

theorem overlaps_row (A B : SpectralData d) (a : Wire d) :
    ∑ b, overlaps A B a b = 1 := by
  have h := unitary_column_sum (adjoint_unitary (mul_unitary (adjoint_unitary A.orth) B.orth)) a
  simpa only [overlaps,Matrix.conjTranspose_apply, Complex.normSq_eq_norm_sq, norm_star] using h

def Supports (A B : SpectralData d) : Prop :=
  ∀ a b, A.val a ≠ 0 → B.val b = 0 → overlaps A B a b = 0

def relativeEntropy (A B : SpectralData d) : ℝ :=
  (∑ a, ∑ b, overlaps A B a b * (A.val a * (Real.log (A.val a) - Real.log (B.val b)))) /
    Real.log 2

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * (Real.log x - Real.log y) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ y hx.ne'] at h
  linarith

theorem relativeEntropy_nonneg (X : Density d) (B : SpectralData d)
    (hb : RainsBudget B.op) (hs : Supports (spectrum X) B) : 0 ≤ relativeEntropy (spectrum X) B := by
  let A := spectrum X
  refine div_nonneg ?_ log_two_pos.le
  have hz : (∑ a, ∑ b, overlaps A B a b * (A.val a - B.val b)) =
      (∑ a, A.val a) - ∑ b, B.val b := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,overlaps_row,one_mul]
    rw [sum_comm (f := fun a b => overlaps A B a b * B.val b)]
    simp only [← sum_mul,overlaps_column,one_mul]
  refine le_trans (show 0 ≤ ∑ a, ∑ b, overlaps A B a b * (A.val a - B.val b) by
    rw [hz,spectrum_mass]; exact sub_nonneg.mpr hb.mass) ?_
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases ha : A.val a = 0
  · apply mul_le_mul_of_nonneg_left _ (overlaps_nonneg A B a b)
    change A.val a - B.val b ≤ A.val a * _
    simp [ha,B.pos]
  by_cases hc : B.val b = 0
  · change overlaps A B a b * _ ≤ overlaps A B a b * _
    rw [hs a b ha hc,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left
    (log_tangent (lt_of_le_of_ne (A.pos a) (Ne.symm ha)) (lt_of_le_of_ne (B.pos b) (Ne.symm hc)))
      (overlaps_nonneg A B a b)

def rainsValues (x : State) : Set ℝ :=
  {v | ∃ n : ℕ, 0 < n ∧ ∃ B : SpectralData (powerDim x.1 n),
    RainsBudget B.op ∧ Supports (spectrum (tensorPowerDensity x.2 n)) B ∧
    v = relativeEntropy (spectrum (tensorPowerDensity x.2 n)) B / n}

def regularizedRains : EntanglementFunctional := fun x => sInf (rainsValues x)

theorem rainsValues_nonneg {x : State} {v : ℝ} (hv : v ∈ rainsValues x) : 0 ≤ v := by
  obtain ⟨n,_,B,hb,hs,rfl⟩ := hv
  exact div_nonneg (relativeEntropy_nonneg _ B hb hs) (Nat.cast_nonneg _)

theorem regularizedRains_nonneg (x : State) : 0 ≤ regularizedRains x :=
  Real.sInf_nonneg fun _ => rainsValues_nonneg

theorem regularizedRains_le {x : State} {v : ℝ} (h : v ∈ rainsValues x) :
    regularizedRains x ≤ v :=
  csInf_le ⟨0,fun _ => rainsValues_nonneg⟩ h

theorem tensor_pt (X : Sq d) (n : ℕ) :
    partialTranspose (tensorPower X n) = tensorPower (partialTranspose X) n := rfl

theorem supports_diagonal (A B : SpectralData d) (hv : B.vec = A.vec)
    (h : ∀ a, B.val a = 0 → A.val a = 0) : Supports A B := by
  intro a b ha hb
  have hn : a ≠ b := fun h' => ha (h'.symm ▸ h b hb)
  simp [overlaps,hv,A.orth.1,hn]

theorem relativeEntropy_diagonal (A B : SpectralData d) (hv : B.vec = A.vec) :
    relativeEntropy A B =
      (∑ a, A.val a * (Real.log (A.val a) - Real.log (B.val a))) / Real.log 2 := by
  unfold relativeEntropy
  congr 1
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single a]
  · simp [overlaps,hv,A.orth.1]
  · intro b _ h
    simp [overlaps,hv,A.orth.1,h.symm]
  · simp

theorem regularizedRains_ppt (x : State) (h : Quantum.GramPositive (partialTranspose x.2.mat)) :
    regularizedRains x = 0 := by
  refine le_antisymm (regularizedRains_le ?_) (regularizedRains_nonneg x)
  let X := tensorPowerDensity x.2 1
  refine ⟨1,by decide,spectrum X,?_,supports_diagonal _ _ rfl (fun _ => id),?_⟩
  · rw [spectrum_op]
    exact ppt_budget X (tensorPower_gram h 1)
  · rw [relativeEntropy_diagonal _ _ rfl]
    simp

theorem separable_ppt {X : Sq d} (h : Separable X) : Quantum.GramPositive (partialTranspose X) := by
  obtain ⟨r,A,B,rfl⟩ := h
  let Y : Matrix (Wire d) (Fin r) ℂ := fun k j => A j k.1 * B j k.2
  let Z : Matrix (Wire d) (Fin r) ℂ := fun i j => A j i.1 * star (B j i.2)
  refine ⟨r,Z,?_⟩
  change partialTranspose (Y * Yᴴ) = Z * Zᴴ
  ext i k
  simp only [partialTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply]
  simp only [Z,Y,star_mul,star_star]
  apply sum_congr rfl
  intro j _
  ring

theorem regularizedRains_separable (x : State) (h : Separable x.2.mat) :
    regularizedRains x = 0 :=
  regularizedRains_ppt x (separable_ppt h)

theorem regularizedRains_tiles : regularizedRains tilesState.val = 0 := by
  have he : partialTranspose tilesState.val.2.mat = tilesState.val.2.mat :=
    Matrix.ext fun i j => tilesState_ppt i j
  apply regularizedRains_ppt
  rw [he]
  exact tilesState.val.2.positive

theorem SpectralData.overlap_trace (A B : SpectralData d) :
    (trace (A.op * B.op)).re = ∑ a, ∑ b, overlaps A B a b * (A.val a * B.val b) := by
  let W := A.vecᴴ * B.vec
  let P := diagonal (fun i => (A.val i : ℂ))
  let Q := diagonal (fun i => (B.val i : ℂ))
  have h : trace (A.op * B.op) = trace (W * Q * Wᴴ * P) := by
    rw [trace_mul_comm, show A.op = A.vec * P * A.vecᴴ from rfl, trace_conjugate]
    congr 2
    simp only [W,op,Q,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [h,trace_mul_diagonal, Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [Matrix.mul_apply,Finset.sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro b _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  have he : W a b * star (W a b) = (overlaps A B a b : ℂ) := Complex.mul_conj _
  rw [mul_right_comm (W a b) (B.val b : ℂ),he]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem SpectralData.projection_val (A : SpectralData d) (h : A.op * A.op = A.op)
    (a : Wire d) (ha : A.val a ≠ 0) : A.val a = 1 := by
  let P := diagonal (fun i => (A.val i : ℂ))
  have he : A.vecᴴ * A.op * A.vec = P := by
    rw [op, ← Matrix.mul_assoc,← Matrix.mul_assoc,A.orth.1,one_mul,
      Matrix.mul_assoc,A.orth.1,mul_one]
  have hp : P * P = P := by
    calc
      _ = A.vecᴴ * A.op * (A.vec * A.vecᴴ) * A.op * A.vec := by
        rw [← he]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [A.orth.2,mul_one,Matrix.mul_assoc _ A.op A.op,h,he]
  have hv := congrArg (fun T : Sq d => T a a) hp
  simp only [P,Matrix.diagonal_mul_diagonal,diagonal_apply_eq] at hv
  have hw : A.val a * A.val a = A.val a := by exact_mod_cast hv
  exact mul_left_cancel₀ ha (hw.trans (mul_one _).symm)

theorem relativeEntropy_projection_lower (X : Density d) (B : SpectralData d)
    (hX : X.mat * X.mat = X.mat) (hs : Supports (spectrum X) B)
    {c : ℝ} (hc : 0 < c) (ho : c * (trace (X.mat * B.op)).re ≤ 1) :
    Real.log c / Real.log 2 ≤ relativeEntropy (spectrum X) B := by
  let A := spectrum X
  have hh : A.op * A.op = A.op := by rw [spectrum_op,hX]
  have hw : (∑ a, ∑ b, overlaps A B a b * (A.val a * (Real.log c + 1 - c * B.val b))) =
      (Real.log c + 1) - c * (trace (X.mat * B.op)).re := by
    rw [← spectrum_op X,A.overlap_trace]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul,overlaps_row,one_mul,
      show (∑ a, A.val a) = 1 from spectrum_mass X]
    simp only [mul_sum]
    congr 1
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  refine div_le_div_of_nonneg_right (le_trans (show Real.log c ≤
      ∑ a, ∑ b, overlaps A B a b * (A.val a * (Real.log c + 1 - c * B.val b))
    by rw [hw]; linarith) ?_) log_two_pos.le
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  change overlaps A B a b * _ ≤ overlaps A B a b * (A.val a * (Real.log (A.val a) - _))
  by_cases ha : A.val a = 0
  · rw [ha,zero_mul,zero_mul]
  by_cases hb : B.val b = 0
  · rw [hs a b ha hb,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (overlaps_nonneg A B a b)
  rw [A.projection_val hh a ha,Real.log_one,one_mul,one_mul]
  have hh' := Real.log_le_sub_one_of_pos (mul_pos hc (lt_of_le_of_ne (B.pos b) (Ne.symm hb)))
  rw [Real.log_mul hc.ne' hb] at hh'
  linarith

theorem tensorPower_mul (X Y : Sq d) (n : ℕ) :
    tensorPower (X * Y) n = tensorPower X n * tensorPower Y n := by
  ext a b
  rw [tensorPower_as_word,Matrix.mul_apply]
  simp only [Matrix.mul_apply,tensorPower_as_word,← prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact ((wordWire d n).sum_comp (fun f => ∏ j, X (wordWire d n a j) (f j) *
    Y (f j) (wordWire d n b j))).symm

theorem tensorPower_one (d : Dim) (n : ℕ) : tensorPower (1 : Sq d) n = 1 := by
  ext a b
  rw [tensorPower_as_word]
  by_cases h : a = b
  · subst b
    simp only [Matrix.one_apply_eq,prod_const_one]
  · have hn : wordWire d n a ≠ wordWire d n b := (wordWire d n).injective.ne h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    rw [Matrix.one_apply_ne h]
    apply prod_eq_zero (mem_univ j)
    exact Matrix.one_apply_ne hj

theorem tensorPower_unitary {U : Sq d} (h : IsUnitary U) (n : ℕ) :
    IsUnitary (tensorPower U n) := by
  have he : (tensorPower U n)ᴴ = tensorPower Uᴴ n := by
    ext a b
    simp only [Matrix.conjTranspose_apply,tensorPower_as_word,star_prod]
  simp only [IsUnitary,he,← tensorPower_mul,h.1,h.2,tensorPower_one,and_self]

theorem tensorPower_scale (X : Sq d) (z : ℂ) (n : ℕ) :
    tensorPower (z • X) n = z^n • tensorPower X n := by
  ext a b
  simp [tensorPower_as_word,prod_mul_distrib]

theorem pt_trace (X Y : Sq d) :
    trace (X * partialTranspose Y) = trace (partialTranspose X * Y) := by
  simp only [trace,Matrix.diag,Matrix.mul_apply,partialTranspose,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_comm

def flipBell : Sq (2,2) := fun a b => if a.swap = b then 1 else 0

theorem flipBell_unitary : IsUnitary flipBell := by
  have he : flipBellᴴ = flipBell := by
    ext a b
    rw [Matrix.conjTranspose_apply]
    unfold flipBell
    split_ifs with h k k
    · exact star_one _
    · exact (k (by rw [← h,Prod.swap_swap])).elim
    · exact (h (by rw [← k,Prod.swap_swap])).elim
    · exact star_zero _
  have hh : flipBell * flipBell = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    rw [sum_eq_single a.swap]
    · simp [flipBell,Matrix.one_apply]
    · intro j _ hj
      simp [flipBell,hj.symm]
    · simp
  exact ⟨by rw [he,hh],by rw [he,hh]⟩

theorem bell_pt : partialTranspose bellMatrix = (1/2 : ℂ) • flipBell := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [partialTranspose,bellMatrix,Matrix.mul_apply,Fintype.sum_unique,
    Matrix.conjTranspose_apply,bellColumn,flipBell,Matrix.smul_apply,smul_eq_mul,
    Prod.swap_prod_mk,Prod.mk.injEq]
  by_cases h : a = d <;> by_cases k : c = b <;> simp [h,k,Ne.symm,eq_comm]
  simpa using bell_amplitude_sq.symm

theorem bell_projection : bellMatrix * bellMatrix = bellMatrix := by
  have he : bellColumnᴴ * bellColumn = 1 := by
    have h := (trace_mul_comm bellColumnᴴ bellColumn).trans bellMatrix_trace
    simp only [trace,Matrix.diag,Fintype.sum_unique] at h
    ext a b
    fin_cases a
    fin_cases b
    exact h
  rw [bellMatrix,← Matrix.mul_assoc,Matrix.mul_assoc bellColumn bellColumnᴴ bellColumn,
    he,Matrix.mul_one]

theorem bell_power_lower (n : ℕ) (B : SpectralData (powerDim (2,2) n)) (hb : RainsBudget B.op)
    (hs : Supports (spectrum (tensorPowerDensity bellState.val.2 n)) B) :
    (n : ℝ) ≤ relativeEntropy (spectrum (tensorPowerDensity bellState.val.2 n)) B := by
  let X : Density (powerDim (2,2) n) := tensorPowerDensity bellState.val.2 n
  have hi : X.mat * X.mat = X.mat := by
    change tensorPower bellMatrix n * tensorPower bellMatrix n = _
    rw [← tensorPower_mul,bell_projection]
    rfl
  have ha := hb _ (tensorPower_unitary flipBell_unitary n)
  have he : (2^n : ℂ) * trace (X.mat * B.op) =
      trace (tensorPower flipBell n * partialTranspose B.op) := by
    change (2^n : ℂ) * trace (tensorPower bellMatrix n * B.op) = _
    have he : partialTranspose flipBell = (2 : ℂ) • bellMatrix := by
      rw [← show (2 : ℂ) • partialTranspose bellMatrix = flipBell by
        rw [bell_pt,smul_smul,show (2 : ℂ) * (1/2) = 1 by norm_num,one_smul]]
      rfl
    rw [pt_trace,tensor_pt,he,tensorPower_scale,Matrix.smul_mul,trace_smul,smul_eq_mul]
  rw [← he] at ha
  have h := (Complex.re_le_norm _).trans ha
  rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,Complex.re_ofReal_mul] at h
  have hl := relativeEntropy_projection_lower X B hi hs (by positivity : (0:ℝ) < 2^n) h
  rw [Real.log_pow,mul_div_cancel_right₀ _ log_two_pos.ne'] at hl
  exact hl

def halfSpectrum (A : SpectralData d) : SpectralData d where
  vec := A.vec
  val := fun a => A.val a / 2
  orth := A.orth
  pos := fun i => div_nonneg (A.pos i) (by norm_num)

theorem half_op (A : SpectralData d) : (halfSpectrum A).op = (1/2 : ℂ) • A.op := by
  have hd : diagonal (fun i => ((A.val i / 2 : ℝ) : ℂ)) =
      (1/2 : ℂ) • diagonal (fun i => (A.val i : ℂ)) := by
    ext a b
    by_cases h : a = b
    · subst b
      simp
      ring
    · simp [h]
  simp only [SpectralData.op,halfSpectrum,hd,Matrix.mul_smul,Matrix.smul_mul]

theorem half_relativeEntropy (X : Density d) :
    relativeEntropy (spectrum X) (halfSpectrum (spectrum X)) = 1 := by
  let A := spectrum X
  have he (a : Wire d) :
      A.val a * (Real.log (A.val a) - Real.log ((halfSpectrum A).val a)) =
        A.val a * Real.log 2 := by
    by_cases h : A.val a = 0
    · rw [h,zero_mul,zero_mul]
    · simp [halfSpectrum,Real.log_div h (by norm_num : (2:ℝ) ≠ 0)]
  rw [relativeEntropy_diagonal (spectrum X) (halfSpectrum (spectrum X)) rfl]
  dsimp only [A] at he
  simp only [he,← sum_mul,spectrum_mass,one_mul,div_self log_two_pos.ne']

theorem trace_unitary_le_card {U : Sq d} (hu : IsUnitary U) :
    ‖trace U‖ ≤ Fintype.card (Wire d) := by
  refine (norm_sum_le _ _).trans ?_
  simpa using (sum_le_sum (s := univ) (fun i _ => unitary_entry_norm_le hu i i))

theorem half_bell_budget :
    RainsBudget (halfSpectrum (spectrum (tensorPowerDensity bellState.val.2 1))).op := by
  rw [half_op,spectrum_op]
  change RainsBudget ((1/2 : ℂ) • tensorPower bellMatrix 1)
  intro U hu
  have he : partialTranspose ((1/2 : ℂ) • tensorPower bellMatrix 1) =
      (1/4 : ℂ) • tensorPower flipBell 1 := by
    change (1/2 : ℂ) • partialTranspose (tensorPower bellMatrix 1) = _
    rw [tensor_pt,bell_pt,tensorPower_scale,pow_one,smul_smul]
    norm_num
  rw [he,Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul]
  have ht := trace_unitary_le_card (mul_unitary hu (tensorPower_unitary flipBell_unitary 1))
  norm_num [Wire,powerDim] at ht ⊢
  linarith

theorem bell_rains_feasible : 1 ∈ rainsValues bellState.val := by
  let A := spectrum (tensorPowerDensity bellState.val.2 1)
  refine ⟨1,by decide,halfSpectrum A,half_bell_budget,supports_diagonal _ _ rfl ?_,?_⟩
  · intro i h
    simpa [halfSpectrum,A] using h
  · rw [half_relativeEntropy]
    norm_num

theorem regularizedRains_bell : regularizedRains bellState.val = 1 := by
  refine le_antisymm (regularizedRains_le bell_rains_feasible)
    (le_csInf ⟨1,bell_rains_feasible⟩ ?_)
  rintro v ⟨n,hn,B,hb,hs,rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n),one_mul]
  exact bell_power_lower n B hb hs


variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def entropyTerm (x : ℝ) : ℝ := -(x * Real.log x) / Real.log 2

def vonNeumann [DecidableEq I] (X : Matrix I I ℂ) : ℝ :=
  (X.charpoly.roots.map (fun z => entropyTerm z.re)).sum

theorem vonNeumann_diagonal [DecidableEq I] (v : I → ℝ) :
    vonNeumann (diagonal fun i => (v i : ℂ)) = ∑ i, entropyTerm (v i) := by
  rw [vonNeumann,Matrix.charpoly_diagonal,Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem vonNeumann_conj [DecidableEq I] (X U : Matrix I I ℂ) (hu : Uᴴ * U = 1) :
    vonNeumann (U * X * Uᴴ) = vonNeumann X := by
  rw [vonNeumann,vonNeumann,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hu,one_mul]

theorem vonNeumann_reindex [DecidableEq I] [DecidableEq J] (e : I ≃ J) (X : Matrix J J ℂ) :
    vonNeumann (fun i j => X (e i) (e j) : Matrix I I ℂ) = vonNeumann X := by
  change vonNeumann (Matrix.reindex e.symm e.symm X) = _
  rw [vonNeumann,vonNeumann,Matrix.charpoly_reindex]

theorem entropyTerm_mul (x y : ℝ) :
    entropyTerm (x*y) = x * entropyTerm y + entropyTerm x * y := by
  by_cases hx : x = 0
  · simp [hx,entropyTerm]
  by_cases hy : y = 0
  · simp [hy,entropyTerm]
  unfold entropyTerm
  rw [Real.log_mul hx hy]
  ring

theorem density_spectral [DecidableEq I] (X : DensityOn I) :
    ∃ U : Matrix I I ℂ, ∃ v : I → ℝ, Uᴴ * U = 1 ∧
    (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧ X.mat = U * diagonal (fun i => (v i : ℂ)) * Uᴴ := by
  have hp := gram_posSemidef X.positive
  have h := hp.isHermitian
  refine ⟨h.eigenvectorUnitary,h.eigenvalues,Unitary.coe_star_mul_self _,
    hp.eigenvalues_nonneg,?_,h.spectral_theorem⟩
  have ht := h.trace_eq_sum_eigenvalues.symm.trans X.normed
  change (∑ i, (h.eigenvalues i : ℂ)) = 1 at ht
  exact_mod_cast ht

theorem vonNeumann_tensor [DecidableEq I] [DecidableEq J] (X : DensityOn I) (Y : DensityOn J) :
    vonNeumann (X.mat ⊗ₖ Y.mat) = vonNeumann X.mat + vonNeumann Y.mat := by
  obtain ⟨U,x,hu,_,hx,he⟩ := density_spectral X
  obtain ⟨V,y,hv,_,hy,hf⟩ := density_spectral Y
  have h : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hu,hv,one_kronecker_one]
  rw [he,hf,vonNeumann_conj _ U hu,vonNeumann_conj _ V hv,
    mul_kronecker_mul,mul_kronecker_mul,← conjTranspose_kronecker,vonNeumann_conj _ _ h,
    diagonal_kronecker_diagonal]
  simp only [← Complex.ofReal_mul,vonNeumann_diagonal,Fintype.sum_prod_type,entropyTerm_mul,
    sum_add_distrib,← mul_sum,hy,mul_one,← sum_mul,hx,one_mul]
  ring

def removeA (X : DensityOn (Wire d × Fin k)) : DensityOn (Fin d.2 × Fin k) :=
  (X.reindex (Equiv.prodAssoc (Fin d.1) (Fin d.2) (Fin k)).symm).discardLeft

def removeB (X : DensityOn (Wire d × Fin k)) : DensityOn (Fin d.1 × Fin k) :=
  (X.reindex ((Equiv.prodAssoc (Fin d.2) (Fin d.1) (Fin k)).symm.trans
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)))).discardLeft

def conditionalMutualInfo (X : DensityOn (Wire d × Fin k)) : ℝ :=
  vonNeumann (removeB X).mat + vonNeumann (removeA X).mat -
    vonNeumann X.discardLeft.mat - vonNeumann X.mat

def squashingValues (x : State) : Set ℝ :=
  {r | ∃ k : ℕ, ∃ X : DensityOn (Wire x.1 × Fin k),
     X.discardRight.mat = x.2.mat ∧ r = conditionalMutualInfo X / 2}

def squashedEntanglement : EntanglementFunctional := fun x => sInf (squashingValues x)

theorem squashingValues_nonempty (x : State) : (squashingValues x).Nonempty := by
  let X := x.2.toOn.reindex ((Equiv.prodUnique (Wire x.1) (Fin 1)))
  refine ⟨_,1,X,?_,rfl⟩
  ext i j
  simp only [DensityOn.discardRight,traceOutRight,Fintype.sum_unique]
  rfl


theorem amp_expect [DecidableEq J] (P : Matrix I I ℂ) (Y : Matrix (I × J) (I × J) ℂ) :
    trace ((P ⊗ₖ (1 : Matrix J J ℂ)) * Y) = trace (P * traceOutRight Y) := by
  simp only [trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
    traceOutRight,kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

theorem projection_support [DecidableEq I] (Y : DensityOn I) (P : Matrix I I ℂ)
    (hp : Pᴴ = P) (hi : P * P = P) (he : trace (P * Y.mat) = 1) :
    P * Y.mat * P = Y.mat := by
  let Q := 1 - P
  have hq : Qᴴ = Q := by simp [Q,hp]
  have hj : Q * Q = Q := by simp [Q,sub_mul,mul_sub,hi]
  have hv : trace (Q * Y.mat * Qᴴ) = 0 := by
    rw [trace_mul_comm,← Matrix.mul_assoc,hq,hj]
    simp [Q,sub_mul,he,Y.normed]
  obtain ⟨r,Z,hz⟩ := Y.positive
  have hw : Q * Z = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [hz] at hv
    rw [conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using hv
  have hx : P * Z = Z := by
    simpa only [Q,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] using hw
  have hy : Zᴴ * P = Zᴴ := by simpa only [conjTranspose_mul,hp] using congrArg Matrix.conjTranspose hx
  rw [hz,← Matrix.mul_assoc,hx,Matrix.mul_assoc,hy]

theorem extension_projector [DecidableEq I] [DecidableEq J] (Y : DensityOn (I × J))
    (X : DensityOn I) (he : Y.discardRight.mat = X.mat) (hi : X.mat * X.mat = X.mat) :
    let P := X.mat ⊗ₖ (1 : Matrix J J ℂ)
    P * Y.mat * P = Y.mat := by
  have hp := (gram_posSemidef X.positive).isHermitian
  apply projection_support
  · rw [conjTranspose_kronecker,hp.eq,conjTranspose_one]
  · rw [← mul_kronecker_mul,hi,one_mul]
  · rw [amp_expect]
    change trace (X.mat * Y.discardRight.mat) = 1
    rw [he,hi,X.normed]

theorem pure_factor [DecidableEq I] [DecidableEq J] (Y : DensityOn (I × J))
    (X : DensityOn I) (he : Y.discardRight.mat = X.mat) (hi : X.mat * X.mat = X.mat)
    (v : I → ℂ) (hv : ∀ a b, X.mat a b = v a * star (v b)) :
    Y.mat = X.mat ⊗ₖ Y.discardLeft.mat := by
  let P := X.mat ⊗ₖ (1 : Matrix J J ℂ)
  let T : Matrix J J ℂ := fun s t => ∑ b, ∑ a, star (v a) * Y.mat (a,s) (b,t) * v b
  have hy : Y.mat = X.mat ⊗ₖ T := by
    refine (extension_projector Y X he hi).symm.trans ?_
    change P * Y.mat * P = _
    ext ⟨i,s⟩ ⟨j,t⟩
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,P,kronecker_apply,Matrix.one_apply,
      mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_eq,Finset.sum_ite_eq',
      mem_univ,ite_true,hv]
    simp only [T,Finset.sum_mul,mul_sum]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro a _
    ring
  have ht : Y.discardLeft.mat = T := by
    ext s t
    change ∑ i, Y.mat (i,s) (i,t) = _
    rw [hy]
    simp only [kronecker_apply,← Finset.sum_mul]
    change trace X.mat * _ = _
    rw [X.normed,one_mul]
  rw [ht,hy]

theorem bell_extension (Y : DensityOn (Wire (2,2) × Fin k)) (h : Y.discardRight.mat = bellMatrix) :
    Y.mat = bellMatrix ⊗ₖ Y.discardLeft.mat := by
  apply pure_factor Y bellState.val.2.toOn h bell_projection (fun i => bellColumn i 0)
  intro a b
  change (bellColumn * bellColumnᴴ) a b = _
  rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply]
  rfl

theorem projection_entropy (X : Density d) (h : X.mat * X.mat = X.mat) :
    vonNeumann X.mat = 0 := by
  have hp : (spectrum X).op * (spectrum X).op = (spectrum X).op := by rw [spectrum_op,h]
  rw [← spectrum_op X, SpectralData.op, vonNeumann_conj _ _ (spectrum X).orth.1, vonNeumann_diagonal]
  apply sum_eq_zero
  intro a _
  by_cases ha : (spectrum X).val a = 0
  · simp [ha,entropyTerm]
  · simp [(spectrum X).projection_val hp a ha,entropyTerm]

theorem bell_left :
    traceOutRight bellMatrix = diagonal (fun _ : Fin 2 => ((1/2 : ℝ) : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [traceOutRight,Fin.sum_univ_two,bellMatrix,Matrix.mul_apply,Fintype.sum_unique,
      Matrix.conjTranspose_apply,bellColumn,diagonal_apply] <;>
    norm_num [show bellAmplitude * (starRingEnd ℂ) bellAmplitude = 1/2 from bell_amplitude_sq]

theorem bell_right :
    traceOutLeft bellMatrix = diagonal (fun _ : Fin 2 => ((1/2 : ℝ) : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [traceOutLeft,Fin.sum_univ_two,bellMatrix,Matrix.mul_apply,Fintype.sum_unique,
      Matrix.conjTranspose_apply,bellColumn,diagonal_apply] <;>
    norm_num [show bellAmplitude * (starRingEnd ℂ) bellAmplitude = 1/2 from bell_amplitude_sq]

theorem bit_entropy : vonNeumann (diagonal (fun _ : Fin 2 => ((1/2 : ℝ) : ℂ))) = 1 := by
  rw [vonNeumann_diagonal]
  simp [entropyTerm]
  have := log_two_pos.ne'
  field_simp

theorem product_extension_info (X : Density d) (Y : DensityOn (Wire d × Fin k))
    (h : Y.mat = X.mat ⊗ₖ Y.discardLeft.mat) :
    conditionalMutualInfo Y =
      vonNeumann X.toOn.discardRight.mat + vonNeumann X.toOn.discardLeft.mat - vonNeumann X.mat := by
  have he : (removeB Y).mat = X.toOn.discardRight.mat ⊗ₖ Y.discardLeft.mat := by
    ext ⟨i,s⟩ ⟨j,t⟩
    change ∑ a, Y.mat ((i,a),s) ((j,a),t) = _
    rw [h,kronecker_apply]
    change _ = (∑ a, X.mat (i,a) (j,a)) * _
    simp only [kronecker_apply,Finset.sum_mul]
  have hf : (removeA Y).mat = X.toOn.discardLeft.mat ⊗ₖ Y.discardLeft.mat := by
    ext ⟨i,s⟩ ⟨j,t⟩
    change ∑ a, Y.mat ((a,i),s) ((a,j),t) = _
    rw [h,kronecker_apply]
    change _ = (∑ a, X.mat (a,i) (a,j)) * _
    simp only [kronecker_apply,Finset.sum_mul]
  have ht : vonNeumann (X.mat ⊗ₖ Y.discardLeft.mat) =
      vonNeumann X.mat + vonNeumann Y.discardLeft.mat := vonNeumann_tensor X.toOn Y.discardLeft
  rw [conditionalMutualInfo,he,hf,h,vonNeumann_tensor,vonNeumann_tensor,ht]
  ring

theorem bell_extension_info (Y : DensityOn (Wire (2,2) × Fin k)) (h : Y.discardRight.mat = bellMatrix) :
    conditionalMutualInfo Y / 2 = 1 := by
  let X : Density (2,2) := ⟨bellMatrix,bellMatrix_gram,bellMatrix_trace⟩
  rw [product_extension_info X Y (bell_extension Y h),projection_entropy X bell_projection]
  change (vonNeumann (traceOutRight bellMatrix) + vonNeumann (traceOutLeft bellMatrix) - 0) / 2 = _
  rw [bell_left,bell_right,bit_entropy]
  norm_num

theorem squashed_bell : squashedEntanglement bellState.val = 1 := by
  have he : squashingValues bellState.val = {1} := by
    have hx (v) (hv : v ∈ squashingValues bellState.val) : v = 1 := by
      obtain ⟨k,Y,hm,rfl⟩ := hv
      exact bell_extension_info Y hm
    ext v
    refine ⟨hx v,?_⟩
    obtain ⟨r,hr⟩ := squashingValues_nonempty bellState.val
    intro hv
    rw [(show v = 1 from hv),← hx r hr]
    exact hr
  rw [squashedEntanglement,he,csInf_singleton]

namespace Entropy

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]


open scoped ComplexOrder

structure Frame (I : Type) [Fintype I] [DecidableEq I] where
  U : Matrix I I ℂ
  p : I → ℝ
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  pos : ∀ i, 0 ≤ p i

def Frame.op (A : Frame I) := A.U * diagonal (fun i => (A.p i : ℂ)) * A.Uᴴ

def frame (X : DensityOn I) : Frame I where
  U := (gram_posSemidef X.positive).isHermitian.eigenvectorUnitary
  p := (gram_posSemidef X.positive).isHermitian.eigenvalues
  left := Unitary.coe_star_mul_self _
  right := Unitary.coe_mul_star_self _
  pos := (gram_posSemidef X.positive).eigenvalues_nonneg

theorem frame_op (X : DensityOn I) : (frame X).op = X.mat :=
  (gram_posSemidef X.positive).isHermitian.spectral_theorem.symm

def coord (A B : Frame I) (M : Matrix I I ℂ) := A.Uᴴ * M * B.U

def weight (A B : Frame I) (i j : I) := Complex.normSq (coord A B 1 i j)

theorem coord_adjoint (A B : Frame I) (M : Matrix I I ℂ) :
    coord B A Mᴴ = (coord A B M)ᴴ := by
  simp only [coord,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem coord_mul (A B : Frame I) (M N : Matrix I I ℂ) :
    coord A A (M * Nᴴ) = coord A B M * (coord A B N)ᴴ := by
  rw [← coord_adjoint]
  unfold coord
  rw [Matrix.mul_assoc _ B.U,← Matrix.mul_assoc B.U,← Matrix.mul_assoc B.U,B.right,one_mul]
  simp only [Matrix.mul_assoc]

theorem trace_pair (A B : Frame I) (M N : Matrix I I ℂ) :
    (trace (A.op * (M * Nᴴ))).re =
      ∑ i, ∑ j, A.p i * (coord A B M i j * star (coord A B N i j)).re := by
  have eq : trace (A.op * (M * Nᴴ)) =
      trace (coord A A (M * Nᴴ) * diagonal (fun i => (A.p i : ℂ))) := by
    rw [trace_mul_comm,Frame.op,← Matrix.mul_assoc,trace_mul_comm]
    simp only [coord, Matrix.mul_assoc]
  rw [eq, coord_mul A B M N]
  simp only [trace,Matrix.diag,Matrix.mul_diagonal]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,
    Finset.sum_mul,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

theorem trace_square (A B : Frame I) (M : Matrix I I ℂ) :
    (trace (A.op * (M * Mᴴ))).re =
      ∑ i, ∑ j, A.p i * Complex.normSq (coord A B M i j) := by
  rw [trace_pair A B]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) from fun _ => Complex.mul_conj _,
    Complex.ofReal_re]

theorem trace_rev_square (A B : Frame I) (M : Matrix I I ℂ) :
    (trace (B.op * (Mᴴ * M))).re =
      ∑ i, ∑ j, B.p j * Complex.normSq (coord A B M i j) := by
  have h := trace_square B A Mᴴ
  rw [conjTranspose_conjTranspose,coord_adjoint,sum_comm] at h
  simpa only [Matrix.conjTranspose_apply,Complex.normSq_eq_norm_sq,norm_star] using h

def cost (X Y : Matrix I I ℂ) (t : ℝ) (M : Matrix I I ℂ) :=
  2 * (trace (X * M)).re - (1-t) * (trace (X * (M * Mᴴ))).re -
    t * (trace (Y * (Mᴴ * M))).re

def mix (a b t : ℝ) := (1-t)*a + t*b

def score (a b t : ℝ) (w z : ℂ) :=
  2 * a * (z * star w).re - mix a b t * Complex.normSq z

theorem cost_sum (A B : Frame I) (M : Matrix I I ℂ) (t : ℝ) :
    cost A.op B.op t M = ∑ i, ∑ j, score (A.p i) (B.p j) t (coord A B 1 i j) (coord A B M i j) := by
  have h := trace_pair A B M 1
  rw [conjTranspose_one,Matrix.mul_one] at h
  simp only [cost,h,trace_square A B M,trace_rev_square A B M,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold score mix
  ring


theorem mix_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < mix a b t :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) ha) (mul_nonneg ht.1.le hb)

def slope (a b t : ℝ) (w : ℂ) :=
  a * Complex.normSq w * ((a-b) / mix a b t)

def pivot (a b t : ℝ) (w : ℂ) := ((a / mix a b t : ℝ) : ℂ) * w

theorem quadratic_identity {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (w z : ℂ) :
    score a b t w z + mix a b t * Complex.normSq (z - pivot a b t w) =
      a * Complex.normSq w + t * slope a b t w := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simp [score,slope,pivot]
  have hx := (mix_pos h hb ht).ne'
  have he (x : ℝ) : (z * (starRingEnd ℂ) ((x : ℂ) * w)).re = x * (z * star w).re := by
    rw [map_mul,Complex.conj_ofReal,mul_left_comm,Complex.re_ofReal_mul]
    rfl
  rw [score,pivot,Complex.normSq_sub,he,Complex.normSq_mul,Complex.normSq_ofReal,slope]
  field_simp
  unfold mix
  ring

def derivative (A B : Frame I) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, slope (A.p i) (B.p j) t (coord A B 1 i j)

def optimizer (A B : Frame I) (t : ℝ) :=
  let M : Matrix I I ℂ := fun i j => pivot (A.p i) (B.p j) t (coord A B 1 i j)
  A.U * M * B.Uᴴ

theorem coord_optimizer (A B : Frame I) (t : ℝ) (i j : I) :
    coord A B (optimizer A B t) i j = pivot (A.p i) (B.p j) t (coord A B 1 i j) := by
  have he (M : Matrix I I ℂ) : coord A B (A.U * M * B.Uᴴ) = M := by
    rw [coord,← Matrix.mul_assoc,← Matrix.mul_assoc,A.left,one_mul,Matrix.mul_assoc,B.left,mul_one]
  exact congrArg (fun M : Matrix I I ℂ => M i j)
    (he (fun a b => pivot (A.p a) (B.p b) t (coord A B 1 a b)))

theorem cost_difference (A B : Frame I) (M : Matrix I I ℂ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    cost A.op B.op t M + (∑ i, ∑ j, mix (A.p i) (B.p j) t *
      Complex.normSq (coord A B M i j - coord A B (optimizer A B t) i j)) =
    (trace A.op).re + t * derivative A B t := by
  have h := trace_square A B 1
  rw [conjTranspose_one,one_mul,Matrix.mul_one] at h
  simp only [cost_sum,h,derivative,mul_sum,← sum_add_distrib,coord_optimizer]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    quadratic_identity (A.pos i) (B.pos j) ht _ _

def Simulates (A B : Frame I) (C D : Frame J) : Prop :=
  trace A.op = trace C.op ∧
  ∀ M : Matrix J J ℂ, ∃ N : Matrix I I ℂ, ∀ t : ℝ, cost A.op B.op t N = cost C.op D.op t M

theorem derivative_mono {A B : Frame I} {C D : Frame J} (h : Simulates A B C D)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    derivative C D t ≤ derivative A B t := by
  obtain ⟨N,hN⟩ := h.2 (optimizer C D t)
  have hu := cost_difference C D (optimizer C D t) ht
  simp only [sub_self,map_zero,mul_zero,sum_const_zero,add_zero] at hu
  have he := cost_difference A B N ht
  rw [hN,hu,h.1] at he
  apply le_of_mul_le_mul_left _ ht.1
  apply le_of_add_le_add_left (a := (trace C.op).re)
  rw [← he]
  refine le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (A.pos i))
      (mul_nonneg ht.1.le (B.pos j))) (Complex.normSq_nonneg _))


def compatible (A B : Frame I) : Prop :=
  ∀ i j, B.p j = 0 → A.p i * weight A B i j = 0

def path (A B : Frame I) (t : ℝ) :=
  ∑ i, ∑ j, A.p i * weight A B i j * (Real.log (A.p i) - Real.log (mix (A.p i) (B.p j) t))

theorem path_zero (A B : Frame I) : path A B 0 = 0 := by simp [path,mix]

theorem path_deriv {A B : Frame I} (hs : compatible A B) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (path A B) (derivative A B t) t := by
  unfold path derivative
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  by_cases h : A.p i * weight A B i j = 0
  · change HasDerivAt (fun x => A.p i * weight A B i j * _) (A.p i * weight A B i j * _) _
    simp only [h,zero_mul]
    exact hasDerivAt_const _ _
  have ha := lt_of_le_of_ne (A.pos i) (Ne.symm (left_ne_zero_of_mul h))
  have hb := lt_of_le_of_ne (B.pos j) (Ne.symm (fun hn => h (hs i j hn)))
  have hm : 0 < mix (A.p i) (B.p j) t := by
    rcases ht.2.eq_or_lt with he|he
    · simpa [he,mix] using hb
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he) ha) (mul_nonneg ht.1 hb.le)
  have hd : HasDerivAt (mix (A.p i) (B.p j)) (B.p j - A.p i) t := by
    refine ((((hasDerivAt_id' t).const_sub 1).mul_const (A.p i)).add
      ((hasDerivAt_id' t).mul_const (B.p j))).congr_deriv ?_
    ring
  refine (((hd.log hm.ne').const_sub (Real.log (A.p i))).const_mul
    (A.p i * weight A B i j)).congr_deriv ?_
  unfold slope weight
  ring

theorem path_mono {A B : Frame I} {C D : Frame J}
    (hs : compatible A B) (hr : compatible C D) (h : Simulates A B C D) :
    path C D 1 ≤ path A B 1 := by
  let f := fun t => path A B t - path C D t
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (derivative A B t - derivative C D t) t :=
    (path_deriv hs ht).sub (path_deriv hr ht)
  have hf : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr (derivative_mono h ht)
  have hh := hf (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [f,path_zero] using hh


def extra (I : Type) [Fintype I] [DecidableEq I] (B : Frame J) : Frame (I × J) where
  U := (1 : Matrix I I ℂ) ⊗ₖ B.U
  p := fun j => B.p j.2
  left := by rw [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,one_mul,B.left,
      one_kronecker_one]
  right := by rw [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,one_mul,B.right,
      one_kronecker_one]
  pos := fun j => B.pos j.2

theorem extra_op (I : Type) [Fintype I] [DecidableEq I] (B : Frame J) :
    (extra I B).op = (1 : Matrix I I ℂ) ⊗ₖ B.op := by
  let E : Matrix I I ℂ := 1
  have hd : diagonal (fun j : I × J => (B.p j.2 : ℂ)) =
      E ⊗ₖ diagonal (fun j => (B.p j : ℂ)) := by
    have he : E = diagonal (fun _ : I => (1:ℂ)) := diagonal_one.symm
    rw [he,diagonal_kronecker_diagonal]
    simp only [one_mul]
  simp only [Frame.op,extra,hd,conjTranspose_kronecker,← mul_kronecker_mul,
    conjTranspose_one,mul_one,E]

theorem weight_row (A B : Frame I) (i : I) : ∑ j, weight A B i j = 1 := by
  have hh := coord_mul A B 1 1
  have he : coord A B 1 * (coord A B 1)ᴴ = 1 := by
    rw [← hh,conjTranspose_one,one_mul,coord,Matrix.mul_one,A.left]
  have h := congrArg (fun X : Matrix I I ℂ => (X i i).re) he
  have hm (z : ℂ) : (z * star z).re = Complex.normSq z := by
    rw [show z * star z = (Complex.normSq z : ℂ) from Complex.mul_conj _,Complex.ofReal_re]
  simpa only [weight,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,hm,Matrix.one_apply_eq,
    Complex.one_re] using h

theorem weight_diag (A B : Frame I) (j : I) :
    ∑ i, A.p i * weight A B i j = (coord B B A.op j j).re := by
  let W := coord A B 1
  have he : coord B B A.op = Wᴴ * diagonal (fun i => (A.p i : ℂ)) * W := by
    simp only [W,coord,Frame.op,Matrix.mul_one,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [he,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_comm (star (W i j)),mul_assoc,
    Complex.re_ofReal_mul,mul_comm (star (W i j))]
  change _ = A.p i * (W i j * (starRingEnd ℂ) (W i j)).re
  rw [Complex.mul_conj,Complex.ofReal_re]
  rfl

theorem extra_coord (B : Frame J) (M : Matrix (I × J) (I × J) ℂ) :
    traceOutLeft (coord (extra I B) (extra I B) M) = coord B B (traceOutLeft M) := by
  let E := (1 : Matrix I I ℂ)
  have he (X : Matrix (I × J) (I × J) ℂ) (Y : Matrix J J ℂ) :
      traceOutLeft ((E ⊗ₖ Y) * X) = Y * traceOutLeft X := by
    ext a b
    simp only [traceOutLeft,Matrix.mul_apply,kronecker_apply,E,Fintype.sum_prod_type,
      Matrix.one_apply,ite_mul,one_mul,zero_mul,mul_sum]
    apply Eq.trans _ (sum_comm (f := fun i j => Y a j * X (i,j) (i,b)))
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · simp
    · intro k _ h
      simp [h.symm]
    · simp
  have hf (X : Matrix (I × J) (I × J) ℂ) (Y : Matrix J J ℂ) :
      traceOutLeft (X * (E ⊗ₖ Y)) = traceOutLeft X * Y := by
    ext a b
    simp only [traceOutLeft,Matrix.mul_apply,kronecker_apply,E,Fintype.sum_prod_type,
      Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_mul]
    apply Eq.trans _ (sum_comm (f := fun i j => X (i,a) (i,j) * Y j b))
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · simp
    · intro k _ h
      simp [h]
    · simp
  rw [coord,coord]
  change traceOutLeft ((E ⊗ₖ B.U)ᴴ * M * (E ⊗ₖ B.U)) = _
  rw [hf,conjTranspose_kronecker,show Eᴴ = E from conjTranspose_one,he]

theorem weight_marginal (X : DensityOn (I × J)) (j : J) :
    ∑ a : I, ∑ i, (frame X).p i *
      weight (frame X) (extra I (frame X.discardLeft)) i (a,j) = (frame X.discardLeft).p j := by
  let B := frame X.discardLeft
  simp only [weight_diag,← Complex.re_sum]
  change (traceOutLeft (coord (extra I B) (extra I B) (frame X).op) j j).re = _
  rw [extra_coord,frame_op]
  change (coord B B X.discardLeft.mat j j).re = _
  rw [← frame_op X.discardLeft]
  change (coord B B B.op j j).re = _
  rw [coord,Frame.op,← Matrix.mul_assoc,← Matrix.mul_assoc,B.left,one_mul,
    Matrix.mul_assoc,B.left,mul_one,diagonal_apply_eq,Complex.ofReal_re]

theorem frame_compatible (X : DensityOn (I × J)) :
    compatible (frame X) (extra I (frame X.discardLeft)) := by
  rintro i ⟨a,j⟩ h
  let f := fun (b : I) (k : I × J) =>
    (frame X).p k * weight (frame X) (extra I (frame X.discardLeft)) k (b,j)
  have hp (b k) : 0 ≤ f b k := mul_nonneg ((frame X).pos k) (Complex.normSq_nonneg _)
  refine le_antisymm ?_ (hp a i)
  have he : (∑ b, ∑ k, f b k) = 0 := (weight_marginal X j).trans h
  exact le_trans (single_le_sum (f := f a) (fun k _ => hp _ k) (mem_univ i))
    ((single_le_sum (f := fun b => ∑ k, f b k)
      (fun b _ => sum_nonneg fun k _ => hp b k) (mem_univ a)).trans_eq he)


theorem entropy_frame (X : DensityOn I) :
    (∑ i, (frame X).p i * Real.log ((frame X).p i)) = -vonNeumann X.mat * Real.log 2 := by
  rw [← frame_op X,Frame.op,vonNeumann_conj _ _ (frame X).left,vonNeumann_diagonal]
  simp only [entropyTerm,← Finset.sum_div,sum_neg_distrib,neg_div,neg_neg,
    div_mul_cancel₀ _ log_two_pos.ne']

theorem path_one (X : DensityOn (I × J)) :
    path (frame X) (extra I (frame X.discardLeft)) 1 =
      (vonNeumann X.discardLeft.mat - vonNeumann X.mat) * Real.log 2 := by
  let A := frame X
  let B := frame X.discardLeft
  let C := extra I B
  have he : (∑ i, ∑ j, A.p i * weight A C i j * Real.log (A.p i)) =
      -vonNeumann X.mat * Real.log 2 := by
    simp only [← Finset.sum_mul,← mul_sum,weight_row,mul_one]
    exact entropy_frame X
  have hf : (∑ i, ∑ j, A.p i * weight A C i j * Real.log (C.p j)) =
      -vonNeumann X.discardLeft.mat * Real.log 2 := by
    rw [sum_comm,Fintype.sum_prod_type,sum_comm]
    simp only [show ∀ (a : I) (b : J), C.p (a,b) = B.p b from fun _ _ => rfl,← Finset.sum_mul]
    refine Eq.trans ?_ (entropy_frame X.discardLeft)
    exact sum_congr rfl fun j _ => congrArg (fun r => r * Real.log (B.p j)) (weight_marginal X j)
  unfold path
  simp only [mix,sub_self,zero_mul,one_mul,zero_add,mul_sub,sum_sub_distrib]
  rw [he,hf]
  ring

def dropLast (X : DensityOn (I × (J × K))) : DensityOn (I × J) :=
  (X.reindex (Equiv.prodAssoc I J K)).discardRight

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem drop_commute (X : DensityOn (I × (J × K))) :
    (dropLast X).discardLeft.mat = X.discardLeft.discardRight.mat := by
  ext i j
  change ∑ a, ∑ c, X.mat (a,i,c) (a,j,c) = ∑ c, ∑ a, X.mat (a,i,c) (a,j,c)
  exact sum_comm

def liftLast (K : Type) [DecidableEq K] (M : Matrix (I × J) (I × J) ℂ) :
    Matrix (I × J × K) (I × J × K) ℂ :=
  Matrix.reindex (Equiv.prodAssoc I J K) (Equiv.prodAssoc I J K)
    (M ⊗ₖ (1 : Matrix K K ℂ))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem lift_adjoint (K : Type) [DecidableEq K] (M : Matrix (I × J) (I × J) ℂ) :
    (liftLast K M)ᴴ = liftLast K Mᴴ := by
  simp [liftLast,Matrix.reindex_apply,conjTranspose_submatrix,conjTranspose_kronecker]

omit [DecidableEq I] [DecidableEq J] in
theorem lift_mul (K : Type) [Fintype K] [DecidableEq K] (M N : Matrix (I × J) (I × J) ℂ) :
    liftLast K M * liftLast K N = liftLast K (M*N) := by
  simp only [liftLast,Matrix.reindex_apply,Matrix.submatrix_mul_equiv,
    ← mul_kronecker_mul,one_mul]

omit [DecidableEq I] [DecidableEq J] in
theorem lift_trace (X : Matrix (I × J × K) (I × J × K) ℂ)
    (M : Matrix (I × J) (I × J) ℂ) :
    trace (X * liftLast K M) = trace (traceOutRight
      (Matrix.reindex (Equiv.prodAssoc I J K).symm (Equiv.prodAssoc I J K).symm X) * M) := by
  let e := Equiv.prodAssoc I J K
  rw [trace_mul_comm,← reindex_trace e]
  conv_rhs => rw [trace_mul_comm,← amp_expect]
  change trace ((liftLast K M * X).submatrix e e) = _
  rw [← Matrix.submatrix_mul_equiv _ _ _ e _]
  rfl


omit [DecidableEq J] [DecidableEq K] in
theorem lift_extra (X : DensityOn (I × J × K)) :
    traceOutRight (Matrix.reindex (Equiv.prodAssoc I J K).symm (Equiv.prodAssoc I J K).symm
      ((1 : Matrix I I ℂ) ⊗ₖ X.discardLeft.mat)) =
      (1 : Matrix I I ℂ) ⊗ₖ (dropLast X).discardLeft.mat := by
  rw [drop_commute]
  ext ⟨i,j⟩ ⟨u,v⟩
  change ∑ l, ((1 : Matrix I I ℂ) i u) * X.discardLeft.mat (j,l) (v,l) =
    (1 : Matrix I I ℂ) i u * ∑ l, X.discardLeft.mat (j,l) (v,l)
  rw [mul_sum]

theorem discard_simulates (X : DensityOn (I × J × K)) :
    Simulates (frame X) (extra I (frame X.discardLeft))
      (frame (dropLast X)) (extra I (frame (dropLast X).discardLeft)) := by
  constructor
  · rw [frame_op,frame_op,X.normed,(dropLast X).normed]
  intro M
  refine ⟨liftLast K M,fun t => ?_⟩
  simp only [cost,extra_op,frame_op,lift_adjoint,lift_mul,lift_trace,lift_extra]
  rfl

theorem strong_subadditivity (X : DensityOn (I × J × K)) :
    vonNeumann (dropLast X).discardLeft.mat + vonNeumann X.mat ≤
      vonNeumann (dropLast X).mat + vonNeumann X.discardLeft.mat := by
  have h := path_mono (frame_compatible X) (frame_compatible (dropLast X)) (discard_simulates X)
  rw [path_one,path_one] at h
  linarith only [le_of_mul_le_mul_right h log_two_pos]

def rotate (d : Dim) (k : ℕ) : (Fin d.1 × Fin k × Fin d.2) ≃ (Wire d × Fin k) where
  toFun a := ((a.1,a.2.2),a.2.1)
  invFun a := (a.1.1,a.2,a.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem conditional_nonneg (X : DensityOn (Wire d × Fin k)) : 0 ≤ conditionalMutualInfo X := by
  let Y := X.reindex (rotate d k)
  have he : (dropLast Y).mat = (removeB X).mat := rfl
  have hf : Y.discardLeft.mat =
      ((removeA X).reindex (Equiv.prodComm (Fin k) (Fin d.2))).mat := rfl
  have hg : (dropLast Y).discardLeft.mat = X.discardLeft.mat := by
    ext i j
    change ∑ a, ∑ b, X.mat ((a,b),i) ((a,b),j) = ∑ p : Wire d, X.mat (p,i) (p,j)
    rw [Fintype.sum_prod_type]
  have hv (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (V : DensityOn A) (e : B ≃ A) : vonNeumann (V.reindex e).mat = vonNeumann V.mat :=
    vonNeumann_reindex e _
  have h := strong_subadditivity Y
  rw [hg,he,hf,hv,hv] at h
  unfold conditionalMutualInfo
  linarith

theorem squashed_nonneg (x : State) : 0 ≤ squashedEntanglement x := by
  apply Real.sInf_nonneg
  rintro _ ⟨_,X,_,rfl⟩
  exact div_nonneg (conditional_nonneg X) (by norm_num)

end Entropy

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


abbrev Triple (A B E : Type) [Fintype A] [Fintype B] [Fintype E] := DensityOn ((A × B) × E)

def left (X : Triple A B E) : DensityOn (A × E) :=
  (X.reindex ((Equiv.prodAssoc B A E).symm.trans
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)))).discardLeft

def right (X : Triple A B E) : DensityOn (B × E) :=
  (X.reindex (Equiv.prodAssoc A B E).symm).discardLeft

def changeBasis (X : Triple A B E) (a : C ≃ A) (b : D ≃ B) (e : F ≃ E) : Triple C D F :=
  X.reindex ((a.prodCongr b).prodCongr e)

def flip (X : Triple A B E) : Triple B A E :=
  X.reindex ((Equiv.prodComm B A).prodCongr (Equiv.refl _))

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq E] [DecidableEq F]

def H (X : DensityOn A) := vonNeumann X.mat

theorem H_congr (X : DensityOn A) (Y : DensityOn B) (e : A ≃ B)
    (he : ∀ i j, X.mat i j = Y.mat (e i) (e j)) : H X = H Y := by
  refine Eq.trans ?_ (vonNeumann_reindex e Y.mat)
  exact congrArg vonNeumann (Matrix.ext he)

def info (X : Triple A B E) :=
  H (left X) + H (right X) - H X.discardLeft - H X

theorem info_basis (X : Triple A B E) (a : C ≃ A) (b : D ≃ B) (e : F ≃ E) :
    info (changeBasis X a b e) = info X := by
  let Y := changeBasis X a b e
  have hl : H (left Y) = H (left X) := by
    apply H_congr _ _ (a.prodCongr e)
    intro i j
    exact b.sum_comp (fun x => X.mat ((a i.1,x),e i.2) ((a j.1,x),e j.2))
  have hr : H (right Y) = H (right X) := by
    apply H_congr _ _ (b.prodCongr e)
    intro i j
    exact a.sum_comp (fun x => X.mat ((x,b i.1),e i.2) ((x,b j.1),e j.2))
  have ht : H Y.discardLeft = H X.discardLeft := by
    apply H_congr _ _ e
    intro i j
    exact (a.prodCongr b).sum_comp (fun x => X.mat (x,e i) (x,e j))
  have hu : H Y = H X := vonNeumann_reindex ((a.prodCongr b).prodCongr e) X.mat
  unfold info
  rw [hl,hr,ht,hu]

theorem info_flip (X : Triple A B E) : info (flip X) = info X := by
  have ht : H (flip X).discardLeft = H X.discardLeft := by
    apply H_congr _ _ (Equiv.refl E)
    intro i j
    exact (Equiv.prodComm B A).sum_comp (fun x => X.mat (x,i) (x,j))
  have hu : H (flip X) = H X :=
    vonNeumann_reindex ((Equiv.prodComm B A).prodCongr (Equiv.refl _)) X.mat
  unfold info
  rw [ht,hu,add_comm (H (left X))]
  rfl

theorem info_nonneg (X : Triple A B E) : 0 ≤ info X := by
  rw [← info_basis X (Fintype.equivFin A).symm (Fintype.equivFin B).symm
    (Fintype.equivFin E).symm]
  exact Entropy.conditional_nonneg (d := (Fintype.card A,Fintype.card B)) _

theorem squashed_le {X : Density d} (Y : Triple (Fin d.1) (Fin d.2) E)
    (he : Y.discardRight.mat = X.mat) : squashedEntanglement ⟨_,X⟩ ≤ info Y / 2 := by
  let e := (Fintype.equivFin E).symm
  let Z := changeBasis Y (Equiv.refl _) (Equiv.refl _) e
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨_,W,_,rfl⟩
    exact div_nonneg (Entropy.conditional_nonneg W) (by norm_num)
  refine ⟨_,Z,?_,?_⟩
  · change Z.discardRight.mat = X.mat
    rw [← he]
    exact Matrix.ext fun i j => e.sum_comp (fun k => Y.mat (i,k) (j,k))
  · exact congrArg (fun r : ℝ => r / 2)
      (info_basis Y (Equiv.refl _) (Equiv.refl _) e).symm

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


def cut (X : Triple (A × C) B E) : Triple A B E :=
  (X.reindex (show ((A × B) × E) × C ≃ ((A × C) × B) × E from
    ⟨fun p => (((p.1.1.1,p.2),p.1.1.2),p.1.2),
     fun p => (((p.1.1.1,p.1.2),p.2),p.1.1.2),fun _ => rfl,fun _ => rfl⟩)).discardRight

def holdEquiv (A B C E : Type) : ((C × B) × (A × E)) ≃ ((A × C) × B) × E :=
  ⟨fun p => (((p.2.1,p.1.1),p.1.2),p.2.2),
   fun p => ((p.1.1.2,p.1.2),p.1.1.1,p.2),fun _ => rfl,fun _ => rfl⟩

def hold (X : Triple (A × C) B E) : Triple C B (A × E) :=
  X.reindex (holdEquiv A B C E)

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq E] [DecidableEq F]

theorem info_chain (X : Triple (A × C) B E) :
    info X = info (cut X) + info (hold X) := by
  have hr : H (right (cut X)) = H (right X) := by
    apply H_congr _ _ (Equiv.refl _)
    intro i j
    change ∑ a, ∑ c, X.mat (((a,c),i.1),i.2) (((a,c),j.1),j.2) =
      ∑ p : A × C, X.mat ((p,i.1),i.2) ((p,j.1),j.2)
    rw [Fintype.sum_prod_type]
  have ht : H (cut X).discardLeft = H X.discardLeft := by
    apply H_congr _ _ (Equiv.refl _)
    intro i j
    change ∑ p : A × B, ∑ c, X.mat (((p.1,c),p.2),i) (((p.1,c),p.2),j) =
      ∑ q : (A × C) × B, X.mat (q,i) (q,j)
    simp only [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_comm
  have he : H (hold X).discardLeft = H (left (cut X)) := by
    apply H_congr _ _ (Equiv.refl _)
    intro i j
    change ∑ p : C × B, X.mat (((i.1,p.1),p.2),i.2) (((j.1,p.1),p.2),j.2) =
      ∑ b, ∑ c, X.mat (((i.1,c),b),i.2) (((j.1,c),b),j.2)
    rw [Fintype.sum_prod_type,sum_comm]
  have hl : H (left (hold X)) = H (left X) :=
    H_congr _ _ ⟨fun p => ((p.2.1,p.1),p.2.2),fun p => (p.1.2,p.1.1,p.2),
      fun _ => rfl,fun _ => rfl⟩ fun _ _ => rfl
  have hh : H (right (hold X)) = H (cut X) :=
    H_congr _ _ ⟨fun p => ((p.2.1,p.1),p.2.2),fun p => (p.1.2,p.1.1,p.2),
      fun _ => rfl,fun _ => rfl⟩ fun _ _ => rfl
  have hu : H (hold X) = H X := vonNeumann_reindex (holdEquiv A B C E) X.mat
  unfold info
  rw [hr,ht,he,hl,hh,hu]
  ring

theorem info_pairs (X : Triple (A × C) (B × D) E) :
    info (flip (cut (flip (cut X)))) + info (flip (hold (flip (hold X)))) ≤ info X := by
  rw [info_flip,info_flip,info_chain X,← info_flip (cut X),← info_flip (hold X),
    info_chain (flip (cut X)),info_chain (flip (hold X))]
  exact add_le_add (le_add_of_nonneg_right (info_nonneg _)) (le_add_of_nonneg_left (info_nonneg _))

def splitExtension (X : DensityOn (Wire (tensorDim d s) × Fin k)) :
    Triple (Fin d.1 × Fin s.1) (Fin d.2 × Fin s.2) (Fin k) :=
  changeBasis X finProdFinEquiv finProdFinEquiv (Equiv.refl _)

theorem squashed_strong (X : Density (tensorDim d s)) :
    squashedEntanglement ⟨_,baseState X⟩ + squashedEntanglement ⟨_,spectator X⟩ ≤
      squashedEntanglement ⟨_,X⟩ := by
  apply le_csInf (squashingValues_nonempty _)
  rintro _ ⟨k,Y,h,rfl⟩
  change Y.discardRight.mat = X.mat at h
  let Z := splitExtension (d := d) (s := s) Y
  have h₁ : (flip (cut (flip (cut Z)))).discardRight.mat = (baseState X).mat := by
    ext a b
    rw [baseState,discard_entry,← h]
    change ∑ e, ∑ v, ∑ u,
      Y.mat (joinWire (a,(u,v)),e) (joinWire (b,(u,v)),e) =
      ∑ p : Wire s, ∑ e, Y.mat (joinWire (a,p),e) (joinWire (b,p),e)
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [sum_comm]
    conv_lhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have h₂ : (flip (hold (flip (hold Z)))).discardRight.mat = (spectator X).mat := by
    ext a b
    simp only [spectator,conditionalBlock,Matrix.one_mul,trace,Matrix.diag,of_apply,← h]
    change ∑ p : Fin d.2 × Fin d.1 × Fin k,
      Y.mat (joinWire ((p.2.1,p.1),a),p.2.2) (joinWire ((p.2.1,p.1),b),p.2.2) =
      ∑ p : Wire d, ∑ e, Y.mat (joinWire (p,a),e) (joinWire (p,b),e)
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
  have hp := info_pairs Z
  have hz : info Z = conditionalMutualInfo Y :=
    info_basis Y finProdFinEquiv finProdFinEquiv (Equiv.refl _)
  rw [hz] at hp
  exact (add_le_add (squashed_le _ h₁) (squashed_le _ h₂)).trans (by linarith)

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


def prodState (X : DensityOn A) (Y : DensityOn B) : DensityOn (A × B) where
  mat := X.mat ⊗ₖ Y.mat
  positive := by
    obtain ⟨r,U,hu⟩ := X.positive
    obtain ⟨s,V,hv⟩ := Y.positive
    let e : Fin (r*s) ≃ Fin r × Fin s := finProdFinEquiv.symm
    refine ⟨r*s,(U ⊗ₖ V).submatrix id e,?_⟩
    rw [hu,hv,conjTranspose_submatrix,Matrix.submatrix_mul_equiv,conjTranspose_kronecker,
      ← mul_kronecker_mul]
    rfl
  normed := by rw [trace_kronecker,X.normed,Y.normed,one_mul]

def pairOrder (A B C D E F : Type) :
    (((A × C) × (B × D)) × (E × F)) ≃ (((A × B) × E) × ((C × D) × F)) :=
  ((Equiv.prodProdProdComm A C B D).prodCongr (Equiv.refl _)).trans
    (Equiv.prodProdProdComm _ _ E F)

def pair (X : Triple A B E) (Y : Triple C D F) : Triple (A × C) (B × D) (E × F) :=
  (prodState X Y).reindex (pairOrder _ _ _ _ _ _)

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq E] [DecidableEq F]

theorem H_prod (X : DensityOn A) (Y : DensityOn B) (Z : DensityOn C) (e : C ≃ A × B)
    (he : ∀ i j, Z.mat i j = X.mat (e i).1 (e j).1 * Y.mat (e i).2 (e j).2) :
    H Z = H X + H Y :=
  (H_congr Z (prodState X Y) e he).trans (vonNeumann_tensor X Y)

theorem info_pair (X : Triple A B E) (Y : Triple C D F) :
    info (pair X Y) = info X + info Y := by
  have hl : H (left (pair X Y)) = H (left X) + H (left Y) := by
    apply H_prod _ _ _ (Equiv.prodProdProdComm A C E F)
    rintro ⟨⟨a,c⟩,e,f⟩ ⟨⟨a',c'⟩,e',f'⟩
    change ∑ p : B × D, X.mat ((a,p.1),e) ((a',p.1),e') *
        Y.mat ((c,p.2),f) ((c',p.2),f') =
      (∑ b, X.mat ((a,b),e) ((a',b),e')) * ∑ d, Y.mat ((c,d),f) ((c',d),f')
    simp only [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [mul_sum]
  have hr : H (right (pair X Y)) = H (right X) + H (right Y) := by
    apply H_prod _ _ _ (Equiv.prodProdProdComm B D E F)
    rintro ⟨⟨b,d⟩,e,f⟩ ⟨⟨b',d'⟩,e',f'⟩
    change ∑ p : A × C, X.mat ((p.1,b),e) ((p.1,b'),e') *
        Y.mat ((p.2,d),f) ((p.2,d'),f') =
      (∑ a, X.mat ((a,b),e) ((a,b'),e')) * ∑ c, Y.mat ((c,d),f) ((c,d'),f')
    simp only [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [mul_sum]
  have he : H (pair X Y).discardLeft = H X.discardLeft + H Y.discardLeft := by
    apply H_prod _ _ _ (Equiv.refl _)
    rintro ⟨e,f⟩ ⟨e',f'⟩
    let z := fun p : (A × B) × (C × D) => X.mat (p.1,e) (p.1,e') * Y.mat (p.2,f) (p.2,f')
    refine ((Equiv.prodProdProdComm A C B D).sum_comp z).trans ?_
    change ∑ p, z p = (∑ x, X.mat (x,e) (x,e')) * ∑ y, Y.mat (y,f) (y,f')
    simp only [z,Fintype.sum_prod_type,Finset.sum_mul]
    simp only [mul_sum]
  have ht : H (pair X Y) = H X + H Y := H_prod X Y _ (pairOrder A B C D E F) (fun _ _ => rfl)
  unfold info
  rw [hl,hr,he,ht]
  ring

theorem squashed_subadditive (X : Density d) (Y : Density s) :
    squashedEntanglement ⟨_,productDensity X Y⟩ ≤
      squashedEntanglement ⟨_,X⟩ + squashedEntanglement ⟨_,Y⟩ := by
  rw [← sub_le_iff_le_add']
  apply le_csInf (squashingValues_nonempty _)
  rintro _ ⟨k,U,hu,rfl⟩
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  apply le_csInf (squashingValues_nonempty _)
  rintro _ ⟨l,V,hv,rfl⟩
  rw [sub_le_iff_le_add]
  change U.discardRight.mat = Y.mat at hu
  change V.discardRight.mat = X.mat at hv
  let Z := changeBasis (pair V U) finProdFinEquiv.symm finProdFinEquiv.symm (Equiv.refl _)
  have hz : Z.discardRight.mat = (productDensity X Y).mat := by
    ext i j
    let a := (splitWireEquiv d s) i
    let b := (splitWireEquiv d s) j
    change ∑ p : Fin l × Fin k, V.mat (a.1,p.1) (b.1,p.1) * U.mat (a.2,p.2) (b.2,p.2) =
      X.mat a.1 b.1 * Y.mat a.2 b.2
    rw [← hu,← hv]
    change _ = (∑ v, V.mat (a.1,v) (b.1,v)) * ∑ u, U.mat (a.2,u) (b.2,u)
    simp only [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [mul_sum]
  refine (squashed_le Z hz).trans ?_
  change info Z / 2 ≤ info V / 2 + info U / 2
  rw [show info Z = info (pair V U) from info_basis _ _ _ _,info_pair]
  exact (add_div _ _ _).le

theorem squashed_product (X : Density d) (Y : Density s) :
    squashedEntanglement ⟨_,productDensity X Y⟩ =
      squashedEntanglement ⟨_,X⟩ + squashedEntanglement ⟨_,Y⟩ := by
  have hb : baseState (productDensity X Y) = X := by
    apply Density.ext_mat
    ext i j
    rw [baseState,discard_entry]
    simp only [productDensity,productMatrix,submatrix_apply,Equiv.apply_symm_apply,kronecker_apply,
      ← mul_sum]
    change X.mat i j * trace Y.mat = _
    rw [Y.normed,mul_one]
  have hs : spectator (productDensity X Y) = Y := by
    apply Density.ext_mat
    ext i j
    simp only [spectator,conditionalBlock,Matrix.one_mul,trace,Matrix.diag,of_apply]
    change ∑ p, (productMatrix X.mat Y.mat) ((splitWireEquiv d s).symm (p,i))
      ((splitWireEquiv d s).symm (p,j)) = _
    simp only [productMatrix,submatrix_apply,Equiv.apply_symm_apply,kronecker_apply,← Finset.sum_mul]
    change trace X.mat * _ = _
    rw [X.normed,one_mul]
  have h := squashed_strong (productDensity X Y)
  rw [hb,hs] at h
  exact le_antisymm (squashed_subadditive X Y) h

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


theorem permute_le (X : Density i) (a : Fin o.1 ≃ Fin i.1) (b : Fin o.2 ≃ Fin i.2) :
    squashedEntanglement ⟨o,X.permute (a.prodCongr b)⟩ ≤ squashedEntanglement ⟨_,X⟩ := by
  apply le_csInf (squashingValues_nonempty _)
  rintro _ ⟨k,Y,h,rfl⟩
  change Y.discardRight.mat = X.mat at h
  let Z := changeBasis Y a b (Equiv.refl _)
  have hz : Z.discardRight.mat = (X.permute (o:=o) (a.prodCongr b)).mat := by
    ext u v
    exact congrArg (fun P : Sq i => P (a.prodCongr b u) (a.prodCongr b v)) h
  exact (squashed_le Z hz).trans_eq (congrArg (fun r : ℝ => r / 2) (info_basis Y a b (Equiv.refl _)))

theorem permute_eq (X : Density i) (a : Fin o.1 ≃ Fin i.1) (b : Fin o.2 ≃ Fin i.2) :
    squashedEntanglement ⟨o,X.permute (a.prodCongr b)⟩ = squashedEntanglement ⟨_,X⟩ := by
  refine le_antisymm (permute_le (o := o) X a b) ?_
  let e : Wire o ≃ Wire i := a.prodCongr b
  have h : squashedEntanglement ⟨_,(X.permute e).permute e.symm⟩ ≤ squashedEntanglement ⟨_,X.permute e⟩ :=
    permute_le (o := i) (X.permute e) a.symm b.symm
  rwa [Density.undo] at h

def prepend (d n : ℕ) : Fin (d * d^n) ≃ Fin (d^(n+1)) :=
  finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr (wordEquiv d n)).trans
    ((Fin.consEquiv (fun _ : Fin (n+1) => Fin d)).trans (wordEquiv d (n+1)).symm))

def unstack (X : Density (powerDim d (n+1))) : Density (tensorDim d (powerDim d n)) :=
  X.permute ((prepend d.1 n).prodCongr (prepend d.2 n))

theorem unstack_eq (X : Density (powerDim d (n+1))) :
    squashedEntanglement ⟨_,unstack X⟩ = squashedEntanglement ⟨_,X⟩ :=
  permute_eq (o:=tensorDim d (powerDim d n)) X _ _

def consWire (a : Wire d) (w : Fin n → Wire d) : Fin (n+1) → Wire d :=
  Fin.cons a w

def code (d : Dim) (n : ℕ) : Wire d × (Fin n → Wire d) ≃ (Fin (n+1) → Wire d) :=
  Fin.consEquiv (fun _ => Wire d)

def blocks (X : Density (powerDim d n)) (w v : Fin n → Wire d) :=
  X.mat ((wordWire d n).symm w) ((wordWire d n).symm v)

theorem unstack_word (X : Density (powerDim d (n+1))) (a b : Wire d) (w v : Fin n → Wire d) :
    (unstack X).mat (joinWire (a,(wordWire d n).symm w)) (joinWire (b,(wordWire d n).symm v)) =
      blocks X (consWire a w) (consWire b v) := by
  let e := ((prepend d.1 n).prodCongr (prepend d.2 n))
  have he (a : Wire d) (w : Fin n → Wire d) :
      e (joinWire (a,(wordWire d n).symm w)) = (wordWire d (n+1)).symm (consWire a w) := by
    apply (wordWire d (n+1)).injective
    rw [Equiv.apply_symm_apply]
    funext j
    have aux {r : ℕ} (x : Fin r) (f : Fin n → Fin r) :
        wordEquiv r (n+1) (prepend r n (finProdFinEquiv (x,(wordEquiv r n).symm f))) =
        Fin.cons x f := by
      simp [prepend,Prod.map]
      rfl
    change (wordEquiv d.1 (n+1) (prepend d.1 n (finProdFinEquiv (a.1,
        (wordEquiv d.1 n).symm fun t => (w t).1))) j,
      wordEquiv d.2 (n+1) (prepend d.2 n (finProdFinEquiv (a.2,
        (wordEquiv d.2 n).symm fun t => (w t).2))) j) = _
    rw [aux,aux]
    induction j using Fin.cases <;> simp [consWire]
  change X.mat (e _) (e _) = _
  rw [he,he]
  rfl

theorem unstack_power (X : Density d) (n : ℕ) :
    unstack (tensorPowerDensity X (n+1)) = productDensity X (tensorPowerDensity X n) := by
  apply Density.ext_mat
  apply Matrix.ext
  intro i j
  obtain ⟨⟨a,x⟩,rfl⟩ := (splitWireEquiv d (powerDim d n)).symm.surjective i
  obtain ⟨⟨b,y⟩,rfl⟩ := (splitWireEquiv d (powerDim d n)).symm.surjective j
  obtain ⟨w,rfl⟩ := (wordWire d n).symm.surjective x
  obtain ⟨v,rfl⟩ := (wordWire d n).symm.surjective y
  simp only [productDensity,productMatrix,submatrix_apply,Equiv.apply_symm_apply,kronecker_apply]
  change (unstack _).mat (joinWire _) (joinWire _) = _
  rw [unstack_word]
  simp only [blocks,tensorPowerDensity,tensorPower_as_word,Equiv.apply_symm_apply]
  rw [Fin.prod_univ_succ]
  simp [consWire]

theorem squashed_power (X : Density d) (n : ℕ) :
    squashedEntanglement ⟨_,tensorPowerDensity X n⟩ = n * squashedEntanglement ⟨_,X⟩ := by
  induction n with
  | zero =>
    let Z := tensorPowerDensity X 0
    have he : squashedEntanglement ⟨_,productDensity Z Z⟩ = squashedEntanglement ⟨_,Z⟩ := by
      let e : Wire (tensorDim (powerDim d 0) (powerDim d 0)) ≃ Wire (powerDim d 0) :=
        (Equiv.refl _).prodCongr (Equiv.refl _)
      have hz : productDensity Z Z = Z.permute e := by
        apply Density.ext_mat
        ext i j
        change _ = Z.mat (e i) (e j)
        simp [Z,tensorPowerDensity,productDensity,productMatrix,tensorPower_as_word]
      rw [hz]
      exact permute_eq (o:=tensorDim (powerDim d 0) (powerDim d 0)) _ _ _
    rw [squashed_product] at he
    rw [Nat.cast_zero,zero_mul]
    exact (add_left_cancel (he.trans (add_zero _).symm))
  | succ n ih =>
    rw [← unstack_eq,unstack_power,squashed_product,ih,Nat.cast_succ]
    ring

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


theorem marginal_word (X : Density (powerDim d n)) (j : Fin n) (a b : Wire d) :
    (marginal X j).mat a b =
      ∑ w : Fin n → Wire d, if w j = a then blocks X w (Function.update w j b) else 0 := by
  let e := Equiv.funSplitAt j (Wire d)
  let f := fun w : Fin n → Wire d => if w j = a then blocks X w (Function.update w j b) else 0
  have he (x : Wire d) (u : {l : Fin n // l ≠ j} → Wire d) :
      f (e.symm (x,u)) = if x = a then blocks X (e.symm (x,u)) (e.symm (b,u)) else 0 := by
    have hu : Function.update (e.symm (x,u)) j b = e.symm (b,u) := by
      funext l
      by_cases h : l = j
      · simp [h,e,Equiv.funSplitAt_symm_apply]
      · simp [h,e,Equiv.funSplitAt_symm_apply]
    unfold f
    rw [hu]
    simp [e,Equiv.funSplitAt_symm_apply]
  rw [marginal,discard_entry]
  change _ = ∑ w, f w
  rw [← e.symm.sum_comp f,Fintype.sum_prod_type]
  simp only [he,← ite_sum_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  rfl

theorem head_unstack (X : Density (powerDim d (n+1))) :
    baseState (unstack X) = marginal X 0 := by
  apply Density.ext_mat
  ext a b
  rw [baseState,discard_entry,marginal_word]
  let f := fun w : Fin (n+1) → Wire d =>
    if w 0 = a then blocks X w (Function.update w 0 b) else 0
  change (∑ x, (unstack X).mat (joinWire (a,x)) (joinWire (b,x))) = ∑ w, f w
  rw [← (wordWire d n).symm.sum_comp (fun x => (unstack X).mat (joinWire (a,x)) (joinWire (b,x))),
    ← (code d n).sum_comp f,Fintype.sum_prod_type]
  simp only [unstack_word,f,code,Fin.consEquiv_apply,Fin.cons_zero,
    ← ite_sum_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  apply sum_congr rfl
  intro w _
  change blocks X (Fin.cons a w) (Fin.cons b w) =
    blocks X (Fin.cons a w) (Function.update (Fin.cons a w) 0 b)
  rw [Fin.update_cons_zero]

theorem tail_unstack (X : Density (powerDim d (n+1))) (j : Fin n) :
    marginal (spectator (unstack X)) j = marginal X j.succ := by
  apply Density.ext_mat
  ext a b
  rw [marginal_word,marginal_word]
  let f := fun w : Fin (n+1) → Wire d =>
    if w j.succ = a then blocks X w (Function.update w j.succ b) else 0
  have he (w v : Fin n → Wire d) :
      blocks (spectator (unstack X)) w v =
        ∑ u : Wire d, blocks X (consWire u w) (consWire u v) := by
    simp only [blocks,spectator,conditionalBlock,Matrix.one_mul,trace,Matrix.diag,
      of_apply,unstack_word]
  rw [← (code d n).sum_comp f,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro w _
  rw [he]
  by_cases h : w j = a <;>
    simp [f,code,consWire,Fin.consEquiv_apply,h]
  apply sum_congr rfl
  intro u _
  rfl

theorem squashed_superadditive : Superadditive squashedEntanglement := by
  intro d n X
  induction n with
  | zero =>
    rw [Finset.sum_of_isEmpty]
    exact Entropy.squashed_nonneg _
  | succ n ih =>
    have h := squashed_strong (unstack X)
    rw [unstack_eq,head_unstack] at h
    have he := ih (spectator (unstack X))
    simp only [tail_unstack] at he
    rw [Fin.sum_univ_succ]
    exact (add_le_add le_rfl he).trans h

theorem squashed_strong_pairs : StrongPairs squashedEntanglement := by
  intro d s n X
  rw [add_comm]
  exact (add_le_add (squashed_superadditive (baseState X)) le_rfl).trans (squashed_strong X)

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]

variable {L : Type} [Fintype L] [DecidableEq L] {R : L → Type}
  [∀ j, Fintype (R j)]

def marked (w : L → ℝ) (X : ∀ j, DensityOn (R j)) :=
  blockDiagonal' (fun j => (w j : ℂ) • (X j).mat)

theorem marked_gram (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (X : ∀ j, DensityOn (R j)) :
    Quantum.GramPositive (marked w X) := by
  choose r U hu using fun j => (X j).positive
  let V := fun j => (Real.sqrt (w j) : ℂ) • U j
  have he : ∀ j, (w j : ℂ) • (X j).mat = V j * (V j)ᴴ := by
    intro j
    rw [hu]
    simp [V,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Real.mul_self_sqrt (hw j)]
  let e := (Fintype.equivFin (Σ j, Fin (r j))).symm
  refine ⟨_,(blockDiagonal' V).submatrix id e,?_⟩
  simp only [marked,he,blockDiagonal'_mul,conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,blockDiagonal'_conjTranspose]
  rfl

def markedState (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : ∀ j, DensityOn (R j)) : DensityOn (Σ j, R j) where
  mat := marked w X
  positive := marked_gram w hw X
  normed := by
    rw [marked,trace_blockDiagonal']
    simp only [trace_smul,DensityOn.normed,smul_eq_mul,mul_one,← Complex.ofReal_sum,hs,Complex.ofReal_one]

variable [∀ j, DecidableEq (R j)]

theorem marked_entropy (w : L → ℝ) (X : ∀ j, DensityOn (R j)) :
    vonNeumann (marked w X) = ∑ j, (entropyTerm (w j) + w j * H (X j)) := by
  choose U p hu _ hp he using fun j => density_spectral (X j)
  let V := blockDiagonal' U
  have hv : Vᴴ * V = 1 := by
    simp only [V,blockDiagonal'_conjTranspose,← blockDiagonal'_mul,hu]
    exact blockDiagonal'_one
  have ha (j : L) : (w j : ℂ) • (X j).mat =
      U j * diagonal (fun i => ((w j * p j i : ℝ) : ℂ)) * (U j)ᴴ := by
    have h : diagonal (fun i => ((w j * p j i : ℝ) : ℂ)) =
        (w j : ℂ) • diagonal (fun i => (p j i : ℂ)) := by
      ext a b
      by_cases h : a = b <;> simp [h]
    rw [h,Matrix.mul_smul,Matrix.smul_mul,he]
  have hh : marked w X = V * diagonal (fun i => ((w i.1 * p i.1 i.2 : ℝ) : ℂ)) * Vᴴ := by
    simp only [marked,ha,blockDiagonal'_mul,V,blockDiagonal'_conjTranspose]
    rw [blockDiagonal'_diagonal (fun j i => ((w j * p j i : ℝ) : ℂ))]
  rw [hh,vonNeumann_conj _ _ hv,vonNeumann_diagonal,Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  rw [H,he,vonNeumann_conj _ _ (hu j),vonNeumann_diagonal]
  simp only [entropyTerm_mul,sum_add_distrib,← mul_sum,hp,mul_one]
  exact add_comm _ _

def label (A : Type) (R : L → Type) : (A × (Σ j, R j)) ≃ (Σ j, A × R j) :=
  ⟨fun p => ⟨p.2.1,p.1,p.2.2⟩,fun p => (p.2.1,⟨p.1,p.2.2⟩),fun _ => rfl,fun _ => rfl⟩

def tagged (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : ∀ j, Triple A B (R j)) : Triple A B (Σ j, R j) :=
  (markedState w hw hs X).reindex (label _ _)

omit [∀ j, DecidableEq (R j)] in
theorem tagged_discard (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : ∀ j, Triple A B (R j)) :
    (tagged w hw hs X).discardRight.mat = ∑ j, (w j : ℂ) • (X j).discardRight.mat := by
  ext a b
  simp only [tagged,DensityOn.discardRight,traceOutRight,DensityOn.reindex,markedState,marked,
    label,Equiv.coe_fn_mk,Fintype.sum_sigma,blockDiagonal'_apply_eq,Matrix.smul_apply,
    Matrix.sum_apply,smul_eq_mul,mul_sum]

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]

variable {L : Type} [Fintype L] [DecidableEq L] {R : L → Type}
  [∀ j, Fintype (R j)]

variable [∀ j, DecidableEq (R j)] [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem tagged_left (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : ∀ j, Triple A B (R j)) :
    H (left (tagged w hw hs X)) = vonNeumann (marked w (fun j => left (X j))) := by
    refine Eq.trans ?_ (vonNeumann_reindex (label A R) _)
    apply congrArg vonNeumann
    ext ⟨a,⟨j,u⟩⟩ ⟨b,⟨k,v⟩⟩
    change ∑ c, blockDiagonal' (fun l => (w l : ℂ) • (X l).mat)
        ⟨j,((a,c),u)⟩ ⟨k,((b,c),v)⟩ =
      blockDiagonal' (fun l => (w l : ℂ) • (left (X l)).mat) ⟨j,(a,u)⟩ ⟨k,(b,v)⟩
    by_cases h : j = k
    · subst k
      simp only [blockDiagonal'_apply_eq,Matrix.smul_apply,smul_eq_mul,← mul_sum]
      rfl
    · simp only [blockDiagonal'_apply_ne _ _ _ h,sum_const_zero]

omit [DecidableEq A] in
theorem tagged_right (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : ∀ j, Triple A B (R j)) :
    H (right (tagged w hw hs X)) = vonNeumann (marked w (fun j => right (X j))) := by
    refine Eq.trans ?_ (vonNeumann_reindex (label B R) _)
    apply congrArg vonNeumann
    ext ⟨a,⟨j,u⟩⟩ ⟨b,⟨k,v⟩⟩
    change ∑ c, blockDiagonal' (fun l => (w l : ℂ) • (X l).mat)
        ⟨j,((c,a),u)⟩ ⟨k,((c,b),v)⟩ =
      blockDiagonal' (fun l => (w l : ℂ) • (right (X l)).mat) ⟨j,(a,u)⟩ ⟨k,(b,v)⟩
    by_cases h : j = k
    · subst k
      simp only [blockDiagonal'_apply_eq,Matrix.smul_apply,smul_eq_mul,← mul_sum]
      rfl
    · simp only [blockDiagonal'_apply_ne _ _ _ h,sum_const_zero]

omit [DecidableEq A] [DecidableEq B] in
theorem tagged_env (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : ∀ j, Triple A B (R j)) :
    H (tagged w hw hs X).discardLeft = vonNeumann (marked w (fun j => (X j).discardLeft)) := by
    apply congrArg vonNeumann
    ext ⟨j,u⟩ ⟨k,v⟩
    change ∑ c, blockDiagonal' (fun l => (w l : ℂ) • (X l).mat) ⟨j,(c,u)⟩ ⟨k,(c,v)⟩ =
      blockDiagonal' (fun l => (w l : ℂ) • (X l).discardLeft.mat) ⟨j,u⟩ ⟨k,v⟩
    by_cases h : j = k
    · subst k
      simp only [blockDiagonal'_apply_eq,Matrix.smul_apply,smul_eq_mul,← mul_sum]
      rfl
    · simp only [blockDiagonal'_apply_ne _ _ _ h,sum_const_zero]

theorem tagged_info (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : ∀ j, Triple A B (R j)) :
    info (tagged w hw hs X) = ∑ j, w j * info (X j) := by
  have ht : H (tagged w hw hs X) = vonNeumann (marked w X) :=
    vonNeumann_reindex (label (A × B) R) (marked w X)
  rw [info,tagged_left,tagged_right,tagged_env,ht,marked_entropy,marked_entropy,
    marked_entropy,marked_entropy]
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold info
  ring

theorem squashed_convex (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : Fin k → Density d) (Y : Density d) (hy : Y.mat = barycenter w X) :
    squashedEntanglement ⟨_,Y⟩ ≤ ∑ j, w j * squashedEntanglement ⟨_,X j⟩ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h (j : Fin k) : ∃ r : ℕ, ∃ Z : Triple (Fin d.1) (Fin d.2) (Fin r),
      Z.discardRight.mat = (X j).mat ∧ info Z / 2 ≤ squashedEntanglement ⟨_,X j⟩ + ε := by
    obtain ⟨v,⟨l,Z,hZ,rfl⟩,hv⟩ := exists_lt_of_csInf_lt (squashingValues_nonempty ⟨_,X j⟩)
      (lt_add_of_pos_right _ hε)
    exact ⟨l,Z,hZ,hv.le⟩
  choose r Z hz hh using h
  let T := tagged w hw hs Z
  have ht : T.discardRight.mat = Y.mat := by
    rw [tagged_discard,hy,barycenter]
    exact sum_congr rfl fun j _ => congrArg (fun M : Sq d => (w j:ℂ) • M) (hz j)
  refine (squashed_le T ht).trans ?_
  rw [tagged_info,Finset.sum_div]
  calc
    _ ≤ ∑ j, w j * (squashedEntanglement ⟨_,X j⟩ + ε) := by
      apply sum_le_sum
      intro j _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hh j) (hw j)
    _ = _ := by simp only [mul_add,sum_add_distrib,← Finset.sum_mul,hs,one_mul]

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open scoped ComplexOrder

theorem normalizeOn (X : Matrix A A ℂ) (hp : Quantum.GramPositive X) (Y : DensityOn A) :
    ∃ p : ℝ, ∃ Z : DensityOn A, 0 ≤ p ∧ X = (p : ℂ) • Z.mat := by
  classical
  have h := gram_posSemidef hp
  let p := (trace X).re
  have he : (p : ℂ) = trace X := by
    unfold p
    rw [h.isHermitian.trace_eq_sum_eigenvalues]
    simp [Complex.re_sum]
  rcases (Quantum.gram_trace_re_nonnegative hp).eq_or_lt with hz|hz
  · refine ⟨0,Y,le_rfl,?_⟩
    rw [Complex.ofReal_zero,zero_smul]
    apply h.trace_eq_zero_iff.mp
    rw [← he,show p = 0 from hz.symm,Complex.ofReal_zero]
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show p ≠ 0 from hz.ne')
  have hg : Quantum.GramPositive ((p : ℂ)⁻¹ • X) := by
    obtain ⟨r,V,hv⟩ := hp
    refine ⟨r,((Real.sqrt p : ℂ)⁻¹) • V,?_⟩
    have hs : ((Real.sqrt p : ℂ)⁻¹) * star ((Real.sqrt p : ℂ)⁻¹) = (p : ℂ)⁻¹ := by
      rw [star_inv₀,← mul_inv]
      congr 1
      simp [← Complex.ofReal_mul,Real.mul_self_sqrt (show 0 ≤ p from hz.le)]
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs,hv]
  refine ⟨p,⟨_,hg,?_⟩,hz.le,?_⟩
  · rw [trace_smul,smul_eq_mul,← he,inv_mul_cancel₀ hp']
  · change X = (p : ℂ) • ((p : ℂ)⁻¹ • X)
    rw [smul_smul,mul_inv_cancel₀ hp',one_smul]

def localProduct (U : DensityOn (Fin d.1)) (V : DensityOn (Fin d.2)) : Density d :=
  ⟨(prodState U V).mat,(prodState U V).positive,(prodState U V).normed⟩

theorem squashed_localProduct (U : DensityOn (Fin d.1)) (V : DensityOn (Fin d.2)) :
    squashedEntanglement ⟨d,localProduct U V⟩ = 0 := by
  let X := localProduct (d:=d) U V
  let Z := X.toOn.reindex (Equiv.prodUnique (Wire d) (Fin 1))
  have hz : Z.discardRight.mat = X.mat := by
    ext i j
    simp only [DensityOn.discardRight,traceOutRight,Fintype.sum_unique]
    rfl
  have ht : Z.mat = X.mat ⊗ₖ Z.discardLeft.mat := by
    have he (s t : Fin 1) : Z.discardLeft.mat s t = 1 := by
      have h := Z.discardLeft.normed
      rw [Subsingleton.elim s default, Subsingleton.elim t default]
      simpa [trace,Matrix.diag] using h
    ext i j
    rw [kronecker_apply,he,mul_one]
    rfl
  have hl : X.toOn.discardRight.mat = U.mat := by
    ext i j
    change ∑ v, U.mat i j * V.mat v v = _
    rw [← mul_sum,show ∑ v, V.mat v v = 1 from V.normed,mul_one]
  have hr : X.toOn.discardLeft.mat = V.mat := by
    ext i j
    change ∑ u, U.mat u u * V.mat i j = _
    rw [← Finset.sum_mul,show ∑ u, U.mat u u = 1 from U.normed,one_mul]
  refine le_antisymm ((squashed_le Z hz).trans ?_) (Entropy.squashed_nonneg _)
  change conditionalMutualInfo Z / 2 ≤ 0
  rw [product_extension_info X Z ht,hl,hr,show vonNeumann X.mat =
    vonNeumann U.mat + vonNeumann V.mat from vonNeumann_tensor U V]
  simp

def outer (v : A → ℂ) : Matrix A A ℂ := fun a b => v a * star (v b)

omit [Fintype A] in
theorem outer_gram (v : A → ℂ) : Quantum.GramPositive (outer v) := by
  let M : Matrix A (Fin 1) ℂ := fun i _ => v i
  refine ⟨1,M,?_⟩
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply]
  rfl

theorem squashed_zero (x : State) (hx : Separable x.2.mat) : squashedEntanglement x = 0 := by
  obtain ⟨d,X⟩ := x
  change Separable X.mat at hx
  obtain ⟨r,A,B,h⟩ := hx
  choose p U hp hu using fun j => normalizeOn _ (outer_gram (A j)) X.toOn.discardRight
  choose q V hq hv using fun j => normalizeOn _ (outer_gram (B j)) X.toOn.discardLeft
  let Y := fun j => localProduct (d:=d) (U j) (V j)
  let w := fun j => p j * q j
  have he : X.mat = barycenter w Y := by
    let M : Matrix (Wire d) (Fin r) ℂ := fun u j => A j u.1 * B j u.2
    have hm : X.mat = M * Mᴴ := h
    ext a b
    rw [hm,Matrix.mul_apply,barycenter,Matrix.sum_apply]
    apply sum_congr rfl
    intro j _
    rw [Matrix.conjTranspose_apply,Matrix.smul_apply]
    have ha := congrArg (fun T => T a.1 b.1) (hu j)
    have hb := congrArg (fun T => T a.2 b.2) (hv j)
    change A j a.1 * B j a.2 * star (A j b.1 * B j b.2) =
      ((p j * q j : ℝ) : ℂ) * ((U j).mat a.1 b.1 * (V j).mat a.2 b.2)
    rw [StarMul.star_mul,mul_comm (star (B j b.2)),Complex.ofReal_mul,mul_mul_mul_comm,mul_mul_mul_comm (p j : ℂ)]
    exact congrArg₂ (· * ·) ha hb
  have hs : ∑ j, w j = 1 := by
    have ht := X.normed
    rw [he,barycenter,trace_sum] at ht
    simp only [trace_smul,Density.normed,smul_eq_mul,mul_one,← Complex.ofReal_sum] at ht
    exact_mod_cast ht
  refine le_antisymm ((squashed_convex w (fun j => mul_nonneg (hp j) (hq j)) hs Y X he).trans ?_)
    (Entropy.squashed_nonneg _)
  simp [Y,squashed_localProduct]

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open Quantum

theorem entropy_isometry [DecidableEq A] [DecidableEq C] (M : Matrix C A ℂ)
    (hm : Mᴴ * M = 1) (X : Matrix A A ℂ) :
    vonNeumann (M * X * Mᴴ) = vonNeumann X := by
  have hh (k : ℕ) {I : Type} [Fintype I] [DecidableEq I] (Y : Matrix I I ℂ) :
      (((Polynomial.X ^ k * Y.charpoly).roots).map (fun z : ℂ => entropyTerm z.re)).sum = vonNeumann Y := by
    rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic Y).ne_zero),Polynomial.roots_X_pow]
    simp [vonNeumann,entropyTerm]
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul]; simp [ih]
  have hh' := Matrix.charpoly_mul_comm' (M * X) Mᴴ
  rw [← Matrix.mul_assoc Mᴴ,hm,one_mul] at hh'
  rw [← hh (Fintype.card A),hh',hh]

variable [DecidableEq E]

def lifted (M : Matrix C A ℂ) (X : Matrix (A × E) (A × E) ℂ) :=
  amp E M * X * (amp E M)ᴴ

omit [Fintype C] in
theorem lifted_entry (M : Matrix C A ℂ) (X : Matrix (A × E) (A × E) ℂ) (c c' : C) (e e' : E) :
    lifted M X (c,e) (c',e') =
      ∑ b, (∑ a, M c a * X (a,e) (b,e')) * star (M c' b) := by
  have h : spectatorBlock (lifted M X) e e' = M * spectatorBlock X e e' * Mᴴ := by
    rw [lifted,amp_star,spectatorBlock_mul_amp,spectatorBlock_amp_mul]
  have hh := congrArg (fun T => T c c') h
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply] at hh
  exact hh

omit [Fintype C] in
theorem lifted_discard (M : Matrix C A ℂ) (X : Matrix (A × E) (A × E) ℂ) :
    traceOutRight (lifted M X) = M * traceOutRight X * Mᴴ := by
  ext i j
  simp only [traceOutRight,lifted_entry,Matrix.mul_apply,Matrix.conjTranspose_apply]
  simp only [Finset.sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem lifted_keep [DecidableEq A] (M : Matrix C A ℂ) (h : Mᴴ * M = 1)
    (X : Matrix (A × E) (A × E) ℂ) :
    traceOutLeft (lifted M X) = traceOutLeft X := by
  ext i j
  change trace (spectatorBlock (lifted M X) i j) = trace (spectatorBlock X i j)
  rw [lifted,amp_star,spectatorBlock_mul_amp,spectatorBlock_amp_mul,trace_mul_cycle,h,one_mul]

omit [Fintype A] in
theorem amp_isometry [DecidableEq A] (E : Type) [Fintype E] [DecidableEq E]
    (M : Matrix C A ℂ) (h : Mᴴ * M = 1) : (amp E M)ᴴ * amp E M = 1 := by
  rw [amp_star,amp_mul,h,amp_one]

variable [DecidableEq B]

def localImage (M : Matrix C A ℂ) (X : Triple A B E) := lifted (amp B M) X.mat

omit [Fintype C] in
theorem localImage_entry (M : Matrix C A ℂ) (X : Triple A B E)
    (i j : C) (u v : B) (s t : E) :
    localImage M X ((i,u),s) ((j,v),t) =
      ∑ b, (∑ a, M i a * X.mat ((a,u),s) ((b,v),t)) * star (M j b) := by
  have hh : spectatorBlock (localImage M X) s t = lifted M (spectatorBlock X.mat s t) := by
    rw [localImage,lifted,amp_star,spectatorBlock_mul_amp,spectatorBlock_amp_mul]
    rfl
  exact (congrArg (fun T => T (i,u) (j,v)) hh).trans
    (lifted_entry M (spectatorBlock X.mat s t) i j u v)

variable [DecidableEq A]

def isometric (M : Matrix C A ℂ) (h : Mᴴ * M = 1) (X : Triple A B E) : Triple C B E where
  mat := localImage M X
  positive := gram_conj _ X.positive
  normed := by
    rw [localImage,lifted,trace_mul_cycle,amp_isometry E _ (amp_isometry B M h),one_mul,X.normed]

theorem info_isometric [DecidableEq C] (M : Matrix C A ℂ) (h : Mᴴ * M = 1) (X : Triple A B E) :
    info (isometric M h X) = info X := by
  let Y := isometric M h X
  have he : Y.discardLeft.mat = X.discardLeft.mat :=
    lifted_keep _ (amp_isometry B M h) X.mat
  have hr : (right Y).mat = (right X).mat := by
    ext ⟨i,s⟩ ⟨j,t⟩
    change traceOutLeft (spectatorBlock (localImage M X) s t) i j =
      traceOutLeft (spectatorBlock X.mat s t) i j
    rw [localImage,lifted,amp_star,spectatorBlock_mul_amp,spectatorBlock_amp_mul]
    exact congrArg (fun T => T i j) (lifted_keep M h (spectatorBlock X.mat s t))
  have hl : (left Y).mat = lifted M (left X).mat := by
    ext ⟨i,s⟩ ⟨j,t⟩
    change ∑ b, localImage M X ((i,b),s) ((j,b),t) = _
    rw [lifted_entry]
    simp only [localImage_entry,Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    change _ = M i v * (∑ b, X.mat ((v,b),s) ((u,b),t)) * _
    rw [mul_sum,Finset.sum_mul]
  have hu : H Y = H X := entropy_isometry _ (amp_isometry E _ (amp_isometry B M h)) _
  change info Y = _
  rw [info,hu]
  unfold H info
  rw [he,hr,hl,lifted,entropy_isometry _ (amp_isometry E _ h)]
  rfl

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


variable {L : Type} [Fintype L] [DecidableEq L]
open Quantum

def record (M : L → Matrix C A ℂ) : Matrix ((L × C) × L) A ℂ :=
  fun p a => if p.1.1 = p.2 then M p.2 p.1.2 a else 0

omit [Fintype A] in
theorem record_isometry [DecidableEq A] (M : L → Matrix C A ℂ) (h : ∑ j, (M j)ᴴ * M j = 1) :
    (record M)ᴴ * record M = 1 := by
  rw [← h]
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,record,Matrix.sum_apply,
    Fintype.sum_prod_type,apply_ite star,star_zero,mul_ite,mul_zero,
    Finset.sum_ite_eq,mem_univ,ite_true]

variable [DecidableEq B] [DecidableEq E]

omit [Fintype C] in
theorem recorded_entry (M : L → Matrix C A ℂ) (X : Triple A B E) (j k : L) (c c' : C)
    (b b' : B) (e e' : E) :
    ∑ t, localImage (record M) X ((((j,c),t),b),e) ((((k,c'),t),b'),e') =
      if j = k then localImage (M j) X ((c,b),e) ((c',b'),e') else 0 := by
  rw [sum_eq_single j]
  · by_cases h : j = k
    · subst k
      simp [localImage_entry,record]
    · simp [localImage_entry,record,h,Ne.symm h]
  · intro t _ ht
    simp [localImage_entry,record,ht.symm]
  · simp

variable [DecidableEq A] [DecidableEq C]

theorem instrument_info (X : Triple A B E)
    (M : L → Matrix C A ℂ) (h : ∑ j, (M j)ᴴ * M j = 1)
    (p : L → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (Y : L → Triple C B E) (hy : ∀ j, localImage (M j) X = (p j : ℂ) • (Y j).mat) :
    ∑ j, p j * info (Y j) ≤ info X := by
  let Z := isometric (record M) (record_isometry M h) X
  let V := hold (cut Z)
  let e := (Equiv.sigmaEquivProd L E).symm
  let T := tagged (R := fun _ => E) p hp hs Y
  have he : V = changeBasis T (Equiv.refl _) (Equiv.refl _) e := by
    suffices he : V.mat = (changeBasis T (Equiv.refl _) (Equiv.refl _) e).mat by
      exact (DensityOn.mk.injEq _ _ _ _ _ _).mpr he
    ext ⟨⟨c,b⟩,j,u⟩ ⟨⟨c',b'⟩,k,v⟩
    change ∑ t, localImage (record M) X ((((j,c),t),b),u) ((((k,c'),t),b'),v) =
      blockDiagonal' (m' := fun _ : L => (C × B) × E) (n' := fun _ : L => (C × B) × E)
        (fun l => (p l : ℂ) • (Y l).mat) ⟨j,((c,b),u)⟩ ⟨k,((c',b'),v)⟩
    rw [recorded_entry]
    by_cases h : j = k
    · subst k
      rw [ite_eq_left rfl,hy,blockDiagonal'_apply_eq]
    rw [ite_eq_right h,blockDiagonal'_apply_ne _ _ _ h]
  have hh : info V = ∑ j, p j * info (Y j) := by
    rw [he,info_basis,tagged_info]
  have hz : info Z = info X := info_isometric _ _ _
  rw [← hh,← hz,info_chain Z, info_chain (cut Z)]
  exact (le_add_of_nonneg_left (info_nonneg _)).trans (le_add_of_nonneg_right (info_nonneg _))

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


variable {L : Type} [Fintype L] [DecidableEq L]
open Quantum

omit [DecidableEq L] in
theorem weightsOn [DecidableEq A] (X : DensityOn A) (M : L → Matrix C A ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) (p : L → ℝ) (Y : L → DensityOn C)
    (hy : ∀ j, M j * X.mat * (M j)ᴴ = (p j : ℂ) • (Y j).mat) :
    (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 := by
  have he (j : L) : trace (M j * X.mat * (M j)ᴴ) = (p j : ℂ) := by
    rw [hy,trace_smul,DensityOn.normed,smul_eq_mul,mul_one]
  constructor
  · intro j
    rw [← Complex.ofReal_re (p j),← he]
    exact gram_trace_re_nonnegative (gram_conj _ X.positive)
  · have ht := (krausMap_trace_preserving _ h X.mat).trans X.normed
    simp only [krausMap,trace_sum,he] at ht
    exact_mod_cast ht

omit [DecidableEq L] in
theorem local_weights [DecidableEq A] [DecidableEq B] (X : DensityOn (A × B))
    (M : L → Matrix C A ℂ) (h : ∑ j, (M j)ᴴ * M j = 1) (p : L → ℝ)
    (Y : L → DensityOn (C × B)) (hy : ∀ j, lifted (M j) X.mat = (p j : ℂ) • (Y j).mat) :
    (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 :=
  weightsOn X (fun j => amp B (M j)) (amp_complete (S:=B) M h) p Y hy


theorem extend_branch [DecidableEq B] [DecidableEq E]
    (Z : Triple A B E) (M : Matrix C A ℂ) (p : ℝ) (Y : DensityOn (C × B))
    (hy : lifted M Z.discardRight.mat = (p : ℂ) • Y.mat) :
    ∃ W : Triple C B E, localImage M Z = (p : ℂ) • W.mat ∧
      (p ≠ 0 → W.discardRight.mat = Y.mat) := by
  have he : traceOutRight (localImage M Z) = (p : ℂ) • Y.mat := by
    rw [localImage,lifted_discard]
    exact hy
  obtain ⟨q,W,_,hw⟩ := normalizeOn (localImage M Z) (gram_conj _ Z.positive)
    (prodState Y Z.discardLeft)
  have hh := congrArg Matrix.trace he
  rw [trace_traceOutRight,hw,trace_smul,trace_smul,W.normed,Y.normed,smul_eq_mul,
    smul_eq_mul,mul_one,mul_one] at hh
  rw [hh] at hw
  refine ⟨W,hw,?_⟩
  intro hj
  rw [hw] at he
  ext u v
  have h' := congrArg (fun T : Matrix (C × B) (C × B) ℂ => T u v) he
  simp only [traceOutRight,Matrix.smul_apply,smul_eq_mul,← mul_sum] at h'
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hj) h'

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


variable {L : Type} [Fintype L] [DecidableEq L]
open Quantum

theorem alice_average {a b c : ℕ} (X : Density (a,b)) (M : L → Matrix (Fin c) (Fin a) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) (p : L → ℝ) (Y : L → Density (c,b))
    (hy : ∀ j, lifted (M j) X.mat = (p j : ℂ) • (Y j).mat) :
    ∑ j, p j * squashedEntanglement ⟨_,Y j⟩ ≤ squashedEntanglement ⟨_,X⟩ := by
  obtain ⟨hp,hs⟩ := local_weights X.toOn M h p (fun j => (Y j).toOn) hy
  apply le_csInf (squashingValues_nonempty _)
  rintro _ ⟨k,Z,hz,rfl⟩
  change Z.discardRight.mat = X.mat at hz
  have he (j : L) : lifted (M j) Z.discardRight.mat = (p j : ℂ) • (Y j).mat := by
    rw [hz,hy]
  choose W hw hv using fun j => extend_branch Z (M j) (p j) (Y j).toOn (he j)
  have ht := instrument_info Z M h p hp hs W hw
  change _ ≤ info Z / 2
  refine le_trans ?_ (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.sum_div]
  apply sum_le_sum
  intro j _
  by_cases hj : p j = 0
  · simp [hj]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (squashed_le (X := Y j) (W j) (hv j hj)) (hp j)

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


variable {L : Type} [Fintype L] [DecidableEq L]
open Quantum

def exchange (X : Density d) : Density (d.2,d.1) := X.permute (Equiv.prodComm _ _)

theorem exchange_le (X : Density d) :
    squashedEntanglement ⟨_,exchange X⟩ ≤ squashedEntanglement ⟨_,X⟩ := by
  apply le_csInf (squashingValues_nonempty _)
  rintro _ ⟨k,Y,hy,rfl⟩
  have hf : (flip Y).discardRight.mat = (exchange X).mat := by
    ext a b
    exact congrArg (fun M : Sq d => M a.swap b.swap) hy
  exact (squashed_le (flip Y) hf).trans_eq (congrArg (fun r : ℝ => r / 2) (info_flip Y))

theorem squashed_exchange (X : Density d) :
    squashedEntanglement ⟨_,exchange X⟩ = squashedEntanglement ⟨_,X⟩ :=
  le_antisymm (exchange_le X) (exchange_le (exchange X))

theorem bob_average {a b c : ℕ} (X : Density (a,b)) (M : L → Matrix (Fin c) (Fin b) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) (p : L → ℝ) (Y : L → Density (a,c))
    (hy : ∀ j, ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) * X.mat *
      ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j)ᴴ = (p j : ℂ) • (Y j).mat) :
    ∑ j, p j * squashedEntanglement ⟨_,Y j⟩ ≤ squashedEntanglement ⟨_,X⟩ := by
  have hb (j : L) : lifted (M j) (exchange X).mat = (p j : ℂ) • (exchange (Y j)).mat := by
    let e := Equiv.prodComm (Fin b) (Fin a)
    let f := Equiv.prodComm (Fin c) (Fin a)
    let N := (1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j
    have hm : amp (Fin a) (M j) = N.submatrix f e := by
      ext i u
      exact mul_comm _ _
    change amp (Fin a) (M j) * X.mat.submatrix e e * (amp (Fin a) (M j))ᴴ =
      ((p j : ℂ) • (Y j).mat).submatrix f f
    rw [hm,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,← hy]
  have hh := alice_average (exchange X) M h p (fun j => exchange (Y j)) hb
  refine le_trans (le_of_eq ?_) (hh.trans_eq (squashed_exchange X))
  exact sum_congr rfl fun j _ => congrArg (fun r => p j * r) (squashed_exchange (Y j)).symm

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open Quantum

theorem local_smul {T : Sq i → Sq o} (h : LocalTree i o T) (z : ℂ) (X : Sq i) :
    T (z • X) = z • T X := by
  induction h with
  | relabel e _ => rfl
  | alice M h T _ ih =>
    simp only [Matrix.mul_smul,Matrix.smul_mul,ih,Finset.smul_sum]
  | bob M h T _ ih =>
    simp only [Matrix.mul_smul,Matrix.smul_mul,ih,Finset.smul_sum]

theorem local_split (X : Density i) (e : Wire o ≃ Wire i) (he : LocalPermutation e) :
    ∃ a : Fin o.1 ≃ Fin i.1, ∃ b : Fin o.2 ≃ Fin i.2, e = a.prodCongr b := by
  let x := (occupied X).1.some
  let y := (occupied X).2.some
  let u := (e.symm (x,y)).1
  let v := (e.symm (x,y)).2
  let f := fun a => (e (a,v)).1
  let g := fun b => (e (u,b)).2
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact congrArg Prod.fst (e.injective (show e (a,v) = e (b,v) from Prod.ext h (he.2 a v b)))
    · intro p
      obtain ⟨⟨a,b⟩,ha⟩ := e.surjective (p,y)
      exact ⟨a,(he.1 a v b).trans (congrArg Prod.fst ha)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact congrArg Prod.snd (e.injective (show e (u,a) = e (u,b) from Prod.ext (he.1 u a b) h))
    · intro p
      obtain ⟨⟨a,b⟩,ha⟩ := e.surjective (x,p)
      exact ⟨b,(he.2 u b a).trans (congrArg Prod.snd ha)⟩
  exact ⟨Equiv.ofBijective f hf,Equiv.ofBijective g hg,
    Equiv.ext fun p => Prod.ext (he.1 p.1 p.2 v) (he.2 p.1 p.2 u)⟩

theorem normalize_all (X : Density i) (M : Fin k → Matrix (Wire d) (Wire i) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) :
    ∃ p : Fin k → ℝ, ∃ Y : Fin k → Density d, (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      ∀ j, M j * X.mat * (M j)ᴴ = (p j : ℂ) • (Y j).mat := by
  let D : Density d := ⟨krausMap M X.mat,krausMap_gramPositive M X.positive,
    (krausMap_trace_preserving M h X.mat).trans X.normed⟩
  choose Y hy using fun j => normalize_gram (gram_conj (M j) X.positive) D
  let p := fun j => (trace (M j * X.mat * (M j)ᴴ)).re
  have hp := weightsOn X.toOn M h p (fun j => (Y j).toOn) hy
  exact ⟨p,Y,hp.1,hp.2,hy⟩

def NoGain (T : Sq i → Sq o) :=
  ∀ X : Density i, ∃ Y : Density o, T X.mat = Y.mat ∧
    squashedEntanglement ⟨_,Y⟩ ≤ squashedEntanglement ⟨_,X⟩

theorem compose_branches (M : Fin k → Matrix (Wire d) (Wire i) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1)
    (T : Fin k → Sq d → Sq o) (ht : ∀ j, LocalTree d o (T j)) (ih : ∀ j, NoGain (T j))
    (hm : ∀ (X : Density i) (p : Fin k → ℝ) (Y : Fin k → Density d),
       (∀ j, M j * X.mat * (M j)ᴴ = (p j : ℂ) • (Y j).mat) →
       ∑ j, p j * squashedEntanglement ⟨_,Y j⟩ ≤ squashedEntanglement ⟨_,X⟩) :
    NoGain (fun X => ∑ j, T j (M j * X * (M j)ᴴ)) := by
  intro X
  obtain ⟨p,Y,hp,hs,hy⟩ := normalize_all X M h
  choose Z hz hl using fun j => ih j (Y j)
  refine ⟨blend p hp hs Z,?_,(squashed_convex p hp hs Z _ rfl).trans ?_⟩
  · change _ = barycenter p Z
    unfold barycenter
    exact sum_congr rfl fun j _ => by rw [hy,local_smul (ht j),hz]
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j) (hp j)).trans (hm X p Y hy)

theorem local_tree {T : Sq i → Sq o} (h : LocalTree i o T) : NoGain T := by
  induction h with
  | relabel e he =>
    intro X
    obtain ⟨a,b,rfl⟩ := local_split X e he
    exact ⟨_,rfl,permute_le X a b⟩
  | @alice a b c k o M h T ht ih =>
    exact compose_branches (i:=(a,b)) (d:=(c,b)) (fun j => amp (Fin b) (M j))
      (amp_complete (S:=Fin b) M h) T ht ih (fun X p Y => alice_average X M h p Y)
  | @bob a b c k o M h T ht ih =>
    have hc : ∑ j, ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j)ᴴ *
        ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) = 1 := by
      simp only [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,
        one_mul,sum_kronecker_right,h,one_kronecker_one]
    exact compose_branches (i:=(a,b)) (d:=(a,c))
      (fun j => (1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) hc T ht ih (fun X p Y => bob_average X M h p Y)

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open Quantum

def act (s : Dim) (T : Sq i → Sq o) (X : Sq (tensorDim i s)) : Sq (tensorDim o s) :=
  fun a b => T (fun l r => X (joinWire (l,(splitWire a).2)) (joinWire (r,(splitWire b).2)))
     (splitWire a).1 (splitWire b).1

def wide (s : Dim) (M : Matrix (Wire d) (Wire i) ℂ) :
    Matrix (Wire (tensorDim d s)) (Wire (tensorDim i s)) ℂ :=
  (amp (Wire s) M).submatrix (splitWireEquiv d s) (splitWireEquiv i s)

theorem wide_sum (s : Dim) (M : Fin k → Matrix (Wire d) (Wire i) ℂ)
    (T : Fin k → Sq d → Sq o) :
    act s (i:=i) (o:=o) (fun X => ∑ j, T j (M j * X * (M j)ᴴ)) =
      fun X => ∑ j, act s (T j) (wide s (M j) * X * (wide s (M j))ᴴ) := by
  funext X
  ext a b
  let u := splitWireEquiv i s
  let v := splitWireEquiv d s
  let w := splitWireEquiv o s
  let Z := X.submatrix u.symm u.symm
  have hX : X = Z.submatrix u u := by ext x y; simp [Z]
  simp only [act,Matrix.sum_apply]
  apply sum_congr rfl
  intro j _
  have he : wide s (M j) * X * (wide s (M j))ᴴ =
      (lifted (M j) Z).submatrix v v := by
    rw [hX]
    simp only [wide,u,v,conjTranspose_submatrix,submatrix_mul_equiv,lifted]
  rw [he]
  let l := (w a).2
  let r := (w b).2
  have hh : spectatorBlock (lifted (M j) Z) l r = M j * spectatorBlock Z l r * (M j)ᴴ := by
    rw [lifted,amp_star,spectatorBlock_mul_amp,spectatorBlock_amp_mul]
  refine congrArg (fun P : Sq d => T j P (w a).1 (w b).1) ?_
  refine hh.symm.trans ?_
  ext x y
  change _ = (lifted (M j) Z) (v (v.symm (x,l))) (v (v.symm (y,r)))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

def localAmp {a c : ℕ} (q : ℕ) (M : Matrix (Fin c) (Fin a) ℂ) :
    Matrix (Fin (c*q)) (Fin (a*q)) ℂ :=
  (amp (Fin q) M).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem localAmp_complete {a c : ℕ} {L : Type} [Fintype L] (q : ℕ) (M : L → Matrix (Fin c) (Fin a) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) :
    ∑ j, (localAmp q (M j))ᴴ * localAmp q (M j) = 1 := by
  have he := amp_complete (S:=Fin q) M h
  simp only [localAmp,conjTranspose_submatrix,submatrix_mul_equiv]
  rw [← submatrix_one_equiv (α:=ℂ)
    (finProdFinEquiv.symm : Fin (a*q) ≃ Fin a × Fin q),← he]
  ext i j
  simp only [Matrix.sum_apply,submatrix_apply]


theorem identity_split {a b : ℕ} (x y : Fin (a*b)) :
    (1 : Matrix (Fin (a*b)) (Fin (a*b)) ℂ) x y =
      (1 : Matrix (Fin a) (Fin a) ℂ) (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
      (1 : Matrix (Fin b) (Fin b) ℂ) (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 := by
  let e := (finProdFinEquiv.symm : Fin (a*b) ≃ Fin a × Fin b)
  have h := submatrix_one_equiv (α:=ℂ) e
  rw [← one_kronecker_one] at h
  exact (congrArg (fun M => M x y) h).symm

theorem identity_pair {s : Dim} (x y : Wire s) :
    (1 : Sq s) x y =
      (1 : Matrix (Fin s.1) (Fin s.1) ℂ) x.1 y.1 *
      (1 : Matrix (Fin s.2) (Fin s.2) ℂ) x.2 y.2 := by
  exact congrArg (fun T : Sq s => T x y) (one_kronecker_one (α:=ℂ)).symm

theorem wide_left {a b c : ℕ} (s : Dim) (M : Matrix (Fin c) (Fin a) ℂ) :
    wide (i:=(a,b)) (d:=(c,b)) s (amp (Fin b) M) =
      amp (Fin (b*s.2)) (localAmp s.1 M) := by
  ext ⟨u,v⟩ ⟨x,y⟩
  let e := (finProdFinEquiv.symm : Fin (b*s.2) ≃ Fin b × Fin s.2)
  change (M _ _ * (1 : Matrix (Fin b) (Fin b) ℂ) (e v).1 (e y).1) *
    (1 : Sq s) _ _ = (M _ _ * (1 : Matrix (Fin s.1) (Fin s.1) ℂ) _ _) *
      (1 : Matrix (Fin (b*s.2)) (Fin (b*s.2)) ℂ) v y
  rw [identity_pair]
  have h := identity_split (a:=b) (b:=s.2) v y
  exact (mul_mul_mul_comm _ _ _ _).trans (congrArg (fun z : ℂ => _ * z) h.symm)

theorem wide_right {a b c : ℕ} (s : Dim) (M : Matrix (Fin c) (Fin b) ℂ) :
    wide (i:=(a,b)) (d:=(a,c)) s ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M) =
      (1 : Matrix (Fin (a*s.1)) (Fin (a*s.1)) ℂ) ⊗ₖ localAmp s.2 M := by
  ext ⟨u,v⟩ ⟨x,y⟩
  let e := (finProdFinEquiv.symm : Fin (a*s.1) ≃ Fin a × Fin s.1)
  change ((1 : Matrix (Fin a) (Fin a) ℂ) (e u).1 (e x).1 * M _ _) *
    (1 : Sq s) _ _ = (1 : Matrix (Fin (a*s.1)) (Fin (a*s.1)) ℂ) u x *
      (M _ _ * (1 : Matrix (Fin s.2) (Fin s.2) ℂ) _ _)
  rw [identity_pair]
  have h := identity_split (a:=a) (b:=s.1) u x
  exact (mul_mul_mul_comm _ _ _ _).trans (congrArg (fun z : ℂ => z * _) h.symm)

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open Quantum

def spectatorEquiv (s : Dim) (e : Wire o ≃ Wire i) :
    Wire (tensorDim o s) ≃ Wire (tensorDim i s) :=
  (splitWireEquiv o s).trans ((e.prodCongr (Equiv.refl _)).trans (splitWireEquiv i s).symm)

theorem localSpectator (s : Dim) (e : Wire o ≃ Wire i) (h : LocalPermutation e) :
    LocalPermutation (spectatorEquiv s e) := by
  constructor
  · intro a b c
    exact congrArg (fun x => finProdFinEquiv (x,(finProdFinEquiv.symm a).2))
      (h.1 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm c).1)
  · intro a b c
    exact congrArg (fun x => finProdFinEquiv (x,(finProdFinEquiv.symm b).2))
      (h.2 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm c).1)

theorem tree_with_spectators (s : Dim) {T : Sq i → Sq o} (h : LocalTree i o T) :
    LocalTree (tensorDim i s) (tensorDim o s) (act s T) := by
  induction h with
  | relabel e he => exact .relabel _ (localSpectator s e he)
  | @alice a b c k o M h T ht ih =>
    rw [wide_sum (i:=(a,b)) (d:=(c,b)) s (fun j => amp (Fin b) (M j)) T]
    have he (j : Fin k) := wide_left (b:=b) s (M j)
    simp only [he]
    exact .alice (fun j => localAmp s.1 (M j)) (localAmp_complete _ _ h) _ ih
  | @bob a b c k o M h T ht ih =>
    rw [wide_sum (i:=(a,b)) (d:=(a,c)) s
      (fun j => (1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) T]
    have he (j : Fin k) := wide_right (a:=a) s (M j)
    simp only [he]
    exact .bob (fun j => localAmp s.2 (M j)) (localAmp_complete _ _ h) _ ih

theorem LOCC_extend (s : Dim) {K : Channel i o} (h : LOCC K) : LOCC (K.extend s) := by
  obtain ⟨T,ht,he⟩ := h
  refine ⟨fun n => act s (T n),fun n => tree_with_spectators s (ht n),?_⟩
  intro X a b
  let u := splitWireEquiv o s
  exact he (fun l r => X (joinWire (l,(u a).2)) (joinWire (r,(u b).2))) (u a).1 (u b).1

def LowerSemi (E : EntanglementFunctional) :=
  ∀ {d} (Y : Density d) (δ : ℝ), 0 < δ →
    ∃ η : ℝ, 0 < η ∧ ∀ X : Density d, traceDistance X.mat Y.mat ≤ η →
      E ⟨_,Y⟩ - δ ≤ E ⟨_,X⟩

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem local_mono (hl : LowerSemi squashedEntanglement)
    (K : Channel i o) (h : LOCC K) (X : Density i) :
    squashedEntanglement ⟨_,K.mapDensity X⟩ ≤ squashedEntanglement ⟨_,X⟩ := by
  obtain ⟨T,ht,he⟩ := h
  choose Y hy hv using fun n => local_tree (ht n) X
  let Z := K.mapDensity X
  have hc : Tendsto (fun n => (Y n).mat) atTop (𝓝 Z.mat) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    simp_rw [← hy]
    exact he _ _ _
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨η,hη,hr⟩ := hl Z δ hδ
  have hz : Tendsto (fun n => ((Fintype.card (Wire o) : ℝ)^2 / 2) * ‖(Y n).mat - Z.mat‖)
      atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (hc.sub (tendsto_const_nhds (x:=Z.mat))).norm.const_mul ((Fintype.card (Wire o) : ℝ)^2 / 2)
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds hη)).exists
  exact sub_le_iff_le_add.mp ((hr _ ((traceDistance_le_entrywise _ _).trans (le_of_lt hn))).trans
    (hv n))

theorem complete_mono (hl : LowerSemi squashedEntanglement) (K : Channel i o) (h : LOCC K) :
    GainBound squashedEntanglement K 0 :=
  fun s X => sub_nonpos.mpr (local_mono hl (K.extend s) (LOCC_extend s h) X)

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open Quantum
variable {L N : Type} [Fintype L] [Fintype N] [DecidableEq L] [DecidableEq N]

theorem product_average {a b : ℕ} (X : Density (a,b)) (U : L → Matrix (Fin a) (Fin a) ℂ)
    (V : N → Matrix (Fin b) (Fin b) ℂ)
    (hu : ∑ j, (U j)ᴴ * U j = 1) (hv : ∑ j, (V j)ᴴ * V j = 1)
    (p : L × N → ℝ) (Y : L × N → Density (a,b))
    (hy : ∀ j k, (U j ⊗ₖ V k) * X.mat * (U j ⊗ₖ V k)ᴴ = (p (j,k) : ℂ) • (Y (j,k)).mat) :
    ∑ j, p j * squashedEntanglement ⟨_,Y j⟩ ≤ squashedEntanglement ⟨_,X⟩ := by
  let P := fun j => amp (Fin b) (U j)
  let Q := fun k => (1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ V k
  choose Z hz using fun j => normalize_gram (gram_conj (P j) X.positive) X
  let q := fun j => (trace (P j * X.mat * (P j)ᴴ)).re
  have hq (j) : 0 ≤ q j := gram_trace_re_nonnegative (gram_conj (P j) X.positive)
  have he (j k) : (q j : ℂ) • (Q k * (Z j).mat * (Q k)ᴴ) = (p (j,k) : ℂ) • (Y (j,k)).mat := by
    have hm : Q k * P j = U j ⊗ₖ V k := by
      simp only [Q,P,amp,← mul_kronecker_mul,one_mul,mul_one]
    rw [← Matrix.smul_mul,← Matrix.mul_smul,← hy,← hm,conjTranspose_mul]
    change Q k * ((trace (P j * X.mat * (P j)ᴴ)).re • (Z j).mat) * (Q k)ᴴ = _
    rw [← Complex.coe_smul,← hz]
    simp only [Matrix.mul_assoc]
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (alice_average X U hu q Z hz)
  apply sum_le_sum
  intro j _
  by_cases hj : q j = 0
  · have hp (k) : p (j,k) = 0 := by
      have hh := congrArg Matrix.trace (he j k)
      rw [hj,Complex.ofReal_zero,zero_smul,trace_zero,trace_smul,Density.normed,smul_eq_mul,
        mul_one] at hh
      exact Complex.ofReal_eq_zero.mp hh.symm
    simp [hj,hp]
  have hb (k) : Q k * (Z j).mat * (Q k)ᴴ =
      ((p (j,k) / q j : ℝ) : ℂ) • (Y (j,k)).mat := by
    rw [Complex.ofReal_div,div_eq_inv_mul, mul_smul,← he,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hj)]
  have hh := mul_le_mul_of_nonneg_left (bob_average (Z j) V hv (fun k => p (j,k) / q j)
    (fun k => Y (j,k)) hb) (hq j)
  rw [mul_sum] at hh
  simpa only [← mul_assoc,mul_div_cancel₀ _ hj] using hh

theorem branch_wide (X : Density (tensorDim i s)) (A : Sq i) :
    branchMatrix A X = wide s A * X.mat * (wide s A)ᴴ := by
  let e := splitWireEquiv i s
  let U := amp (Wire s) A
  let Z := X.mat.submatrix e.symm e.symm
  have he : branchMatrix A X = (U * Z * Uᴴ).submatrix e e := by
    ext x y
    have hh := spectatorBlock_mul_amp (U * Z) Aᴴ (e x).2 (e y).2
    rw [← amp_star,spectatorBlock_amp_mul] at hh
    exact congrArg (fun V : Sq i => V (e x).1 (e y).1) hh.symm
  have hx : X.mat = Z.submatrix e e := by ext x y; simp [Z]
  rw [he,hx]
  simp only [wide,e,U,conjTranspose_submatrix,submatrix_mul_equiv]

theorem wide_product {a b : ℕ} (s : Dim) (U : Matrix (Fin a) (Fin a) ℂ)
    (V : Matrix (Fin b) (Fin b) ℂ) :
    wide (i:=(a,b)) (d:=(a,b)) s (U ⊗ₖ V) = localAmp s.1 U ⊗ₖ localAmp s.2 V := by
  ext ⟨x,y⟩ ⟨u,v⟩
  change (U _ _ * V _ _) * (1 : Sq s) _ _ =
    (U _ _ * (1 : Matrix (Fin s.1) (Fin s.1) ℂ) _ _) *
    (V _ _ * (1 : Matrix (Fin s.2) (Fin s.2) ℂ) _ _)
  rw [identity_pair]
  exact mul_mul_mul_comm _ _ _ _

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open Quantum

def letter (a : ℕ) (j : Fin n) : Fin (a^n) ≃ Fin a × ({l : Fin n // l ≠ j} → Fin a) :=
  (wordEquiv a n).trans (Equiv.funSplitAt j (Fin a))

def readLetter {a : ℕ} (j : Fin n) (u : Fin a) (b : TomographyOutcome (Fin a)) :
    Matrix (Fin (a^n)) (Fin (a^n)) ℂ := fun x y =>
  if x = (letter a j).symm (u,(letter a j y).2)
  then star (localTomography b (letter a j y).1 ()) else 0

theorem read_complete {a : ℕ} (j : Fin n) (u : Fin a) :
    ∑ b, (readLetter j u b)ᴴ * readLetter j u b = 1 := by
  let : Nonempty (Fin a) := ⟨u⟩
  let e := letter a j
  ext x y
  have hs (b : TomographyOutcome (Fin a)) :
      ((readLetter j u b)ᴴ * readLetter j u b) x y =
        if (e x).2 = (e y).2
        then (localTomography b * (localTomography b)ᴴ) (e x).1 (e y).1 else 0 := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,readLetter,apply_ite star,star_zero,
      star_star,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,Equiv.apply_eq_iff_eq,
      Prod.mk.injEq,true_and,mul_ite,mul_zero,Fintype.sum_unique]
    simp [e,eq_comm]
  rw [Matrix.sum_apply]
  simp_rw [hs]
  by_cases h : (e x).2 = (e y).2
  · simp only [h,ite_true,← Matrix.sum_apply,localTomography_complete,Matrix.one_apply]
    have ht : (e x).1 = (e y).1 ↔ x = y :=
      ⟨fun p => e.injective (Prod.ext p h),fun p => by rw [p]⟩
    simp [ht]
  · have ht : x ≠ y := fun p => h (by rw [p])
    simp [h,ht]

theorem site_product (j : Fin n) (u : Wire d) (b : PairOutcome d) :
    measureSite j u b = readLetter j u.1 b.1 ⊗ₖ readLetter j u.2 b.2 := by
  ext x y
  have he : (siteEquiv d j).symm (u,(siteEquiv d j y).2) =
      ((letter d.1 j).symm (u.1,(letter d.1 j y.1).2),
       (letter d.2 j).symm (u.2,(letter d.2 j y.2).2)) := by
    apply Prod.ext
    · apply (wordEquiv d.1 n).injective
      funext l
      simp [siteEquiv,wordWire,letter,Equiv.funSplitAt_symm_apply]
      split <;> rfl
    · apply (wordEquiv d.2 n).injective
      funext l
      simp [siteEquiv,wordWire,letter,Equiv.funSplitAt_symm_apply]
      split <;> rfl
  change _ = readLetter j u.1 b.1 x.1 y.1 * readLetter j u.2 b.2 x.2 y.2
  have hx : x = (siteEquiv d j).symm (u,(siteEquiv d j y).2) ↔
      x.1 = (letter d.1 j).symm (u.1,(letter d.1 j y.1).2) ∧
      x.2 = (letter d.2 j).symm (u.2,(letter d.2 j y.2).2) := by
    rw [he]
    exact Prod.ext_iff
  simp only [measureSite,readLetter,hx]
  split_ifs <;> try simp only [zero_mul,mul_zero]
  · exact (StarMul.star_mul (localTomography b.1 (letter d.1 j y.1).1 ())
      (localTomography b.2 (letter d.2 j y.2).1 ())).trans (mul_comm _ _)
  all_goals tauto

theorem site_monotone : SiteMonotone squashedEntanglement := by
  intro d s n X j u p Y h
  let U := fun b => localAmp s.1 (readLetter j u.1 b)
  let V := fun b => localAmp s.2 (readLetter j u.2 b)
  have hh (b : PairOutcome d) : wide (i:=powerDim d n) (d:=powerDim d n) s
      (measureSite j u b) = U b.1 ⊗ₖ V b.2 := by
    rw [site_product]
    exact wide_product s _ _
  refine product_average (a:=d.1^n*s.1) (b:=d.2^n*s.2) X U V
    (localAmp_complete _ _ (read_complete j u.1)) (localAmp_complete _ _ (read_complete j u.2))
    p Y ?_
  intro a b
  have hv := h (a,b)
  rw [branch_wide,hh] at hv
  exact hv

theorem measure (hl : LowerSemi squashedEntanglement) :
    AdditiveMeasure squashedEntanglement where
  nonneg := Entropy.squashed_nonneg
  zero := squashed_zero
  localMono := local_mono hl
  completeMono := complete_mono hl
  convex := squashed_convex
  additive := squashed_power
  lsc := hl
  subadditive := squashed_subadditive
  strong := squashed_strong_pairs
  oneSite := site_monotone

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open scoped ComplexOrder
variable [DecidableEq A] [DecidableEq B]

theorem H_unit (X : DensityOn Unit) : H X = 0 := by
  have h : X.mat = diagonal (fun _ : Unit => ((1:ℝ):ℂ)) := by
    ext i j
    cases i
    cases j
    have h := X.normed
    simpa [trace,Matrix.diag] using h
  rw [H,h,vonNeumann_diagonal]
  simp [entropyTerm]

theorem H_sub (X : DensityOn (A × B)) : H X ≤ H X.discardRight + H X.discardLeft := by
  let T := X.reindex (Equiv.prodUnique (A × B) Unit)
  have hl : H (left T) = H X.discardRight :=
    H_congr _ _ (Equiv.prodUnique A Unit) (fun _ _ => rfl)
  have hr : H (right T) = H X.discardLeft :=
    H_congr _ _ (Equiv.prodUnique B Unit) (fun _ _ => rfl)
  have hx : H T = H X := vonNeumann_reindex _ _
  have hi := info_nonneg T
  rw [info,hl,hr,H_unit,hx] at hi
  linarith

theorem H_gram (M : Matrix A B ℂ) :
    vonNeumann (M * Mᴴ) = vonNeumann (Mᴴ * M) := by
  have hh (k : ℕ) {I : Type} [Fintype I] [DecidableEq I] (Y : Matrix I I ℂ) :
      (((Polynomial.X ^ k * Y.charpoly).roots).map (fun z : ℂ => entropyTerm z.re)).sum =
      vonNeumann Y := by
    rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic Y).ne_zero),Polynomial.roots_X_pow]
    simp [vonNeumann,entropyTerm]
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul]; simp [ih]
  rw [← hh (Fintype.card B),Matrix.charpoly_mul_comm',hh]

theorem H_triangle (X : DensityOn (A × B)) :
    H X.discardRight ≤ H X + H X.discardLeft := by
  obtain ⟨r,V,hv⟩ := X.positive
  let W : Matrix A (B × Fin r) ℂ := fun i j => V (i,j.1) j.2
  have hw : W * Wᴴ = X.discardRight.mat := by
    ext a b
    change _ = ∑ j, X.mat (a,j) (b,j)
    rw [hv]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
    rfl
  let e := (Fintype.equivFin A).symm
  have hp : Quantum.GramPositive (Wᴴ * W) := by
    refine ⟨_,Wᴴ.submatrix id e,?_⟩
    rw [conjTranspose_submatrix,conjTranspose_conjTranspose,submatrix_mul_equiv]
    rfl
  let Y : DensityOn (B × Fin r) :=
    ⟨_,hp,by rw [trace_mul_comm,hw,X.discardRight.normed]⟩
  have hl : Y.discardRight.mat = X.discardLeft.matᵀ := by
    ext a b
    change ∑ j, (Wᴴ * W) (a,j) (b,j) = ∑ i, X.mat (i,b) (i,a)
    rw [hv]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have hr : Y.discardLeft.mat = Vᴴ * V := by
    ext a b
    change ∑ j, (Wᴴ * W) (j,a) (j,b) = _
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
    exact sum_comm
  have ht : H Y.discardRight = H X.discardLeft := by
    rw [H,hl,vonNeumann,charpoly_transpose]
    rfl
  have hu : H Y.discardLeft = H X := by rw [H,hr,← H_gram,H,hv]
  have hz : H X.discardRight = H Y := by rw [H,← hw,H_gram]; rfl
  rw [hz,← hu,← ht,add_comm]
  exact H_sub Y

def cap (A : Type) [Fintype A] : ℝ := (Fintype.card A : ℝ) / Real.log 2

omit [DecidableEq A] in
theorem cap_nonneg (A : Type) [Fintype A] : 0 ≤ cap A :=
  div_nonneg (Nat.cast_nonneg _) log_two_pos.le

theorem H_bound (X : DensityOn A) : H X ≤ cap A := by
  obtain ⟨U,v,hU,hv,_,he⟩ := density_spectral X
  rw [H,he,vonNeumann_conj _ _ hU,vonNeumann_diagonal,cap]
  have hb (j : A) : entropyTerm (v j) ≤ 1 / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ log_two_pos.le
    rcases (hv j).eq_or_lt with h|h
    · simp [← h]
    · have hx := log_tangent h zero_lt_one
      rw [Real.log_one] at hx
      linarith
  exact (sum_le_sum fun j _ => hb j).trans_eq (by simp [div_eq_mul_inv])

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


variable [DecidableEq A] [DecidableEq B] [DecidableEq E]

theorem H_triangle_left (X : DensityOn (A × B)) :
    H X.discardLeft ≤ H X + H X.discardRight := by
  let Y := X.reindex (Equiv.prodComm B A)
  have ht : H Y = H X := vonNeumann_reindex _ _
  have hs := H_triangle Y
  rw [ht] at hs
  exact hs

def ceilingH (A B : Type) [Fintype A] [Fintype B] := cap A + cap B + cap (A × B)

theorem info_cap (X : Triple A B E) : info X ≤ ceilingH A B := by
  have hl : H (left X).discardLeft = H X.discardLeft := by
    refine H_congr _ _ (Equiv.refl _) ?_
    intro i j
    change ∑ a, ∑ b, X.mat ((a,b),i) ((a,b),j) = ∑ x : A × B, X.mat (x,i) (x,j)
    rw [Fintype.sum_prod_type]
  have hr : H (right X).discardLeft = H X.discardLeft := by
    refine H_congr _ _ (Equiv.refl _) ?_
    intro i j
    change ∑ b, ∑ a, X.mat ((a,b),i) ((a,b),j) = ∑ x : A × B, X.mat (x,i) (x,j)
    rw [Fintype.sum_prod_type,sum_comm]
  have h₁ := H_sub (left X)
  have h₂ := H_sub (right X)
  rw [hl] at h₁
  rw [hr] at h₂
  unfold info ceilingH
  linarith only [h₁,h₂,H_triangle_left X,H_bound X.discardRight,
    H_bound (left X).discardRight,H_bound (right X).discardRight]

variable {L : Type} [Fintype L] [DecidableEq L]

def flagState (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : L → DensityOn A) : DensityOn (L × A) :=
  (markedState (R:= fun _ => A) w hw hs X).reindex (Equiv.sigmaEquivProd L A).symm

omit [DecidableEq A] in
theorem flag_left (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : L → DensityOn A) :
    (flagState w hw hs X).discardLeft.mat = ∑ j, (w j : ℂ) • (X j).mat := by
  ext a b
  change ∑ j, blockDiagonal' (m':= fun _ : L => A) (n':= fun _ : L => A)
    (fun l => (w l : ℂ) • (X l).mat) ⟨j,a⟩ ⟨j,b⟩ = _
  simp only [blockDiagonal'_apply_eq,Matrix.sum_apply]

omit [DecidableEq A] in
theorem flag_right (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : L → DensityOn A) :
    (flagState w hw hs X).discardRight.mat = diagonal (fun j => (w j : ℂ)) := by
  ext i j
  change ∑ a, blockDiagonal' (m':= fun _ : L => A) (n':= fun _ : L => A)
    (fun l => (w l : ℂ) • (X l).mat) ⟨i,a⟩ ⟨j,a⟩ = _
  by_cases h : i = j
  · subst j
    simp only [blockDiagonal'_apply_eq,Matrix.smul_apply,smul_eq_mul,← mul_sum,diagonal_apply_eq]
    change _ * trace (X i).mat = _
    rw [DensityOn.normed,mul_one]
  · simp only [blockDiagonal'_apply_ne _ _ _ h,sum_const_zero,diagonal_apply_ne _ h]

theorem H_mixture (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : L → DensityOn A) (Y : DensityOn A) (hy : Y.mat = ∑ j, (w j : ℂ) • (X j).mat) :
    (∑ j, w j * H (X j)) ≤ H Y ∧
    H Y ≤ (∑ j, w j * H (X j)) + 2 * ∑ j, entropyTerm (w j) := by
  let Z := flagState w hw hs X
  have hz : H Z = (∑ j, entropyTerm (w j)) + ∑ j, w j * H (X j) := by
    have he : H Z = vonNeumann (marked (R:=fun _ => A) w X) :=
      vonNeumann_reindex (Equiv.sigmaEquivProd L A).symm (marked (R:=fun _ => A) w X)
    rw [he,marked_entropy (R:=fun _ => A) w X,sum_add_distrib]
  have hl : H Z.discardLeft = H Y :=
    congrArg vonNeumann ((flag_left w hw hs X).trans hy.symm)
  have hr : H Z.discardRight = ∑ j, entropyTerm (w j) :=
    (congrArg vonNeumann (flag_right w hw hs X)).trans (vonNeumann_diagonal w)
  have h₁ := H_sub Z
  have h₂ := H_triangle_left Z
  rw [hz,hl,hr] at h₁ h₂
  constructor <;> linarith

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


variable [DecidableEq A] [DecidableEq B] [DecidableEq E]

theorem info_mixture {L : Type} [Fintype L] [DecidableEq L]
    (w : L → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : L → Triple A B E) (Y : Triple A B E) (hy : Y.mat = ∑ j, (w j : ℂ) • (X j).mat) :
    (∑ j, w j * info (X j)) - 4 * ∑ j, entropyTerm (w j) ≤ info Y ∧
    info Y ≤ (∑ j, w j * info (X j)) + 4 * ∑ j, entropyTerm (w j) := by
  have hl := H_mixture w hw hs (fun j => left (X j)) (left Y) (by
    ext ⟨a,u⟩ ⟨b,v⟩
    change ∑ c, Y.mat ((a,c),u) ((b,c),v) = _
    rw [hy]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm)
  have hr := H_mixture w hw hs (fun j => right (X j)) (right Y) (by
    ext ⟨a,u⟩ ⟨b,v⟩
    change ∑ c, Y.mat ((c,a),u) ((c,b),v) = _
    rw [hy]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm)
  have he := H_mixture w hw hs (fun j => (X j).discardLeft) Y.discardLeft (by
    ext u v
    simp only [DensityOn.discardLeft,traceOutLeft,hy,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
    exact sum_comm)
  have hf := H_mixture w hw hs X Y hy
  simp only [info,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  constructor <;> linarith only [hl.1,hr.1,he.1,hf.1,hl.2,hr.2,he.2,hf.2]

theorem info_binary (X Y Z : Triple A B E) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (hz : Z.mat = (p : ℂ) • X.mat + (q : ℂ) • Y.mat) :
    p * info X - 4 * (entropyTerm p + entropyTerm q) ≤ info Z ∧
    info Z ≤ p * info X + q * ceilingH A B + 4 * (entropyTerm p + entropyTerm q) := by
  let w : Fin 2 → ℝ := ![p,q]
  let V : Fin 2 → Triple A B E := ![X,Y]
  have hw (j : Fin 2) : 0 ≤ w j := by fin_cases j; exact hp; exact hq
  have hh := info_mixture w hw (by rw [Fin.sum_univ_two]; exact hs) V Z
    (by rw [Fin.sum_univ_two]; exact hz)
  simp only [Fin.sum_univ_two] at hh
  change p * info X + q * info Y - 4 * (entropyTerm p + entropyTerm q) ≤ info Z ∧
    info Z ≤ p * info X + q * info Y + 4 * (entropyTerm p + entropyTerm q) at hh
  constructor <;> linarith only [hh.1,hh.2,mul_nonneg hq (info_nonneg Y),
    mul_le_mul_of_nonneg_left (info_cap Y) hq]

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open scoped ComplexOrder

theorem real_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ (x:ℂ) := Complex.nonneg_iff.mpr ⟨h,rfl⟩

theorem gram_of_psd {M : Matrix A A ℂ} (h : M.PosSemidef) : Quantum.GramPositive M := by
  classical
  let U := (h.isHermitian.eigenvectorUnitary : Matrix A A ℂ)
  let v := h.isHermitian.eigenvalues
  let D := diagonal (fun a => (Real.sqrt (v a) : ℂ))
  have hd : D * Dᴴ = diagonal (fun a => (v a : ℂ)) := by
    rw [show Dᴴ = D by simp [D],Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (h.eigenvalues_nonneg a)]
  let e := (Fintype.equivFin A).symm
  refine ⟨_,(U * D).submatrix id e,?_⟩
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id,conjTranspose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc U D Dᴴ,hd]
  exact h.isHermitian.spectral_theorem

def spectral (U : Sq d) (v : Wire d → ℝ) : Sq d :=
  U * diagonal (fun a => (v a : ℂ)) * Uᴴ

theorem spectral_pos (U : Sq d) (v : Wire d → ℝ) (h : ∀ a, 0 ≤ v a) :
    (spectral U v).PosSemidef :=
  (Matrix.PosSemidef.diagonal (fun a => real_nonneg (h a))).mul_mul_conjTranspose_same U

theorem spectral_const {U : Sq d} (hu : IsUnitary U) (t : ℝ) :
    spectral U (fun _ => t) = (t : ℂ) • (1 : Sq d) := by
  have he : diagonal (fun _ : Wire d => (t:ℂ)) = (t : ℂ) • (1 : Sq d) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [spectral,he,Matrix.mul_smul,mul_one,Matrix.smul_mul,hu.2]

theorem spectral_scale (U : Sq d) (x : Wire d → ℝ) (t : ℝ) :
    (t : ℂ) • spectral U x = spectral U (fun a => t*x a) := by
  unfold spectral
  rw [← Matrix.smul_mul,← Matrix.mul_smul]
  congr 2
  ext a b
  by_cases h : a = b <;> simp [h]

theorem spectral_diff (U : Sq d) (x y : Wire d → ℝ) :
    spectral U x - spectral U y = spectral U (fun a => x a - y a) := by
  unfold spectral
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  congr 2
  ext a b
  by_cases h : a = b <;> simp [h]

theorem spectral_mul {U : Sq d} (hu : IsUnitary U) (x y : Wire d → ℝ) :
    spectral U x * spectral U y = spectral U (fun a => x a * y a) := by
  unfold spectral
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hu.1,mul_one,
    Matrix.mul_assoc U,Matrix.diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem support_projection (Y : Density d) :
    ∃ (P : Sq d) (m : ℝ), 0 < m ∧ Pᴴ = P ∧ P * P = P ∧ P * Y.mat = Y.mat ∧
    (Y.mat - (m:ℂ) • P).PosSemidef := by
  let A := spectrum Y
  let w := fun i => if A.val i = 0 then 0 else (1:ℝ)
  let f := fun i => if A.val i = 0 then 1 else A.val i
  have hp (i) : 0 < f i := by
    unfold f
    split_ifs with h
    · exact zero_lt_one
    exact lt_of_le_of_ne (A.pos i) (Ne.symm h)
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image univ f
    ⟨((occupied Y).1.some,(occupied Y).2.some),mem_univ _⟩
  have he : Y.mat = spectral A.vec A.val := (spectrum_op Y).symm
  refine ⟨spectral A.vec w,f a,hp a,?_,?_,?_,?_⟩
  · have hw : star (fun a => (w a : ℂ)) = (fun a => (w a : ℂ)) := by ext; simp
    simp [spectral,Matrix.mul_assoc,hw]
  · rw [spectral_mul A.orth]
    congr 1
    funext i
    unfold w
    split <;> simp
  · rw [he,spectral_mul A.orth]
    congr 1
    funext i
    by_cases h : A.val i = 0 <;> simp [w,h]
  · rw [he,spectral_scale,spectral_diff]
    apply spectral_pos
    intro i
    by_cases h : A.val i = 0
    · simp [w,h]
    simpa [w,h,sub_nonneg] using (show f a ≤ A.val i by simpa [f,h] using ha i (mem_univ i))

theorem density_order (X Y : Density d) {t : ℝ} (h : traceDistance X.mat Y.mat ≤ t/2) :
    ((t:ℂ) • (1 : Sq d) - (X.mat - Y.mat)).PosSemidef := by
  obtain ⟨U,v,hu,_,he⟩ := density_diff_spectral X Y
  rw [traceDistance_eq_spectrum hu he] at h
  change X.mat - Y.mat = spectral U v at he
  rw [he,← spectral_const hu,spectral_diff]
  apply spectral_pos
  intro i
  apply sub_nonneg.mpr
  exact (le_abs_self _).trans ((single_le_sum (f := fun a => |v a|)
    (fun a _ => abs_nonneg _) (mem_univ i)).trans (by linarith))

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open scoped ComplexOrder
open Quantum

theorem proj_gram {P : Matrix A A ℂ} (h : Pᴴ = P) (hi : P * P = P) :
    GramPositive P := by
  have h' := Matrix.posSemidef_self_mul_conjTranspose P
  rw [h,hi] at h'
  exact gram_of_psd h'

theorem proj_neg [DecidableEq A] {P : Matrix A A ℂ} (h : Pᴴ = P) (hi : P * P = P) :
    (1-P)ᴴ = 1-P ∧ (1-P) * (1-P) = 1-P := by
  simp [h,Matrix.sub_mul,Matrix.mul_sub,hi]

omit [Fintype A] in
theorem psd_scale {X : Matrix A A ℂ} {r : ℝ} (h : X.PosSemidef) (hr : 0 ≤ r) :
    ((r:ℂ) • X).PosSemidef := h.smul (real_nonneg hr)

theorem proj_compress (X Y : Density d) (P : Sq d) (m t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hm' : 0 ≤ m)
    (hp : Pᴴ = P) (hi : P * P = P) (hy : P * Y.mat = Y.mat)
    (hm : (Y.mat - (m:ℂ) • P).PosSemidef)
    (hc : traceDistance X.mat Y.mat ≤ t*m/2) :
    (Y.mat - ((1-t:ℝ):ℂ) • (P * X.mat * P)).PosSemidef := by
  have hz := (density_order X Y hc).mul_mul_conjTranspose_same P
  have hy' : Y.mat * P = Y.mat := by
    simpa only [conjTranspose_mul,hp,(gram_hermitian Y.positive).eq] using
      congrArg Matrix.conjTranspose hy
  rw [hp,Matrix.mul_sub,Matrix.mul_smul,mul_one,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.smul_mul,hi,hy,Matrix.sub_mul,hy'] at hz
  have hu := (psd_scale hm ht).add ((psd_scale hz (sub_nonneg.mpr ht')).add
    (psd_scale (gram_posSemidef (proj_gram hp hi)) (mul_nonneg (sq_nonneg t) hm')))
  convert hu using 1
  ext a b
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.add_apply,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem proj_loss (X Y : Density d) (P : Sq d) (hp : Pᴴ = P) (hi : P * P = P)
    (hy : P * Y.mat = Y.mat) :
    (trace ((1-P)*X.mat)).re ≤ traceDistance X.mat Y.mat := by
  have hn := proj_neg hp hi
  have he : Effect (1-P) :=
    ⟨proj_gram hn.1 hn.2,by rw [sub_sub_cancel]; exact proj_gram hp hi⟩
  rw [traceDistance_eq_effectDistance]
  have h := le_csSup (effectDistance_bound X Y)
    (show |(trace ((1-P)*X.mat)).re - (trace ((1-P)*Y.mat)).re| ∈
      {v : ℝ | ∃ F : Sq d, Effect F ∧ v = |(trace (F*X.mat)).re - (trace (F*Y.mat)).re|}
      from ⟨_,he,rfl⟩)
  rw [Matrix.sub_mul _ P Y.mat,one_mul,hy,sub_self,trace_zero,Complex.zero_re,sub_zero] at h
  exact (le_abs_self _).trans h

omit [Fintype A] [Fintype B] in
theorem gram_tensor {X : Matrix A A ℂ} {Y : Matrix B B ℂ}
    (hx : GramPositive X) (hy : GramPositive Y) : GramPositive (X ⊗ₖ Y) := by
  obtain ⟨r,U,rfl⟩ := hx
  obtain ⟨s,V,rfl⟩ := hy
  let e : Fin (r*s) ≃ Fin r × Fin s := finProdFinEquiv.symm
  refine ⟨r*s,(U ⊗ₖ V).submatrix id e,?_⟩
  rw [conjTranspose_submatrix,Matrix.submatrix_mul_equiv,conjTranspose_kronecker,
    ← mul_kronecker_mul]
  rfl

theorem trace_real {M : Matrix A A ℂ} (h : M.PosSemidef) :
    ((trace M).re : ℂ) = trace M :=
  Complex.ext rfl (Complex.nonneg_iff.mp h.trace_nonneg).2

theorem trace_pieces [DecidableEq A] (X : DensityOn A) (P : Matrix A A ℂ)
    (hp : Pᴴ = P) (hi : P * P = P) :
    ∃ q : ℝ, 0 ≤ q ∧ trace ((1-P) * X.mat) = (q:ℂ) ∧ trace (P * X.mat) = ((1-q:ℝ):ℂ) := by
  have hn := proj_neg hp hi
  have hb := (gram_posSemidef X.positive).mul_mul_conjTranspose_same (1-P)
  have hr := trace_real hb
  have ht := (Complex.nonneg_iff.mp hb.trace_nonneg).1
  rw [hn.1,trace_mul_cycle,hn.2] at hr ht
  refine ⟨_,ht,hr.symm,?_⟩
  rw [Complex.ofReal_sub,Complex.ofReal_one,hr,Matrix.sub_mul,one_mul,trace_sub,X.normed,sub_sub_cancel]

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open scoped ComplexOrder
variable [DecidableEq A]

def correction (P : Matrix A A ℂ) (c : ℝ) := P - ((2*c:ℝ):ℂ) • (1-P)

theorem correction_sq (P : Matrix A A ℂ) (hp : Pᴴ = P) (hi : P * P = P) (c : ℝ) :
    (correction P c)ᴴ * correction P c = P + ((4*c^2:ℝ):ℂ) • (1-P) := by
  have h : (correction P c)ᴴ = correction P c := by simp [correction,hp]
  rw [h]
  simp only [correction,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,hi]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring

def adjust (X P D : Matrix A A ℂ) (c : ℝ) :=
  ((1/2:ℝ):ℂ) • (correction P c * X * (correction P c)ᴴ) + (c:ℂ) • D

theorem adjust_pos (X : DensityOn A) (P D : Matrix A A ℂ) (hd : D.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (adjust X.mat P D c).PosSemidef :=
  (psd_scale ((gram_posSemidef X.positive).mul_mul_conjTranspose_same _)
    (by norm_num : 0 ≤ (1/2:ℝ))).add (psd_scale hd hc)

theorem adjust_balance (X : DensityOn A) (P D : Matrix A A ℂ) (hp : Pᴴ = P)
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (adjust X.mat P D c + (c:ℂ) • X.mat -
      (c:ℂ) • (((1-t:ℝ):ℂ) • (P * X.mat * P) + D)).PosSemidef := by
  have h₁ := (gram_posSemidef X.positive).mul_mul_conjTranspose_same P
  have h₂ := (gram_posSemidef X.positive).mul_mul_conjTranspose_same (1-P)
  rw [hp] at h₁
  rw [conjTranspose_sub,conjTranspose_one,hp] at h₂
  have hh := (psd_scale h₁ (by positivity : 0 ≤ 1/2 + c*t)).add
    (psd_scale h₂ (by positivity : 0 ≤ 2*c^2 + c))
  have he : (correction P c)ᴴ = correction P c := by simp [correction,hp]
  convert hh using 1
  rw [adjust,he]
  simp only [correction,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub]
  ring

theorem adjust_trace (X : DensityOn A) (P D : Matrix A A ℂ) (hp : Pᴴ = P) (hi : P * P = P)
    (c q r : ℝ) (hq : trace ((1-P) * X.mat) = (q:ℂ))
    (hr : trace (P * X.mat) = ((1-q:ℝ):ℂ)) (hd : trace D = (r:ℂ)) :
    trace (adjust X.mat P D c) = ((1/2*(1-q+4*c^2*q)+c*r:ℝ):ℂ) := by
  rw [adjust,trace_add,trace_smul,trace_smul,trace_mul_cycle,correction_sq P hp hi,
    Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,hr,hq,hd]
  simp only [smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]

omit [DecidableEq A] in
theorem complete_state (X Y : DensityOn A) (M : Matrix A A ℂ) (c r : ℝ)
    (hp : M.PosSemidef) (hn : (M + (c : ℂ) • X.mat - (c : ℂ) • Y.mat).PosSemidef)
    (hr : r ≤ 1) (he : trace M = (r:ℂ)) :
    ∃ U V : DensityOn A, M + ((1-r:ℝ):ℂ) • X.mat = U.mat ∧
      U.mat + (c:ℂ) • X.mat = V.mat + (c:ℂ) • Y.mat := by
  let F := ((1-r:ℝ):ℂ) • X.mat
  have hf : F.PosSemidef := psd_scale (gram_posSemidef X.positive) (sub_nonneg.mpr hr)
  have ht : trace F = ((1-r:ℝ):ℂ) := by rw [show F = _ from rfl]; simp [F,trace_smul,X.normed]
  have hu : trace (M + F) = 1 := by rw [trace_add,he,ht,Complex.ofReal_sub,Complex.ofReal_one]; ring
  have hv : trace (M + (c : ℂ) • X.mat - (c : ℂ) • Y.mat + F) = 1 := by
    rw [trace_add,trace_sub,trace_add,trace_smul,trace_smul,X.normed,Y.normed,
      add_sub_cancel_right,← trace_add,hu]
  refine ⟨⟨_,gram_of_psd (hp.add hf),hu⟩,⟨_,gram_of_psd (hn.add hf),hv⟩,rfl,?_⟩
  change M + F + _ = M + _ - _ + F + _
  abel

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open scoped ComplexOrder
variable [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq A] in
theorem density_pair (X Y : DensityOn A) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1) :
    ∃ Z : DensityOn A, Z.mat = (p : ℂ) • X.mat + (q : ℂ) • Y.mat := by
  have he := (psd_scale (gram_posSemidef X.positive) hp).add (psd_scale (gram_posSemidef Y.positive) hq)
  refine ⟨⟨_,gram_of_psd he,?_⟩,rfl⟩
  rw [trace_add,trace_smul,trace_smul,X.normed,Y.normed,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one,← Complex.ofReal_add,hs,Complex.ofReal_one]

def penalty (C u : ℝ) :=
  u * C + 8 * (entropyTerm (1-u) + entropyTerm u)

theorem info_comparison (X Y U V : Triple A B E) {u : ℝ} (hl : 0 < u) (hr : u < 1)
    (he : U.mat + (((1-u)/u : ℝ):ℂ) • X.mat = V.mat + (((1-u)/u : ℝ):ℂ) • Y.mat) :
    (1-u) * (info Y - info X) ≤ penalty (ceilingH A B) u := by
  obtain ⟨W,hw⟩ := density_pair X U (sub_nonneg.mpr hr.le) hl.le (sub_add_cancel _ _)
  have hw' : W.mat = ((1-u:ℝ):ℂ) • Y.mat + (u:ℂ) • V.mat := by
    have hh := congrArg ((u:ℂ) • ·) he
    simp only [smul_add,smul_smul,← Complex.ofReal_mul,mul_div_cancel₀ _ hl.ne'] at hh
    rw [hw,add_comm,hh,add_comm]
  have h₁ := (info_binary X U W (sub_nonneg.mpr hr.le) hl.le (sub_add_cancel _ _) hw).2
  have h₂ := (info_binary Y V W (sub_nonneg.mpr hr.le) hl.le (sub_add_cancel _ _) hw').1
  unfold penalty
  linarith only [h₁,h₂]

theorem penalty_small (C δ : ℝ) (hd : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ penalty C u < (1-u)*δ := by
  have hc : Continuous entropyTerm := (Real.continuous_mul_log.neg.div_const (Real.log 2))
  have hp : Continuous (penalty C) := by
    unfold penalty
    exact (continuous_id.mul continuous_const).add
      (continuous_const.mul ((hc.comp (continuous_const.sub continuous_id)).add hc))
  have h : ∀ᶠ u in 𝓝[>] (0:ℝ), penalty C u < (1-u)*δ := by
    have h₁ : Continuous (fun u : ℝ => (1-u)*δ) :=
      (continuous_const.sub continuous_id).mul continuous_const
    exact (hp.continuousAt.continuousWithinAt.eventually_lt
      h₁.continuousAt.continuousWithinAt (by simpa [penalty,entropyTerm] using hd))
  have h₀ : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  exact ((h₀.and ((eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds)).and h).exists.imp fun u hu => ⟨hu.1.1,hu.1.2,hu.2⟩

theorem adjust_bound {u q : ℝ} (hl : 0 < u) (hr : u < 1) (hq : 0 ≤ q)
    (ht : q ≤ u^2 / 16) :
    1/2*(1-q+4*((1-u)/u)^2*q)+((1-u)/u)*(1-(1-u/8)*(1-q)) ≤ 1 := by
  let c := (1-u)/u
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hr.le) hl.le
  have hu : c * u = 1-u := div_mul_cancel₀ _ hl.ne'
  have h₁ : c^2 * q ≤ 1/16 := by
    refine (mul_le_mul_of_nonneg_left ht (sq_nonneg c)).trans ?_
    rw [← mul_div_assoc,← mul_pow,hu]
    nlinarith
  have h₂ : c * q ≤ 1/16 := by
    have hq' : q ≤ u/16 := by nlinarith
    refine (mul_le_mul_of_nonneg_left hq' hc).trans ?_
    rw [← mul_div_assoc,hu]
    linarith
  change 1/2*(1-q+4*c^2*q)+c*(1-(1-u/8)*(1-q)) ≤ 1
  nlinarith [mul_nonneg (mul_nonneg hc hl.le) hq]

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open scoped ComplexOrder
variable [DecidableEq A]

theorem alter (X : DensityOn A) (P D : Matrix A A ℂ) (hp : Pᴴ = P) (hi : P * P = P)
    (hd : D.PosSemidef) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hloss : (trace ((1-P)*X.mat)).re ≤ u^2/16)
    (hn : trace (((1-u/8:ℝ):ℂ) • (P*X.mat*P)+D)=1) :
    ∃ Y U V : DensityOn A, Y.mat = ((1-u/8:ℝ):ℂ) • (P*X.mat*P)+D ∧
      U.mat + (((1-u)/u:ℝ):ℂ) • X.mat = V.mat + (((1-u)/u:ℝ):ℂ) • Y.mat := by
  let c := (1-u)/u
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hu'.le) hu.le
  obtain ⟨q,hq,h₁,h₂⟩ := trace_pieces X P hp hi
  rw [h₁,Complex.ofReal_re] at hloss
  have hD : trace D = ((1-(1-u/8)*(1-q):ℝ):ℂ) := by
    rw [trace_add,trace_smul,trace_mul_cycle,hi,h₂,smul_eq_mul] at hn
    rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
    exact eq_sub_of_add_eq' hn
  have hm : (P*X.mat*P).PosSemidef := by
    simpa only [hp] using (gram_posSemidef X.positive).mul_mul_conjTranspose_same P
  let Y : DensityOn A := ⟨_,gram_of_psd ((psd_scale hm (show 0 ≤ 1-u/8 by linarith)).add hd),hn⟩
  obtain ⟨U,V,_,he⟩ := complete_state X Y (adjust X.mat P D c) c _
    (adjust_pos X P D hd hc) (adjust_balance X P D hp hc (show 0 ≤ u/8 by positivity))
    (adjust_bound hu hu' hq hloss) (adjust_trace X P D hp hi c q _ h₁ h₂ hD)
  exact ⟨Y,U,V,rfl,he⟩

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open Quantum
open scoped ComplexOrder

theorem alter_extension (X Y : Density d) (P : Sq d)
    (hp : Pᴴ = P) (hi : P * P = P) {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hD : (Y.mat - ((1-u/8:ℝ):ℂ) • (P*X.mat*P)).PosSemidef)
    (hloss : (trace ((1-P)*X.mat)).re ≤ u^2/16)
    (Z : DensityOn (Wire d × Fin k)) (hz : Z.discardRight.mat = X.mat) :
    ∃ W : DensityOn (Wire d × Fin k), W.discardRight.mat = Y.mat ∧
      (1-u) * (info W - info Z) ≤ penalty (ceilingH (Fin d.1) (Fin d.2)) u := by
  let L := amp (Fin k) P
  have hL : Lᴴ = L := by rw [show L = amp (Fin k) P from rfl,amp_star,hp]
  have hLL : L * L = L := by rw [show L = amp (Fin k) P from rfl,amp_mul,hi]
  let R := Y.mat - ((1-u/8:ℝ):ℂ) • (P*X.mat*P)
  let D := R ⊗ₖ Z.discardLeft.mat
  have hd : D.PosSemidef :=
    gram_posSemidef (gram_tensor (gram_of_psd hD) Z.discardLeft.positive)
  have ha : traceOutRight D = R := by
    ext a b
    simp only [D,traceOutRight,kronecker_apply,← Finset.mul_sum]
    change R a b * trace Z.discardLeft.mat = R a b
    rw [Z.discardLeft.normed,mul_one]
  change traceOutRight Z.mat = X.mat at hz
  have h₁ : (trace ((1-L)*Z.mat)).re ≤ u^2/16 := by
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Z.normed]
    rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,X.normed] at hloss
    rw [show trace (L * Z.mat) = _ from amp_expect P Z.mat,hz]
    exact hloss
  have h₂ : traceOutRight (L*Z.mat*L) = P*X.mat*P := by
    have hh := lifted_discard P Z.mat
    unfold lifted at hh
    rw [hz,hp,amp_star,hp] at hh
    exact hh
  have h₃ : traceOutRight (((1-u/8:ℝ):ℂ) • (L*Z.mat*L)+D) = Y.mat := by
    calc
      _ = ((1-u/8:ℝ):ℂ) • traceOutRight (L*Z.mat*L) + traceOutRight D := by
        ext a b
        simp only [traceOutRight,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
          Finset.sum_add_distrib,← Finset.mul_sum]
      _ = Y.mat := by rw [ha,h₂]; exact add_sub_cancel _ _
  have hn : trace (((1-u/8:ℝ):ℂ) • (L*Z.mat*L)+D) = 1 := by
    rw [← trace_traceOutRight,h₃,Y.normed]
  obtain ⟨W,U,V,hw,hv⟩ := alter Z L D hL hLL hd hu hu' h₁ hn
  refine ⟨W,?_,info_comparison Z W U V hu hu' hv⟩
  exact (congrArg traceOutRight hw).trans h₃

end Squash

namespace Squash
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]


open Quantum

theorem squashed_lsc : LowerSemi squashedEntanglement := by
  intro d Y δ hd
  obtain ⟨P,m,hm,hp,hi,hy,hpm⟩ := support_projection Y
  obtain ⟨u,hu,hu',he⟩ := penalty_small (ceilingH (Fin d.1) (Fin d.2)) δ hd
  refine ⟨min (u/8*m/2) (u^2/16),by positivity,?_⟩
  intro X hx
  obtain ⟨hc,hl⟩ := le_min_iff.mp hx
  have hD := proj_compress X Y P m (u/8) (by positivity) (by linarith) hm.le hp hi hy hpm hc
  have hloss := (proj_loss X Y P hp hi hy).trans hl
  apply le_csInf (squashingValues_nonempty _)
  rintro _ ⟨k,Z,hz,rfl⟩
  change Z.discardRight.mat = X.mat at hz
  obtain ⟨W,hw,hv⟩ := alter_extension X Y P hp hi hu hu' hD hloss Z hz
  have hb := lt_of_mul_lt_mul_left (hv.trans_lt he) (sub_nonneg.mpr hu'.le)
  have hs := squashed_le (X := Y) W hw
  change squashedEntanglement ⟨_,Y⟩ - δ ≤ info Z / 2
  linarith only [hb,hs,hd]

theorem squashed_measure : AdditiveMeasure squashedEntanglement := measure squashed_lsc

end Squash

namespace Rains
open scoped ComplexOrder

open Entropy

def reprS (A : SpectralData d) : Frame (Wire d) :=
  ⟨A.vec,A.val,A.orth.1,A.orth.2,A.pos⟩

theorem weight_eq (A B : SpectralData d) (a b : Wire d) :
    weight (reprS A) (reprS B) a b = overlaps A B a b := by
  simp only [weight,coord,reprS,mul_one,overlaps]

theorem compatible_repr {A B : SpectralData d} (h : Supports A B) :
    compatible (reprS A) (reprS B) := by
  intro i j hj
  rw [weight_eq]
  by_cases hi : A.val i = 0
  · exact mul_eq_zero_of_left hi _
  exact mul_eq_zero_of_right _ (h i j hi hj)

theorem path_repr (A B : SpectralData d) :
    relativeEntropy A B = path (reprS A) (reprS B) 1 / Real.log 2 := by
  simp only [relativeEntropy,path,weight_eq,mix,sub_self,zero_mul,zero_add,one_mul]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_left_comm _ _ _).trans
    (mul_assoc _ _ _).symm

theorem change_spectrum {A C B : SpectralData d} (he : C.op = A.op) (hs : Supports A B) :
    Supports C B ∧ relativeEntropy C B ≤ relativeEntropy A B := by
  have ht : Supports C B := by
    intro a b ha hb
    have hz : ∑ i, C.val i * overlaps C B i b = 0 := by
      simp only [← weight_eq]
      change ∑ i, (reprS C).p i * _ = _
      rw [weight_diag, show (reprS C).op = (reprS A).op from he,← weight_diag]
      exact sum_eq_zero fun j _ => compatible_repr hs j b hb
    have hr := (sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (C.pos i) (overlaps_nonneg C B i b)).mp hz a (mem_univ _)
    exact (mul_eq_zero.mp hr).resolve_left ha
  refine ⟨ht,?_⟩
  rw [path_repr,path_repr]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  apply path_mono (compatible_repr hs) (compatible_repr ht)
  have hx : (reprS A).op = (reprS C).op := he.symm
  exact ⟨congrArg trace hx,fun M => ⟨M,fun t => by rw [hx]⟩⟩

def feasible (X : Density d) (v : ℝ) :=
  ∃ A B : SpectralData d, A.op = X.mat ∧ RainsBudget B.op ∧ Supports A B ∧
    relativeEntropy A B ≤ v

theorem lower {X : Density d} {v : ℝ} {n : ℕ} (hn : 0 < n)
    (h : feasible (tensorPowerDensity X n) v) :
    regularizedRains ⟨_,X⟩ ≤ v / n := by
  obtain ⟨A,B,ha,hb,hs,hv⟩ := h
  obtain ⟨hc,hr⟩ := change_spectrum ((spectrum_op (tensorPowerDensity X n)).trans ha.symm) hs
  exact (regularizedRains_le (x := ⟨_,X⟩) (v := relativeEntropy (spectrum (tensorPowerDensity X n)) B / n) ⟨n,hn,B,hb,hc,rfl⟩).trans
    (div_le_div_of_nonneg_right (hr.trans hv) (Nat.cast_nonneg _))

end Rains

namespace Rains
open scoped ComplexOrder

def signedOp (U : Sq d) (p : Wire d → ℝ) :=
  U * diagonal (fun j => (p j : ℂ)) * Uᴴ

theorem budget_iff {U X : Sq d} {p : Wire d → ℝ} (hu : IsUnitary U)
    (he : partialTranspose X = signedOp U p) :
    RainsBudget X ↔ ∑ j, |p j| ≤ 1 := by
  constructor
  · intro h
    have hd := h _ (mul_unitary (mul_unitary hu (signDiagonal_unitary p)) (adjoint_unitary hu))
    rw [he,signedOp,trace_conjugate,conjugate_pullback hu,trace_mul_diagonal] at hd
    simpa only [Matrix.diagonal_apply_eq,signWeight_mul,← Complex.ofReal_sum,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun i _ => abs_nonneg (p i))] using hd
  intro h V hv
  have hh := mul_unitary (mul_unitary (adjoint_unitary hu) hv) hu
  rw [he,signedOp,trace_conjugate,trace_mul_diagonal]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) h)
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (unitary_entry_norm_le hh j j)

theorem pt_spectral (A : SpectralData d) :
    ∃ (U : Sq d) (p : Wire d → ℝ), IsUnitary U ∧ partialTranspose A.op = signedOp U p := by
  have hh : A.op.IsHermitian := by
    unfold IsHermitian SpectralData.op
    have he : (diagonal fun i => (A.val i : ℂ))ᴴ = diagonal fun i => (A.val i : ℂ) := by
      ext a b
      by_cases h : a = b
      · subst b; simp
      · simp [conjTranspose_apply,h,Ne.symm h]
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,he,Matrix.mul_assoc]
  have ht : (partialTranspose A.op).IsHermitian := by
    ext a b
    exact congrFun (congrFun hh (a.1,b.2)) (b.1,a.2)
  exact ⟨ht.eigenvectorUnitary,ht.eigenvalues,
    ⟨Unitary.coe_star_mul_self _,Unitary.coe_mul_star_self _⟩,ht.spectral_theorem⟩

theorem prod_unitary {U : Sq d} {V : Sq s} (hu : IsUnitary U) (hv : IsUnitary V) :
    IsUnitary (productMatrix U V) := by
  simp only [IsUnitary,productMatrix,conjTranspose_submatrix,conjTranspose_kronecker,
    submatrix_mul_equiv,← mul_kronecker_mul,hu.1,hu.2,hv.1,hv.2,one_kronecker_one,
    submatrix_one_equiv,and_self]

def times (p : Wire d → ℝ) (q : Wire s → ℝ) (i : Wire (tensorDim d s)) :=
  p ((splitWireEquiv d s) i).1 * q ((splitWireEquiv d s) i).2

theorem prod_op (U : Sq d) (V : Sq s) (p : Wire d → ℝ) (q : Wire s → ℝ) :
    productMatrix (signedOp U p) (signedOp V q) = signedOp (productMatrix U V) (times p q) := by
  let e := splitWireEquiv d s
  have hd : diagonal (fun i => (times p q i : ℂ)) =
      (diagonal (fun i : Wire d × Wire s => (p i.1:ℂ) * (q i.2:ℂ))).submatrix e e := by
    ext a b
    simp [submatrix_apply,diagonal_apply,times,e]
  rw [signedOp,signedOp,signedOp,hd]
  simp only [productMatrix,e,mul_kronecker_mul,diagonal_kronecker_diagonal,
    conjTranspose_submatrix,submatrix_mul_equiv,conjTranspose_kronecker]

theorem prod_budget {A : SpectralData d} {B : SpectralData s}
    (ha : RainsBudget A.op) (hb : RainsBudget B.op) :
    RainsBudget (productMatrix A.op B.op) := by
  obtain ⟨U,p,hu,he⟩ := pt_spectral A
  obtain ⟨V,q,hv,hf⟩ := pt_spectral B
  have hh : partialTranspose (productMatrix A.op B.op) =
      signedOp (productMatrix U V) (times p q) := by
    rw [← prod_op,← he,← hf]
    rfl
  apply (budget_iff (prod_unitary hu hv) hh).mpr
  rw [← (splitWireEquiv d s).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [times,Equiv.apply_symm_apply,abs_mul,← mul_sum,← sum_mul]
  exact (mul_le_of_le_one_right (by positivity) ((budget_iff hv hf).mp hb)).trans
    ((budget_iff hu he).mp ha)

end Rains

namespace Rains
open scoped ComplexOrder

def tensor (A : SpectralData d) (B : SpectralData s) : SpectralData (tensorDim d s) :=
  ⟨productMatrix A.vec B.vec,times A.val B.val,prod_unitary A.orth B.orth,
    fun _ => mul_nonneg (A.pos _) (B.pos _)⟩

theorem tensor_op (A : SpectralData d) (B : SpectralData s) :
    (tensor A B).op = productMatrix A.op B.op := (prod_op _ _ _ _).symm

theorem tensor_weight (A B : SpectralData d) (C D : SpectralData s) (i j : Wire (tensorDim d s)) :
    overlaps (tensor A C) (tensor B D) i j =
    overlaps A B ((splitWireEquiv d s) i).1 ((splitWireEquiv d s) j).1 *
    overlaps C D ((splitWireEquiv d s) i).2 ((splitWireEquiv d s) j).2 := by
  simp only [overlaps,tensor,productMatrix,conjTranspose_submatrix,conjTranspose_kronecker,
    submatrix_mul_equiv,← mul_kronecker_mul,submatrix_apply]
  exact Complex.normSq_mul _ _

theorem tensor_support {A B : SpectralData d} {C D : SpectralData s}
    (h : Supports A B) (g : Supports C D) : Supports (tensor A C) (tensor B D) := by
  intro a b ha hb
  rw [tensor_weight]
  simp only [tensor,times,mul_eq_zero] at ha hb
  exact mul_eq_zero.mpr (hb.imp (h _ _ (left_ne_zero_of_mul ha)) (g _ _ (right_ne_zero_of_mul ha)))

def term (A B : SpectralData d) (a b : Wire d) :=
  overlaps A B a b * (A.val a * (Real.log (A.val a) - Real.log (B.val b)))

def prob (A B : SpectralData d) (a b : Wire d) := overlaps A B a b * A.val a

theorem prob_sum (A B : SpectralData d) (ha : ∑ i, A.val i = 1) :
    ∑ i, ∑ j, prob A B i j = 1 := by
  simp only [prob,← sum_mul,overlaps_row,one_mul,ha]

theorem tensor_term {A B : SpectralData d} {C D : SpectralData s}
    (h : Supports A B) (g : Supports C D) (a b : Wire d) (c e : Wire s) :
    term (tensor A C) (tensor B D) ((splitWireEquiv d s).symm (a,c))
      ((splitWireEquiv d s).symm (b,e)) =
    term A B a b * prob C D c e + prob A B a b * term C D c e := by
  unfold term prob
  rw [tensor_weight]
  simp only [tensor,times,Equiv.apply_symm_apply]
  by_cases ha : A.val a = 0
  · simp [ha]
  by_cases hc : C.val c = 0
  · simp [hc]
  by_cases hb : B.val b = 0
  · simp [h a b ha hb]
  by_cases he : D.val e = 0
  · simp [g c e hc he]
  rw [Real.log_mul ha hc,Real.log_mul hb he]
  ring

theorem tensor_sum (f : Wire d → Wire d → ℝ) (g : Wire s → Wire s → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i k * g j l = (∑ i, ∑ k, f i k) * (∑ j, ∑ l, g j l) := by
  simp only [← mul_sum,← sum_mul]

theorem tensor_relative {A B : SpectralData d} {C D : SpectralData s}
    (h : Supports A B) (g : Supports C D) (ha : ∑ i, A.val i = 1) (hc : ∑ j, C.val j = 1) :
    relativeEntropy (tensor A C) (tensor B D) = relativeEntropy A B + relativeEntropy C D := by
  change (∑ i, ∑ j, term (tensor A C) (tensor B D) i j) / _ = _
  let e := (splitWireEquiv d s).symm
  rw [← e.sum_comp,Fintype.sum_prod_type]
  have he (i : Wire d) (j : Wire s) :
      ∑ k, term (tensor A C) (tensor B D) (e (i,j)) k =
      ∑ k, ∑ l, (term A B i k * prob C D j l + prob A B i k * term C D j l) := by
    rw [← e.sum_comp,Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => tensor_term h g _ _ _ _
  simp only [he,sum_add_distrib,tensor_sum,prob_sum A B ha,prob_sum C D hc,one_mul,mul_one,add_div]
  rfl

theorem feasible.prod {X : Density d} {Y : Density s} {x y : ℝ} (h : feasible X x) (g : feasible Y y) :
    feasible (productDensity X Y) (x+y) := by
  obtain ⟨A,B,ha,hb,hs,hx⟩ := h
  obtain ⟨C,D,hc,hd,ht,hy⟩ := g
  refine ⟨tensor A C,tensor B D,?_,?_,tensor_support hs ht,?_⟩
  · rw [tensor_op,ha,hc]; rfl
  · rw [tensor_op]; exact prod_budget hb hd
  · rw [tensor_relative hs ht (by rw [A.mass,ha,X.normed,Complex.one_re])
        (by rw [C.mass,hc,Y.normed,Complex.one_re])]
    exact add_le_add hx hy

end Rains

namespace Rains
open scoped ComplexOrder

theorem unit_perm {U : Sq i} (hu : IsUnitary U) (e : Wire o ≃ Wire i) :
    IsUnitary (U.submatrix e e) := by
  simp only [IsUnitary,conjTranspose_submatrix,submatrix_mul_equiv,hu.1,hu.2,
    submatrix_one_equiv,and_self]

theorem op_perm (U : Sq i) (p : Wire i → ℝ) (e : Wire o ≃ Wire i) :
    signedOp (U.submatrix e e) (p ∘ e) = (signedOp U p).submatrix e e := by
  have hd : diagonal (fun j => ((p ∘ e) j : ℂ)) =
      (diagonal fun j => (p j:ℂ)).submatrix e e := by
    ext a b
    simp [diagonal_apply]
  rw [signedOp,hd,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

def perm (A : SpectralData i) (e : Wire o ≃ Wire i) : SpectralData o :=
  ⟨A.vec.submatrix e e,A.val ∘ e,unit_perm A.orth e,fun j => A.pos (e j)⟩

theorem perm_op (A : SpectralData i) (e : Wire o ≃ Wire i) :
    (perm A e).op = A.op.submatrix e e := op_perm _ _ _

theorem perm_pt (X : Sq i) (e : Wire o ≃ Wire i) (h : LocalPermutation e) :
    partialTranspose (X.submatrix e e) = (partialTranspose X).submatrix e e := by
  ext a b
  have hl : e (a.1,b.2) = ((e a).1,(e b).2) := Prod.ext (h.1 _ _ _) (h.2 _ _ _)
  have hr : e (b.1,a.2) = ((e b).1,(e a).2) := Prod.ext (h.1 _ _ _) (h.2 _ _ _)
  simp only [partialTranspose,submatrix_apply,hl,hr]

theorem perm_budget {A : SpectralData i} (h : RainsBudget A.op) (e : Wire o ≃ Wire i)
    (he : LocalPermutation e) : RainsBudget (perm A e).op := by
  obtain ⟨U,p,hu,hp⟩ := pt_spectral A
  have hh : partialTranspose (perm A e).op = signedOp (U.submatrix e e) (p ∘ e) := by
    rw [perm_op,perm_pt _ _ he,hp,op_perm]
  apply (budget_iff (unit_perm hu e) hh).mpr
  exact (e.sum_comp (fun a => |p a|)).le.trans ((budget_iff hu hp).mp h)

theorem perm_overlap (A B : SpectralData i) (e : Wire o ≃ Wire i) (a b : Wire o) :
    overlaps (perm A e) (perm B e) a b = overlaps A B (e a) (e b) := by
  simp only [overlaps,perm,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_apply]

theorem feasible.permute {X : Density i} {v : ℝ} (h : feasible X v)
    (e : Wire o ≃ Wire i) (he : LocalPermutation e) : feasible (X.permute e) v := by
  obtain ⟨A,B,ha,hb,hs,hx⟩ := h
  refine ⟨perm A e,perm B e,?_,perm_budget hb e he,?_,?_⟩
  · rw [perm_op,ha]; rfl
  · intro a b h₁ h₂
    rw [perm_overlap]
    exact hs _ _ h₁ h₂
  refine le_trans (le_of_eq ?_) hx
  unfold relativeEntropy
  congr 1
  change _ = ∑ a, ∑ b, term A B a b
  rw [← e.sum_comp (fun a => ∑ b, term A B a b)]
  apply sum_congr rfl
  intro a _
  rw [← e.sum_comp (term A B (e a))]
  apply sum_congr rfl
  intro b _
  rw [perm_overlap]
  rfl

theorem feasible.pow {X : Density d} {v : ℝ} (h : feasible X v) (n : ℕ) (hn : 0 < n) :
    feasible (tensorPowerDensity X n) (n*v) := by
  induction n with
  | zero => omega
  | succ n ih =>
    let e := (Squash.prepend d.1 n).prodCongr (Squash.prepend d.2 n)
    have hu : feasible (Squash.unstack (tensorPowerDensity X (n+1))) ((↑(n+1 : ℕ):ℝ)*v) := by
      rw [Squash.unstack_power,Nat.cast_succ,add_mul,one_mul,add_comm]
      rcases n with _|n
      · rw [Nat.cast_zero,zero_mul,add_zero]
        let : Unique (Fin (d.1^0)) := by rw [pow_zero]; infer_instance
        let : Unique (Fin (d.2^0)) := by rw [pow_zero]; infer_instance
        let f : Wire (tensorDim d (powerDim d 0)) ≃ Wire d :=
          (finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin d.1) (Fin (d.1^0)))).prodCongr
          (finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin d.2) (Fin (d.2^0))))
        have he : productDensity X (tensorPowerDensity X 0) = X.permute f := by
          apply Density.ext_mat
          ext a b
          change _ = X.mat (f a) (f b)
          simp [productDensity,productMatrix,tensorPowerDensity,tensorPower_as_word]
          rfl
        rw [he]
        exact h.permute _ ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
      exact h.prod (ih (Nat.succ_pos n))
    have ht := hu.permute (o:=powerDim d (n+1)) (i:=tensorDim d (powerDim d n))
      e.symm ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    exact (Density.undo (tensorPowerDensity X (n+1)) (o:=tensorDim d (powerDim d n)) e) ▸ ht

end Rains

namespace Rains
open scoped ComplexOrder

variable {l : ℕ}

def assemble (d : Dim) (u : Fin l ≃ Fin n × Fin k) :
    Wire (powerDim d l) ≃ Wire (powerDim (powerDim d k) n) :=
  (wordWire d l).trans ((u.arrowCongr (Equiv.refl (Wire d))).trans
    ((Equiv.curry _ _ _).trans (((Equiv.refl (Fin n)).arrowCongr (wordWire d k).symm).trans
      (wordWire (powerDim d k) n).symm)))

theorem assembled (X : Density d) (u : Fin l ≃ Fin n × Fin k) :
    tensorPowerDensity X l = (tensorPowerDensity (tensorPowerDensity X k) n).permute
      (o:=powerDim d l) (assemble d u) := by
  apply Density.ext_mat
  ext a b
  change tensorPower X.mat l a b =
    tensorPower (tensorPower X.mat k) n (assemble d u a) (assemble d u b)
  rw [tensorPower_as_word,← u.symm.prod_comp,Fintype.prod_prod_type]
  simp only [tensorPower_as_word,assemble,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.arrowCongr_apply,Function.comp_apply]
  rfl

theorem feasible.repeat {X : Density d} {v : ℝ} (h : feasible (tensorPowerDensity X k) v)
    (u : Fin l ≃ Fin n × Fin k) (hn : 0 < n) :
    feasible (tensorPowerDensity X l) (n*v) := by
  rw [assembled X u]
  exact (h.pow n hn).permute _ ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

def weave (d s : Dim) (n : ℕ) :
    Wire (powerDim (tensorDim d s) n) ≃ Wire (tensorDim (powerDim d n) (powerDim s n)) :=
  (wordWire (tensorDim d s) n).trans (((Equiv.refl (Fin n)).arrowCongr (splitWireEquiv d s)).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).trans
      (((wordWire d n).symm.prodCongr (wordWire s n).symm).trans
        (splitWireEquiv (powerDim d n) (powerDim s n)).symm)))

theorem woven (X : Density d) (Y : Density s) (n : ℕ) :
    tensorPowerDensity (productDensity X Y) n =
      (productDensity (tensorPowerDensity X n) (tensorPowerDensity Y n)).permute
        (o:=powerDim (tensorDim d s) n) (weave d s n) := by
  apply Density.ext_mat
  ext a b
  change tensorPower (productMatrix X.mat Y.mat) n a b =
    productMatrix (tensorPower X.mat n) (tensorPower Y.mat n) (weave d s n a) (weave d s n b)
  simp only [productMatrix,tensorPower_as_word,submatrix_apply,weave,Equiv.trans_apply,
    Equiv.apply_symm_apply,kroneckerMap_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,prod_mul_distrib]
  rfl

theorem feasible.weave_prod {X : Density d} {Y : Density s} {v w : ℝ}
    (h : feasible (tensorPowerDensity X k) v) (g : feasible (tensorPowerDensity Y n) w)
    (hk : 0 < k) (hn : 0 < n) :
    feasible (tensorPowerDensity (productDensity X Y) (n*k)) (n*v+k*w) := by
  have hx := h.repeat (l:=n*k) finProdFinEquiv.symm hn
  have hy := g.repeat (l:=n*k) (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)) hk
  rw [woven]
  exact (hx.prod hy).permute _ ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

end Rains

namespace Rains
open scoped ComplexOrder

theorem interior (d : Dim) :
    ∃ B : SpectralData d, RainsBudget B.op ∧ ∀ j, B.val j ≠ 0 := by
  let r := ((Fintype.card (Wire d):ℝ) + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let B : SpectralData d := ⟨1,fun _ => r,by simp [IsUnitary],fun _ => hr.le⟩
  refine ⟨B,?_,fun _ => hr.ne'⟩
  have ht : partialTranspose B.op = signedOp (1 : Sq d) (fun _ => r) := by
    simp only [B,SpectralData.op,signedOp,one_mul,conjTranspose_one,mul_one]
    ext a b
    simp [partialTranspose,diagonal_apply,Prod.ext_iff,eq_comm]
  apply (budget_iff (by simp [IsUnitary]) ht).mpr
  simp only [abs_of_pos hr,sum_const,card_univ,nsmul_eq_mul]
  rw [← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem nonempty (X : Density d) : (rainsValues ⟨_,X⟩).Nonempty := by
  obtain ⟨B,hb,hp⟩ := interior (powerDim d 1)
  exact ⟨_,1,one_pos,B,hb,fun _ j _ hj => (hp j hj).elim,rfl⟩

theorem inf {X : Density d} {x : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ v : ℝ, feasible (tensorPowerDensity X n) v → x ≤ v / n) :
    x ≤ regularizedRains ⟨_,X⟩ := by
  apply le_csInf (nonempty X)
  rintro _ ⟨n,hn,B,hb,hs,rfl⟩
  exact h n hn _ ⟨_,B,spectrum_op _,hb,hs,le_rfl⟩

theorem subadditive (X : Density d) (Y : Density s) :
    regularizedRains ⟨_,productDensity X Y⟩ ≤
    regularizedRains ⟨_,X⟩ + regularizedRains ⟨_,Y⟩ := by
  rw [← sub_le_iff_le_add]
  apply inf
  intro k hk x hx
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply inf
  intro n hn y hy
  rw [sub_le_iff_le_add,add_comm]
  refine (lower (Nat.mul_pos hn hk) (hx.weave_prod hy hk hn)).trans_eq ?_
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_mul]
  field_simp

def liftPerm (e : Wire o ≃ Wire i) (n : ℕ) : Wire (powerDim o n) ≃ Wire (powerDim i n) :=
  (wordWire o n).trans (((Equiv.refl (Fin n)).arrowCongr e).trans (wordWire i n).symm)

theorem permute_le (X : Density i) (e : Wire o ≃ Wire i) (he : LocalPermutation e) :
    regularizedRains ⟨_,X.permute e⟩ ≤ regularizedRains ⟨_,X⟩ := by
  apply inf
  intro n hn v hv
  have ht : tensorPowerDensity (X.permute e) n =
      (tensorPowerDensity X n).permute (o:=powerDim o n) (liftPerm e n) := by
    apply Density.ext_mat
    ext a b
    change tensorPower (X.mat.submatrix e e) n a b =
      tensorPower X.mat n (liftPerm e n a) (liftPerm e n b)
    simp only [tensorPower_as_word,liftPerm,Equiv.trans_apply,Equiv.apply_symm_apply,submatrix_apply]
    rfl
  apply lower hn
  rw [ht]
  apply hv.permute
  constructor
  · intro a b c
    exact congrArg (wordEquiv i.1 n).symm (funext fun t => he.1 (wordEquiv o.1 n a t)
      (wordEquiv o.2 n b t) (wordEquiv o.2 n c t))
  · intro a b c
    exact congrArg (wordEquiv i.2 n).symm (funext fun t => he.2 (wordEquiv o.1 n a t)
      (wordEquiv o.2 n b t) (wordEquiv o.1 n c t))

theorem permute_eq (X : Density i) (e : Wire o ≃ Wire i) (he : LocalPermutation e)
    (hf : LocalPermutation e.symm) :
    regularizedRains ⟨_,X.permute e⟩ = regularizedRains ⟨_,X⟩ := by
  refine le_antisymm (permute_le X e he) ?_
  have hh := permute_le (X.permute e) e.symm hf
  rwa [Density.undo] at hh

end Rains

namespace Rains
open scoped ComplexOrder

theorem power_lower (X : Density d) (k : ℕ) (hk : 0 < k) :
    (k:ℝ) * regularizedRains ⟨_,X⟩ ≤ regularizedRains ⟨_,tensorPowerDensity X k⟩ := by
  apply inf
  intro n hn v hv
  have ht : feasible (tensorPowerDensity X (n*k)) v := by
    rw [assembled X (n:=n) (k:=k) finProdFinEquiv.symm]
    exact hv.permute _ ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  refine (mul_le_mul_of_nonneg_left (lower (Nat.mul_pos hn hk) ht) (Nat.cast_nonneg k)).trans_eq ?_
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [Nat.cast_mul,div_mul_eq_div_div,mul_div_cancel₀ _ hk'.ne']

theorem unstack_eq (X : Density (powerDim d (n+1))) :
    regularizedRains ⟨_,Squash.unstack X⟩ = regularizedRains ⟨_,X⟩ :=
  permute_eq (o:=tensorDim d (powerDim d n)) X ((Squash.prepend d.1 n).prodCongr (Squash.prepend d.2 n))
    ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩ ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem power (X : Density d) (n : ℕ) :
    regularizedRains ⟨_,tensorPowerDensity X n⟩ = n * regularizedRains ⟨_,X⟩ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    apply regularizedRains_ppt
    have he : partialTranspose (tensorPower X.mat 0) = tensorPower X.mat 0 := by
      ext a b
      simp only [partialTranspose,tensorPower,Finset.prod_of_isEmpty]
    change Quantum.GramPositive (partialTranspose (tensorPower X.mat 0))
    rw [he]
    exact (tensorPowerDensity X 0).positive
  | succ n ih =>
    refine le_antisymm ?_ (power_lower X _ (Nat.succ_pos n))
    rw [← unstack_eq,Squash.unstack_power,Nat.cast_succ,add_mul,one_mul,add_comm,← ih]
    exact subadditive X _

def Strong : Prop :=
  ∀ {d s} (X : Density (tensorDim d s)),
    regularizedRains ⟨_,baseState X⟩ + regularizedRains ⟨_,spectator X⟩ ≤ regularizedRains ⟨_,X⟩

theorem superadditive (hs : Strong) : Superadditive regularizedRains := by
  intro d n X
  induction n with
  | zero =>
    rw [Finset.sum_of_isEmpty]
    exact regularizedRains_nonneg _
  | succ n ih =>
    have h := hs (Squash.unstack X)
    rw [unstack_eq,Squash.head_unstack] at h
    have he := ih (spectator (Squash.unstack X))
    simp only [Squash.tail_unstack] at he
    rw [Fin.sum_univ_succ]
    exact (add_le_add le_rfl he).trans h

theorem strong_pairs (hs : Strong) : StrongPairs regularizedRains := by
  intro d s n X
  rw [add_comm]
  exact (add_le_add (superadditive hs (baseState X)) le_rfl).trans (hs X)

end Rains

namespace Rains
open scoped ComplexOrder

open Entropy

def readout (U X : Sq d) (i : Wire d) := ((Uᴴ * X * U) i i).re

theorem expectation (X U : Sq d) (p : Wire d → ℝ) :
    (trace (X * signedOp U p)).re = ∑ j, readout U X j * p j := by
  rw [signedOp,trace_conjugate,trace_mul_diagonal,Complex.re_sum]
  simp [readout]

theorem signed_one {U : Sq d} (h : IsUnitary U) :
    signedOp U (fun _ => 1) = 1 := by
  simp [signedOp,h.2]

theorem readout_sum {U : Sq d} (h : IsUnitary U) (X : Sq d) :
    ∑ j, readout U X j = (trace X).re := by
  simpa only [signed_one h,Matrix.mul_one,mul_one] using
    (expectation X U (fun _ => 1)).symm

theorem signed_sq {U : Sq d} (h : IsUnitary U) (p : Wire d → ℝ) :
    signedOp U p * signedOp U p = signedOp U (fun j => (p j)^2) := by
  let D := diagonal (fun j => (p j:ℂ))
  change U * D * Uᴴ * (U * D * Uᴴ) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,h.1,one_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc U D,diagonal_mul_diagonal]
  simp only [signedOp,Complex.ofReal_mul,sq]

theorem signed_star (U : Sq d) (p : Wire d → ℝ) :
    (signedOp U p)ᴴ = signedOp U p := by
  have he : (diagonal fun i => (p i : ℂ))ᴴ = diagonal fun i => (p i : ℂ) := by
    ext a b
    by_cases h : a = b
    · subst b; simp
    · simp [conjTranspose_apply,h,Ne.symm h]
  simp only [signedOp,conjTranspose_mul,conjTranspose_conjTranspose,he,Matrix.mul_assoc]

def denom (h t : ℝ) := (1-t)+t/h

theorem denom_pos {h t : ℝ} (hh : 0 < h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < denom h t := by
  rcases ht.1.eq_or_lt with hx|hx
  · simp [← hx,denom]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (div_pos hx hh)

def tangent (x y h t : ℝ) := -x * Real.log (denom h t) + (x/h-y) * (t/denom h t)

def tangentD (x y h t : ℝ) :=
  -x * ((1/h-1)/denom h t) + (x/h-y) * ((denom h t - t*(1/h-1))/denom h t ^ 2)

theorem tangent_deriv (x y : ℝ) {h t : ℝ} (hh : 0 < h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (tangent x y h) (tangentD x y h t) t := by
  have h₁ : HasDerivAt (denom h) (1/h-1) t := by
    exact (((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_id' t).div_const h)).congr_deriv (by ring)
  have h₂ := (denom_pos hh ht).ne'
  exact ((h₁.log h₂).const_mul (-x)).add (((hasDerivAt_id' t).div h₁ h₂).const_mul
    (x/h-y)) |>.congr_deriv (by simp only [tangentD,one_mul])

theorem tangent_cost (x y : ℝ) {h t : ℝ} (hh : 0 < h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    2*(x * (denom h t)⁻¹) - (1-t)*(x * ((denom h t)⁻¹)^2) -
      t*(y * ((denom h t)⁻¹)^2) = x + t * tangentD x y h t := by
  have hd := (denom_pos hh ht).ne'
  unfold tangentD
  field_simp
  unfold denom
  field_simp
  ring

end Rains

namespace Rains
open scoped ComplexOrder

open Entropy

def trajectory (A B H : SpectralData d) (t : ℝ) :=
  ∑ j, tangent (readout H.vec A.op j) (readout H.vec B.op j) (H.val j) t

def speed (A B H : SpectralData d) (t : ℝ) :=
  ∑ j, tangentD (readout H.vec A.op j) (readout H.vec B.op j) (H.val j) t

def logOp (H : SpectralData d) := signedOp H.vec (fun i => Real.log (H.val i))

theorem speed_le (A B H : SpectralData d) (hh : ∀ j, 0 < H.val j)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : speed A B H t ≤ derivative (reprS A) (reprS B) t := by
  let p := fun j => (denom (H.val j) t)⁻¹
  let M := signedOp H.vec p
  have hc : cost A.op B.op t M = (trace A.op).re + t * speed A B H t := by
    simp only [M,cost,signed_star,signed_sq H.orth,expectation,← readout_sum H.orth A.op,
      speed,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun j _ => tangent_cost _ _ (hh j) (Set.Ioo_subset_Icc_self ht)
  have hd := cost_difference (reprS A) (reprS B) M ht
  apply le_of_mul_le_mul_left _ ht.1
  apply le_of_add_le_add_left (a := (trace (reprS A).op).re)
  rw [← hd,show (reprS A).op = A.op from rfl,← hc]
  refine le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (A.pos i))
      (mul_nonneg ht.1.le (B.pos j))) (Complex.normSq_nonneg _))

theorem trajectory_bound (A B H : SpectralData d) (hs : Supports A B)
    (hh : ∀ j, 0 < H.val j) : trajectory A B H 1 ≤ path (reprS A) (reprS B) 1 := by
  let f := fun t => path (reprS A) (reprS B) t - trajectory A B H t
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (derivative (reprS A) (reprS B) t - speed A B H t) t :=
    (path_deriv (compatible_repr hs) ht).sub
      (HasDerivAt.fun_sum fun j _ => tangent_deriv _ _ (hh j) ht)
  have hf : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr (speed_le A B H hh ht)
  have h := hf (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hz : trajectory A B H 0 = 0 := by simp [trajectory,tangent,denom]
  simpa only [f,hz,path_zero,sub_zero,sub_nonneg] using h

theorem tangent_one (x y : ℝ) {h : ℝ} (hh : 0 < h) :
    tangent x y h 1 = x * Real.log h + x - y*h := by
  simp only [tangent,denom,sub_self,zero_add,one_div,Real.log_inv,inv_inv]
  field_simp
  ring

theorem witness_lower (A B H : SpectralData d) (hs : Supports A B)
    (hh : ∀ j, 0 < H.val j) (ha : trace A.op = 1)
    (hb : (trace (B.op * H.op)).re ≤ 1) :
    (trace (A.op * logOp H)).re / Real.log 2 ≤ relativeEntropy A B := by
  rw [path_repr]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  refine le_trans ?_ (trajectory_bound A B H hs hh)
  have he : trajectory A B H 1 =
      (trace (A.op * logOp H)).re + (trace A.op).re - (trace (B.op * H.op)).re := by
    unfold trajectory
    change _ = (trace (A.op * signedOp H.vec _)).re + _ -
      (trace (B.op * signedOp H.vec H.val)).re
    rw [expectation,expectation,← readout_sum H.orth A.op,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => tangent_one _ _ (hh j)
  rw [he,ha,Complex.one_re]
  linarith only [hb]

end Rains

namespace Rains
open scoped ComplexOrder

def Test (H : SpectralData d) : Prop :=
  (∀ j, 0 < H.val j) ∧ ∃ (U : Sq d) (p : Wire d → ℝ), IsUnitary U ∧
    partialTranspose H.op = signedOp U p ∧ ∀ i, |p i| ≤ 1

theorem Test.tensor_test {H : SpectralData d} {K : SpectralData s} (h : Test H) (g : Test K) :
    Test (tensor H K) := by
  obtain ⟨hh,U,p,hu,he,hp⟩ := h
  obtain ⟨hk,V,q,hv,hf,hq⟩ := g
  refine ⟨fun i => mul_pos (hh _) (hk _),productMatrix U V,times p q,prod_unitary hu hv,?_,?_⟩
  · rw [tensor_op,← prod_op,← he,← hf]
    rfl
  intro i
  rw [times,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hq _)).trans (hp _)

theorem signed_read (U V : Sq d) (p : Wire d → ℝ) (i : Wire d) :
    readout U (signedOp V p) i = ∑ j, p j * Complex.normSq ((Vᴴ * U) j i) := by
  let W := Vᴴ * U
  have he : Uᴴ * signedOp V p * U = Wᴴ * diagonal (fun i => (p i : ℂ)) * W := by
    simp only [W,signedOp,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [readout,he,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_comm (star (W j i)),mul_assoc,
    Complex.re_ofReal_mul,mul_comm (star (W j i))]
  change p j * (W j i * (starRingEnd ℂ) (W j i)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re]

theorem Test.bound {H B : SpectralData d} (h : Test H) (hb : RainsBudget B.op) :
    (trace (B.op * H.op)).re ≤ 1 := by
  obtain ⟨_,V,q,hv,hf,hq⟩ := h
  obtain ⟨U,p,hu,he⟩ := pt_spectral B
  have hh := (budget_iff hu he).mp hb
  rw [trace_mul_comm,← show partialTranspose (partialTranspose B.op) = B.op from rfl,
    pt_trace,he,hf,expectation]
  refine le_trans (sum_le_sum ?_) hh
  intro i _
  rw [signed_read]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_)
    (unitary_column_sum (mul_unitary (adjoint_unitary hv) hu) i).le)
  intro j _
  rw [abs_mul,abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (hq _)

def charge (X : Density d) (H : SpectralData d) :=
  (trace (X.mat * logOp H)).re / Real.log 2

theorem Test.lower {X : Density d} {v : ℝ} {H : SpectralData d} (h : Test H)
    (f : feasible X v) : charge X H ≤ v := by
  obtain ⟨A,B,ha,hb,hs,hv⟩ := f
  have hl := witness_lower A B H hs h.1 (ha ▸ X.normed) (h.bound hb)
  rw [ha] at hl
  exact hl.trans hv

theorem signed_add (U : Sq d) (p q : Wire d → ℝ) :
    signedOp U p + signedOp U q = signedOp U (fun i => p i + q i) := by
  simp only [signedOp,← Matrix.add_mul,← Matrix.mul_add,← diagonal_add,Complex.ofReal_add]

theorem log_tensor {H : SpectralData d} {K : SpectralData s} (h : Test H) (g : Test K) :
    logOp (tensor H K) = productMatrix (logOp H) (1 : Sq s) +
      productMatrix (1 : Sq d) (logOp K) := by
  unfold logOp
  rw [← signed_one K.orth,← signed_one H.orth,prod_op,prod_op,signed_add]
  congr 1
  funext i
  simp only [tensor,times,one_mul,mul_one]
  rw [Real.log_mul (h.1 _).ne' (g.1 _).ne']

end Rains

namespace Rains
open scoped ComplexOrder

theorem Test.permute {H : SpectralData i} (h : Test H) (e : Wire o ≃ Wire i)
    (he : LocalPermutation e) : Test (perm H e) := by
  obtain ⟨hh,U,p,hu,hp,hv⟩ := h
  refine ⟨fun j => hh (e j),U.submatrix e e,p ∘ e,unit_perm hu e,?_,fun j => hv (e j)⟩
  rw [perm_op,perm_pt _ _ he,hp,op_perm]

theorem charge_perm (X : Density i) (H : SpectralData i) (e : Wire o ≃ Wire i) :
    charge (X.permute e) (perm H e) = charge X H := by
  have ho : logOp (perm H e) = (logOp H).submatrix e e :=
    op_perm H.vec (fun j => Real.log (H.val j)) e
  unfold charge
  rw [ho,show (X.permute e).mat = X.mat.submatrix e e from rfl,submatrix_mul_equiv]
  exact congrArg (fun z : ℂ => z.re / Real.log 2) (reindex_trace e (X.mat * logOp H))

theorem trans_trace {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (M : Matrix J J ℂ) (N : Matrix I I ℂ) :
    trace (M.submatrix e e * N) = trace (M * N.submatrix e.symm e.symm) := by
  have hh : N = (N.submatrix e.symm e.symm).submatrix e e := by ext a b; simp
  conv_lhs => rw [hh,submatrix_mul_equiv]
  exact reindex_trace e (M * N.submatrix e.symm e.symm)

theorem last_expect {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (Q : Matrix J J ℂ)
    (X : Matrix (I × J) (I × J) ℂ) :
    trace (((1:Matrix I I ℂ) ⊗ₖ Q) * X) = trace (Q * traceOutLeft X) := by
  simp only [trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
    traceOutLeft,kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  simp

theorem charge_tensor (X : Density (tensorDim d s)) {H : SpectralData d} {K : SpectralData s}
    (h : Test H) (g : Test K) :
    charge X (tensor H K) = charge (baseState X) H + charge (spectator X) K := by
  let e := splitWireEquiv d s
  have h₁ : traceOutRight (X.mat.submatrix e.symm e.symm) = (baseState X).mat := by
    ext i j
    rw [baseState,discard_entry]
    rfl
  have h₂ : traceOutLeft (X.mat.submatrix e.symm e.symm) = (spectator X).mat := by
    ext i j
    simp only [spectator,conditionalBlock,one_mul]
    rfl
  unfold charge
  rw [log_tensor h g,trace_mul_comm,Matrix.add_mul,trace_add,productMatrix,productMatrix,trans_trace,
    trans_trace,amp_expect,last_expect,h₁,h₂,trace_mul_comm,trace_mul_comm (logOp K),
    Complex.add_re,add_div]

theorem charge_prod (X : Density d) (Y : Density s) {H : SpectralData d} {K : SpectralData s}
    (h : Test H) (g : Test K) :
    charge (productDensity X Y) (tensor H K) = charge X H + charge Y K := by
  have hb : baseState (productDensity X Y) = X := by
    apply Density.ext_mat
    ext i j
    rw [baseState,discard_entry]
    simp only [productDensity,productMatrix,submatrix_apply,Equiv.apply_symm_apply,kronecker_apply,
      ← mul_sum]
    change X.mat i j * trace Y.mat = _
    rw [Y.normed,mul_one]
  have hs : spectator (productDensity X Y) = Y := by
    apply Density.ext_mat
    ext i j
    simp only [spectator,conditionalBlock,Matrix.one_mul,trace,Matrix.diag,of_apply]
    change ∑ p, (productMatrix X.mat Y.mat) ((splitWireEquiv d s).symm (p,i))
      ((splitWireEquiv d s).symm (p,j)) = _
    simp only [productMatrix,submatrix_apply,Equiv.apply_symm_apply,kronecker_apply,← Finset.sum_mul]
    change trace X.mat * _ = _
    rw [X.normed,one_mul]
  rw [charge_tensor _ h g,hb,hs]

end Rains

namespace Rains
open scoped ComplexOrder

def certified (X : Density d) (v : ℝ) := ∃ H : SpectralData d, Test H ∧ charge X H = v

theorem certified.zero (X : Density d) : certified X 0 := by
  let H : SpectralData d := ⟨1,fun _ => 1,by simp [IsUnitary],fun _ => zero_le_one⟩
  have he : H.op = 1 := signed_one H.orth
  refine ⟨H,⟨fun _ => zero_lt_one,1,fun _ => 1,by simp [IsUnitary],?_,by simp⟩,?_⟩
  · rw [he,signed_one (by simp [IsUnitary])]
    ext i j
    simp [partialTranspose,Matrix.one_apply,Prod.ext_iff,eq_comm]
  simp [H,charge,logOp,signedOp]

theorem certified.permute {X : Density i} {v : ℝ} (h : certified X v)
    (e : Wire o ≃ Wire i) (he : LocalPermutation e) : certified (X.permute e) v := by
  obtain ⟨H,hh,rfl⟩ := h
  exact ⟨_,hh.permute e he,charge_perm X H e⟩

theorem certified.prod {X : Density d} {Y : Density s} {x y : ℝ}
    (h : certified X x) (g : certified Y y) : certified (productDensity X Y) (x+y) := by
  obtain ⟨H,hh,rfl⟩ := h
  obtain ⟨K,hk,rfl⟩ := g
  exact ⟨_,hh.tensor_test hk,charge_prod X Y hh hk⟩

theorem certified.power {X : Density d} {v : ℝ} (h : certified X v) (n : ℕ) :
    certified (tensorPowerDensity X n) (n*v) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact certified.zero _
  | succ n ih =>
    let e := (Squash.prepend d.1 n).prodCongr (Squash.prepend d.2 n)
    have hu := h.prod ih
    rw [← Squash.unstack_power] at hu
    have ht := hu.permute (o:=powerDim d (n+1)) (i:=tensorDim d (powerDim d n))
      e.symm ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ v]
    exact (Density.undo (tensorPowerDensity X (n+1)) (o:=tensorDim d (powerDim d n)) e) ▸ ht

theorem certified.lower {X : Density d} {v : ℝ} (h : certified X v) :
    v ≤ regularizedRains ⟨_,X⟩ := by
  apply inf
  intro n hn w hw
  obtain ⟨H,hh,he⟩ := h.power n
  apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  rw [mul_comm,← he]
  exact hh.lower hw

theorem certified.repeat {X : Density d} {v : ℝ} (h : certified (tensorPowerDensity X k) v)
    {l : ℕ} (u : Fin l ≃ Fin n × Fin k) :
    certified (tensorPowerDensity X l) (n*v) := by
  rw [assembled X u]
  exact (h.power n).permute _ ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

def Approximation : Prop :=
  ∀ {d} (X : Density d) (δ : ℝ), 0 < δ → ∃ n : ℕ, 0 < n ∧
    ∃ v : ℝ, certified (tensorPowerDensity X n) v ∧
      regularizedRains ⟨_,X⟩ - δ ≤ v / n

theorem dual_bound {X : Density d} {v : ℝ} (h : certified (tensorPowerDensity X n) v)
    (hn : 0 < n) : v / n ≤ regularizedRains ⟨_,X⟩ := by
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),mul_comm,← power]
  exact h.lower

end Rains

namespace Rains
open scoped ComplexOrder

def across (X : Density (tensorDim d s)) (n : ℕ) : Density (tensorDim (powerDim d n) (powerDim s n)) :=
  (tensorPowerDensity X n).permute (weave d s n).symm

theorem across_entry (X : Density (tensorDim d s)) (a b : Wire (powerDim d n))
    (i j : Wire (powerDim s n)) :
    (across X n).mat (joinWire (a,i)) (joinWire (b,j)) =
      ∏ t, X.mat (joinWire (wordWire d n a t,wordWire s n i t))
        (joinWire (wordWire d n b t,wordWire s n j t)) := by
  let e := splitWireEquiv (powerDim d n) (powerDim s n)
  change tensorPower X.mat n ((weave d s n).symm (e.symm (a,i)))
    ((weave d s n).symm (e.symm (b,j))) = _
  simp only [tensorPower_as_word,weave,e,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
  rfl

theorem across_base (X : Density (tensorDim d s)) (n : ℕ) :
    baseState (across X n) = tensorPowerDensity (baseState X) n := by
  apply Density.ext_mat
  ext a b
  rw [baseState,discard_entry]
  change ∑ j, (across X n).mat (joinWire (a,j)) (joinWire (b,j)) =
    tensorPower (baseState X).mat n a b
  simp only [tensorPower_as_word,baseState,discard_entry,across_entry]
  rw [Fintype.prod_sum]
  exact (wordWire s n).sum_comp (fun f => ∏ t, X.mat
    (joinWire (wordWire d n a t,f t)) (joinWire (wordWire d n b t,f t)))

theorem across_spec (X : Density (tensorDim d s)) (n : ℕ) :
    spectator (across X n) = tensorPowerDensity (spectator X) n := by
  apply Density.ext_mat
  ext a b
  simp only [spectator,conditionalBlock,Matrix.one_mul,trace,Matrix.diag,of_apply,
    tensorPowerDensity,tensorPower_as_word,across_entry]
  rw [Fintype.prod_sum]
  exact (wordWire d n).sum_comp (fun f => ∏ t, X.mat
    (joinWire (f t,wordWire s n a t)) (joinWire (f t,wordWire s n b t)))

theorem across_bound (X : Density (tensorDim d s)) {x y : ℝ}
    (h : certified (tensorPowerDensity (baseState X) n) x)
    (g : certified (tensorPowerDensity (spectator X) n) y) :
    x+y ≤ (n:ℝ) * regularizedRains ⟨_,X⟩ := by
  obtain ⟨H,hh,rfl⟩ := h
  obtain ⟨K,hk,rfl⟩ := g
  have hc : certified (across X n) (charge (across X n) (tensor H K)) :=
    ⟨_,hh.tensor_test hk,rfl⟩
  have he : regularizedRains ⟨_,across X n⟩ = (n:ℝ)*regularizedRains ⟨_,X⟩ :=
    (permute_eq (o:=tensorDim (powerDim d n) (powerDim s n)) (tensorPowerDensity X n)
      (weave d s n).symm ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
        ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩).trans (power X n)
  have hv := hc.lower.trans_eq he
  rwa [charge_tensor _ hh hk,across_base,across_spec] at hv

theorem strong (ha : Approximation) : Strong := by
  intro d s X
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨k,hk,x,hx,h₁⟩ := ha (baseState X) (δ/2) (half_pos hδ)
  obtain ⟨n,hn,y,hy,h₂⟩ := ha (spectator X) (δ/2) (half_pos hδ)
  have hx' := hx.repeat (n:=n) (l:=n*k) finProdFinEquiv.symm
  have hy' := hy.repeat (n:=k) (l:=n*k) (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))
  have h := across_bound X hx' hy'
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_mul] at h
  have hb : x/k + y/n ≤ regularizedRains ⟨_,X⟩ := by
    field_simp
    linarith only [h]
  linarith only [h₁,h₂,hb]

end Rains

namespace Rains
open scoped ComplexOrder

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem norm_distance (X Y : Density d) : ‖X.mat-Y.mat‖ ≤ 2 * traceDistance X.mat Y.mat := by
  obtain ⟨U,p,hu,_,he⟩ := density_diff_spectral X Y
  rw [traceDistance_eq_spectrum hu he,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),he]
  apply (Matrix.norm_le_iff (sum_nonneg fun i _ => abs_nonneg (p i))).mpr
  intro i j
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro k _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,norm_mul,norm_mul,norm_star,
    Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity) (unitary_entry_norm_le hu j k)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (unitary_entry_norm_le hu i k))

theorem continuous_value (H : SpectralData (powerDim d n)) :
    Continuous (fun X : Sq d =>
      (trace (tensorPower X n * logOp H)).re / Real.log 2 / (n:ℝ)) := by
  simp only [trace,Matrix.diag,Matrix.mul_apply,tensorPower_as_word]
  fun_prop

theorem lsc (ha : Approximation) : Squash.LowerSemi regularizedRains := by
  intro d Y δ hd
  obtain ⟨n,hn,v,⟨H,hh,rfl⟩,hv⟩ := ha Y (δ/2) (half_pos hd)
  obtain ⟨η,hη,hr⟩ := Metric.continuousAt_iff.mp
    ((continuous_value (d:=d) (n:=n) H).continuousAt (x:=Y.mat)) (δ/2) (half_pos hd)
  refine ⟨η/4,by positivity,?_⟩
  intro X hx
  have ht := hr (x:=X.mat) (by
    rw [dist_eq_norm]
    exact (norm_distance X Y).trans_lt (by linarith))
  rw [Real.dist_eq,abs_lt] at ht
  change -(δ/2) < charge (tensorPowerDensity X n) H / n -
    charge (tensorPowerDensity Y n) H / n ∧ _ at ht
  have hh' := dual_bound (X:=X) (n:=n) (v:=charge (tensorPowerDensity X n) H)
    ⟨H,hh,rfl⟩ hn
  linarith only [hv,ht.1,hh']

end Rains

namespace Rains
open scoped ComplexOrder

def AffineEval (f : Density d → ℝ) :=
  ∀ {k} (w : Fin k → ℝ) (X : Fin k → Density d) (Y : Density d),
    Y.mat = barycenter w X → f Y = ∑ j, w j * f (X j)

theorem affine_charge (H : SpectralData d) : AffineEval (fun X => charge X H) := by
  intro k w X Y he
  simp only [charge,he,barycenter,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,
    smul_eq_mul,Complex.re_sum,Complex.re_ofReal_mul,Finset.sum_div,mul_div_assoc]

def stack (X : Density d) (Y : Density (powerDim d n)) : Density (powerDim d (n+1)) :=
  (productDensity X Y).permute
    ((Squash.prepend d.1 n).prodCongr (Squash.prepend d.2 n)).symm

theorem stack_le (X : Density d) (Y : Density (powerDim d n)) :
    regularizedRains ⟨_,stack X Y⟩ ≤ regularizedRains ⟨_,X⟩ + regularizedRains ⟨_,Y⟩ :=
  (permute_le (o:=powerDim d (n+1)) (productDensity X Y)
    ((Squash.prepend d.1 n).prodCongr (Squash.prepend d.2 n)).symm
      ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩).trans (subadditive X Y)

theorem stack_power (X : Density d) (n : ℕ) :
    stack X (tensorPowerDensity X n) = tensorPowerDensity X (n+1) := by
  unfold stack
  rw [← Squash.unstack_power]
  exact Density.undo (o:=tensorDim d (powerDim d n)) _ _

theorem stack_affine {f : Density (powerDim d (n+1)) → ℝ} (hf : AffineEval f)
    (X : Density d) : AffineEval (fun Y : Density (powerDim d n) => f (stack X Y)) := by
  intro k w V Y he
  apply hf w (fun j => stack X (V j))
  ext a b
  let e : Wire (powerDim d (n+1)) ≃ Wire (tensorDim d (powerDim d n)) := ((Squash.prepend d.1 n).prodCongr (Squash.prepend d.2 n)).symm
  change productMatrix X.mat Y.mat (e a) (e b) = _
  rw [he]
  simp only [barycenter,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,productMatrix,
    submatrix_apply,kroneckerMap_apply,mul_sum]
  apply sum_congr rfl
  intro j _
  apply mul_left_comm

theorem stack_mix (X : Fin k → Density d) (Y : Density d) (w : Fin k → ℝ)
    (he : Y.mat = barycenter w X) (V : Density (powerDim d n)) :
    (stack Y V).mat = barycenter w (fun j => stack (X j) V) := by
  ext a b
  let e : Wire (powerDim d (n+1)) ≃ Wire (tensorDim d (powerDim d n)) := ((Squash.prepend d.1 n).prodCongr (Squash.prepend d.2 n)).symm
  change productMatrix Y.mat V.mat (e a) (e b) = _
  rw [he]
  simp only [barycenter,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,productMatrix,
    submatrix_apply,kroneckerMap_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  apply mul_assoc

theorem affine_power (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : Fin k → Density d) (Y : Density d) (he : Y.mat = barycenter w X)
    (n : ℕ) (f : Density (powerDim d n) → ℝ) (hf : AffineEval f)
    (c : ℝ) (hu : ∀ V, f V ≤ regularizedRains ⟨_,V⟩ + c) :
    f (tensorPowerDensity Y n) ≤ (n:ℝ) * (∑ j, w j * regularizedRains ⟨_,X j⟩) + c := by
  induction n generalizing c with
  | zero =>
    have h := hu (tensorPowerDensity Y 0)
    rw [power,Nat.cast_zero,zero_mul] at h
    rw [Nat.cast_zero,zero_mul]
    exact h
  | succ n ih =>
    rw [← stack_power,hf w _ _ (stack_mix X Y w he _)]
    let a := ∑ j, w j * regularizedRains ⟨_,X j⟩
    have hb (j : Fin k) : f (stack (X j) (tensorPowerDensity Y n)) ≤
        n * a + (regularizedRains ⟨_,X j⟩ + c) := by
      apply ih _ (stack_affine hf (X j))
      intro V
      exact (hu _).trans ((add_le_add (stack_le (X j) V) (le_refl c)).trans_eq (by ring))
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (hw j)).trans_eq ?_
    simp only [mul_add,sum_add_distrib,← sum_mul,hs,one_mul,Nat.cast_succ]
    change ↑n*a + (a+c) = _
    unfold a
    ring

theorem convex (ha : Approximation) (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) (X : Fin k → Density d) (Y : Density d) (he : Y.mat = barycenter w X) :
    regularizedRains ⟨_,Y⟩ ≤ ∑ j, w j * regularizedRains ⟨_,X j⟩ := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨n,hn,v,⟨H,hh,rfl⟩,hv⟩ := ha Y δ hδ
  apply sub_le_iff_le_add.mp
  refine hv.trans ((div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr ?_)
  have h := affine_power w hw hs X Y he n _ (affine_charge H) 0
    (fun V => by rw [add_zero]; exact certified.lower ⟨_,hh,rfl⟩)
  rwa [add_zero,mul_comm (n:ℝ)] at h

end Rains

namespace Rains
open scoped ComplexOrder

open Quantum
variable {L : Type} [Fintype L]

def Step (X : Density d) (p : L → ℝ) (Y : L → Density o) : Prop :=
  ∀ {s} (V : Density s) (v : ℝ), feasible (productDensity X V) v →
    ∃ c : L → ℝ, (∑ j, p j * c j) ≤ v ∧
      ∀ j, p j ≠ 0 → feasible (productDensity (Y j) V) (c j)

theorem assoc_prod (X : Density d) (Y : Density s) (Z : Density t) :
    (productDensity (productDensity X Y) Z).permute (regroup d s t) =
      productDensity X (productDensity Y Z) := by
  apply Density.ext_mat
  ext a b
  change productMatrix (productMatrix X.mat Y.mat) Z.mat (regroup d s t a) (regroup d s t b) =
    productMatrix X.mat (productMatrix Y.mat Z.mat) a b
  simp only [productMatrix,submatrix_apply,regroup,Equiv.trans_apply,Equiv.apply_symm_apply,
    kroneckerMap_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,
    Equiv.prodAssoc_symm_apply,Equiv.refl_apply,mul_assoc]

def exchangeFirst (A B C : Type) : A × B × C ≃ B × A × C :=
  ⟨fun i => (i.2.1,i.1,i.2.2),fun i => (i.2.1,i.1,i.2.2),fun _ => rfl,fun _ => rfl⟩

theorem shuffle_prod (X : Density d) (Y : Density s) (Z : Density t) {v : ℝ}
    (h : feasible (productDensity X (productDensity Y Z)) v) :
    feasible (productDensity Y (productDensity X Z)) v := by
  let e : Wire (tensorDim s (tensorDim d t)) ≃ Wire (tensorDim d (tensorDim s t)) :=
    (splitWireEquiv s (tensorDim d t)).trans
      (((Equiv.refl _).prodCongr (splitWireEquiv d t)).trans
      ((exchangeFirst _ _ _).trans
      (((Equiv.refl _).prodCongr (splitWireEquiv s t).symm).trans (splitWireEquiv d (tensorDim s t)).symm)))
  have he : productDensity Y (productDensity X Z) =
      (productDensity X (productDensity Y Z)).permute e := by
    apply Density.ext_mat
    ext a b
    change productMatrix Y.mat (productMatrix X.mat Z.mat) a b =
      productMatrix X.mat (productMatrix Y.mat Z.mat) (e a) (e b)
    simp only [productMatrix,submatrix_apply,e,Equiv.trans_apply,Equiv.apply_symm_apply,
      kroneckerMap_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.refl_apply]
    rw [mul_left_comm]
    rfl
  rw [he]
  exact h.permute e ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem front (X : Density d) (Y : Density s) (n : ℕ) {v : ℝ}
    (h : feasible (productDensity (tensorPowerDensity X (n+1)) Y) v) :
    feasible (productDensity X (productDensity (tensorPowerDensity X n) Y)) v := by
  let e : Wire (tensorDim d (powerDim d n)) ≃ Wire (powerDim d (n+1)) :=
    (Squash.prepend d.1 n).prodCongr (Squash.prepend d.2 n)
  have he : (productDensity (tensorPowerDensity X (n+1)) Y).permute (Squash.spectatorEquiv s e) =
      productDensity (Squash.unstack (tensorPowerDensity X (n+1))) Y := by
    apply Density.ext_mat
    ext a b
    let f := Squash.spectatorEquiv s e
    change productMatrix (tensorPower X.mat (n+1)) Y.mat (f a) (f b) = _
    simp only [f,Squash.spectatorEquiv,productDensity,productMatrix,submatrix_apply,
      Equiv.trans_apply,Equiv.apply_symm_apply,kroneckerMap_apply,
      Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.refl_apply]
    rfl
  have ht := h.permute _ (Squash.localSpectator s e ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩)
  rw [he,Squash.unstack_power] at ht
  rw [← assoc_prod]
  exact ht.permute _ (regroup_local _ _ _).1

theorem prod_lower (ha : Approximation) (X : Density d) (Y : Density s) :
    regularizedRains ⟨_,X⟩ + regularizedRains ⟨_,Y⟩ ≤
      regularizedRains ⟨_,productDensity X Y⟩ := by
  have hb : baseState (productDensity X Y) = X := by
    apply Density.ext_mat
    ext i j
    rw [baseState,discard_entry]
    simp only [productDensity,productMatrix,submatrix_apply,Equiv.apply_symm_apply,kronecker_apply,
      ← mul_sum]
    change X.mat i j * trace Y.mat = _
    rw [Y.normed,mul_one]
  have hs : spectator (productDensity X Y) = Y := by
    apply Density.ext_mat
    ext i j
    simp only [spectator,conditionalBlock,Matrix.one_mul,trace,Matrix.diag,of_apply]
    change ∑ p, (productMatrix X.mat Y.mat) ((splitWireEquiv d s).symm (p,i))
      ((splitWireEquiv d s).symm (p,j)) = _
    simp only [productMatrix,submatrix_apply,Equiv.apply_symm_apply,kronecker_apply,← Finset.sum_mul]
    change trace X.mat * _ = _
    rw [X.normed,one_mul]
  have hh := strong ha (productDensity X Y)
  rwa [hb,hs] at hh

theorem Step.iterate (ha : Approximation) {X : Density d} {p : L → ℝ} {Y : L → Density o}
    (h : Step X p Y) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (n : ℕ) (V : Density s) (v : ℝ) (hf : feasible (productDensity (tensorPowerDensity X n) V) v) :
    (n:ℝ) * (∑ j, p j * regularizedRains ⟨_,Y j⟩) + regularizedRains ⟨_,V⟩ ≤ v := by
  induction n generalizing s v with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_add]
    have hh := (prod_lower ha (tensorPowerDensity X 0) V)
    rw [power,Nat.cast_zero,zero_mul,zero_add] at hh
    have hw := lower (X:=productDensity (tensorPowerDensity X 0) V) one_pos (hf.pow 1 one_pos)
    simpa using hh.trans hw
  | succ n ih =>
    obtain ⟨c,hc,hf'⟩ := h _ v (front X V n hf)
    let a := ∑ j, p j * regularizedRains ⟨_,Y j⟩
    have he (j : L) : p j * (n*a + (regularizedRains ⟨_,Y j⟩ + regularizedRains ⟨_,V⟩)) ≤
        p j * c j := by
      by_cases hj : p j = 0
      · simp [hj]
      apply mul_le_mul_of_nonneg_left _ (hp j)
      exact (add_le_add (le_refl _) (prod_lower ha _ _)).trans
        (ih _ _ (shuffle_prod _ _ _ (hf' j hj)))
    refine le_trans ?_ ((sum_le_sum fun j _ => he j).trans hc)
    simp only [mul_add,sum_add_distrib,← sum_mul,hs,one_mul,Nat.cast_succ]
    unfold a
    linarith

end Rains

namespace Rains
open scoped ComplexOrder

open Quantum Vienna20.Operational.Squash
variable {L : Type} [Fintype L] [DecidableEq L]

theorem feasible.unit_right {X : Density d} {v : ℝ} (h : feasible X v) :
    feasible (productDensity X (tensorPowerDensity X 0)) v := by
  let : Unique (Fin (d.1^0)) := by rw [pow_zero]; infer_instance
  let : Unique (Fin (d.2^0)) := by rw [pow_zero]; infer_instance
  let f : Wire (tensorDim d (powerDim d 0)) ≃ Wire d :=
    (finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin d.1) (Fin (d.1^0)))).prodCongr
    (finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin d.2) (Fin (d.2^0))))
  have he : productDensity X (tensorPowerDensity X 0) = X.permute f := by
    apply Density.ext_mat
    ext a b
    change _ = X.mat (f a) (f b)
    simp [productDensity,productMatrix,tensorPowerDensity,tensorPower_as_word]
    rfl
  rw [he]
  exact h.permute _ ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

omit [DecidableEq L] in
theorem Step.average (ha : Approximation) {X : Density d} {p : L → ℝ} {Y : L → Density o}
    (h : Step X p Y) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    ∑ j, p j * regularizedRains ⟨_,Y j⟩ ≤ regularizedRains ⟨_,X⟩ := by
  apply Rains.inf
  intro n hn v hv
  have he := h.iterate ha hp hs n _ _ hv.unit_right
  rw [power,Nat.cast_zero,zero_mul,add_zero,mul_comm] at he
  exact (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr he

structure BranchBound : Prop where
  left : ∀ {L : Type} [Fintype L] [DecidableEq L] {a b c : ℕ} (X : Density (a,b))
    (M : L → Matrix (Fin c) (Fin a) ℂ), (∑ j, (M j)ᴴ * M j = 1) →
    ∀ (p : L → ℝ) (Y : L → Density (c,b)),
    (∀ j, lifted (M j) X.mat = (p j : ℂ) • (Y j).mat) → Step X p Y
  right : ∀ {L : Type} [Fintype L] [DecidableEq L] {a b c : ℕ} (X : Density (a,b))
    (M : L → Matrix (Fin c) (Fin b) ℂ), (∑ j, (M j)ᴴ * M j = 1) →
    ∀ (p : L → ℝ) (Y : L → Density (a,c)),
    (∀ j, ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) * X.mat *
      ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j)ᴴ = (p j : ℂ) • (Y j).mat) → Step X p Y

theorem alice_average (ha : Approximation) (hb : BranchBound) {a b c : ℕ} (X : Density (a,b)) (M : L → Matrix (Fin c) (Fin a) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) (p : L → ℝ) (Y : L → Density (c,b))
    (hy : ∀ j, lifted (M j) X.mat = (p j : ℂ) • (Y j).mat) :
    ∑ j, p j * regularizedRains ⟨_,Y j⟩ ≤ regularizedRains ⟨_,X⟩ := by
  obtain ⟨hp,hs⟩ := local_weights X.toOn M h p (fun j => (Y j).toOn) hy
  exact Step.average ha (hb.left X M h p Y hy) hp hs

theorem bob_average (ha : Approximation) (hb : BranchBound) {a b c : ℕ} (X : Density (a,b)) (M : L → Matrix (Fin c) (Fin b) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) (p : L → ℝ) (Y : L → Density (a,c))
    (hy : ∀ j, ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) * X.mat *
      ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j)ᴴ = (p j : ℂ) • (Y j).mat) :
    ∑ j, p j * regularizedRains ⟨_,Y j⟩ ≤ regularizedRains ⟨_,X⟩ := by
  have hc : ∑ j, ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j)ᴴ *
      ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) = 1 := by
    simp only [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,
      one_mul,sum_kronecker_right,h,one_kronecker_one]
  obtain ⟨hp,hs⟩ := weightsOn X.toOn _ hc p (fun j => (Y j).toOn) hy
  exact Step.average ha (hb.right X M h p Y hy) hp hs

end Rains

namespace Rains
open scoped ComplexOrder

open Quantum Vienna20.Operational.Squash

def TreeBound (T : Sq i → Sq o) :=
  ∀ X : Density i, ∃ Y : Density o, T X.mat = Y.mat ∧
    regularizedRains ⟨_,Y⟩ ≤ regularizedRains ⟨_,X⟩

theorem compose_branches (ha : Approximation) (M : Fin k → Matrix (Wire d) (Wire i) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1)
    (T : Fin k → Sq d → Sq o) (ht : ∀ j, LocalTree d o (T j)) (ih : ∀ j, TreeBound (T j))
    (hm : ∀ (X : Density i) (p : Fin k → ℝ) (Y : Fin k → Density d),
       (∀ j, M j * X.mat * (M j)ᴴ = (p j : ℂ) • (Y j).mat) →
       ∑ j, p j * regularizedRains ⟨_,Y j⟩ ≤ regularizedRains ⟨_,X⟩) :
    TreeBound (fun X => ∑ j, T j (M j * X * (M j)ᴴ)) := by
  intro X
  obtain ⟨p,Y,hp,hs,hy⟩ := normalize_all X M h
  choose Z hz hl using fun j => ih j (Y j)
  refine ⟨blend p hp hs Z,?_,(Rains.convex ha p hp hs Z _ rfl).trans ?_⟩
  · change _ = barycenter p Z
    unfold barycenter
    exact sum_congr rfl fun j _ => by rw [hy,local_smul (ht j),hz]
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j) (hp j)).trans (hm X p Y hy)

theorem local_tree (ha : Approximation) (hb : BranchBound) {T : Sq i → Sq o} (h : LocalTree i o T) : TreeBound T := by
  induction h with
  | relabel e he =>
    intro X
    exact ⟨_,rfl,Rains.permute_le X e he⟩
  | @alice a b c k o M h T ht ih =>
    exact compose_branches ha (i:=(a,b)) (d:=(c,b)) (fun j => amp (Fin b) (M j))
      (amp_complete (S:=Fin b) M h) T ht ih (fun X p Y => Rains.alice_average ha hb X M h p Y)
  | @bob a b c k o M h T ht ih =>
    have hc : ∑ j, ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j)ᴴ *
        ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) = 1 := by
      simp only [conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,
        one_mul,sum_kronecker_right,h,one_kronecker_one]
    exact compose_branches ha (i:=(a,b)) (d:=(a,c))
      (fun j => (1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) hc T ht ih (fun X p Y => Rains.bob_average ha hb X M h p Y)

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem local_mono (ha : Approximation) (hb : BranchBound)
    (K : Channel i o) (h : LOCC K) (X : Density i) :
    regularizedRains ⟨_,K.mapDensity X⟩ ≤ regularizedRains ⟨_,X⟩ := by
  obtain ⟨T,ht,he⟩ := h
  choose Y hy hv using fun n => Rains.local_tree ha hb (ht n) X
  let Z := K.mapDensity X
  have hc : Tendsto (fun n => (Y n).mat) atTop (𝓝 Z.mat) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    simp_rw [← hy]
    exact he _ _ _
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨η,hη,hr⟩ := Rains.lsc ha Z δ hδ
  have hz : Tendsto (fun n => ((Fintype.card (Wire o) : ℝ)^2 / 2) * ‖(Y n).mat - Z.mat‖)
      atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (hc.sub (tendsto_const_nhds (x:=Z.mat))).norm.const_mul ((Fintype.card (Wire o) : ℝ)^2 / 2)
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds hη)).exists
  exact sub_le_iff_le_add.mp ((hr _ ((traceDistance_le_entrywise _ _).trans (le_of_lt hn))).trans
    (hv n))

theorem complete_mono (ha : Approximation) (hb : BranchBound) (K : Channel i o) (h : LOCC K) :
    GainBound regularizedRains K 0 :=
  fun s X => sub_nonpos.mpr (Rains.local_mono ha hb (K.extend s) (LOCC_extend s h) X)

variable {L N : Type} [Fintype L] [Fintype N] [DecidableEq L] [DecidableEq N]

theorem product_average (ha : Approximation) (hb' : BranchBound) {a b : ℕ} (X : Density (a,b)) (U : L → Matrix (Fin a) (Fin a) ℂ)
    (V : N → Matrix (Fin b) (Fin b) ℂ)
    (hu : ∑ j, (U j)ᴴ * U j = 1) (hv : ∑ j, (V j)ᴴ * V j = 1)
    (p : L × N → ℝ) (Y : L × N → Density (a,b))
    (hy : ∀ j k, (U j ⊗ₖ V k) * X.mat * (U j ⊗ₖ V k)ᴴ = (p (j,k) : ℂ) • (Y (j,k)).mat) :
    ∑ j, p j * regularizedRains ⟨_,Y j⟩ ≤ regularizedRains ⟨_,X⟩ := by
  let P := fun j => amp (Fin b) (U j)
  let Q := fun k => (1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ V k
  choose Z hz using fun j => normalize_gram (gram_conj (P j) X.positive) X
  let q := fun j => (trace (P j * X.mat * (P j)ᴴ)).re
  have hq (j) : 0 ≤ q j := gram_trace_re_nonnegative (gram_conj (P j) X.positive)
  have he (j k) : (q j : ℂ) • (Q k * (Z j).mat * (Q k)ᴴ) = (p (j,k) : ℂ) • (Y (j,k)).mat := by
    have hm : Q k * P j = U j ⊗ₖ V k := by
      simp only [Q,P,amp,← mul_kronecker_mul,one_mul,mul_one]
    rw [← Matrix.smul_mul,← Matrix.mul_smul,← hy,← hm,conjTranspose_mul]
    change Q k * ((trace (P j * X.mat * (P j)ᴴ)).re • (Z j).mat) * (Q k)ᴴ = _
    rw [← Complex.coe_smul,← hz]
    simp only [Matrix.mul_assoc]
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (Rains.alice_average ha hb' X U hu q Z hz)
  apply sum_le_sum
  intro j _
  by_cases hj : q j = 0
  · have hp (k) : p (j,k) = 0 := by
      have hh := congrArg Matrix.trace (he j k)
      rw [hj,Complex.ofReal_zero,zero_smul,trace_zero,trace_smul,Density.normed,smul_eq_mul,
        mul_one] at hh
      exact Complex.ofReal_eq_zero.mp hh.symm
    simp [hj,hp]
  have hb (k) : Q k * (Z j).mat * (Q k)ᴴ =
      ((p (j,k) / q j : ℝ) : ℂ) • (Y (j,k)).mat := by
    rw [Complex.ofReal_div,div_eq_inv_mul, mul_smul,← he,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hj)]
  have hh := mul_le_mul_of_nonneg_left (Rains.bob_average ha hb' (Z j) V hv (fun k => p (j,k) / q j)
    (fun k => Y (j,k)) hb) (hq j)
  rw [mul_sum] at hh
  simpa only [← mul_assoc,mul_div_cancel₀ _ hj] using hh

theorem site_monotone (ha : Approximation) (hb : BranchBound) : SiteMonotone regularizedRains := by
  intro d s n X j u p Y h
  let U := fun b => localAmp s.1 (readLetter j u.1 b)
  let V := fun b => localAmp s.2 (readLetter j u.2 b)
  have hh (b : PairOutcome d) : wide (i:=powerDim d n) (d:=powerDim d n) s
      (measureSite j u b) = U b.1 ⊗ₖ V b.2 := by
    rw [site_product]
    exact wide_product s _ _
  refine Rains.product_average ha hb (a:=d.1^n*s.1) (b:=d.2^n*s.2) X U V
    (localAmp_complete _ _ (read_complete j u.1)) (localAmp_complete _ _ (read_complete j u.2))
    p Y ?_
  intro a b
  have hv := h (a,b)
  rw [branch_wide,hh] at hv
  exact hv


theorem measure (ha : Approximation) (hb : BranchBound) :
    AdditiveMeasure regularizedRains where
  nonneg := regularizedRains_nonneg
  zero := regularizedRains_separable
  localMono := Rains.local_mono ha hb
  completeMono := Rains.complete_mono ha hb
  convex := Rains.convex ha
  additive := Rains.power
  lsc := Rains.lsc ha
  subadditive := Rains.subadditive
  strong := strong_pairs (strong ha)
  oneSite := Rains.site_monotone ha hb

end Rains

namespace Rains
open scoped ComplexOrder

open Quantum Vienna20.Operational.Squash

structure LocalBound : Prop where
  left : ∀ {L : Type} [Fintype L] [DecidableEq L] {a b c : ℕ} (X : Density (a,b))
    (M : L → Matrix (Fin c) (Fin a) ℂ), (∑ j, (M j)ᴴ * M j = 1) →
    ∀ (p : L → ℝ) (Y : L → Density (c,b)),
    (∀ j, lifted (M j) X.mat = (p j : ℂ) • (Y j).mat) →
    ∀ v, feasible X v → ∃ c : L → ℝ, (∑ j, p j * c j) ≤ v ∧ ∀ j, p j ≠ 0 → feasible (Y j) (c j)
  right : ∀ {L : Type} [Fintype L] [DecidableEq L] {a b c : ℕ} (X : Density (a,b))
    (M : L → Matrix (Fin c) (Fin b) ℂ), (∑ j, (M j)ᴴ * M j = 1) →
    ∀ (p : L → ℝ) (Y : L → Density (a,c)),
    (∀ j, ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) * X.mat *
      ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j)ᴴ = (p j : ℂ) • (Y j).mat) →
    ∀ v, feasible X v → ∃ c : L → ℝ, (∑ j, p j * c j) ≤ v ∧ ∀ j, p j ≠ 0 → feasible (Y j) (c j)


theorem branch_product (X : Density i) (Y : Density o) (V : Density s)
    (M : Matrix (Wire o) (Wire i) ℂ) (p : ℝ) (he : M * X.mat * Mᴴ = (p:ℂ) • Y.mat) :
    wide s M * (productDensity X V).mat * (wide s M)ᴴ = (p:ℂ) • (productDensity Y V).mat := by
  simp only [wide,amp,productDensity,productMatrix,conjTranspose_submatrix,conjTranspose_kronecker,
    submatrix_mul_equiv,← mul_kronecker_mul,conjTranspose_one,one_mul,mul_one,he]
  ext a b
  simp only [submatrix_apply,kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem branches (h : LocalBound) : BranchBound where
  left := by
    intro L _ _ a b c X M hm p Y hy s V v hv
    refine h.left (a:=a*s.1) (b:=b*s.2) (c:=c*s.1) (productDensity X V)
      (fun j => localAmp s.1 (M j)) (localAmp_complete _ _ hm) p
      (fun j => productDensity (Y j) V) ?_ v hv
    intro j
    have ht := branch_product X (Y j) V (amp (Fin b) (M j)) (p j) (hy j)
    rw [wide_left] at ht
    exact ht
  right := by
    intro L _ _ a b c X M hm p Y hy s V v hv
    refine h.right (a:=a*s.1) (b:=b*s.2) (c:=c*s.2) (productDensity X V)
      (fun j => localAmp s.2 (M j)) (localAmp_complete _ _ hm) p
      (fun j => productDensity (Y j) V) ?_ v hv
    intro j
    have ht := branch_product X (Y j) V ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) (p j) (hy j)
    rw [wide_right] at ht
    exact ht

end Rains

namespace Rains
open scoped ComplexOrder

open Quantum Entropy
variable {L : Type} [Fintype L]

theorem op_psd (A : SpectralData d) : A.op.PosSemidef :=
  Squash.spectral_pos A.vec A.val A.pos

theorem exists_data {A : Sq d} (h : A.PosSemidef) : ∃ B : SpectralData d, B.op = A :=
  ⟨⟨h.isHermitian.eigenvectorUnitary,h.isHermitian.eigenvalues,
    ⟨Unitary.coe_star_mul_self _,Unitary.coe_mul_star_self _⟩,h.eigenvalues_nonneg⟩,
      h.isHermitian.spectral_theorem.symm⟩

theorem diag_transfer (U : Sq i) (p : Wire i → ℝ) (V : Sq o) (q : Wire o → ℝ)
    (M : Matrix (Wire o) (Wire i) ℂ) (hv : IsUnitary V)
    (h : signedOp V q = M * signedOp U p * Mᴴ) (j : Wire o) :
    q j = ∑ l, p l * Complex.normSq ((Uᴴ * Mᴴ * V) l j) := by
  let W := Uᴴ * Mᴴ * V
  have he : diagonal (fun a => (q a : ℂ)) = Wᴴ * diagonal (fun a => (p a : ℂ)) * W := by
    rw [← conjugate_pullback hv (diagonal _)]
    change Vᴴ * signedOp V q * V = _
    rw [h]
    simp only [W,signedOp,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hd := congrArg (fun N : Sq o => (N j j).re) he
  rw [diagonal_apply_eq,Complex.ofReal_re,Matrix.mul_apply,Complex.re_sum] at hd
  rw [hd]
  apply sum_congr rfl
  intro l _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_comm (star (W l j)),mul_assoc,
    Complex.re_ofReal_mul,mul_comm (star (W l j))]
  change p l * (W l j * (starRingEnd ℂ) (W l j)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re]

theorem diag_zero {A : SpectralData i} {C : SpectralData o} (M : Matrix (Wire o) (Wire i) ℂ)
    (he : C.op = M * A.op * Mᴴ) (j : Wire o) (hj : C.val j = 0) (l : Wire i) (hl : A.val l ≠ 0) :
    (A.vecᴴ * Mᴴ * C.vec) l j = 0 := by
  have hd := diag_transfer A.vec A.val C.vec C.val M C.orth he j
  rw [hj] at hd
  have hh := (sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (A.pos a) (Complex.normSq_nonneg _)).mp hd.symm l (mem_univ _)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hl)

theorem support_transfer {A B : SpectralData i} {C D : SpectralData o}
    (h : Supports A B) (M : Matrix (Wire o) (Wire i) ℂ)
    (hc : C.op = M * A.op * Mᴴ) (hd : D.op = M * B.op * Mᴴ) : Supports C D := by
  intro a b ha hb
  have he (l : Wire i) (hl : A.val l ≠ 0) : (A.vecᴴ * Mᴴ * D.vec) l b = 0 := by
    have hf : A.vecᴴ * Mᴴ * D.vec = (A.vecᴴ * B.vec) * (B.vecᴴ * Mᴴ * D.vec) := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc B.vec B.vecᴴ,B.orth.2,Matrix.one_mul]
    rw [hf,Matrix.mul_apply]
    apply sum_eq_zero
    intro j _
    by_cases hj : B.val j = 0
    · exact mul_eq_zero_of_left (Complex.normSq_eq_zero.mp (h l j hl hj)) _
    rw [diag_zero M hd b hb j hj,mul_zero]
  have hz : ∑ l, A.val l * Complex.normSq ((A.vecᴴ * Mᴴ * D.vec) l b) = 0 := by
    apply sum_eq_zero
    intro l _
    by_cases hl : A.val l = 0
    · rw [hl,zero_mul]
    rw [he l hl,map_zero,mul_zero]
  have h₂ : (readout D.vec C.op b) = 0 := by
    let W := A.vecᴴ * Mᴴ * D.vec
    have hw : D.vecᴴ * C.op * D.vec = Wᴴ * diagonal (fun j => (A.val j:ℂ)) * W := by
      rw [hc]
      simp only [W,SpectralData.op,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [readout,hw,Matrix.mul_apply,Complex.re_sum,← hz]
    apply sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_comm (star (W j b)),mul_assoc,
      Complex.re_ofReal_mul,mul_comm (star (W j b))]
    change A.val j * (W j b * (starRingEnd ℂ) (W j b)).re = _
    rw [Complex.mul_conj,Complex.ofReal_re]
  change readout D.vec (signedOp C.vec C.val) b = 0 at h₂
  rw [signed_read] at h₂
  have ht := (sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (C.pos j) (Complex.normSq_nonneg _)).mp h₂ a (mem_univ _)
  exact (mul_eq_zero.mp ht).resolve_left ha

end Rains

namespace Rains
open scoped ComplexOrder

open Quantum Entropy
variable {L : Type} [Fintype L]

theorem branch_read (U : Sq i) (p : Wire i → ℝ) (V : Sq o)
    (M : Matrix (Wire o) (Wire i) ℂ) (b : Wire o) :
    readout V (M * signedOp U p * Mᴴ) b =
      ∑ j, p j * Complex.normSq ((Uᴴ * Mᴴ * V) j b) := by
  let W := Uᴴ * Mᴴ * V
  have hw : Vᴴ * (M * signedOp U p * Mᴴ) * V = Wᴴ * diagonal (fun j => (p j:ℂ)) * W := by
    simp only [W,signedOp,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [readout,hw,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_comm (star (W j b)),mul_assoc,
    Complex.re_ofReal_mul,mul_comm (star (W j b))]
  change p j * (W j b * (starRingEnd ℂ) (W j b)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re]

theorem branch_mass (U : Sq i) (p : Wire i → ℝ) (V : Sq o) (q : Wire o → ℝ)
    (M : Matrix (Wire o) (Wire i) ℂ) (hv : IsUnitary V)
    (h : signedOp V q = M * signedOp U p * Mᴴ) :
    (∑ j, |q j|) ≤ (trace (M * signedOp U (fun a => |p a|) * Mᴴ)).re := by
  rw [← readout_sum hv]
  refine sum_le_sum fun j _ => ?_
  rw [diag_transfer U p V q M hv h j,branch_read]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun a _ => ?_)
  rw [abs_mul,abs_of_nonneg (Complex.normSq_nonneg _)]

def rescale (A : SpectralData d) (p : ℝ) (hp : 0 ≤ p) : SpectralData d :=
  ⟨A.vec,fun j => p * A.val j,A.orth,fun j => mul_nonneg hp (A.pos j)⟩

theorem rescale_op (A : SpectralData d) (p : ℝ) (hp : 0 ≤ p) :
    (rescale A p hp).op = (p:ℂ) • A.op := (Squash.spectral_scale _ _ _).symm

theorem zero_of_budget {V : Sq o} {q : Wire o → ℝ} {B : SpectralData o}
    (h : partialTranspose B.op = signedOp V q) (hz : ∑ j, |q j| = 0) : ∀ j, B.val j = 0 := by
  have hq : q = 0 := funext fun j => abs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _).mp hz j (mem_univ _))
  have hb : B.op = 0 := by
    rw [hq] at h
    have he : partialTranspose B.op = 0 := by simpa [signedOp] using h
    exact congrArg partialTranspose he
  have hm := B.mass
  rw [hb,trace_zero,Complex.zero_re] at hm
  exact fun j => (sum_eq_zero_iff_of_nonneg fun j _ => B.pos j).mp hm j (mem_univ _)

theorem branch_budget {B : SpectralData i} (D : L → SpectralData o)
    (K : L → Matrix (Wire o) (Wire i) ℂ) (hk : ∑ j, (K j)ᴴ * K j = 1)
    (h : RainsBudget B.op) (he : ∀ j, partialTranspose (D j).op = K j * partialTranspose B.op * (K j)ᴴ) :
    ∃ q : L → ℝ, (∀ j, 0 ≤ q j) ∧ (∑ j, q j) ≤ 1 ∧
      (∀ j, q j = 0 → ∀ l, (D j).val l = 0) ∧
      ∀ j, 0 < q j → RainsBudget ((((q j)⁻¹:ℝ) : ℂ) • (D j).op) := by
  obtain ⟨U,p,hu,hp⟩ := pt_spectral B
  choose V v hv hf using fun j => pt_spectral (D j)
  refine ⟨fun j => ∑ l, |v j l|,fun _ => sum_nonneg fun _ _ => abs_nonneg _,?_,
    fun j => zero_of_budget (hf j),?_⟩
  · let W := signedOp U (fun a => |p a|)
    have ht : ∑ j, (trace (K j * W * (K j)ᴴ)).re = ∑ a, |p a| := by
      rw [← Complex.re_sum,← trace_sum]
      change (trace (krausMap K W)).re = _
      rw [krausMap_trace_preserving K hk]
      unfold W signedOp
      rw [trace_mul_cycle,hu.1,one_mul,trace_diagonal,Complex.re_sum]
      simp
    refine (sum_le_sum ?_).trans (ht.le.trans ((budget_iff hu hp).mp h))
    intro j _
    exact branch_mass U p (V j) (v j) (K j) (hv j) (by rw [← hf j,← hp,he j])
  intro j hj
  let r := ∑ l, |v j l|
  have hb : partialTranspose (((r⁻¹:ℝ):ℂ) • (D j).op) =
      signedOp (V j) (fun a => r⁻¹ * v j a) := by
    change ((r⁻¹:ℝ):ℂ) • partialTranspose (D j).op = _
    rw [hf j]
    exact Squash.spectral_scale _ _ _
  apply (budget_iff (hv j) hb).mpr
  simp only [abs_mul,abs_inv,abs_of_pos (show 0 < r from hj),← mul_sum]
  exact (inv_mul_cancel₀ hj.ne').le

end Rains

namespace Rains
open scoped ComplexOrder

open Quantum Entropy
variable {L : Type} [Fintype L]

def adjointSum (M : L → Matrix (Wire o) (Wire i) ℂ) (N : L → Sq o) : Sq i :=
  ∑ j, (M j)ᴴ * N j * M j

theorem adjoint_star (M : L → Matrix (Wire o) (Wire i) ℂ) (N : L → Sq o) :
    (adjointSum M N)ᴴ = adjointSum M (fun j => (N j)ᴴ) := by
  simp only [adjointSum,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem adjoint_trace (M : L → Matrix (Wire o) (Wire i) ℂ) (N : L → Sq o) (X : Sq i) :
    (trace (X * adjointSum M N)).re =
      ∑ j, (trace ((M j * X * (M j)ᴴ) * N j)).re := by
  rw [adjointSum,Matrix.mul_sum,trace_sum,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [← Matrix.mul_assoc X,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem schwarz_identity (M : L → Matrix (Wire o) (Wire i) ℂ) (N : L → Sq o)
    (h : ∑ j, (M j)ᴴ * M j = 1) :
    adjointSum M (fun j => (N j)ᴴ * N j) - (adjointSum M N)ᴴ * adjointSum M N =
    ∑ j, (N j * M j - M j * adjointSum M N)ᴴ * (N j * M j - M j * adjointSum M N) := by
  let U := adjointSum M N
  have he (j) : (N j * M j - M j * U)ᴴ * (N j * M j - M j * U) =
      ((M j)ᴴ * ((N j)ᴴ * N j) * M j - ((M j)ᴴ * N j * M j)ᴴ * U) -
      (Uᴴ * ((M j)ᴴ * N j * M j) - Uᴴ * ((M j)ᴴ * M j) * U) := by
    simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  change _ = ∑ j, (N j * M j - M j * U)ᴴ * (N j * M j - M j * U)
  simp only [he,sum_sub_distrib,← Matrix.sum_mul,← Matrix.mul_sum,h,Matrix.mul_one,
    ← conjTranspose_sum]
  change _ = (_ - Uᴴ * U) - (Uᴴ * U - Uᴴ * U)
  rw [sub_self,sub_zero]
  rfl

theorem schwarz (M : L → Matrix (Wire o) (Wire i) ℂ) (N : L → Sq o)
    (h : ∑ j, (M j)ᴴ * M j = 1) (A : SpectralData i) :
    (trace (A.op * ((adjointSum M N)ᴴ * adjointSum M N))).re ≤
    (trace (A.op * adjointSum M (fun j => (N j)ᴴ * N j))).re := by
  rw [← sub_nonneg,← Complex.sub_re,← trace_sub,← Matrix.mul_sub,schwarz_identity M N h,
    Matrix.mul_sum,trace_sum,Complex.re_sum]
  exact sum_nonneg fun j _ => gram_trace_product _ _ (Squash.gram_of_psd (op_psd A))
    (Squash.gram_of_psd (posSemidef_conjTranspose_mul_self _))

theorem cost_transfer (M : L → Matrix (Wire o) (Wire i) ℂ) (N : L → Sq o)
    (h : ∑ j, (M j)ᴴ * M j = 1) (A B : SpectralData i)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (∑ j, cost (M j * A.op * (M j)ᴴ) (M j * B.op * (M j)ᴴ) t (N j)) ≤
      cost A.op B.op t (adjointSum M N) := by
  have ha := schwarz M (fun j => (N j)ᴴ) h A
  rw [← adjoint_star,conjTranspose_conjTranspose] at ha
  simp only [conjTranspose_conjTranspose] at ha
  have hb := schwarz M N h B
  simp only [cost,sum_sub_distrib,← mul_sum]
  rw [adjoint_trace M N]
  rw [adjoint_trace] at ha hb
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2.le)))
    (mul_le_mul_of_nonneg_left hb ht.1.le)

end Rains

namespace Rains
open scoped ComplexOrder

open Quantum Entropy
variable {L : Type} [Fintype L]

theorem cost_bound (A B : SpectralData i) (N : Sq i) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    cost A.op B.op t N ≤ (trace A.op).re + t * derivative (reprS A) (reprS B) t := by
  have he := cost_difference (reprS A) (reprS B) N ht
  refine le_trans ?_ he.le
  refine le_add_of_nonneg_right (sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (A.pos a))
      (mul_nonneg ht.1.le (B.pos b))) (Complex.normSq_nonneg _))

theorem optimal_cost (A B : SpectralData i) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    cost A.op B.op t (optimizer (reprS A) (reprS B) t) =
    (trace A.op).re + t * derivative (reprS A) (reprS B) t := by
  have hu := cost_difference (reprS A) (reprS B) (optimizer (reprS A) (reprS B) t) ht
  simp only [sub_self,map_zero,mul_zero,sum_const_zero,add_zero] at hu
  exact hu

theorem deriv_branches (M : L → Matrix (Wire o) (Wire i) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) (A B : SpectralData i) (C D : L → SpectralData o)
    (hc : ∀ j, (C j).op = M j * A.op * (M j)ᴴ) (hd : ∀ j, (D j).op = M j * B.op * (M j)ᴴ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∑ j, derivative (reprS (C j)) (reprS (D j)) t ≤ derivative (reprS A) (reprS B) t := by
  have hz : ∑ j, (trace (C j).op).re = (trace A.op).re := by
    simp only [hc,← Complex.re_sum,← trace_sum]
    exact congrArg Complex.re (krausMap_trace_preserving M h A.op)
  let N := fun j => optimizer (reprS (C j)) (reprS (D j)) t
  apply le_of_mul_le_mul_left _ ht.1
  apply le_of_add_le_add_left (a:=(trace A.op).re)
  refine le_trans ?_ ((cost_transfer M N h A B ht).trans (cost_bound _ _ _ ht))
  rw [← hz,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← hc j,← hd j]
  exact (optimal_cost (C j) (D j) ht).ge

theorem data_processing (M : L → Matrix (Wire o) (Wire i) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) (A B : SpectralData i) (C D : L → SpectralData o)
    (hc : ∀ j, (C j).op = M j * A.op * (M j)ᴴ) (hd : ∀ j, (D j).op = M j * B.op * (M j)ᴴ)
    (hs : Supports A B) :
    ∑ j, relativeEntropy (C j) (D j) ≤ relativeEntropy A B := by
  have hv (j) := compatible_repr (support_transfer hs (M j) (hc j) (hd j))
  let f := fun t => path (reprS A) (reprS B) t - ∑ j, path (reprS (C j)) (reprS (D j)) t
  have hx (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (derivative (reprS A) (reprS B) t -
        ∑ j, derivative (reprS (C j)) (reprS (D j)) t) t :=
    (path_deriv (compatible_repr hs) ht).sub (HasDerivAt.fun_sum fun j _ => path_deriv (hv j) ht)
  have hf : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hx t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hx t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hx t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr (deriv_branches M h A B C D hc hd ht)
  have hh := hf (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [path_repr,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  simpa [f,path_zero] using hh

end Rains

namespace Rains
open scoped ComplexOrder

open Quantum Entropy
variable {L : Type} [Fintype L]

theorem support_normalize {A B : SpectralData d} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : Supports (rescale A p hp.le) B) :
    Supports A (rescale B q⁻¹ (by positivity)) := by
  intro a b ha hb
  exact hs a b (mul_ne_zero hp.ne' ha) ((mul_eq_zero.mp hb).resolve_left (inv_ne_zero hq.ne'))

theorem rescale_entropy (X : Density d) (B : SpectralData d) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : Supports (rescale (spectrum X) p hp.le) B) :
    relativeEntropy (rescale (spectrum X) p hp.le) B =
      p * relativeEntropy (spectrum X) (rescale B q⁻¹ (by positivity)) +
        p * (Real.log p - Real.log q) / Real.log 2 := by
  let A := spectrum X
  let C := rescale B q⁻¹ (by positivity)
  have ht (a b) : term (rescale A p hp.le) B a b =
      p * term A C a b + prob A B a b * (p * (Real.log p - Real.log q)) := by
    have he : overlaps (rescale A p hp.le) B a b = overlaps A B a b := rfl
    have hf : overlaps A C a b = overlaps A B a b := rfl
    unfold term prob
    rw [he,hf]
    by_cases ha : A.val a = 0
    · simp [rescale,ha]
    by_cases hb : B.val b = 0
    · have hz : overlaps A B a b = 0 := hs a b (mul_ne_zero hp.ne' ha) hb
      simp [hz]
    simp only [C,rescale,Real.log_mul hp.ne' ha,Real.log_mul (inv_ne_zero hq.ne') hb,Real.log_inv]
    ring
  change (∑ a, ∑ b, term (rescale A p hp.le) B a b) / Real.log 2 =
    p * ((∑ a, ∑ b, term A C a b) / Real.log 2) + _
  simp only [ht,sum_add_distrib,← mul_sum,← sum_mul,prob_sum A B (spectrum_mass X),one_mul,
    add_div,mul_div_assoc]

theorem branch_nonzero (X : Density d) (B : SpectralData d) {p : ℝ} (hp : 0 < p)
    (hs : Supports (rescale (spectrum X) p hp.le) B) : ¬ ∀ l, B.val l = 0 := by
  intro hz
  have he : ∑ j, ∑ k, prob (spectrum X) B j k = 0 := by
    refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
    by_cases h : (spectrum X).val j = 0
    · simp [prob,h]
    exact mul_eq_zero_of_left (hs j k (mul_ne_zero hp.ne' h) (hz k)) _
  rw [prob_sum _ _ (spectrum_mass X)] at he
  exact one_ne_zero he

theorem branch_cost (X : Density d) (B : SpectralData d) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : Supports (rescale (spectrum X) p hp) B)
    (hz : q = 0 → ∀ l, B.val l = 0)
    (hb : 0 < q → RainsBudget (((q⁻¹:ℝ):ℂ) • B.op)) :
    ∃ c : ℝ, p*c + (p-q)/Real.log 2 ≤ relativeEntropy (rescale (spectrum X) p hp) B ∧
      (p ≠ 0 → feasible X c) := by
  rcases hp.eq_or_lt with h | h
  · subst p
    refine ⟨0,?_,fun h => (h rfl).elim⟩
    simp only [relativeEntropy,rescale,zero_mul,mul_zero,sum_const_zero,zero_div,zero_add]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) log_two_pos.le
  have hq' : 0 < q := lt_of_le_of_ne hq fun he => branch_nonzero X B h hs (hz he.symm)
  let D := rescale B q⁻¹ (by positivity)
  refine ⟨relativeEntropy (spectrum X) D,?_,fun _ =>
    ⟨spectrum X,D,spectrum_op X,?_,support_normalize h hq' hs,le_rfl⟩⟩
  · rw [rescale_entropy X B h hq' hs]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (log_tangent h hq') log_two_pos.le)
  rw [show D.op = _ from rescale_op _ _ _]
  exact hb hq'

theorem average_data (A B : SpectralData i) (M K : L → Matrix (Wire o) (Wire i) ℂ)
    (hm : ∑ j, (M j)ᴴ * M j = 1) (hk : ∑ j, (K j)ᴴ * K j = 1)
    (p : L → ℝ) (Y : L → Density o) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (hy : ∀ j, M j * A.op * (M j)ᴴ = (p j:ℂ) • (Y j).mat)
    (he : ∀ j, partialTranspose (M j * B.op * (M j)ᴴ) = K j * partialTranspose B.op * (K j)ᴴ)
    (hb : RainsBudget B.op) (ha : Supports A B) :
    ∃ c : L → ℝ, (∑ j, p j * c j) ≤ relativeEntropy A B ∧ ∀ j, p j ≠ 0 → feasible (Y j) (c j) := by
  let C := fun j => rescale (spectrum (Y j)) (p j) (hp j)
  have hc (j) : (C j).op = M j * A.op * (M j)ᴴ := by
    rw [hy,show (C j).op = _ from rescale_op _ _ _,spectrum_op]
  choose D hd using fun j => exists_data ((op_psd B).mul_mul_conjTranspose_same (M j))
  obtain ⟨q,hq,hmass,hz,hb'⟩ := branch_budget D K hk hb (fun j => by rw [hd,he])
  choose c hcost hfeas using fun j => branch_cost (Y j) (D j) (hp j) (hq j)
    (support_transfer ha (M j) (hc j) (hd j)) (hz j) (hb' j)
  refine ⟨c,?_,hfeas⟩
  have hh := sum_le_sum (s:=univ) fun j _ => hcost j
  rw [sum_add_distrib,← Finset.sum_div,sum_sub_distrib,hs] at hh
  exact (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hmass) log_two_pos.le)).trans
    (hh.trans (data_processing M hm A B C D hc hd ha))

end Rains

namespace Rains
open scoped ComplexOrder

open Quantum Entropy
variable {L : Type} [Fintype L]

open Vienna20.Operational.Squash
variable {a b c : ℕ}

def rightOp (a : ℕ) (M : Matrix (Fin c) (Fin b) ℂ) :=
  (1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M

def conjugate (M : Matrix (Fin c) (Fin b) ℂ) : Matrix (Fin c) (Fin b) ℂ :=
  fun i j => star (M i j)

theorem conjugate_complete (M : L → Matrix (Fin c) (Fin b) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) :
    ∑ j, (conjugate (M j))ᴴ * conjugate (M j) = 1 := by
  ext i j
  have he := congrArg (fun P : Matrix (Fin b) (Fin b) ℂ => P j i) h
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] at he
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,conjugate,star_star,
    Matrix.one_apply]
  rw [show (if i = j then (1:ℂ) else 0) = (if j = i then 1 else 0) by simp [eq_comm],← he]
  exact sum_congr rfl fun l _ => sum_congr rfl fun u _ => mul_comm _ _

theorem right_complete (a : ℕ) (M : L → Matrix (Fin c) (Fin b) ℂ)
    (h : ∑ j, (M j)ᴴ * M j = 1) :
    ∑ j, (rightOp a (M j))ᴴ * rightOp a (M j) = 1 := by
  simp only [rightOp,conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,
      one_mul,sum_kronecker_right,h,one_kronecker_one]

theorem pt_left (X : Sq (a,b)) (M : Matrix (Fin c) (Fin a) ℂ) :
    partialTranspose (d:=(c,b)) (lifted M X) = lifted M (partialTranspose X) := by
  ext ⟨u,v⟩ ⟨l,r⟩
  simp only [partialTranspose,lifted_entry]

theorem right_entry (X : Sq (a,b)) (M : Matrix (Fin c) (Fin b) ℂ)
    (u l : Fin a) (v r : Fin c) :
    (rightOp a M * X * (rightOp a M)ᴴ) (u,v) (l,r) =
      ∑ j, (∑ i, M v i * X (u,i) (l,j)) * star (M r j) := by
  let e := Equiv.prodComm (Fin b) (Fin a)
  let f := Equiv.prodComm (Fin c) (Fin a)
  have hm : amp (Fin a) M = (rightOp a M).submatrix f e := by
    ext x y
    exact mul_comm _ _
  have he := lifted_entry M (X.submatrix e e) v r u l
  rw [lifted,hm,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv] at he
  exact he

theorem pt_right (X : Sq (a,b)) (M : Matrix (Fin c) (Fin b) ℂ) :
    partialTranspose (d:=(a,c)) (rightOp a M * X * (rightOp a M)ᴴ) =
    rightOp a (conjugate M) * partialTranspose X * (rightOp a (conjugate M))ᴴ := by
  ext ⟨u,v⟩ ⟨l,r⟩
  change (rightOp a M * X * (rightOp a M)ᴴ) (u,r) (l,v) = _
  rw [right_entry,right_entry]
  simp only [Finset.sum_mul,conjugate,star_star,partialTranspose]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem local_data [DecidableEq L] (X : Density i) (p : L → ℝ) (Y : L → Density o)
    (M K : L → Matrix (Wire o) (Wire i) ℂ)
    (hm : ∑ j, (M j)ᴴ * M j = 1) (hk : ∑ j, (K j)ᴴ * K j = 1)
    (hy : ∀ j, M j * X.mat * (M j)ᴴ = (p j:ℂ) • (Y j).mat)
    (he : ∀ j B, partialTranspose (M j * B * (M j)ᴴ) = K j * partialTranspose B * (K j)ᴴ)
    (v : ℝ) (hv : feasible X v) :
    ∃ c : L → ℝ, (∑ j, p j * c j) ≤ v ∧ ∀ j, p j ≠ 0 → feasible (Y j) (c j) := by
  obtain ⟨A,B,hx,hb,hs,hr⟩ := hv
  obtain ⟨hp,ht⟩ := weightsOn X.toOn M hm p (fun j => (Y j).toOn) hy
  obtain ⟨c,hc,hf⟩ := average_data A B M K hm hk p Y hp ht
    (by rw [hx]; exact hy) (fun j => he j B.op) hb hs
  exact ⟨c,hc.trans hr,hf⟩

theorem local_bound : LocalBound where
  left := by
    intro L _ _ a b c X M hm p Y hy
    have he := amp_complete (S:=Fin b) M hm
    exact local_data X p Y _ _ he he hy (fun j B => pt_left B (M j))
  right := by
    intro L _ _ a b c X M hm p Y hy
    have ht := right_complete a (fun j => conjugate (M j)) (conjugate_complete M hm)
    exact local_data X p Y _ _ (right_complete a M hm) ht hy (fun j B => pt_right B (M j))

theorem measure_of_approximation (ha : Approximation) : AdditiveMeasure regularizedRains :=
  Rains.measure ha (branches local_bound)

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def Full (A : SpectralData d) := ∀ j, 0 < A.val j

def value (X : Sq d) (A : SpectralData d) := (trace (X * logOp A)).re

theorem self_read (A : SpectralData d) (j : Wire d) :
    readout A.vec A.op j = A.val j := by
  unfold readout SpectralData.op
  rw [conjugate_pullback A.orth,diagonal_apply_eq,Complex.ofReal_re]

theorem read_nonneg {X : Sq d} (hx : X.PosSemidef) (V : Sq d) (j : Wire d) :
    0 ≤ readout V X j := by
  have hp := (hx.conjTranspose_mul_mul_same V).diag_nonneg (i:=j)
  exact (Complex.nonneg_iff.mp hp).1

theorem read_pos {A : SpectralData d} (ha : Full A) {V : Sq d} (hv : IsUnitary V) (j : Wire d) :
    0 < readout V A.op j := by
  by_contra! he
  have hz := le_antisymm he (read_nonneg (op_psd A) V j)
  change readout V (signedOp A.vec A.val) j = 0 at hz
  rw [signed_read] at hz
  have hu := unitary_column_sum (mul_unitary (adjoint_unitary A.orth) hv) j
  have hzero : ∑ l, Complex.normSq ((A.vecᴴ * V) l j) = 0 := by
    refine sum_eq_zero fun l _ => ?_
    have hh := (sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (A.pos k) (Complex.normSq_nonneg _)).mp hz l (mem_univ _)
    exact (mul_eq_zero.mp hh).resolve_left (ha l).ne'
  exact zero_ne_one (hzero.symm.trans hu)

theorem read_smul (U X : Sq d) (r : ℝ) (j : Wire d) :
    readout U (r • X) j = r * readout U X j := by
  simp only [readout,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Complex.real_smul,
    Complex.re_ofReal_mul]

theorem read_add (U X Y : Sq d) (j : Wire d) :
    readout U (X+Y) j = readout U X j + readout U Y j := by
  simp only [readout,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Complex.add_re]

theorem read_le {X Y : Sq d} (h : (Y-X).PosSemidef) (U : Sq d) (j : Wire d) :
    readout U X j ≤ readout U Y j := by
  have hh := read_nonneg h U j
  simpa only [readout,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,Complex.sub_re,sub_nonneg] using hh

theorem full_mix {A B : SpectralData d} (ha : Full A) (hb : Full B) {a b : ℝ}
    (h₁ : 0 ≤ a) (h₂ : 0 ≤ b) (h₃ : a+b=1) :
    ∃ C : SpectralData d, C.op = a • A.op + b • B.op ∧ Full C := by
  have hm : (a • A.op + b • B.op).PosSemidef := by
    simpa only [Complex.coe_smul] using
      (Squash.psd_scale (op_psd A) h₁).add (Squash.psd_scale (op_psd B) h₂)
  obtain ⟨C,hc⟩ := exists_data hm
  refine ⟨C,hc,fun j => ?_⟩
  rw [← self_read C j,hc,read_add,read_smul,read_smul]
  have hu := read_pos ha C.orth j
  have hv := read_pos hb C.orth j
  rcases h₁.eq_or_lt with h|h
  · rw [← h,zero_add] at h₃
    simpa [← h,h₃] using hv
  exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg h₂ hv.le)

theorem value_formula (X : Sq d) (A : SpectralData d) :
    value X A = ∑ j, readout A.vec X j * Real.log (A.val j) := expectation _ _ _

theorem value_diag (A : SpectralData d) :
    value A.op A = ∑ i, A.val i * Real.log (A.val i) := by
  rw [value_formula]
  simp only [self_read]

theorem path_value (A B : SpectralData d) :
    path (reprS A) (reprS B) 1 = value A.op A - value A.op B := by
  simp only [path,mix,sub_self,zero_mul,zero_add,one_mul,mul_sub,sum_sub_distrib]
  rw [value_diag,value_formula]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [← sum_mul,← mul_sum,weight_row,mul_one]; rfl
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_mul,weight_diag]; rfl

theorem Full.support {B : SpectralData d} (h : Full B) (A : SpectralData d) : Supports A B :=
  fun _ j _ hj => ((h j).ne' hj).elim

theorem relative_value (A B : SpectralData d) :
    relativeEntropy A B = (value A.op A - value A.op B) / Real.log 2 := by
  rw [path_repr,path_value]

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem mix_derivative (A B C D : SpectralData d) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (ho : (C.op - (a • B.op + b • D.op)).PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    derivative (reprS A) (reprS C) t ≤
      a * derivative (reprS A) (reprS B) t + b * derivative (reprS A) (reprS D) t := by
  let N := optimizer (reprS A) (reprS C) t
  have hn : 0 ≤ (trace ((C.op - (a • B.op + b • D.op)) * (Nᴴ * N))).re :=
    gram_trace_product _ _ (Squash.gram_of_psd ho)
      (Squash.gram_of_psd (posSemidef_conjTranspose_mul_self _))
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,trace_sub,trace_add,trace_smul,
    Complex.sub_re,Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul] at hn
  have he : cost A.op C.op t N ≤ a * cost A.op B.op t N + b * cost A.op D.op t N := by
    let z := 2 * (trace (A.op * N)).re - (1-t) * (trace (A.op * (N * Nᴴ))).re
    have hz : (a+b) * z = z := by rw [hs,one_mul]
    unfold z at hz
    unfold cost
    linarith only [hz,mul_nonneg ht.1.le hn]
  have hh := he.trans (add_le_add (mul_le_mul_of_nonneg_left (cost_bound A B N ht) ha)
    (mul_le_mul_of_nonneg_left (cost_bound A D N ht) hb))
  rw [show cost A.op C.op t N = _ from optimal_cost A C ht] at hh
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [hh,congrArg (fun x : ℝ => x * (trace A.op).re) hs]

theorem value_mix (A B C D : SpectralData d) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hB : Supports A B) (hC : Supports A C) (hD : Supports A D)
    (ho : (C.op - (a • B.op + b • D.op)).PosSemidef) :
    a * value A.op B + b * value A.op D ≤ value A.op C := by
  let f := fun t => a * path (reprS A) (reprS B) t + b * path (reprS A) (reprS D) t -
    path (reprS A) (reprS C) t
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (a * derivative (reprS A) (reprS B) t + b * derivative (reprS A) (reprS D) t -
        derivative (reprS A) (reprS C) t) t :=
    (((path_deriv (compatible_repr hB) ht).const_mul a).add
      ((path_deriv (compatible_repr hD) ht).const_mul b)).sub (path_deriv (compatible_repr hC) ht)
  have hf : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr (mix_derivative A B C D ha hb hs ho ht)
  have h := hf (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [f,path_zero,path_value,mul_zero,add_zero,sub_zero] at h
  linarith only [h,congrArg (fun x : ℝ => x * value A.op A) hs]

theorem value_mono (A B C : SpectralData d) (hb : Supports A B) (hc : Full C)
    (h : (C.op - B.op).PosSemidef) : value A.op B ≤ value A.op C := by
  simpa only [one_mul,zero_mul,add_zero] using value_mix A B C B zero_le_one le_rfl
    (add_zero 1) hb (hc.support A) hb (by simpa only [one_smul,zero_smul,add_zero] using h)

theorem value_scale (X : Density d) (A : SpectralData d) (ha : Supports (spectrum X) A)
    {r : ℝ} (hr : 0 < r) :
    value X.mat (rescale A r hr.le) = Real.log r + value X.mat A := by
  have hz (j) (hj : A.val j = 0) : readout A.vec X.mat j = 0 := by
    rw [← spectrum_op X]
    change readout A.vec (signedOp _ _) j = _
    rw [signed_read]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : (spectrum X).val i = 0
    · rw [hi,zero_mul]
    exact mul_eq_zero_of_right _ (ha i j hi hj)
  rw [value_formula,value_formula]
  have hx : ∑ j, readout A.vec X.mat j * Real.log r = Real.log r := by
    rw [← sum_mul,readout_sum A.orth,X.normed,Complex.one_re,one_mul]
  conv_rhs => lhs; rw [← hx]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [rescale]
  by_cases hj : A.val j = 0
  · simp [hz j hj]
  rw [Real.log_mul hr.ne' hj,mul_add]

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def arena (d : Dim) : Set (Sq d) :=
  Metric.closedBall 0 1 ∩ ({X | X.IsHermitian} ∩ {X | RainsBudget X})

theorem arena_nonempty (d : Dim) : (arena d).Nonempty := by
  refine ⟨0,Metric.mem_closedBall.mpr (by simp),show (0:Sq d).IsHermitian from by
    simp [Matrix.IsHermitian],?_⟩
  intro U _
  rw [show partialTranspose (0 : Sq d) = 0 from rfl]
  simp

theorem arena_compact (d : Dim) : IsCompact (arena d) := by
  apply (isCompact_closedBall (0:Sq d) 1).inter_right
  apply IsClosed.inter
  · change IsClosed {X : Sq d | Xᴴ = X}
    apply isClosed_eq _ continuous_id
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [Matrix.conjTranspose_apply]
    fun_prop
  have he : {X : Sq d | RainsBudget X} =
      ⋂ U : Sq d, ⋂ _h : IsUnitary U, {X | ‖trace (U * partialTranspose X)‖ ≤ 1} := by
    ext X
    simp only [Set.mem_ofPred_eq,RainsBudget,Set.mem_iInter]
  rw [he]
  refine isClosed_iInter fun U => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  simp only [trace,Matrix.diag,Matrix.mul_apply,partialTranspose]
  fun_prop

theorem budget_mix {X Y : Sq d} (hx : RainsBudget X) (hy : RainsBudget Y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    RainsBudget (a • X + b • Y) := by
  intro U hu
  rw [show partialTranspose (a • X + b • Y) = a • partialTranspose X + b • partialTranspose Y from rfl,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_of_le_one_right ha (hx U hu))
    (mul_le_of_le_one_right hb (hy U hu))).trans_eq hs

theorem arena_convex (d : Dim) : Convex ℝ (arena d) := by
  intro X hx Y hy a b ha hb hs
  exact ⟨convex_closedBall (0:Sq d) 1 hx.1 hy.1 ha hb hs,
    (Matrix.IsHermitian.smul hx.2.1 (show IsSelfAdjoint a from rfl)).add
      (Matrix.IsHermitian.smul hy.2.1 (show IsSelfAdjoint b from rfl)),
    budget_mix hx.2.2 hy.2.2 ha hb hs⟩

def offers (X : Density d) : Set (Sq d × ℝ) :=
  {y | ∃ H : SpectralData d, Full H ∧ H.op = y.1 ∧ y.2 ≤ value X.mat H}

theorem offers_convex (X : Density d) : Convex ℝ (offers X) := by
  rintro ⟨_,x⟩ ⟨B,hB,rfl,hx⟩ ⟨_,y⟩ ⟨D,hD,rfl,hy⟩ a b ha hb hs
  obtain ⟨C,hc,hC⟩ := full_mix hB hD ha hb hs
  have hh := value_mix (spectrum X) B C D ha hb hs (hB.support _) (hC.support _) (hD.support _)
    (by rw [hc,sub_self]; exact PosSemidef.zero)
  rw [spectrum_op] at hh
  exact ⟨C,hC,hc,(add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans hh⟩

def payoff (S : Sq d) (Y : Sq d × ℝ) := Y.2 + 1 - (trace (S * Y.1)).re

theorem payoff_left (y : Sq d × ℝ) :
    QuasiconvexOn ℝ (arena d) (fun S => payoff S y) := by
  intro r S hS T hT a b ha hb hs
  refine ⟨arena_convex d hS.1 hT.1 ha hb hs,?_⟩
  have h₁ : payoff S y ≤ r := hS.2
  have h₂ : payoff T y ≤ r := hT.2
  simp only [payoff,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,Complex.add_re,
    Complex.real_smul,Complex.re_ofReal_mul] at *
  linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
    congrArg (fun z : ℝ => z * (y.2+1-r)) hs]

theorem payoff_right (X : Density d) (S : Sq d) :
    QuasiconcaveOn ℝ (offers X) (payoff S) := by
  intro r Y hY Z hZ a b ha hb hs
  refine ⟨offers_convex X hY.1 hZ.1 ha hb hs,?_⟩
  have h₁ : r ≤ payoff S Y := hY.2
  have h₂ : r ≤ payoff S Z := hZ.2
  simp only [payoff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,Complex.real_smul,
    Complex.re_ofReal_mul] at *
  linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
    congrArg (fun z : ℝ => z * (1-r)) hs]

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem minimize (X : Density d) (r : ℝ)
    (h : ∀ S ∈ arena d, ∃ Y ∈ offers X, r < payoff S Y) :
    ∃ H : SpectralData d, Full H ∧
      ∀ S ∈ arena d, r < value X.mat H + 1 - (trace (S * H.op)).re := by
  have hc (Y : Sq d × ℝ) (_ : Y ∈ offers X) :
      LowerSemicontinuousOn (fun S => payoff S Y) (arena d) := by
    apply ContinuousOn.lowerSemicontinuousOn
    apply Continuous.continuousOn
    simp only [payoff,trace,Matrix.diag,Matrix.mul_apply]
    fun_prop
  have hd (S : Sq d) (_ : S ∈ arena d) :
      UpperSemicontinuousOn (payoff S) (offers X) := by
    apply ContinuousOn.upperSemicontinuousOn
    apply Continuous.continuousOn
    unfold payoff
    simp only [trace,Matrix.diag,Matrix.mul_apply]
    fun_prop
  have hfin : ∃ s : Finset (offers X), ∀ S ∈ arena d, ∃ i ∈ s, r < payoff S i := by
    rw [← LowerSemicontinuousOn.disjoint_biInter_preimage_Iic_iff_exists_finset
      (arena_compact d) hc,Set.disjoint_iff_inter_eq_empty]
    apply Set.eq_empty_of_forall_notMem
    rintro S ⟨hS,hs⟩
    obtain ⟨Y,hy,ht⟩ := h S hS
    exact ht.not_ge (Set.mem_iInter₂.mp hs Y hy)
  obtain ⟨s,hs⟩ := hfin
  have hs' (S) (hS : S ∈ arena d) : ∃ y ∈ Subtype.val '' (s : Set (offers X)), r < payoff S y := by
    obtain ⟨i,hi,ht⟩ := hs S hS
    exact ⟨_,⟨i,hi,rfl⟩,ht⟩
  obtain ⟨Y,⟨H,hh,he,hv⟩,ht⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
    (f:=payoff) (arena_nonempty d) (arena_compact d) hc (fun y _ => payoff_left y)
    (offers_convex X) hd (fun S _ => payoff_right X S) (arena_convex d) (t:=r)
    (Set.toFinite _) (Subtype.coe_image_subset (offers X) ↑s) hs'
  refine ⟨H,hh,fun S hS => ?_⟩
  rw [he]
  exact (ht S hS).trans_le (sub_le_sub (add_le_add hv le_rfl) le_rfl)

theorem pt_hermitian {M : Sq d} (h : M.IsHermitian) : (partialTranspose M).IsHermitian := by
  ext a b
  exact congrFun (congrFun h (a.1,b.2)) (b.1,a.2)

theorem ball_signed {U : Sq d} (hu : IsUnitary U) (p : Wire d → ℝ) (hp : ∑ i, |p i| ≤ 1) :
    partialTranspose (signedOp U p) ∈ arena d := by
  refine ⟨?_,pt_hermitian (signed_star U p),(budget_iff hu rfl).mpr hp⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  rw [partialTranspose,signedOp,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hp)
  intro l _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,norm_mul,norm_star,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity) (unitary_entry_norm_le hu _ _)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (unitary_entry_norm_le hu _ _))

theorem signed_pairing {U : Sq d} (hu : IsUnitary U) (p q : Wire d → ℝ) :
    (trace (signedOp U p * signedOp U q)).re = ∑ i, p i * q i := by
  rw [expectation]
  apply sum_congr rfl
  intro j _
  unfold readout signedOp
  rw [conjugate_pullback hu,diagonal_apply_eq,Complex.ofReal_re]

theorem normalize_offer (X : Density d) (r : ℝ) (H : SpectralData d) (hh : Full H)
    (h : ∀ S ∈ arena d, r < value X.mat H + 1 - (trace (S * H.op)).re) :
    ∃ K : SpectralData d, Test K ∧ r ≤ value X.mat K := by
  obtain ⟨U,p,hu,hp⟩ := pt_spectral H
  let m := value X.mat H + 1 - r
  have ht (j) : |p j| < m := by
    let q := fun l => if l = j then (if 0 ≤ p j then (1:ℝ) else -1) else 0
    have hq : ∑ i, |q i| ≤ 1 := by
      by_cases hj : 0 ≤ p j <;> simp [q,hj,apply_ite abs]
    have hb := h _ (ball_signed hu q hq)
    rw [← pt_trace,hp,signed_pairing hu] at hb
    have hq' : ∑ i, q i * p i = |p j| := by
      by_cases hj : 0 ≤ p j
      · simp [q,hj,ite_mul,abs_of_nonneg hj]
      simp [q,hj,ite_mul,abs_of_neg (lt_of_not_ge hj)]
    rw [hq'] at hb
    exact by unfold m; linarith
  let j : Wire d := ((occupied X).1.some,(occupied X).2.some)
  have hm : 0 < m := (abs_nonneg _).trans_lt (ht j)
  refine ⟨rescale H m⁻¹ (by positivity),⟨fun i => mul_pos (inv_pos.mpr hm) (hh i),
    U,fun a => m⁻¹ * p a,hu,?_,?_⟩,?_⟩
  · rw [rescale_op]
    change ((m⁻¹:ℝ):ℂ) • partialTranspose H.op = _
    rw [hp]
    exact Squash.spectral_scale _ _ _
  · intro i
    rw [abs_mul,abs_inv,abs_of_pos hm,inv_mul_eq_div]
    exact (div_le_one hm).mpr (ht i).le
  rw [value_scale X H (hh.support _) (inv_pos.mpr hm),Real.log_inv]
  have hl := Real.log_le_sub_one_of_pos hm
  unfold m at hl ⊢
  linarith

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem negative_offer (X : Density d) (r : ℝ) (S : Sq d) (hs : S.IsHermitian)
    (hn : ¬ S.PosSemidef) : ∃ Y ∈ offers X, r < payoff S Y := by
  let U : Sq d := hs.eigenvectorUnitary
  let p := hs.eigenvalues
  have hu : IsUnitary U := ⟨Unitary.coe_star_mul_self _,Unitary.coe_mul_star_self _⟩
  have he : S = signedOp U p := hs.spectral_theorem
  have hn' : ¬∀ i, 0 ≤ p i := fun h => hn (hs.posSemidef_iff_eigenvalues_nonneg.mpr h)
  obtain ⟨j,hj⟩ := not_forall.mp hn'
  have hp := lt_of_not_ge hj
  let m := (|r + ∑ i, p i| + 1) / (-p j)
  have hm : 0 < m := div_pos (by positivity) (neg_pos.mpr hp)
  let q := fun i => 1 + if i=j then m else 0
  have hq (i) : 1 ≤ q i := by unfold q; split <;> linarith
  let H : SpectralData d := ⟨U,q,hu,fun i => zero_le_one.trans (hq i)⟩
  have hv : 0 ≤ value X.mat H := by
    rw [value_formula]
    exact sum_nonneg fun i _ => mul_nonneg (read_nonneg (gram_posSemidef X.positive) U i)
      (Real.log_nonneg (hq i))
  refine ⟨(H.op,0),⟨H,fun i => zero_lt_one.trans_le (hq i),rfl,hv⟩,?_⟩
  change r < 0 + 1 - (trace (S * signedOp U q)).re
  rw [he,signed_pairing hu]
  have ht : (∑ i, p i * q i) = (∑ i, p i) + p j * m := by
    simp [q,mul_add,mul_ite,sum_add_distrib]
  rw [ht]
  have hm' : m * (-p j) = |r + ∑ i, p i| + 1 := div_mul_cancel₀ _ (neg_pos.mpr hp).ne'
  linarith only [le_abs_self (r + ∑ i, p i),hm']

theorem duality (X : Density d) (r : ℝ)
    (h : ∀ B : SpectralData d, RainsBudget B.op →
      ∃ H : SpectralData d, Full H ∧ r < value X.mat H + 1 - (trace (B.op * H.op)).re) :
    ∃ K : SpectralData d, Test K ∧ r ≤ value X.mat K := by
  apply Exists.elim (minimize X r ?_) (fun H hh => normalize_offer X r H hh.1 hh.2)
  intro S hs
  by_cases hn : S.PosSemidef
  · obtain ⟨B,hb⟩ := exists_data hn
    obtain ⟨H,hh,ht⟩ := h B (by rw [hb]; exact hs.2.2)
    rw [hb] at ht
    exact ⟨(H.op,value X.mat H),⟨H,hh,rfl,le_rfl⟩,ht⟩
  exact negative_offer X r S hs.2.1 hn

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {L : Type} [Fintype L] [DecidableEq L]

def blockProj (U : Sq d) (f : Wire d → L) (j : L) :=
  signedOp U (fun a => if f a = j then 1 else 0)

omit [Fintype L] in
theorem block_star (U : Sq d) (f : Wire d → L) (j : L) :
    (blockProj U f j)ᴴ = blockProj U f j := signed_star _ _

omit [Fintype L] in
theorem block_mul {U : Sq d} (hu : IsUnitary U) (f : Wire d → L) (j k : L) :
    blockProj U f j * blockProj U f k = if j=k then blockProj U f j else 0 := by
  unfold blockProj
  rw [show ∀ p q : Wire d → ℝ, signedOp U p * signedOp U q = signedOp U (fun a => p a * q a)
    from Squash.spectral_mul hu]
  by_cases he : j=k
  · subst k
    rw [ite_eq_left rfl]
    congr 1
    funext i
    split <;> simp
  rw [ite_eq_right he]
  have ht : (fun a => (if f a = j then (1:ℝ) else 0) * if f a = k then 1 else 0) = 0 := by
    funext i
    by_cases h : f i = j
    · simp [h,he]
    simp [h]
  rw [ht]
  simp [signedOp]

theorem block_sum (U : Sq d) (f : Wire d → L) (r : L → ℝ) :
    ∑ j, (r j:ℂ) • blockProj U f j = signedOp U (fun a => r (f a)) := by
  simp only [blockProj,signedOp,← Matrix.smul_mul,← Matrix.sum_mul]
  congr 2
  ext i j
  simp [Matrix.sum_apply,apply_ite Complex.ofReal,mul_ite,mul_comm]

theorem block_one_sum {U : Sq d} (hu : IsUnitary U) (f : Wire d → L) :
    ∑ j, blockProj U f j = 1 := by
  simpa only [Complex.ofReal_one,one_smul,signed_one hu] using block_sum U f (fun _ => 1)

def compress (U : Sq d) (f : Wire d → L) (Z : Sq d) (r : L → ℝ) :=
  ∑ j, (r j:ℂ) • (blockProj U f j * Z * blockProj U f j)

theorem compress_left {U : Sq d} (hu : IsUnitary U) (f : Wire d → L) (Z : Sq d)
    (r : L → ℝ) (j : L) :
    blockProj U f j * compress U f Z r =
      (r j:ℂ) • (blockProj U f j * Z * blockProj U f j) := by
  simp only [compress,Matrix.mul_sum,Matrix.mul_smul,← Matrix.mul_assoc,block_mul hu]
  simp [ite_mul]

theorem compress_right {U : Sq d} (hu : IsUnitary U) (f : Wire d → L) (Z : Sq d)
    (r : L → ℝ) (j : L) :
    compress U f Z r * blockProj U f j =
      (r j:ℂ) • (blockProj U f j * Z * blockProj U f j) := by
  simp only [compress,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_assoc,block_mul hu]
  simp [mul_ite]

theorem compress_trace {U : Sq d} (hu : IsUnitary U) (f : Wire d → L) (Z : Sq d) :
    trace (compress U f Z (fun _ => 1)) = trace Z := by
  simp only [compress,Complex.ofReal_one,one_smul,trace_sum,trace_mul_cycle _ Z,
    block_mul hu,ite_true]
  rw [← trace_sum,← Matrix.sum_mul,block_one_sum hu,Matrix.one_mul]

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {L : Type} [Fintype L] [DecidableEq L]

theorem compress_psd (U : Sq d) (f : Wire d → L) {Z : Sq d} (hz : Z.PosSemidef)
    (r : L → ℝ) (hr : ∀ j, 0 ≤ r j) : (compress U f Z r).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro j _
  apply Squash.psd_scale _ (hr j)
  simpa only [block_star] using hz.mul_mul_conjTranspose_same (blockProj U f j)

theorem compress_mono (U : Sq d) (f : Wire d → L) {Z : Sq d} (hz : Z.PosSemidef)
    (r s : L → ℝ) (hr : ∀ j, r j ≤ s j) :
    (compress U f Z s - compress U f Z r).PosSemidef := by
  simpa only [compress,Complex.ofReal_sub,sub_smul,sum_sub_distrib] using
    compress_psd U f hz (fun j => s j - r j) (fun j => sub_nonneg.mpr (hr j))

theorem compress_bound {U : Sq d} (hu : IsUnitary U) (f : Wire d → L)
    {Z : Sq d} (hz : Z.PosSemidef) (hL : 0 < Fintype.card L) :
    (compress U f Z (fun _ => 1) - (((Fintype.card L:ℝ)⁻¹:ℝ):ℂ) • Z).PosSemidef := by
  let t := (Fintype.card L:ℝ)⁻¹
  let P := blockProj U f
  let W := fun j => P j - (t:ℂ) • (1 : Sq d)
  have hh : (∑ j, W j * Z * (W j)ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => hz.mul_mul_conjTranspose_same _
  have he (j) : W j * Z * (W j)ᴴ = P j * Z * P j - (t:ℂ) • (Z * P j) -
      (t:ℂ) • (P j * Z) + (t:ℂ) • ((t:ℂ) • Z) := by
    have hw : (W j)ᴴ = W j := by simp [W,P,block_star]
    rw [hw]
    simp only [W,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,smul_sub]
    abel
  have hp : ∑ j, P j = 1 := block_one_sum hu f
  have ht : (Fintype.card L:ℂ) * (t:ℂ) = 1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,mul_inv_cancel₀
      (by exact_mod_cast hL.ne' : (Fintype.card L:ℝ) ≠ 0),Complex.ofReal_one]
  simp only [he,sum_add_distrib,sum_sub_distrib,← Finset.smul_sum,← Matrix.mul_sum,← Matrix.sum_mul,
    hp,Matrix.one_mul,Matrix.mul_one] at hh
  have hs : (∑ _j : L, Z) = (Fintype.card L:ℂ) • Z := by
    rw [sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  rw [hs,smul_comm (t:ℂ) (Fintype.card L:ℂ),smul_smul,mul_comm (t:ℂ),ht,one_smul,sub_add_cancel] at hh
  simpa only [compress,Complex.ofReal_one,one_smul] using hh

theorem full_above (A : SpectralData d) (ha : Full A) {Z : Sq d}
    (hz : Z.PosSemidef) (hl : (Z-A.op).PosSemidef) :
    ∃ B : SpectralData d, B.op = Z ∧ Full B := by
  obtain ⟨B,hb⟩ := exists_data hz
  refine ⟨B,hb,fun j => ?_⟩
  rw [← self_read B j,hb]
  exact (read_pos ha B.orth j).trans_le (read_le hl B.vec j)

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem diag_left {U : Sq d} (hu : IsUnitary U) (V P : Sq d) (p : Wire d → ℝ) :
    Uᴴ * (signedOp U p * P) * V = diagonal (fun j => (p j:ℂ)) * (Uᴴ * P * V) := by
  simp only [signedOp,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu.1,Matrix.one_mul]

theorem diag_right {V : Sq d} (hv : IsUnitary V) (U P : Sq d) (p : Wire d → ℝ) :
    Uᴴ * (P * signedOp V p) * V = (Uᴴ * P * V) * diagonal (fun j => (p j:ℂ)) := by
  simp only [signedOp,Matrix.mul_assoc,hv.1,Matrix.mul_one]

theorem log_intertwine (A B : SpectralData d) (hb : Full B) (P : Sq d) {r : ℝ}
    (hr : 0 < r) (he : A.op * P = (r:ℂ) • (P * B.op)) :
    logOp A * P = (Real.log r:ℂ) • P + P * logOp B := by
  let W := A.vecᴴ * P * B.vec
  have hh := congrArg (fun T : Sq d => A.vecᴴ * T * B.vec) he
  change A.vecᴴ * (signedOp A.vec A.val * P) * B.vec =
    A.vecᴴ * ((r:ℂ) • (P * signedOp B.vec B.val)) * B.vec at hh
  rw [diag_left A.orth,Matrix.mul_smul,Matrix.smul_mul,diag_right B.orth] at hh
  have hi : Function.Injective (fun T : Sq d => A.vecᴴ * T * B.vec) := by
    have hl : Function.LeftInverse (fun T => A.vec * T * B.vecᴴ)
        (fun T : Sq d => A.vecᴴ * T * B.vec) := by
      intro T
      simp only [Matrix.mul_assoc,B.orth.2,Matrix.mul_one,← Matrix.mul_assoc A.vec A.vecᴴ,
        A.orth.2,Matrix.one_mul]
    exact hl.injective
  apply hi
  change A.vecᴴ * (logOp A * P) * B.vec = A.vecᴴ * _ * B.vec
  rw [logOp,logOp,diag_left A.orth,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,diag_right B.orth]
  ext i j
  have h := congrFun (congrFun hh i) j
  simp only [Matrix.diagonal_mul,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.add_apply,
    smul_eq_mul] at h ⊢
  by_cases hw : W i j = 0
  · simp [show (A.vecᴴ * P * B.vec) i j = 0 from hw]
  rw [mul_comm _ (B.val j : ℂ),← mul_assoc] at h
  have hp := mul_right_cancel₀ hw h
  rw [← Complex.ofReal_mul] at hp
  rw [Complex.ofReal_injective hp,Real.log_mul hr.ne' (hb j).ne',Complex.ofReal_add]
  ring

variable {L : Type} [Fintype L] [DecidableEq L]

theorem compress_relation {U : Sq d} (hu : IsUnitary U) (f : Wire d → L) (Z : Sq d)
    (r : L → ℝ) (hr : ∀ j, 0 < r j) (j : L) :
    compress U f Z (fun _ => 1) * blockProj U f j =
      (r j:ℂ) • (blockProj U f j * compress U f Z (fun k => (r k)⁻¹)) := by
  rw [compress_right hu,compress_left hu,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (hr j).ne']

theorem compress_log {U : Sq d} (hu : IsUnitary U) (f : Wire d → L) (Z : Sq d)
    (r : L → ℝ) (hr : ∀ j, 0 < r j) (J H : SpectralData d) (hh : Full H)
    (hj : J.op = compress U f Z (fun _ => 1))
    (he : H.op = compress U f Z (fun k => (r k)⁻¹)) :
    logOp J = signedOp U (fun i => Real.log (r (f i))) + logOp H := by
  have ht (j) := log_intertwine J H hh (blockProj U f j) (hr j)
    (by rw [hj,he]; exact compress_relation hu f Z r hr j)
  have hw := sum_congr (s₁:=univ) rfl (fun j _ => ht j)
  rw [← Matrix.mul_sum,block_one_sum hu,Matrix.mul_one,sum_add_distrib,
    ← Matrix.sum_mul,block_one_sum hu,Matrix.one_mul,block_sum U f (fun j => Real.log (r j))] at hw
  exact hw

theorem compress_cost {U : Sq d} (hu : IsUnitary U) (f : Wire d → L) (Z : Sq d)
    (r : L → ℝ) (hr : ∀ j, 0 < r j) :
    signedOp U (fun i => r (f i)) * compress U f Z (fun k => (r k)⁻¹) =
      compress U f Z (fun _ => 1) := by
  rw [← block_sum U f r,Matrix.sum_mul]
  simp only [Matrix.smul_mul,← compress_relation hu f Z r hr,
    ← Matrix.mul_sum,block_one_sum hu,Matrix.mul_one]

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {L : Type} [Fintype L] [DecidableEq L]

theorem compression_data (X : Density d) (T : SpectralData d) (ht : Full T)
    {U : Sq d} (hu : IsUnitary U) (f : Wire d → L) (hL : 0 < Fintype.card L) :
    ∃ J : SpectralData d, J.op = compress U f (X.mat + T.op) (fun _ => 1) ∧ Full J ∧
      value X.mat (spectrum X) - Real.log (Fintype.card L) ≤ value X.mat J := by
  let Z := X.mat + T.op
  let a := (Fintype.card L:ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr (by exact_mod_cast hL)
  have hx := gram_posSemidef X.positive
  have hz : Z.PosSemidef := hx.add (op_psd T)
  let M := compress U f Z (fun _ => 1)
  have hm : M.PosSemidef := compress_psd U f hz _ (fun _ => zero_le_one)
  have hb : (M - (a:ℂ) • Z).PosSemidef := compress_bound hu f hz hL
  let C := rescale T a ha.le
  have hd : (M - C.op).PosSemidef := by
    have he : M - C.op = (M - (a:ℂ) • Z) + (a:ℂ) • X.mat := by
      rw [show C.op = _ from rescale_op _ _ _]
      unfold Z
      rw [smul_add]
      abel
    rw [he]
    exact hb.add (Squash.psd_scale hx ha.le)
  obtain ⟨J,hj,hfull⟩ := full_above C (fun i => mul_pos ha (ht i)) hm hd
  refine ⟨J,hj,hfull,?_⟩
  let A := spectrum X
  have hs : Supports A (rescale A a ha.le) :=
    supports_diagonal A _ rfl (fun j he => (mul_eq_zero.mp he).resolve_left ha.ne')
  have hh : (J.op - (rescale A a ha.le).op).PosSemidef := by
    have he : J.op - (rescale A a ha.le).op = (M - (a:ℂ) • Z) + (a:ℂ) • T.op := by
      rw [hj,rescale_op,show A.op = X.mat from spectrum_op X]
      unfold Z
      rw [smul_add]
      abel
    rw [he]
    exact hb.add (Squash.psd_scale (op_psd T) ha.le)
  have hv := value_mono A _ J hs hfull hh
  rw [show A.op = X.mat from spectrum_op X,value_scale X A
    (supports_diagonal A A rfl (fun _ he => he)) ha] at hv
  rw [show Real.log a = -Real.log (Fintype.card L) from Real.log_inv _] at hv
  exact le_trans (le_of_eq (by rw [sub_eq_add_neg,add_comm])) hv

omit [Fintype L] [DecidableEq L] in
theorem value_round (X : Density d) (T : SpectralData d) (ht : Full T) (f : Wire d → L)
    (r : L → ℝ) (hr : ∀ j, 0 < r j) {c : ℝ} (hc : 0 < c)
    (hb : ∀ j, r (f j) ≤ c * T.val j) :
    (trace (X.mat * signedOp T.vec (fun j => Real.log (r (f j))))).re ≤
      Real.log c + value X.mat T := by
  rw [expectation,value_formula]
  have he : ∑ i, readout T.vec X.mat i * Real.log c = Real.log c := by
    rw [← sum_mul,readout_sum T.orth,X.normed,Complex.one_re,one_mul]
  conv_rhs => lhs; rw [← he]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add,← Real.log_mul hc.ne' (ht i).ne']
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (hr _) (hb i))
    (read_nonneg (gram_posSemidef X.positive) T.vec i)

theorem make_offer (X : Density d) (B T : SpectralData d) (ht : Full T)
    (htb : RainsBudget T.op) (hu : B.vec = T.vec) (f : Wire d → L) (hL : 0 < Fintype.card L)
    (r : L → ℝ) (hr : ∀ j, 0 < r j) (hr' : ∀ j, r j ≤ 1)
    (hlo : ∀ j, B.val j ≤ r (f j)) {c : ℝ} (hc : 0 < c) (hhi : ∀ j, r (f j) ≤ c * T.val j) :
    ∃ H : SpectralData d, Full H ∧
      relativeEntropy (spectrum X) T * Real.log 2 - Real.log (Fintype.card L) - Real.log c - 1 ≤
        value X.mat H + 1 - (trace (B.op * H.op)).re := by
  let Z := X.mat + T.op
  have hz : Z.PosSemidef := (gram_posSemidef X.positive).add (op_psd T)
  obtain ⟨J,hj,hj',hv⟩ := compression_data X T ht T.orth f hL
  have hh := compress_psd T.vec f hz (fun j => (r j)⁻¹) (fun j => (inv_pos.mpr (hr j)).le)
  have hl := compress_mono T.vec f hz (fun _ => 1) (fun j => (r j)⁻¹)
    (fun j => one_le_inv₀ (hr j) |>.mpr (hr' j))
  obtain ⟨H,he,hfull⟩ := full_above J hj' hh (by rw [hj]; exact hl)
  refine ⟨H,hfull,?_⟩
  have hcst : (trace (B.op * H.op)).re ≤ 2 := by
    let D := signedOp T.vec (fun i => r (f i))
    have hd : (D-B.op).PosSemidef := by
      unfold D signedOp SpectralData.op
      rw [hu]
      exact (show (Squash.spectral T.vec (fun i => r (f i)) -
          Squash.spectral T.vec B.val).PosSemidef by
        rw [Squash.spectral_diff]
        exact Squash.spectral_pos _ _ fun i => sub_nonneg.mpr (hlo i))
    have hpos := gram_trace_product _ _ (Squash.gram_of_psd hd) (Squash.gram_of_psd (op_psd H))
    rw [Matrix.sub_mul,trace_sub,Complex.sub_re,sub_nonneg] at hpos
    refine hpos.trans ?_
    rw [he,show D * _ = _ from compress_cost T.orth f Z r hr,compress_trace T.orth]
    have hT := htb.mass
    rw [T.mass] at hT
    rw [show Z = X.mat + T.op from rfl,trace_add,X.normed,Complex.add_re,Complex.one_re]
    linarith only [hT]
  have hval := compress_log T.orth f Z r hr J H hfull hj he
  unfold value at hv
  rw [hval,Matrix.mul_add,trace_add,Complex.add_re] at hv
  have hw := value_round X T ht f r hr hc hhi
  rw [relative_value,spectrum_op,div_mul_cancel₀ _ log_two_pos.ne']
  unfold value at *
  linarith only [hcst,hv,hw]

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def smooth (B : SpectralData d) (m : ℝ) (hm : 0 < m) : SpectralData d :=
  ⟨B.vec,fun j => (B.val j + m⁻¹)/2,B.orth,
    fun j => div_nonneg (add_nonneg (B.pos j) (inv_pos.mpr hm).le) (by norm_num)⟩

theorem smooth_full (B : SpectralData d) (m : ℝ) (hm : 0 < m) : Full (smooth B m hm) :=
  fun j => div_pos (add_pos_of_nonneg_of_pos (B.pos j) (inv_pos.mpr hm)) (by norm_num)

theorem smooth_budget (B : SpectralData d) (hb : RainsBudget B.op) {m : ℝ} (hm : 0 < m)
    (he : (Fintype.card (Wire d):ℝ) = m) : RainsBudget (smooth B m hm).op := by
  have hi : RainsBudget (((m⁻¹:ℝ):ℂ) • (1:Sq d)) := by
    intro U hu
    have ht : partialTranspose (1:Sq d) = 1 := by
      ext i j
      simp [partialTranspose,Matrix.one_apply,Prod.ext_iff,eq_comm]
    change ‖trace (U * (((m⁻¹:ℝ):ℂ) • partialTranspose (1:Sq d)))‖ ≤ 1
    rw [ht,Matrix.mul_smul,Matrix.mul_one,trace_smul,smul_eq_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm),inv_mul_eq_div]
    exact (div_le_one hm).mpr ((trace_unitary_le_card hu).trans_eq he)
  have hx : (smooth B m hm).op =
      (1/2:ℝ) • B.op + (1/2:ℝ) • (((m⁻¹:ℝ):ℂ) • (1:Sq d)) := by
    rw [← smul_add,← Squash.spectral_const B.orth]
    change signedOp B.vec _ = (1/2:ℝ) • (signedOp B.vec B.val + signedOp B.vec _)
    rw [signed_add,← Complex.coe_smul]
    exact (show signedOp B.vec (fun a => (B.val a + m⁻¹)/2) =
        ((1/2:ℝ):ℂ) • signedOp B.vec (fun a => B.val a + m⁻¹) by
      have h := Squash.spectral_scale B.vec (fun a => B.val a + m⁻¹) (1/2)
      refine Eq.trans ?_ h.symm
      unfold signedOp Squash.spectral
      congr 3
      funext i
      push_cast
      ring)
  rw [hx]
  exact budget_mix hb hi (by norm_num) (by norm_num) (by norm_num)

def level (D : ℝ) (n : ℕ) (j : Fin (n+1)) := D^j.val / D^n

theorem round_up {D : ℝ} (hd : 1 ≤ D) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ j : Fin (n+1), x ≤ level D n j ∧ level D n j ≤ D * (x + (D^n)⁻¹) := by
  have hd' : 0 < D := zero_lt_one.trans_le hd
  have h : ∃ j : ℕ, x ≤ D^j / D^n := ⟨n,by rw [div_self (by positivity)]; exact hx'⟩
  let k := Nat.find h
  have hk : k ≤ n := Nat.find_min' h (by rw [div_self (by positivity)]; exact hx')
  refine ⟨⟨k,Nat.lt_succ_of_le hk⟩,Nat.find_spec h,?_⟩
  change D^k / D^n ≤ _
  by_cases hz : k = 0
  · rw [hz,pow_zero,one_div]
    exact (le_add_of_nonneg_left hx).trans (le_mul_of_one_le_left (by positivity) hd)
  have he : D^(k-1) / D^n < x := lt_of_not_ge (Nat.find_min h (m:=k-1)
    (show k-1 < k by omega))
  calc
    _ = D * (D^(k-1)/D^n) := by rw [← mul_div_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (he.le.trans (le_add_of_nonneg_right (by positivity))) hd'.le

theorem count_dim (d : Dim) (n : ℕ) : (Fintype.card (Wire (powerDim d n)):ℝ) =
    (Fintype.card (Wire d):ℝ)^n := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  simp [powerDim,mul_pow]

theorem dim_pos (X : Density d) : 1 ≤ (Fintype.card (Wire d):ℝ) := by
  let : Nonempty (Wire d) := ⟨(occupied X).1.some,(occupied X).2.some⟩
  exact_mod_cast (Fintype.card_pos (α:=Wire d))

end Rains

namespace Rains
open scoped ComplexOrder
open Quantum Entropy
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem log_overhead (c ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ Real.log (↑(n+1 : ℕ)) + c < (n:ℝ) * ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 ((4+|c|)/ε))
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hm
  have hm₀ : (0:ℝ) < m := by linarith
  refine ⟨m^2,pow_pos (by exact_mod_cast hm₀) _,?_⟩
  push_cast
  have hh : Real.log ((m:ℝ)^2+1) ≤ Real.log (((m:ℝ)+1)^2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_pow] at hh
  have he := (div_lt_iff₀ hε).mp hm₂
  have ht := mul_lt_mul_of_pos_left he hm₀
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)+1 by positivity)
  norm_num at hh
  nlinarith only [hh,h₁,ht,le_abs_self c,mul_le_mul_of_nonneg_right hm₁.le
    (abs_nonneg c),hm₀]

theorem power_offer (X : Density d) (n : ℕ) (hn : 0 < n) (B : SpectralData (powerDim d n))
    (hb : RainsBudget B.op) :
    ∃ H : SpectralData (powerDim d n), Full H ∧
      (n:ℝ) * regularizedRains ⟨_,X⟩ * Real.log 2 - Real.log (↑(n+1:ℕ)) -
      Real.log (2 * Fintype.card (Wire d)) - 1 ≤
      value (tensorPowerDensity X n).mat H + 1 - (trace (B.op * H.op)).re := by
  let D : ℝ := Fintype.card (Wire d)
  have hd : 1 ≤ D := dim_pos X
  have hpos : 0 < D := zero_lt_one.trans_le hd
  have hp : 0 < D^n := pow_pos hpos n
  let T := smooth B (D^n) hp
  let Y := tensorPowerDensity X n
  have ht : Full T := smooth_full B _ hp
  have htb : RainsBudget T.op := smooth_budget B hb hp (count_dim d n)
  have he : regularizedRains ⟨_,X⟩ ≤ relativeEntropy (spectrum Y) T / n :=
    regularizedRains_le ⟨n,hn,T,htb,ht.support _,rfl⟩
  have hs : (n:ℝ) * regularizedRains ⟨_,X⟩ ≤ relativeEntropy (spectrum Y) T := by
    rw [mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp he
  have hb' (j) : B.val j ≤ 1 := (single_le_sum (f:=B.val) (fun i _ => B.pos i)
    (mem_univ j)).trans hb.mass
  choose f hlo hhi using fun i => round_up hd n (B.pos i) (hb' i)
  have hr (j : Fin (n+1)) : 0 < level D n j := div_pos (pow_pos hpos _) hp
  have hr' (j : Fin (n+1)) : level D n j ≤ 1 :=
    (div_le_one hp).mpr (pow_le_pow_right₀ hd (Nat.le_of_lt_succ j.isLt))
  have hh (i) : level D n (f i) ≤ (2*D) * T.val i := by
    refine (hhi i).trans_eq ?_
    simp only [T,smooth]
    ring
  obtain ⟨H,hH,hv⟩ := make_offer Y B T ht htb rfl f (by simp) (level D n)
    hr hr' hlo (by positivity : 0 < 2*D) hh
  rw [Fintype.card_fin] at hv
  refine ⟨H,hH,le_trans ?_ hv⟩
  exact sub_le_sub (sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_right hs log_two_pos.le)
    le_rfl) le_rfl) le_rfl

theorem approximation : Approximation := by
  intro d X δ hd
  let c := Real.log (2 * Fintype.card (Wire d))
  obtain ⟨n,hn,he⟩ := log_overhead (c+1) (δ * Real.log 2) (mul_pos hd log_two_pos)
  let r := (regularizedRains ⟨_,X⟩ - δ) * (n:ℝ) * Real.log 2
  have hh (B : SpectralData (powerDim d n)) (hb : RainsBudget B.op) :
      ∃ H : SpectralData (powerDim d n), Full H ∧
        r < value (tensorPowerDensity X n).mat H + 1 - (trace (B.op * H.op)).re := by
    obtain ⟨H,hH,hv⟩ := power_offer X n hn B hb
    refine ⟨H,hH,lt_of_lt_of_le ?_ hv⟩
    unfold r
    unfold c at he
    linarith only [he]
  obtain ⟨K,hk,hv⟩ := duality (tensorPowerDensity X n) r hh
  refine ⟨n,hn,_,⟨K,hk,rfl⟩,?_⟩
  rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)]
  exact (le_div_iff₀ log_two_pos).mpr hv

theorem rains_measure : AdditiveMeasure regularizedRains := measure_of_approximation approximation

end Rains

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def simplex (n : ℕ) : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem simplex_compact (n : ℕ) : IsCompact (simplex n) := by
  have he : simplex n = Set.Icc 0 1 ∩ {w : Fin n → ℝ | ∑ i, w i = 1} := by
    ext w
    constructor
    · rintro ⟨hw,hs⟩
      exact ⟨⟨hw,fun i => (single_le_sum (f:=w) (fun j _ => hw j) (mem_univ i)).trans_eq hs⟩,hs⟩
    rintro ⟨⟨hw,_⟩,hs⟩
    exact ⟨hw,hs⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

def combos (s : Set V) (n : ℕ) :=
  (fun z : (Fin n → ℝ) × (Fin n → V) => ∑ i, z.1 i • z.2 i) ''
    (simplex n ×ˢ Set.univ.pi (fun _ : Fin n => s))

omit [FiniteDimensional ℝ V] in
theorem combos_compact {s : Set V} (hs : IsCompact s) (n : ℕ) : IsCompact (combos s n) := by
  apply IsCompact.image
  · exact (simplex_compact _).prod (isCompact_univ_pi fun _ => hs)
  fun_prop

theorem finite_combo {s : Set V} {x : V} (h : x ∈ convexHull ℝ s) :
    ∃ n ∈ Set.Iic (Module.finrank ℝ V + 1), x ∈ combos s n := by
  obtain ⟨I,t,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull h
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,hi.card_le_finrank_succ.trans (Nat.add_le_add_right
    (Submodule.finrank_le _) _),⟨(w ∘ e,z ∘ e),⟨⟨fun i => (hw (e i)).le,?_⟩,?_⟩,?_⟩⟩
  · exact (e.sum_comp w).trans hs
  · intro i _
    exact hz ⟨e i,rfl⟩
  exact (e.sum_comp (fun i => w i • z i)).trans he

theorem hull_compact {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  have he : convexHull ℝ s = ⋃ n ∈ Set.Iic (Module.finrank ℝ V + 1), combos s n := by
    ext x
    simp only [Set.mem_iUnion,exists_prop]
    refine ⟨finite_combo,?_⟩
    rintro ⟨n,_,⟨⟨w,z⟩,⟨⟨hw,he⟩,hz⟩,rfl⟩⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw i) he
      (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ _)))
  rw [he]
  exact (Set.finite_Iic _).isCompact_biUnion fun i _ => combos_compact hs i

def factors (a : ℕ) : Set (Matrix (Fin a) (Fin a) ℂ) :=
  Metric.closedBall 0 1 ∩ {M | trace (M * Mᴴ) = 1}

theorem factors_compact (a : ℕ) : IsCompact (factors a) := by
  apply (isCompact_closedBall (0:Matrix (Fin a) (Fin a) ℂ) 1).inter_right
  apply isClosed_eq _ continuous_const
  simp only [trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply]
  fun_prop

theorem in_factors {a : ℕ} (M : Matrix (Fin a) (Fin a) ℂ) (h : trace (M*Mᴴ)=1) :
    M ∈ factors a := by
  refine ⟨?_,h⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  have hh := congrArg Complex.re h
  simp only [trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
    Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.one_re] at hh
  have h₁ := single_le_sum (f:=fun u => ∑ v, Complex.normSq (M u v))
    (fun u _ => sum_nonneg fun v _ => Complex.normSq_nonneg _) (mem_univ i)
  have h₂ := single_le_sum (f:=fun v => Complex.normSq (M i v))
    (fun v _ => Complex.normSq_nonneg _) (mem_univ j)
  have h₃ := (h₂.trans h₁).trans_eq hh
  rw [Complex.normSq_eq_norm_sq] at h₃
  nlinarith

theorem exists_factor {a : ℕ} (X : DensityOn (Fin a)) :
    ∃ M ∈ factors a, X.mat = M * Mᴴ := by
  obtain ⟨U,x,_,hp,_,he⟩ := density_spectral X
  let D := diagonal (fun i => (Real.sqrt (x i):ℂ))
  have hd : D * Dᴴ = diagonal (fun i => (x i:ℂ)) := by
    rw [show Dᴴ = D by simp [D],diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hp i)]
  have hh : X.mat = (U*D) * (U*D)ᴴ := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U D Dᴴ,hd,he]
  exact ⟨_,in_factors _ ((congrArg trace hh.symm).trans X.normed),hh⟩

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def productLaws (d : Dim) : Set (PairOutcome d → ℝ) :=
  {q | ∃ (U : DensityOn (Fin d.1)) (V : DensityOn (Fin d.2)), q = law (localProduct (d:=d) U V)}

def fromFactor {a : ℕ} (M : Matrix (Fin a) (Fin a) ℂ) (hm : M ∈ factors a) : DensityOn (Fin a) :=
  ⟨M * Mᴴ,⟨a,M,rfl⟩,hm.2⟩

theorem product_compact (d : Dim) : IsCompact (productLaws d) := by
  let f := fun P : Matrix (Fin d.1) (Fin d.1) ℂ × Matrix (Fin d.2) (Fin d.2) ℂ =>
    fun j : PairOutcome d => (tomographyMap (d:=d)
      ((P.1 * P.1ᴴ) ⊗ₖ (P.2 * P.2ᴴ)) j).re
  have he : productLaws d = f '' (factors d.1 ×ˢ factors d.2) := by
    ext q
    constructor
    · rintro ⟨U,V,rfl⟩
      obtain ⟨M,hm,hu⟩ := exists_factor U
      obtain ⟨N,hn,hv⟩ := exists_factor V
      refine ⟨(M,N),⟨hm,hn⟩,?_⟩
      simp only [localProduct,prodState,f,hu,hv]
      rfl
    rintro ⟨⟨M,N⟩,⟨hm,hn⟩,rfl⟩
    exact ⟨fromFactor M hm,fromFactor N hn,rfl⟩
  rw [he]
  apply ((factors_compact _).prod (factors_compact _)).image
  apply continuous_pi
  intro j
  change Continuous (fun P : Matrix (Fin d.1) (Fin d.1) ℂ × Matrix (Fin d.2) (Fin d.2) ℂ => (trace (tomographyEffect j *
    ((P.1 * P.1ᴴ) ⊗ₖ (P.2 * P.2ᴴ)))).re)
  simp only [trace,Matrix.diag,Matrix.mul_apply,kroneckerMap_apply,Matrix.conjTranspose_apply]
  fun_prop

theorem sep_product_mix (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    (U : Fin k → DensityOn (Fin d.1)) (V : Fin k → DensityOn (Fin d.2)) :
    Separable (barycenter w (fun j => localProduct (d:=d) (U j) (V j))) := by
  choose M _ hu using fun j => exists_factor (U j)
  choose N _ hv using fun j => exists_factor (V j)
  let e := (Fintype.equivFin (Fin k × Wire d)).symm
  let A := fun j i => (Real.sqrt (w (e j).1) : ℂ) * M (e j).1 i (e j).2.1
  let B := fun j i => N (e j).1 i (e j).2.2
  refine ⟨_,A,B,?_⟩
  ext a b
  let R := fun l : Fin k × Wire d =>
    (Real.sqrt (w l.1):ℂ) * M l.1 a.1 l.2.1 * N l.1 a.2 l.2.2 *
      star ((Real.sqrt (w l.1):ℂ) * M l.1 b.1 l.2.1 * N l.1 b.2 l.2.2)
  change _ = ∑ j, R (e j)
  rw [e.sum_comp R,Fintype.sum_prod_type,barycenter,Matrix.sum_apply]
  apply sum_congr rfl
  intro j _
  change (w j:ℂ) * ((U j).mat a.1 b.1 * (V j).mat a.2 b.2) = _
  rw [hu,hv,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro l _
  have hh : (Real.sqrt (w j) : ℂ)^2 = (w j:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hw j)]
  simp only [R,Matrix.conjTranspose_apply,Complex.star_def,map_mul,Complex.conj_ofReal]
  linear_combination -(M j a.1 i * N j a.2 l * (starRingEnd ℂ) (M j b.1 i) *
    (starRingEnd ℂ) (N j b.2 l)) * hh

theorem law_mix (w : Fin k → ℝ) (Y : Fin k → Density d) (X : Density d)
    (he : X.mat = barycenter w Y) : law X = ∑ j, w j • law (Y j) := by
  ext a
  simp only [law,he,barycenter,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    Complex.re_sum,smul_eq_mul,Complex.re_ofReal_mul]

theorem sep_of_mem (X : Density d) (h : law X ∈ convexHull ℝ (productLaws d)) :
    Separable X.mat := by
  obtain ⟨k,_,⟨⟨w,z⟩,⟨⟨hw,hs⟩,hz⟩,he⟩⟩ := finite_combo h
  choose U V hq using fun j => (show z j ∈ productLaws d from hz j (Set.mem_univ _))
  let Y := fun j => localProduct (d:=d) (U j) (V j)
  let Z := blend w hw hs Y
  have hl : law Z = law X := by
    rw [law_mix w Y Z rfl,← he]
    exact sum_congr rfl fun j _ => congrArg (fun f => w j • f) (hq j).symm
  have := (occupied X).1
  have := (occupied X).2
  have ht : Z.mat = X.mat := by
    apply tomographyMap_injective
    funext b
    rw [← law_real,← law_real,hl]
  rw [← ht]
  exact sep_product_mix w hw U V

theorem gap (X : Density d) (h : ¬ Separable X.mat) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ convexHull ℝ (productLaws d), δ ≤ dist (law X) y := by
  by_contra! hn
  apply h
  apply sep_of_mem
  rw [← (hull_compact (product_compact d)).isClosed.closure_eq,Metric.mem_closure_iff]
  exact hn

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

abbrev O (a : ℕ) := TomographyOutcome (Fin a)

def te {a : ℕ} (x : O a) := localTomography x * (localTomography x)ᴴ

theorem te_gram {a : ℕ} (x : O a) : GramPositive (te x) :=
  gram_of_psd (posSemidef_self_mul_conjTranspose _)

theorem te_sum {a : ℕ} [Nonempty (Fin a)] : ∑ x : O a, te x = 1 := localTomography_complete

theorem te_prod (a : O d.1) (b : O d.2) :
    tomographyEffect (d:=d) (a,b) = te a ⊗ₖ te b := tensorColumn_outer _ _

def la (X : Density d) (a : O d.1) := ∑ b : O d.2, law X (a,b)
def lb (X : Density d) (b : O d.2) := ∑ a : O d.1, law X (a,b)

theorem la_pos (X : Density d) (a : O d.1) : 0 ≤ la X a :=
  sum_nonneg fun _ _ => law_nonneg _ _

theorem lb_pos (X : Density d) (b : O d.2) : 0 ≤ lb X b :=
  sum_nonneg fun _ _ => law_nonneg _ _

theorem la_sum (X : Density d) : ∑ a, la X a = 1 :=
  (Fintype.sum_prod_type (law X)).symm.trans (law_sum X)

theorem lb_sum (X : Density d) : ∑ b, lb X b = 1 := by
  unfold lb
  rw [sum_comm]
  exact la_sum X

theorem la_le (X : Density d) (a : O d.1) : la X a ≤ 1 :=
  (single_le_sum (fun i _ => la_pos X i) (mem_univ a)).trans_eq (la_sum X)

theorem lb_le (X : Density d) (b : O d.2) : lb X b ≤ 1 :=
  (single_le_sum (fun i _ => lb_pos X i) (mem_univ b)).trans_eq (lb_sum X)

theorem marginal_left (X : Density d) (a : O d.1) :
    (la X a : ℂ) = trace (te a * X.toOn.discardRight.mat) := by
  have := (occupied X).2
  simp only [la,Complex.ofReal_sum,law_real]
  change ∑ b : O d.2, trace (tomographyEffect (d:=d) (a,b) * X.mat) = _
  simp only [te_prod,← trace_sum,← Matrix.sum_mul,sum_kronecker_right,te_sum]
  exact amp_expect _ _

theorem marginal_right (X : Density d) (b : O d.2) :
    (lb X b : ℂ) = trace (te b * X.toOn.discardLeft.mat) := by
  have := (occupied X).1
  simp only [lb,Complex.ofReal_sum,law_real]
  change ∑ a : O d.1, trace (tomographyEffect (d:=d) (a,b) * X.mat) = _
  simp only [te_prod,← trace_sum,← Matrix.sum_mul,sum_kronecker_left,te_sum]
  exact Rains.last_expect _ _

theorem independent (X : Density d) :
    (fun q : PairOutcome d => la X q.1 * lb X q.2) ∈ productLaws d := by
  let U := X.toOn.discardRight
  let V := X.toOn.discardLeft
  refine ⟨U,V,?_⟩
  funext ⟨a,b⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,marginal_left,marginal_right,law_real]
  change _ = trace (tomographyEffect (d:=d) (a,b) * (U.mat ⊗ₖ V.mat))
  rw [te_prod,← mul_kronecker_mul,trace_kronecker]

def instrument {I L : Type} [Fintype L] [DecidableEq I] (P : L → Matrix I I ℂ) :=
  (∀ l, GramPositive (P l)) ∧ ∑ l, P l = 1

def reduce (Z : DensityOn (Wire d × Fin k)) (P : Matrix (Fin k) (Fin k) ℂ) : Sq d :=
  traceOutRight (((1:Sq d) ⊗ₖ P) * Z.mat)

theorem reduce_pos (Z : DensityOn (Wire d × Fin k)) {P : Matrix (Fin k) (Fin k) ℂ}
    (hp : GramPositive P) : GramPositive (reduce Z P) := by
  obtain ⟨r,V,rfl⟩ := hp
  let W := (1:Sq d) ⊗ₖ V
  have he : ((1:Sq d) ⊗ₖ (V * Vᴴ)) = W * Wᴴ := by
    rw [show W = _ from rfl,conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,one_mul]
  have hh : reduce Z (V * Vᴴ) = traceOutRight (Wᴴ * Z.mat * W) := by
    rw [reduce,he,Matrix.mul_assoc]
    ext i j
    let Q := Wᴴ * Z.mat
    change ∑ a, (W * Q) (i,a) (j,a) = ∑ b, (Q * W) (i,b) (j,b)
    simp only [W,Matrix.mul_apply,Fintype.sum_prod_type_right (α₁:=Wire d),kronecker_apply,Matrix.one_apply,
      ite_mul,one_mul,zero_mul,mul_zero,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',mem_univ,ite_true]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    apply mul_comm
  rw [hh]
  apply traceOutRight_gram
  simpa only [conjTranspose_conjTranspose] using gram_conj Wᴴ Z.positive

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {L : Type} [Fintype L]

def outcome (Z : DensityOn (Wire d × Fin k)) (P : Matrix (Fin k) (Fin k) ℂ)
    (a : O d.1) (b : O d.2) := (tomographyMap (reduce Z P) (a,b)).re

def forecast (Z : DensityOn (Wire d × Fin k)) (P : Matrix (Fin k) (Fin k) ℂ)
    (a : O d.1) := ∑ b, outcome Z P a b

def massP (Z : DensityOn (Wire d × Fin k)) (P : Matrix (Fin k) (Fin k) ℂ) :=
  ∑ a, forecast Z P a

def Realizes (Z : DensityOn (Wire d × Fin k)) (P : L → Matrix (Fin k) (Fin k) ℂ)
    (p : L → ℝ) (Y : L → Density d) :=
  (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ ∀ j, reduce Z (P j) = (p j:ℂ) • (Y j).mat

theorem reduce_sum (Z : DensityOn (Wire d × Fin k)) {P : L → Matrix (Fin k) (Fin k) ℂ}
    (h : instrument P) : (∑ j, reduce Z (P j)) = Z.discardRight.mat := by
  have hh : (∑ j, ((1:Sq d) ⊗ₖ P j) * Z.mat) = Z.mat := by
    rw [← Matrix.sum_mul,sum_kronecker_right,h.2,one_kronecker_one,Matrix.one_mul]
  change _ = traceOutRight Z.mat
  conv_rhs => rw [← hh]
  ext a b
  simp only [reduce,Matrix.sum_apply,traceOutRight]
  rw [sum_comm]

theorem realize (Z : DensityOn (Wire d × Fin k)) {P : L → Matrix (Fin k) (Fin k) ℂ}
    (h : instrument P) : ∃ p Y, Realizes Z P p Y := by
  choose p Y hp hy using fun j => normalizeOn _ (reduce_pos Z (h.1 j)) Z.discardRight
  refine ⟨p,fun j => ⟨(Y j).mat,(Y j).positive,(Y j).normed⟩,hp,?_,hy⟩
  have ht := congrArg trace (reduce_sum Z h)
  simp only [trace_sum,hy,trace_smul,DensityOn.normed,smul_eq_mul,mul_one,
    Z.discardRight.normed,← Complex.ofReal_sum] at ht
  exact_mod_cast ht

variable {Z : DensityOn (Wire d × Fin k)} {P : L → Matrix (Fin k) (Fin k) ℂ}
    {p : L → ℝ} {Y : L → Density d}

theorem Realizes.out (h : Realizes Z P p Y) (j : L) (a : O d.1) (b : O d.2) :
    outcome Z (P j) a b = p j * law (Y j) (a,b) := by
  simp only [outcome,h.2.2,law,map_smul,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]

theorem Realizes.pred (h : Realizes Z P p Y) (j : L) (a : O d.1) :
    forecast Z (P j) a = p j * la (Y j) a := by
  simp only [forecast,h.out,la,mul_sum]

theorem Realizes.mass (h : Realizes Z P p Y) (j : L) : massP Z (P j) = p j := by
  simp only [massP,h.pred,← mul_sum,la_sum,mul_one]

theorem Realizes.law_sum (h : Realizes Z P p Y) (hi : instrument P)
    (X : Density d) (hz : Z.discardRight.mat = X.mat) (a : PairOutcome d) :
    law X a = ∑ j, p j * law (Y j) a := by
  have he := (reduce_sum Z hi).trans hz
  simp only [law,← he,h.2.2,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Complex.re_sum,Complex.re_ofReal_mul]

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def bias (X : Density d) (a : O d.1) (b : O d.2) :=
  law X (a,b) - la X a * lb X b

def purity (X : Density d) := ∑ a, (la X a)^2

theorem purity_le (X : Density d) : purity X ≤ 1 := by
  refine (sum_le_sum ?_).trans_eq (la_sum X)
  intro a _
  rw [sq]
  exact mul_le_of_le_one_right (la_pos X a) (la_le X a)

def gain (X : Density d) (a : O d.1) (b : O d.2) :=
  la X a + bias X a b

theorem gain_bounds (X : Density d) (a : O d.1) (b : O d.2) :
    0 ≤ gain X a b ∧ gain X a b ≤ 1 := by
  have hh : law X (a,b) ≤ lb X b :=
    single_le_sum (f:=fun j => law X (j,b)) (fun _ _ => law_nonneg _ _) (mem_univ a)
  unfold gain bias
  constructor
  · nlinarith [law_nonneg X (a,b),la_pos X a,lb_le X b]
  nlinarith [mul_nonneg (sub_nonneg.mpr (la_le X a)) (sub_nonneg.mpr (lb_le X b))]

def reward (u x m : ℝ) := 2*u*x-u^2*m

theorem reward_est {u t s p y : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hp : 0 ≤ p) :
    reward u t s ≤ p * y^2 + 2 * |t-p*y| + |s-p| := by
  have h₁ : 2*u*(t-p*y) ≤ 2*|t-p*y| := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hu).trans
      (mul_le_of_le_one_left (abs_nonneg _) hu')) (by norm_num)
  have h₂ : u^2*(p-s) ≤ |s-p| := by
    rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg u)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith))
  unfold reward
  nlinarith only [h₁,h₂,mul_nonneg hp (sq_nonneg (y-u))]

theorem improve (X : Density d) (q : PairOutcome d) :
    purity X + (bias X q.1 q.2)^2 ≤
    ∑ b, ∑ a, reward (gain X a b) (law X (a,b)) (lb X b) := by
  have h (a : O d.1) (b : O d.2) :
      reward (la X a) (law X (a,b)) (lb X b) + (bias X a b)^2 ≤
        reward (gain X a b) (law X (a,b)) (lb X b) := by
    have ht := mul_nonneg (sub_nonneg.mpr (lb_le X b)) (sq_nonneg (bias X a b))
    unfold reward gain bias at *
    linarith only [ht]
  refine le_trans ?_ (sum_le_sum fun b _ => sum_le_sum fun a _ => h a b)
  simp only [sum_add_distrib]
  apply add_le_add
  · rw [sum_comm]
    apply sum_le_sum
    intro a _
    simp only [reward,sum_sub_distrib,← mul_sum,lb_sum,mul_one]
    change (la X a)^2 ≤ 2*la X a*la X a - (la X a)^2
    exact le_of_eq (by ring)
  exact (single_le_sum (f:=fun a => (bias X a q.2)^2) (fun _ _ => sq_nonneg _)
    (mem_univ q.1)).trans (single_le_sum (f:=fun b => ∑ a, (bias X a b)^2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (mem_univ q.2))

variable {L : Type} [Fintype L]

theorem variance (p x : L → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    (∑ j, p j * x j)^2 ≤ ∑ j, p j * (x j)^2 := by
  let m := ∑ j, p j * x j
  have h : 0 ≤ ∑ j, p j * ((x j)^2 - (2*m)*x j + m^2) := by
    apply sum_nonneg
    intro j _
    exact mul_nonneg (hp j) (by nlinarith [sq_nonneg (x j - m)])
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,hs,one_mul] at h
  simp_rw [mul_left_comm (p _) (2*m)] at h
  rw [← mul_sum] at h
  change 0 ≤ _ - 2*m*m + m^2 at h
  change m^2 ≤ _
  linarith

theorem variance_gap {Z : DensityOn (Wire d × Fin k)} {P : L → Matrix (Fin k) (Fin k) ℂ}
    {p : L → ℝ} {Y : L → Density d} (h : Realizes Z P p Y) (hi : instrument P)
    (X : Density d) (hz : Z.discardRight.mat = X.mat) {δ : ℝ} (hd : 0 < δ)
    (hg : ∀ y ∈ convexHull ℝ (productLaws d), δ ≤ dist (law X) y) :
    ∃ q : PairOutcome d, (δ/2)^2 ≤ ∑ j, p j * (bias (Y j) q.1 q.2)^2 := by
  classical
  let y := fun j (q : PairOutcome d) => la (Y j) q.1 * lb (Y j) q.2
  let z := ∑ j, p j • y j
  have he : z ∈ convexHull ℝ (productLaws d) :=
    (convex_convexHull ℝ _).sum_mem (fun j _ => h.1 j) h.2.1
      (fun j _ => subset_convexHull ℝ _ (independent (Y j)))
  by_contra! hn
  have ht : dist (law X) z ≤ δ/2 := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ/2)).mpr
    intro q
    have hh := (variance p (fun j => bias (Y j) q.1 q.2) h.1 h.2.1).trans_lt (hn q)
    have hx : law X q - z q = ∑ j, p j * bias (Y j) q.1 q.2 := by
      rw [h.law_sum hi X hz]
      simp only [z,y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bias,mul_sub,sum_sub_distrib]
    rw [Pi.sub_apply,hx,Real.norm_eq_abs]
    exact abs_le.mpr (by constructor <;> nlinarith)
  linarith [hg z he]

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {L : Type} [Fintype L]

def loss (Z : DensityOn (Wire d × Fin k)) (P : L → Matrix (Fin k) (Fin k) ℂ)
    (Q : L × O d.2 → Matrix (Fin k) (Fin k) ℂ) (u : L × O d.2) :=
  ∑ a, (2 * |outcome Z (P u.1) a u.2 - forecast Z (Q u) a| +
    |(∑ x, outcome Z (P u.1) x u.2) - massP Z (Q u)|)

def Simulation : Prop :=
  ∀ (d : Dim) (ε : ℝ), 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ {k : ℕ} (Z : DensityOn (Wire d × Fin k)), conditionalMutualInfo Z ≤ η →
    ∀ {L : Type} [Fintype L] (P : L → Matrix (Fin k) (Fin k) ℂ), instrument P →
      ∃ Q : L × O d.2 → Matrix (Fin k) (Fin k) ℂ, instrument Q ∧ ∑ u, loss Z P Q u ≤ ε

def attainable (Z : DensityOn (Wire d × Fin k)) : Set ℝ :=
  {v | ∃ (L : Type) (_ : Fintype L) (P : L → Matrix (Fin k) (Fin k) ℂ) (p : L → ℝ)
    (Y : L → Density d), instrument P ∧ Realizes Z P p Y ∧ v = ∑ j, p j * purity (Y j)}

theorem attainable_nonempty (Z : DensityOn (Wire d × Fin k)) : (attainable Z).Nonempty := by
  let P : Unit → Matrix (Fin k) (Fin k) ℂ := fun _ => 1
  have hi : instrument P := ⟨fun _ => gram_of_psd PosSemidef.one,by simp [P]⟩
  obtain ⟨p,Y,h⟩ := realize Z hi
  exact ⟨_,Unit,inferInstance,P,p,Y,hi,h,rfl⟩

theorem attainable_bound (Z : DensityOn (Wire d × Fin k)) : BddAbove (attainable Z) := by
  refine ⟨1,?_⟩
  rintro _ ⟨L,t,P,p,Y,_,h,rfl⟩
  exact (sum_le_sum fun j _ => mul_le_of_le_one_right (h.1 j) (purity_le _)).trans_eq h.2.1

variable {Z : DensityOn (Wire d × Fin k)} {P : L → Matrix (Fin k) (Fin k) ℂ}
    {p : L → ℝ} {Y : L → Density d}
    {Q : L × O d.2 → Matrix (Fin k) (Fin k) ℂ}
    {q : L × O d.2 → ℝ} {V : L × O d.2 → Density d}

theorem transfer_row (h : Realizes Z P p Y) (g : Realizes Z Q q V) (u : L × O d.2) :
    p u.1 * (∑ a, reward (gain (Y u.1) a u.2) (law (Y u.1) (a,u.2)) (lb (Y u.1) u.2)) ≤
    q u * purity (V u) + loss Z P Q u := by
  rw [mul_sum,purity,mul_sum,loss,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  obtain ⟨h₁,h₂⟩ := gain_bounds (Y u.1) a u.2
  have hh := reward_est (t:=outcome Z (P u.1) a u.2) (s:=∑ x, outcome Z (P u.1) x u.2)
    (y:=la (V u) a) h₁ h₂ (g.1 u)
  rw [g.pred,g.mass,← add_assoc]
  refine le_trans (le_of_eq ?_) hh
  simp only [h.out,← mul_sum,reward,lb]
  ring

theorem transfer (h : Realizes Z P p Y) (g : Realizes Z Q q V) (a : PairOutcome d) :
    (∑ j, p j * purity (Y j)) + (∑ j, p j * (bias (Y j) a.1 a.2)^2) ≤
    (∑ u, q u * purity (V u)) + (∑ u, loss Z P Q u) := by
  have hb := sum_le_sum (s:=univ) fun u _ => transfer_row h g u
  rw [sum_add_distrib,Fintype.sum_prod_type] at hb
  refine le_trans ?_ hb
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [← mul_add,← mul_sum]
  exact mul_le_mul_of_nonneg_left (improve _ a) (h.1 j)

theorem gap_info (sim : Simulation) (X : Density d) (hx : ¬Separable X.mat) :
    ∃ η : ℝ, 0 < η ∧ ∀ {k} (Z : DensityOn (Wire d × Fin k)), Z.discardRight.mat = X.mat →
      η < conditionalMutualInfo Z := by
  obtain ⟨δ,hd,hg⟩ := gap X hx
  let ε := (δ/2)^2 / 3
  have hp : 0 < ε := by unfold ε; positivity
  obtain ⟨η,hη,hr⟩ := sim d ε hp
  refine ⟨η,hη,?_⟩
  intro k Z hz
  by_contra! hn
  let s := sSup (attainable Z)
  obtain ⟨v,⟨L,t,P,p,Y,hi,h,he⟩,hv⟩ := exists_lt_of_lt_csSup (attainable_nonempty Z)
    (show s - ε < s from sub_lt_self _ hp)
  obtain ⟨a,ha⟩ := variance_gap h hi X hz hd hg
  obtain ⟨Q,hQ,hl⟩ := hr Z hn P hi
  obtain ⟨q,V,g⟩ := realize Z hQ
  have hu : ∑ u, q u * purity (V u) ≤ s := le_csSup (attainable_bound Z)
    ⟨L × O d.2,inferInstance,Q,q,V,hQ,g,rfl⟩
  have hc := transfer h g a
  rw [he] at hv
  have hh : (δ/2)^2 = 3 * ε := by unfold ε; ring
  linarith only [hv,hu,hc,hl,ha,hh,hp]

theorem faithful (sim : Simulation) : Faithful squashedEntanglement := by
  rintro ⟨⟨d,X⟩,hx⟩
  obtain ⟨η,hη,h⟩ := gap_info sim X hx
  change 0 < sInf (squashingValues ⟨_,X⟩)
  refine lt_of_lt_of_le (half_pos hη) (le_csInf (squashingValues_nonempty _) ?_)
  rintro _ ⟨k,Z,hz,rfl⟩
  exact div_le_div_of_nonneg_right (h Z hz).le (by norm_num)

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def ReadoutRecovery : Prop :=
  ∀ (d : Dim) (ε : ℝ), 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ {k : ℕ} (Z : DensityOn (Wire d × Fin k)), conditionalMutualInfo Z ≤ η →
    ∀ {L : Type} [Fintype L] (P : L → Matrix (Fin k) (Fin k) ℂ), instrument P →
      ∃ Q : L × O d.2 → Matrix (Fin k) (Fin k) ℂ, instrument Q ∧
        (∑ u, ∑ a, |outcome Z (P u.1) a u.2 - forecast Z (Q u) a|) ≤ ε

theorem simulation_of_recovery (h : ReadoutRecovery) : Simulation := by
  intro d ε he
  let c := 2 + (Fintype.card (O d.1):ℝ)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨η,hη,ht⟩ := h d (ε/c) (div_pos he hc)
  refine ⟨η,hη,?_⟩
  intro k Z hz L _ P hp
  obtain ⟨Q,hq,hs⟩ := ht Z hz P hp
  refine ⟨Q,hq,?_⟩
  have he' := (le_div_iff₀ hc).mp hs
  rw [mul_comm,Finset.mul_sum] at he'
  refine (sum_le_sum ?_).trans he'
  intro u _
  let x := fun a => outcome Z (P u.1) a u.2 - forecast Z (Q u) a
  have hb : |(∑ a, outcome Z (P u.1) a u.2) - massP Z (Q u)| ≤ ∑ a, |x a| := by
    rw [massP,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  rw [loss,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  unfold c
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))

theorem faithful_of_recovery (h : ReadoutRecovery) : Faithful squashedEntanglement :=
  faithful (simulation_of_recovery h)

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def energy (B : Frame I) (M : Matrix I I ℂ) := (trace (B.op * (Mᴴ * M))).re

theorem energy_sum (A B : Frame I) (M : Matrix I I ℂ) :
    energy B M = ∑ i, ∑ j, B.p j * Complex.normSq (coord A B M i j) :=
  trace_rev_square A B M

theorem energy_pos (B : Frame I) (M : Matrix I I ℂ) : 0 ≤ energy B M := by
  rw [energy_sum B]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (B.pos j) (Complex.normSq_nonneg _)

abbrev refState (X : DensityOn (I × J)) := extra I (frame X.discardLeft)

theorem energy_lift (X : DensityOn (I × J × K)) (M : Matrix (I × J) (I × J) ℂ) :
    energy (refState X) (liftLast K M) = energy (refState (dropLast X)) M := by
  simp only [energy,refState,extra_op,frame_op,lift_adjoint,lift_mul,lift_trace,lift_extra]

theorem energy_triangle (B : Frame I) (M N : Matrix I I ℂ) :
    energy B (M - N) ≤ 2 * (energy B M + energy B N) := by
  have h := energy_pos B (M+N)
  simp only [energy,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re] at h ⊢
  linarith

def excess (X : DensityOn (I × J × K)) (t : ℝ) :=
  derivative (frame X) (refState X) t -
    derivative (frame (dropLast X)) (refState (dropLast X)) t

def deficit (X : DensityOn (I × J × K)) (t : ℝ) :=
  path (frame X) (refState X) t - path (frame (dropLast X)) (refState (dropLast X)) t

theorem mismatch (X : DensityOn (I × J × K)) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    energy (refState X) (optimizer (frame X) (refState X) t -
      liftLast K (optimizer (frame (dropLast X)) (refState (dropLast X)) t)) ≤ excess X t := by
  let A := frame X
  let B := refState X
  let C := frame (dropLast X)
  let D := refState (dropLast X)
  let M := optimizer C D t
  let N := liftLast K M
  have hc : cost A.op B.op t N = cost C.op D.op t M := by
    simp only [A,B,C,D,N,refState,cost,extra_op,frame_op,lift_adjoint,lift_mul,lift_trace,lift_extra]
    rfl
  have hu := cost_difference C D (optimizer C D t) ht
  simp only [sub_self,map_zero,mul_zero,sum_const_zero,add_zero] at hu
  have he := cost_difference A B N ht
  rw [hc,show M = optimizer C D t from rfl,hu,show trace A.op = trace C.op from
    (discard_simulates X).1] at he
  apply le_of_mul_le_mul_left _ ht.1
  change t * energy B (optimizer A B t - N) ≤ t * (derivative A B t - derivative C D t)
  rw [energy_sum A,show coord A B (optimizer A B t - N) =
    coord A B (optimizer A B t) - coord A B N by simp [coord, Matrix.mul_sub,Matrix.sub_mul]]
  rw [mul_sub,← add_sub_cancel_left (trace C.op).re (t * derivative A B t),← he]
  simp only [add_sub_cancel_left,add_assoc]
  simp only [mul_sum, Matrix.sub_apply,Complex.normSq_eq_norm_sq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [norm_sub_rev,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr ht.2.le) (A.pos i))) (sq_nonneg _)

theorem deficit_deriv (X : DensityOn (I × J × K)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (deficit X) (excess X t) t :=
  (path_deriv (frame_compatible X) ht).sub (path_deriv (frame_compatible (dropLast X)) ht)

theorem deficit_mono (X : DensityOn (I × J × K)) :
    MonotoneOn (deficit X) (Set.Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t ht => (deficit_deriv X ht).continuousAt.continuousWithinAt
  · exact fun t ht => (deficit_deriv X (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(deficit_deriv X (interior_subset ht)).deriv]
    rw [interior_Icc] at ht
    exact sub_nonneg.mpr (derivative_mono (discard_simulates X) ht)

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def shift (s : ℝ) := s^2 / (1+s^2)

theorem shift_mem {s : ℝ} (hs : 0 < s) : shift s ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by unfold shift; positivity, (div_lt_one (by positivity : 0 < 1+s^2)).mpr (by linarith)⟩

theorem shift_deriv (s : ℝ) : HasDerivAt shift (2*s*(1/(1+s^2))^2) s := by
  have h := (hasDerivAt_id' s).pow 2
  refine (h.div (h.const_add 1) (show 1+s^2 ≠ 0 by positivity)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

def arc (x y s : ℝ) : ℝ :=
  if x = 0 then 0 else if y = 0 then s else
    Real.sqrt x / Real.sqrt y * Real.arctan (s * (Real.sqrt y / Real.sqrt x))

theorem arc_deriv {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < s) :
    HasDerivAt (arc x y) (1/(1+s^2) * (x / mix x y (shift s))) s := by
  unfold arc
  rcases hx.eq_or_lt with hx|hx
  · subst x
    simp only [ite_true,zero_div,mul_zero]
    exact hasDerivAt_const _ _
  have hm := (mix_pos hx hy (shift_mem hs)).ne'
  rcases hy.eq_or_lt with hy|hy
  · subst y
    simp only [hx.ne',ite_true]
    refine (hasDerivAt_id' s).congr_deriv ?_
    field_simp
    unfold mix shift
    field_simp
    ring
  simp only [hx.ne',hy.ne']
  have hp := Real.sqrt_pos.mpr hx
  have hq := Real.sqrt_pos.mpr hy
  refine ((((hasDerivAt_id' s).mul_const (Real.sqrt y / Real.sqrt x)).arctan).const_mul
    (Real.sqrt x / Real.sqrt y)).congr_deriv ?_
  field_simp
  simp only [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  unfold mix shift
  field_simp
  ring

def chart (A B : Frame I) (f : ℝ → ℝ → ℝ) : Matrix I I ℂ :=
  let T : Matrix I I ℂ := fun i j => (f (A.p i) (B.p j) : ℂ) * coord A B 1 i j
  A.U * T * B.Uᴴ

theorem chart_coord (A B : Frame I) (f : ℝ → ℝ → ℝ) (i j : I) :
    coord A B (chart A B f) i j = (f (A.p i) (B.p j) : ℂ) * coord A B 1 i j := by
  have he (M : Matrix I I ℂ) : coord A B (A.U * M * B.Uᴴ) = M := by
    rw [coord,← Matrix.mul_assoc,← Matrix.mul_assoc,A.left,one_mul,Matrix.mul_assoc,B.left,mul_one]
  exact congrArg (fun M : Matrix I I ℂ => M i j)
    (he (fun a b => (f (A.p a) (B.p b):ℂ) * coord A B 1 a b))

def curve (X : DensityOn (I × J)) (s : ℝ) :=
  chart (frame X) (refState X) (fun x y => arc x y s)

def variation (X : DensityOn (I × J)) (s : ℝ) :=
  ((1/(1+s^2) : ℝ):ℂ) • optimizer (frame X) (refState X) (shift s)

theorem curve_deriv (X : DensityOn (I × J)) {s : ℝ} (hs : 0 < s) (i j : I × J) :
    HasDerivAt (fun t => curve X t i j) (variation X s i j) s := by
  let A := frame X
  let B := refState X
  let M : ℝ → Matrix (I × J) (I × J) ℂ := fun t i j =>
    (arc (A.p i) (B.p j) t : ℂ) * coord A B 1 i j
  let N : Matrix (I × J) (I × J) ℂ := fun i j =>
    pivot (A.p i) (B.p j) (shift s) (coord A B 1 i j)
  change HasDerivAt (fun t => (A.U * M t * B.Uᴴ) i j)
    (((1/(1+s^2) : ℝ):ℂ) * (A.U * N * B.Uᴴ) i j) s
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine HasDerivAt.fun_sum fun k _ => ?_
  refine HasDerivAt.fun_sum fun l _ => ?_
  refine ((((arc_deriv (A.pos l) (B.pos k) hs).ofReal_comp.mul_const
    (coord A B 1 l k)).const_mul (A.U i l)).mul_const (B.Uᴴ k j)).congr_deriv ?_
  simp only [N,pivot,Complex.ofReal_mul]
  ring

def deviation (X : DensityOn (I × J × K)) (s : ℝ) :=
  curve X s - liftLast K (curve (dropLast X) s)

def velocity (X : DensityOn (I × J × K)) (s : ℝ) :=
  variation X s - liftLast K (variation (dropLast X) s)

theorem deviation_deriv (X : DensityOn (I × J × K)) {s : ℝ} (hs : 0 < s) (i j : I × J × K) :
    HasDerivAt (fun t => deviation X t i j) (velocity X s i j) s :=
  (curve_deriv X hs i j).sub ((curve_deriv (dropLast X) hs (i.1,i.2.1) (j.1,j.2.1)).mul_const
    ((1:Matrix K K ℂ) i.2.2 j.2.2))

theorem velocity_bound (X : DensityOn (I × J × K)) {s : ℝ} (hs : 0 < s) :
    energy (refState X) (velocity X s) ≤ (1/(1+s^2))^2 * excess X (shift s) := by
  have h (M : Matrix (I × J) (I × J) ℂ) (z : ℂ) : liftLast K (z • M) = z • liftLast K M := by
    ext i j
    change z * _ * _ = z * (_ * _)
    rw [mul_assoc]
  have he (M : Matrix (I × J × K) (I × J × K) ℂ) (a : ℝ) :
      energy (refState X) ((a:ℂ) • M) = a^2 * energy (refState X) M := by
    simp only [energy,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    ring
  rw [velocity,variation,variation,h,← smul_sub,he]
  exact mul_le_mul_of_nonneg_left (mismatch X (shift_mem hs)) (sq_nonneg _)

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def dotB (B : Frame I) (M N : Matrix I I ℂ) := (trace (B.op * (Mᴴ * N))).re

theorem dotB_symm (B : Frame I) (M N : Matrix I I ℂ) : dotB B M N = dotB B N M := by
  have he : B.opᴴ = B.op := by
    have hd : star (fun i => (B.p i : ℂ)) = fun i => (B.p i : ℂ) := by ext; simp
    simp [Frame.op,conjTranspose_mul,Matrix.mul_assoc,hd]
  have h := congrArg Complex.re (trace_conjTranspose (B.op * (Nᴴ * M)))
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,he,
    trace_mul_comm,Complex.star_def,Complex.conj_re] at h
  exact h

theorem dotB_le (B : Frame I) (M N : Matrix I I ℂ) (r : ℝ) :
    2*r * dotB B M N ≤ energy B M + r^2 * energy B N := by
  have h := energy_pos B (M - (r:ℂ) • N)
  have hh := dotB_symm B M N
  simp only [energy,dotB,conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,
    smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at h hh ⊢
  rw [← hh] at h
  linarith

theorem dot_deriv (X : DensityOn (I × J × K)) (M : Matrix (I × J × K) (I × J × K) ℂ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => dotB (refState X) M (deviation X t))
      (dotB (refState X) M (velocity X s)) s := by
  unfold dotB
  apply Complex.reCLM.hasFDerivAt.comp_hasDerivAt
  simp only [trace,Matrix.diag,Matrix.mul_apply]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  apply HasDerivAt.const_mul
  exact HasDerivAt.fun_sum fun k _ => (deviation_deriv X hs k i).const_mul _

theorem deviation_estimate (X : DensityOn (I × J × K)) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    energy (refState X) (deviation X b - deviation X a) ≤ b/a * deficit X 1 := by
  let B := refState X
  let M := deviation X b - deviation X a
  let f (s : ℝ) := s * energy B M + b^2/a * deficit X (shift s) -
    2*b * dotB B M (deviation X s)
  let g (s : ℝ) := energy B M + b^2/a * (excess X (shift s) * (2*s*(1/(1+s^2))^2)) -
    2*b * dotB B M (velocity X s)
  have hd (s : ℝ) (hs : s ∈ Set.Icc a b) : HasDerivAt f (g s) s := by
    have h := ha.trans_le hs.1
    have ht := shift_mem h
    have hh := (deficit_deriv X ⟨ht.1.le,ht.2.le⟩).comp s (shift_deriv s)
    simpa only [one_mul,Function.comp_def,Pi.add_def,Pi.sub_def,f,g,B] using ((((hasDerivAt_id' s).mul_const (energy B M)).add
      (hh.const_mul (b^2/a))).sub ((dot_deriv X M h).const_mul (2*b)))
  have hm : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro s hs
    have h := interior_subset hs
    have hp := ha.trans_le h.1
    rw [(hd s h).deriv]
    apply sub_nonneg.mpr
    apply (dotB_le B M (velocity X s) b).trans
    apply add_le_add le_rfl
    have hv := velocity_bound X hp
    have hw := (energy_pos _ _).trans hv
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg b)).trans ?_
    calc
      _ ≤ b^2/a * (2*s) * ((1/(1+s^2))^2 * excess X (shift s)) := by
        apply mul_le_mul_of_nonneg_right _ hw
        rw [div_mul_eq_mul_div,le_div_iff₀ ha]
        exact mul_le_mul_of_nonneg_left (by linarith [h.1]) (sq_nonneg _)
      _ = _ := by ring
  have he := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hb := ha.trans_le hab
  have h₁ := deficit_mono X (Set.left_mem_Icc.mpr zero_le_one)
    ⟨(shift_mem ha).1.le,(shift_mem ha).2.le⟩ (shift_mem ha).1.le
  have h₂ := deficit_mono X ⟨(shift_mem hb).1.le,(shift_mem hb).2.le⟩
    (Set.right_mem_Icc.mpr zero_le_one) (shift_mem hb).2.le
  rw [show deficit X 0 = 0 by simp [deficit,path_zero]] at h₁
  have h₃ : dotB B M (deviation X b) - dotB B M (deviation X a) = energy B M := by
    change _ = dotB B M (deviation X b - deviation X a)
    simp only [dotB,Matrix.mul_sub,trace_sub,Complex.sub_re]
  change energy B M ≤ _
  apply le_of_mul_le_mul_left _ hb
  rw [← mul_assoc,← mul_div_assoc,← sq]
  unfold f at he
  have h₄ : 0 ≤ b^2/a := by positivity
  linarith only [he,mul_nonneg ha.le (energy_pos B M),mul_nonneg h₄ h₁,
    mul_le_mul_of_nonneg_left h₂ h₄,congrArg (fun x => 2*b*x) h₃]

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def limitRatio (x y : ℝ) := Real.sqrt x / Real.sqrt y
def halfPi := Real.pi / 2

theorem halfPi_pos : 0 < halfPi := half_pos Real.pi_pos

theorem arc_near {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < s) :
    (arc x y s)^2 ≤ s^2 := by
  rcases hx.eq_or_lt with hx|hx
  · simp [arc,← hx,sq_nonneg]
  rcases hy.eq_or_lt with hy|hy
  · simp [arc,← hy,hx.ne']
  have hp := Real.sqrt_pos.mpr hx
  have hq := Real.sqrt_pos.mpr hy
  have hz : 0 ≤ s * (Real.sqrt y / Real.sqrt x) := by positivity
  simp only [arc,hx.ne',hy.ne',ite_false]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.arctan_nonneg.mpr hz)) ?_ 2
  exact (mul_le_mul_of_nonneg_left (Real.arctan_le_self hz)
    (show 0 ≤ Real.sqrt x / Real.sqrt y by positivity)).trans_eq (by field_simp)

theorem arc_far {x y w r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hc : y = 0 → x*w = 0) (hr : 0 < r) :
    r * (y * ((halfPi * limitRatio x y - arc x y (Real.exp r))^2 * w)) ≤
    halfPi^2 * (x*w*(Real.log x - Real.log y) + y*w) + x*w := by
  rcases hy.eq_or_lt with hy|hy
  · have hh := hc hy.symm
    rw [← hy,zero_mul,zero_mul,hh,zero_mul]
    simp
  rcases hx.eq_or_lt with hx|hx
  · subst x
    simp only [arc,ite_true,limitRatio,Real.sqrt_zero,zero_div,mul_zero,sub_self,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,zero_add,add_zero]
    positivity
  have hp := Real.sqrt_pos.mpr hx
  have hq := Real.sqrt_pos.mpr hy
  let z := Real.exp r * (Real.sqrt y / Real.sqrt x)
  have hz : 0 < z := by unfold z; positivity
  have hid : y * ((halfPi * limitRatio x y - arc x y (Real.exp r))^2 * w) =
      (halfPi - Real.arctan z)^2 * (x*w) := by
    simp only [arc,limitRatio,hx.ne',hy.ne',ite_false,z]
    rw [mul_comm halfPi,← mul_sub,mul_pow,div_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
    field_simp
  rw [hid]
  have h₁ : 0 ≤ halfPi - Real.arctan z := sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le
  have h₂ : 0 ≤ x*w*(Real.log x - Real.log y) + y*w := by
    have h := mul_le_mul_of_nonneg_right (log_tangent hx hy) hw
    nlinarith only [h,mul_nonneg hx.le hw]
  rcases le_total r (Real.log x - Real.log y) with h|h
  · have h₃ : halfPi - Real.arctan z ≤ halfPi :=
      sub_le_self _ (Real.arctan_nonneg.mpr hz.le)
    calc
      _ ≤ (Real.log x - Real.log y) * (halfPi^2 * (x*w)) := by
        exact mul_le_mul h (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ h₃ 2)
          (mul_nonneg hx.le hw)) (by positivity) (hr.le.trans h)
      _ ≤ _ := by linarith only [mul_nonneg (sq_nonneg halfPi) (mul_nonneg hy.le hw),mul_nonneg hx.le hw]
  have hu : x ≤ Real.exp r * y := by
    rw [← div_le_iff₀ hy,← Real.log_le_log_iff (div_pos hx hy) (Real.exp_pos r),
      Real.log_div hx.ne' hy.ne',Real.log_exp]
    exact h
  have hv : r ≤ z^2 := by
    unfold z
    rw [mul_pow,div_pow,Real.sq_sqrt hy.le,Real.sq_sqrt hx.le,← mul_div_assoc,le_div_iff₀ hx]
    calc
      _ ≤ Real.exp r * (Real.exp r * y) :=
        mul_le_mul (by linarith [Real.add_one_le_exp r]) hu hx.le (Real.exp_pos r).le
      _ = _ := by ring
  have h₃ : halfPi - Real.arctan z ≤ z⁻¹ := by
    rw [halfPi,← Real.arctan_inv_of_pos hz]
    exact Real.arctan_le_self (by positivity)
  have h₄ : r * (halfPi - Real.arctan z)^2 ≤ 1 := by
    refine (mul_le_mul hv (pow_le_pow_left₀ h₁ h₃ 2) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
    field_simp
  rw [← mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) h₄).trans (le_add_of_nonneg_left
    (mul_nonneg (sq_nonneg _) h₂))

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem weight_mass_left (A B : Frame I) :
    (∑ i, ∑ j, A.p i * weight A B i j) = (trace A.op).re := by
  simpa only [weight,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using (trace_square A B 1).symm

theorem weight_mass_right (A B : Frame I) :
    (∑ i, ∑ j, B.p j * weight A B i j) = (trace B.op).re := by
  simpa only [weight,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using (trace_rev_square A B 1).symm

theorem ref_mass (X : DensityOn (I × J)) : (trace (refState X).op).re = Fintype.card I := by
  rw [refState,extra_op,frame_op,trace_kronecker,X.discardLeft.normed,mul_one,trace_one]
  simp

theorem energy_near (X : DensityOn (I × J)) {a : ℝ} (ha : 0 < a) :
    energy (refState X) (curve X a) ≤ a^2 * Fintype.card I := by
  let A := frame X
  let B := refState X
  rw [energy_sum A,← ref_mass X,← weight_mass_right A]
  simp only [curve,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [chart_coord,Complex.normSq_mul,Complex.normSq_ofReal,mul_left_comm (a^2),← sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (arc_near (A.pos i) (B.pos j) ha) (Complex.normSq_nonneg _)) (B.pos j)

def transport (X : DensityOn (I × J)) := chart (frame X) (refState X) limitRatio

def cutoff (X : DensityOn (I × J)) (r : ℝ) :=
  (halfPi:ℂ) • transport X - curve X (Real.exp r)

def capError (I : Type) [Fintype I] := halfPi^2 * (Fintype.card I + (Fintype.card I:ℝ)) + 1

theorem capError_pos (I : Type) [Fintype I] : 0 < capError I := by unfold capError; positivity

theorem path_bound (X : DensityOn (I × J)) :
    path (frame X) (refState X) 1 ≤ Fintype.card I := by
  rw [refState,path_one]
  have hh := H_triangle_left X
  have hu := H_bound X.discardRight
  unfold H at hh hu
  unfold cap at hu
  exact (le_div_iff₀ log_two_pos).mp (by linarith)

theorem energy_far (X : DensityOn (I × J)) {r : ℝ} (hr : 0 < r) :
    energy (refState X) (cutoff X r) ≤ capError I / r := by
  let A := frame X
  let B := refState X
  have hc : coord A B (cutoff X r) =
      (halfPi:ℂ) • coord A B (transport X) - coord A B (curve X (Real.exp r)) := by
    simp only [cutoff,coord,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm]
  calc
    _ ≤ halfPi^2 * (path A B 1 + (trace B.op).re) + (trace A.op).re := by
      change r * energy B (cutoff X r) ≤ _
      rw [energy_sum A,hc,← weight_mass_left A B,← weight_mass_right A B]
      simp only [path,mix,sub_self,zero_mul,one_mul,zero_add,mul_sum,← sum_add_distrib,
        Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,transport,curve]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [chart_coord,chart_coord,← mul_assoc (halfPi:ℂ),← sub_mul,← Complex.ofReal_mul,
        ← Complex.ofReal_sub,Complex.normSq_mul,Complex.normSq_ofReal,← sq]
      exact arc_far (A.pos i) (B.pos j) (Complex.normSq_nonneg _) (frame_compatible X i j) hr
    _ ≤ _ := by
      rw [show (trace B.op).re = _ from ref_mass X,show A = frame X from rfl,frame_op,X.normed,
        Complex.one_re,capError]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (path_bound X) le_rfl) (sq_nonneg _)) le_rfl

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem energy_scale (B : Frame I) (M : Matrix I I ℂ) (a : ℝ) :
    energy B ((a:ℂ) • M) = a^2 * energy B M := by
  simp only [energy,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  ring

theorem energy_add (B : Frame I) (M N : Matrix I I ℂ) :
    energy B (M + N) ≤ 2 * (energy B M + energy B N) := by
  have h := energy_triangle B M (-N)
  simpa only [sub_neg_eq_add,energy,conjTranspose_neg,neg_mul_neg] using h

def residual (X : DensityOn (I × J × K)) :=
  transport X - liftLast K (transport (dropLast X))

theorem residual_bound (X : DensityOn (I × J × K)) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hab : a ≤ Real.exp r) :
    halfPi^2 * energy (refState X) (residual X) ≤
      8 * (capError I / r) + 16 * (a^2 * Fintype.card I) +
        4 * (Real.exp r / a * deficit X 1) := by
  let B := refState X
  let Y := dropLast X
  let U := cutoff X r - liftLast K (cutoff Y r)
  have h₁ : energy B U ≤ 4 * (capError I / r) := by
    have h := energy_triangle B (cutoff X r) (liftLast K (cutoff Y r))
    unfold B at h
    rw [energy_lift] at h
    change energy (refState X) U ≤ _
    unfold U
    linarith only [h,energy_far X hr,energy_far Y hr]
  have h₂ : energy B (deviation X a) ≤ 4 * (a^2 * Fintype.card I) := by
    have h := energy_triangle (refState X) (curve X a) (liftLast K (curve Y a))
    rw [energy_lift] at h
    unfold B deviation
    linarith only [h,energy_near X ha,energy_near Y ha]
  have h₃ : energy B (deviation X (Real.exp r)) ≤
      2 * (Real.exp r / a * deficit X 1 + energy B (deviation X a)) := by
    have h := energy_add B (deviation X (Real.exp r) - deviation X a) (deviation X a)
    rw [sub_add_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_le_add (deviation_estimate X ha hab) le_rfl) (by norm_num))
  have hh : U + deviation X (Real.exp r) = (halfPi:ℂ) • residual X := by
    have hl (M N : Matrix (I × J) (I × J) ℂ) :
        liftLast K ((halfPi:ℂ) • M - N) = (halfPi:ℂ) • liftLast K M - liftLast K N := by
      ext i j
      change ((halfPi:ℂ) * M _ _ - N _ _) * _ = (halfPi:ℂ) * (M _ _ * _) - N _ _ * _
      rw [sub_mul,mul_assoc]
    unfold U cutoff deviation residual Y
    rw [hl,smul_sub]
    abel
  have h := energy_add B U (deviation X (Real.exp r))
  rw [hh,energy_scale] at h
  change halfPi^2 * energy B (residual X) ≤ _
  linarith only [h,h₁,h₂,h₃]

theorem residual_small (I : Type) [Fintype I] [DecidableEq I] {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
      (X : DensityOn (I × J × K)), deficit X 1 ≤ η → energy (refState X) (residual X) ≤ δ := by
  let c := halfPi^2 * δ
  have hc : 0 < c := mul_pos (pow_pos halfPi_pos _) hδ
  have hh := capError_pos I
  let n := (Fintype.card I:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let r := 1 + (16 * capError I + 32 * n) / c
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hr
  let a := 1/r
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a ≤ 1 := (div_le_one hp).mpr hr
  have h₂ : a ≤ Real.exp r := h₁.trans (by linarith [Real.add_one_le_exp r])
  have h₃ : 8 * (capError I / r) + 16 * (a^2 * n) ≤ c/2 := by
    have he : 16 * capError I + 32 * n ≤ c*r := by
      unfold r
      rw [mul_add,mul_div_cancel₀ _ hc.ne']
      linarith
    have hu : (16 * capError I + 32 * n) / r ≤ c := (div_le_iff₀ hp).mpr he
    rw [add_div,mul_div_assoc,mul_div_assoc] at hu
    have hv := mul_le_mul_of_nonneg_right (pow_le_of_le_one ha.le h₁ (by decide : (2:ℕ) ≠ 0)) hn
    change (1/r)^2 * n ≤ 1/r * n at hv
    unfold a
    linarith only [hu,hv,show 1/r*n=n/r by ring]
  refine ⟨c/8 / (Real.exp r/a),by positivity,?_⟩
  intro J K _ _ _ _ X hx
  have hv := (le_div_iff₀ (by positivity : 0 < Real.exp r/a)).mp hx
  have hb := residual_bound X ha hp h₂
  apply le_of_mul_le_mul_left _ (pow_pos halfPi_pos 2)
  change _ ≤ c
  unfold n at h₃
  linarith only [hv,hb,h₃]

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def diagFun (A : Frame I) (f : ℝ → ℝ) :=
  A.U * diagonal (fun i => (f (A.p i) : ℂ)) * A.Uᴴ

theorem diagFun_symm (A : Frame I) (f : ℝ → ℝ) : (diagFun A f)ᴴ = diagFun A f := by
  have hh : star (fun i => (f (A.p i):ℂ)) = fun i => (f (A.p i):ℂ) := by ext; simp
  simp [diagFun,conjTranspose_mul,Matrix.mul_assoc,hh]

theorem diagFun_mul (A : Frame I) (f g : ℝ → ℝ) :
    diagFun A f * diagFun A g = diagFun A (fun x => f x * g x) := by
  unfold diagFun
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ A.Uᴴ A.U,A.left,mul_one,
    Matrix.mul_assoc A.U,Matrix.diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem diagFun_ext (A : Frame I) {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → f x = g x) :
    diagFun A f = diagFun A g := by
  unfold diagFun
  simp only [h _ (A.pos _)]

theorem diagFun_extra (I : Type) [Fintype I] [DecidableEq I] (B : Frame J) (f : ℝ → ℝ) :
    diagFun (extra I B) f = (1 : Matrix I I ℂ) ⊗ₖ diagFun B f := by
  let E : Matrix I I ℂ := 1
  have hd : diagonal (fun j : I × J => (f (B.p j.2) : ℂ)) =
      E ⊗ₖ diagonal (fun j => (f (B.p j) : ℂ)) := by
    have he : E = diagonal (fun _ : I => (1:ℂ)) := diagonal_one.symm
    rw [he,diagonal_kronecker_diagonal]
    simp only [one_mul]
  simp only [diagFun,extra,hd,conjTranspose_kronecker,← mul_kronecker_mul,
    conjTranspose_one,mul_one,E]

def rootOp (A : Frame I) := diagFun A Real.sqrt
def invRoot (A : Frame I) := diagFun A (fun x => (Real.sqrt x)⁻¹)
def rangeOp (A : Frame I) := diagFun A (fun x => if x = 0 then 0 else 1)

theorem root_symm (A : Frame I) : (rootOp A)ᴴ = rootOp A := diagFun_symm _ _
theorem inv_symm (A : Frame I) : (invRoot A)ᴴ = invRoot A := diagFun_symm _ _
theorem range_symm (A : Frame I) : (rangeOp A)ᴴ = rangeOp A := diagFun_symm _ _

theorem root_sq (A : Frame I) : rootOp A * rootOp A = A.op := by
  rw [rootOp,diagFun_mul]
  exact diagFun_ext (f:=fun x => Real.sqrt x * Real.sqrt x) (g:=fun x => x) A
    (fun _ hx => Real.mul_self_sqrt hx)

theorem range_sq (A : Frame I) : rangeOp A * rangeOp A = rangeOp A := by
  rw [rangeOp,diagFun_mul]
  apply diagFun_ext
  intro x _
  split <;> simp

theorem inv_cancel (A : Frame I) : invRoot A * rootOp A = rangeOp A := by
  rw [invRoot,rootOp,rangeOp,diagFun_mul]
  apply diagFun_ext
  intro x hx
  rcases hx.eq_or_lt with hx|hx
  · simp [← hx]
  simp [hx.ne',(Real.sqrt_pos.mpr hx).ne']

theorem inv_sandwich (A : Frame I) : invRoot A * A.op * invRoot A = rangeOp A := by
  have h : rootOp A * invRoot A = rangeOp A := by
    simpa only [conjTranspose_mul,inv_symm,root_symm,range_symm] using
      congrArg Matrix.conjTranspose (inv_cancel A)
  rw [← root_sq,← Matrix.mul_assoc,inv_cancel,Matrix.mul_assoc,h,range_sq]

theorem root_range (A : Frame I) : rootOp A * rangeOp A = rootOp A := by
  rw [rootOp,rangeOp,diagFun_mul]
  apply diagFun_ext
  intro x _
  by_cases h : x = 0 <;> simp [h]

theorem root_extra (I : Type) [Fintype I] [DecidableEq I] (B : Frame J) :
    rootOp (extra I B) = (1:Matrix I I ℂ) ⊗ₖ rootOp B := diagFun_extra _ _ _

theorem inv_extra (I : Type) [Fintype I] [DecidableEq I] (B : Frame J) :
    invRoot (extra I B) = (1:Matrix I I ℂ) ⊗ₖ invRoot B := diagFun_extra _ _ _

theorem range_extra (I : Type) [Fintype I] [DecidableEq I] (B : Frame J) :
    rangeOp (extra I B) = (1:Matrix I I ℂ) ⊗ₖ rangeOp B := diagFun_extra _ _ _

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem coord_injective (A B : Frame I) : Function.Injective (coord A B) := by
  have he (M : Matrix I I ℂ) : A.U * coord A B M * B.Uᴴ = M := by
    rw [coord,← Matrix.mul_assoc,← Matrix.mul_assoc,A.right,one_mul,Matrix.mul_assoc,B.right,mul_one]
  intro M N h
  rw [← he M,h,he]

theorem coord_right (A B : Frame I) (M : Matrix I I ℂ) (f : ℝ → ℝ) (i j : I) :
    coord A B (M * diagFun B f) i j = coord A B M i j * (f (B.p j) : ℂ) := by
  have h : coord A B (M * diagFun B f) =
      coord A B M * diagonal (fun j => (f (B.p j):ℂ)) := by
    unfold coord diagFun
    simp only [Matrix.mul_assoc,B.left,mul_one]
  rw [h,Matrix.mul_diagonal]

theorem coord_root (A B : Frame I) (i j : I) :
    coord A B (rootOp A) i j = (Real.sqrt (A.p i) : ℂ) * coord A B 1 i j := by
  have h : coord A B (rootOp A) =
      diagonal (fun i => (Real.sqrt (A.p i):ℂ)) * coord A B 1 := by
    rw [coord,rootOp,diagFun,← Matrix.mul_assoc,← Matrix.mul_assoc,A.left,one_mul,
      Matrix.mul_assoc,coord,Matrix.mul_one]
  rw [h,Matrix.diagonal_mul]

theorem transport_eq (X : DensityOn (I × J)) :
    transport X = rootOp (frame X) * invRoot (refState X) := by
  apply coord_injective (frame X) (refState X)
  ext i j
  rw [transport,chart_coord,invRoot,coord_right,coord_root,limitRatio,div_eq_mul_inv,
    Complex.ofReal_mul]
  ring

theorem transport_root (X : DensityOn (I × J)) :
    transport X * rootOp (refState X) = rootOp (frame X) := by
  let A := frame X
  let B := refState X
  apply coord_injective A B
  ext i j
  rw [show rootOp (refState X) = diagFun (refState X) Real.sqrt from rfl,coord_right,transport,chart_coord,coord_root]
  rcases (B.pos j).eq_or_lt with h|h
  · have hc : A.p i * Complex.normSq (coord A B 1 i j) = 0 := frame_compatible X i j h.symm
    rcases mul_eq_zero.mp hc with hv|hv
    · simp [hv,limitRatio]
    · simp [Complex.normSq_eq_zero.mp hv]
  have hp : (Real.sqrt (B.p j):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h).ne'
  rw [limitRatio,Complex.ofReal_div]
  field_simp

theorem supported (X : DensityOn (I × J)) :
    X.mat * ((1:Matrix I I ℂ) ⊗ₖ rangeOp (frame X.discardLeft)) = X.mat := by
  rw [← frame_op,← root_sq,← range_extra,Matrix.mul_assoc]
  have h : rootOp (frame X) * rangeOp (refState X) = rootOp (frame X) := by
    conv_lhs => rw [← transport_root X,Matrix.mul_assoc,root_range,transport_root]
  rw [h]

theorem energy_trace (B : Frame I) (M : Matrix I I ℂ) :
    energy B M = (trace ((M * rootOp B)ᴴ * (M * rootOp B))).re := by
  rw [conjTranspose_mul,root_symm,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,root_sq]
  simp only [energy,Matrix.mul_assoc]

theorem transport_unit (X : DensityOn (I × J)) : energy (refState X) (transport X) = 1 := by
  rw [energy_trace,transport_root,root_symm,root_sq,frame_op,X.normed,Complex.one_re]

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def born (M E : Matrix I I ℂ) := (trace (Mᴴ * M * E)).re

omit [DecidableEq I] in
theorem born_pos (M : Matrix I I ℂ) {E : Matrix I I ℂ} (he : GramPositive E) : 0 ≤ born M E := by
  have h := gram_trace_re_nonnegative (gram_conj M he)
  rw [trace_mul_cycle] at h
  exact h

omit [DecidableEq I] in
theorem born_diff (M N : Matrix I I ℂ) {E : Matrix I I ℂ} (he : GramPositive E) (r : ℝ) :
    2*r * (born M E - born N E) ≤ r^2 * born (M - N) E + born (M+N) E := by
  have h := born_pos ((r:ℂ) • (M-N) - (M+N)) he
  simp only [born,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_sub,trace_smul,
    smul_eq_mul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul] at h ⊢
  linarith only [h]

omit [DecidableEq I] in
theorem born_abs (M N : Matrix I I ℂ) {E : Matrix I I ℂ} (he : GramPositive E) {r : ℝ}
    (hr : 0 < r) :
    2*r * |born M E - born N E| ≤ r^2 * born (M - N) E + born (M+N) E := by
  rw [← abs_of_pos (show 0 < 2*r by positivity),← abs_mul, abs_le]
  have h := born_diff M N he (-r)
  constructor
  · linarith only [h]
  exact born_diff M N he r

theorem born_total (M : Matrix I I ℂ) {P : L → Matrix I I ℂ} (hp : instrument P) :
    ∑ u, born M (P u) = (trace (Mᴴ * M)).re := by
  unfold born
  rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,hp.2,Matrix.mul_one]

def dressed (B : Frame I) (M : Matrix I I ℂ) := M * rootOp B

theorem born_total_energy (B : Frame I) (M : Matrix I I ℂ) {P : L → Matrix I I ℂ}
    (hp : instrument P) : ∑ u, born (dressed B M) (P u) = energy B M := by
  rw [born_total _ hp,energy_trace]
  rfl

theorem born_close (B : Frame I) (M N : Matrix I I ℂ) (hm : energy B M = 1)
    (hn : energy B N = 1) {P : L → Matrix I I ℂ} (hp : instrument P)
    {ε : ℝ} (he : 0 < ε) (h : energy B (M-N) ≤ ε^2/4) :
    (∑ u, |born (dressed B M) (P u) - born (dressed B N) (P u)|) ≤ ε := by
  let r := 4 / ε
  have hr : 0 < r := by unfold r; positivity
  have h₁ := sum_le_sum (s:=univ) fun u _ =>
    born_abs (dressed B M) (dressed B N) (hp.1 u) hr
  have h₂ : dressed B M - dressed B N = dressed B (M - N) := (Matrix.sub_mul _ _ _).symm
  have h₃ : dressed B M + dressed B N = dressed B (M + N) := (Matrix.add_mul _ _ _).symm
  simp only [h₂,h₃,sum_add_distrib,← mul_sum,born_total_energy _ _ hp] at h₁
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  apply h₁.trans
  refine (add_le_add (mul_le_mul_of_nonneg_left h (sq_nonneg r)) (energy_add B M N)).trans ?_
  rw [hm,hn]
  unfold r
  field_simp
  linarith

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def marginalEffect (X : DensityOn (J × K)) (F : Matrix (J × K) (J × K) ℂ) :=
  traceOutRight (rootOp (frame X) * F * rootOp (frame X))

theorem marginalEffect_pos (X : DensityOn (J × K)) {F : Matrix (J × K) (J × K) ℂ}
    (hf : GramPositive F) : GramPositive (marginalEffect X F) := by
  apply traceOutRight_gram
  simpa only [root_symm] using gram_conj (rootOp (frame X)) hf

theorem marginalEffect_sum (X : DensityOn (J × K)) {F : L → Matrix (J × K) (J × K) ℂ}
    (hf : instrument F) : ∑ u, marginalEffect X (F u) = X.discardRight.mat := by
  have h : (∑ u, rootOp (frame X) * F u * rootOp (frame X)) = X.mat := by
    rw [← Matrix.sum_mul,← Matrix.mul_sum,hf.2,Matrix.mul_one,root_sq,frame_op]
  change _ = traceOutRight X.mat
  conv_rhs => rw [← h]
  ext i j
  simp only [marginalEffect,traceOutRight,Matrix.sum_apply]
  exact sum_comm

def conditioned (Y : DensityOn (I × J)) (D : Matrix J J ℂ) :=
  invRoot (frame Y.discardLeft) * D * invRoot (frame Y.discardLeft)

omit [DecidableEq I] in
theorem conditioned_pos (Y : DensityOn (I × J)) {D : Matrix J J ℂ} (hd : GramPositive D) :
    GramPositive (conditioned Y D) := by
  simpa only [inv_symm,conditioned] using gram_conj (invRoot (frame Y.discardLeft)) hd

omit [DecidableEq I] in
theorem conditioned_sum (Y : DensityOn (I × J)) {D : L → Matrix J J ℂ}
    (hd : ∑ u, D u = Y.discardLeft.mat) :
    ∑ u, conditioned Y (D u) = rangeOp (frame Y.discardLeft) := by
  unfold conditioned
  rw [← Matrix.sum_mul,← Matrix.mul_sum,hd,← frame_op Y.discardLeft,inv_sandwich]

theorem supported_zero (Y : DensityOn (I × J)) (A : Matrix I I ℂ) :
    Y.mat * (A ⊗ₖ (1 - rangeOp (frame Y.discardLeft))) = 0 := by
  conv_lhs => lhs; rw [← supported Y]
  rw [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_sub,Matrix.mul_one,range_sq,
    sub_self,kronecker_zero,Matrix.mul_zero]

theorem complete (Y : DensityOn (I × J)) {D : L → Matrix J J ℂ}
    (hp : ∀ u, GramPositive (D u)) (hd : ∑ u, D u = Y.discardLeft.mat) :
    ∃ Q : L → Matrix J J ℂ, instrument Q ∧ ∀ u (A : Matrix I I ℂ),
      Y.mat * (A ⊗ₖ Q u) = Y.mat * (A ⊗ₖ conditioned Y (D u)) := by
  classical
  have hL : Nonempty L := by
    by_contra! h
    have he := congrArg trace hd
    rw [Y.discardLeft.normed] at he
    simp at he
  let v := hL.some
  let P := rangeOp (frame Y.discardLeft)
  let Q (u : L) := conditioned Y (D u) + if u = v then (1 - P) else 0
  refine ⟨Q,⟨?_,?_⟩,?_⟩
  · intro u
    have h := conditioned_pos Y (hp u)
    unfold Q
    split
    · have hh := proj_neg (range_symm (frame Y.discardLeft)) (range_sq _)
      exact gram_of_psd ((gram_posSemidef h).add (gram_posSemidef (proj_gram hh.1 hh.2)))
    simpa using h
  · rw [show (∑ u, Q u) = _ from sum_add_distrib,conditioned_sum Y hd]
    simp [P]
  intro u A
  unfold Q
  split
  · rw [kronecker_add,Matrix.mul_add,supported_zero,add_zero]
  simp

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem trim_tensor (A : Matrix I I ℂ) (F : Matrix (J × K) (J × K) ℂ) :
    traceOutRight (Matrix.reindex (Equiv.prodAssoc I J K).symm
      (Equiv.prodAssoc I J K).symm (A ⊗ₖ F)) = A ⊗ₖ traceOutRight F := by
  ext ⟨i,j⟩ ⟨u,v⟩
  change ∑ l, A i u * F (j,l) (v,l) = A i u * ∑ l, F (j,l) (v,l)
  rw [mul_sum]

theorem born_cycle (B : Frame I) (M E : Matrix I I ℂ) :
    born (dressed B M) E = (trace ((rootOp B * E * rootOp B) * (Mᴴ * M))).re := by
  rw [born,dressed,conjTranspose_mul,root_symm,← Matrix.mul_assoc,Matrix.mul_assoc (rootOp B) Mᴴ]
  rw [Matrix.mul_assoc _ (rootOp B) E,Matrix.mul_assoc (rootOp B) (Mᴴ * M),trace_mul_comm
    (rootOp B),Matrix.mul_assoc,trace_mul_comm (Mᴴ * M),Matrix.mul_assoc (rootOp B) E]

theorem born_lift (X : DensityOn (I × J × K)) (M : Matrix (I × J) (I × J) ℂ)
    (A : Matrix I I ℂ) (F : Matrix (J × K) (J × K) ℂ) :
    born (dressed (refState X) (liftLast K M)) (A ⊗ₖ F) =
      (trace ((A ⊗ₖ marginalEffect X.discardLeft F) * (Mᴴ * M))).re := by
  rw [born_cycle,refState,root_extra,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,
    lift_adjoint,lift_mul,lift_trace,trim_tensor]
  rfl

theorem transported (Y : DensityOn (I × J)) (A : Matrix I I ℂ) (D : Matrix J J ℂ) :
    trace ((A ⊗ₖ D) * ((transport Y)ᴴ * transport Y)) =
      trace (Y.mat * (A ⊗ₖ conditioned Y D)) := by
  let V := invRoot (refState Y)
  have h : (transport Y)ᴴ * transport Y = V * Y.mat * V := by
    rw [transport_eq,conjTranspose_mul,inv_symm,root_symm,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (rootOp _) (rootOp _),root_sq,frame_op]
  rw [h,trace_mul_comm,Matrix.mul_assoc V Y.mat,Matrix.mul_assoc V,trace_mul_comm V]
  have hh : V * (A ⊗ₖ D) * V = A ⊗ₖ conditioned Y D := by
    unfold V refState
    rw [inv_extra,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one]
    rfl
  rw [← hh]
  simp only [Matrix.mul_assoc]

theorem reproduce (X : DensityOn (I × J × K)) {F : L → Matrix (J × K) (J × K) ℂ}
    (hf : instrument F) : ∃ Q : L → Matrix J J ℂ, instrument Q ∧
      ∀ u (A : Matrix I I ℂ),
        born (dressed (refState X) (liftLast K (transport (dropLast X)))) (A ⊗ₖ F u) =
          (trace ((dropLast X).mat * (A ⊗ₖ Q u))).re := by
  have he : ∑ u, marginalEffect X.discardLeft (F u) = (dropLast X).discardLeft.mat := by
    rw [marginalEffect_sum X.discardLeft hf,drop_commute]
  obtain ⟨Q,hq,h⟩ := complete (dropLast X) (fun u => marginalEffect_pos X.discardLeft (hf.1 u)) he
  refine ⟨Q,hq,fun u A => ?_⟩
  rw [born_lift,transported,h]

theorem born_state (X : DensityOn (I × J)) (E : Matrix (I × J) (I × J) ℂ) :
    born (dressed (refState X) (transport X)) E = (trace (X.mat * E)).re := by
  rw [born,dressed,transport_root,root_symm,root_sq,frame_op]

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

variable {T : Type} [Fintype T]

omit [Fintype I] [Fintype J] in
theorem tensor_instrument {P : L → Matrix I I ℂ} {Q : T → Matrix J J ℂ}
    (hp : instrument P) (hq : instrument Q) :
    instrument (fun u : L × T => Q u.2 ⊗ₖ P u.1) := by
  refine ⟨fun u => gram_tensor (hq.1 _) (hp.1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [sum_kronecker_left,hq.2,sum_kronecker_right,hp.2,one_kronecker_one]

omit [Fintype I] [Fintype J] in
theorem tensor_forward {P : L → Matrix I I ℂ} {Q : T → Matrix J J ℂ}
    (hp : instrument P) (hq : instrument Q) :
    instrument (fun u : L × T => P u.1 ⊗ₖ Q u.2) := by
  refine ⟨fun u => gram_tensor (hp.1 _) (hq.1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [sum_kronecker_right,hq.2,sum_kronecker_left,hp.2,one_kronecker_one]

theorem recover_law (X : DensityOn (I × J × K)) {F : L → Matrix (J × K) (J × K) ℂ}
    (hf : instrument F) {P : T → Matrix I I ℂ} (hp : instrument P) {ε : ℝ} (he : 0 < ε)
    (h : energy (refState X) (residual X) ≤ ε^2/4) :
    ∃ Q : L → Matrix J J ℂ, instrument Q ∧ (∑ u, ∑ a,
      |(trace (X.mat * (P a ⊗ₖ F u))).re -
        (trace ((dropLast X).mat * (P a ⊗ₖ Q u))).re|) ≤ ε := by
  obtain ⟨Q,hq,ht⟩ := reproduce X hf
  have hn : energy (refState X) (liftLast K (transport (dropLast X))) = 1 := by
    rw [energy_lift,transport_unit]
  have hh := born_close (refState X) _ _ (transport_unit X) hn (tensor_instrument hf hp) he h
  rw [Fintype.sum_prod_type] at hh
  simp only [born_state,ht] at hh
  exact ⟨Q,hq,hh⟩

theorem rotate_deficit (Z : DensityOn (Wire d × Fin k)) :
    deficit (Z.reindex (rotate d k)) 1 = conditionalMutualInfo Z * Real.log 2 := by
  let X := Z.reindex (rotate d k)
  have he : (dropLast X).mat = (removeB Z).mat := rfl
  have hf : X.discardLeft.mat =
      ((removeA Z).reindex (Equiv.prodComm (Fin k) (Fin d.2))).mat := rfl
  have hg : (dropLast X).discardLeft.mat = Z.discardLeft.mat := by
    ext i j
    change ∑ a, ∑ b, Z.mat ((a,b),i) ((a,b),j) = ∑ p : Wire d, Z.mat (p,i) (p,j)
    rw [Fintype.sum_prod_type]
  have hv (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (V : DensityOn A) (e : B ≃ A) : vonNeumann (V.reindex e).mat = vonNeumann V.mat :=
    vonNeumann_reindex e _
  change deficit X 1 = _
  rw [deficit,refState,refState,path_one,path_one,hg,he,hf,hv,
    show vonNeumann X.mat = vonNeumann Z.mat from hv _ _ _ _,conditionalMutualInfo]
  ring

end Faith

namespace Faith
open scoped ComplexOrder
open Quantum Vienna20.Operational.Squash
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Entropy
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem outcome_trace (Z : DensityOn (Wire d × Fin k)) (P : Matrix (Fin k) (Fin k) ℂ)
    (a : O d.1) (b : O d.2) :
    outcome Z P a b = (trace ((Z.reindex (rotate d k)).mat * (te a ⊗ₖ (P ⊗ₖ te b)))).re := by
  change (trace (tomographyEffect (d:=d) (a,b) * reduce Z P)).re = _
  rw [reduce,← amp_expect,← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.mul_one,one_mul,
    te_prod,trace_mul_comm,← reindex_trace (rotate d k)]
  have hh : ((te a ⊗ₖ te b) ⊗ₖ P).submatrix (rotate d k) (rotate d k) =
      te a ⊗ₖ (P ⊗ₖ te b) := by
    ext i j
    change te a i.1 j.1 * te b i.2.2 j.2.2 * P i.2.1 j.2.1 =
      te a i.1 j.1 * (P i.2.1 j.2.1 * te b i.2.2 j.2.2)
    ring
  change (trace ((Z.mat * ((te a ⊗ₖ te b) ⊗ₖ P)).submatrix (rotate d k) (rotate d k))).re = _
  rw [← Matrix.submatrix_mul_equiv _ _ _ (rotate d k) _,hh]
  rfl

theorem forecast_trace (Z : DensityOn (Wire d × Fin k)) (P : Matrix (Fin k) (Fin k) ℂ)
    (a : O d.1) [Nonempty (Fin d.2)] :
    forecast Z P a = (trace ((dropLast (Z.reindex (rotate d k))).mat * (te a ⊗ₖ P))).re := by
  simp only [forecast,outcome_trace,← Complex.re_sum,← trace_sum,← Matrix.mul_sum,
    sum_kronecker_right,te_sum]
  have hh : te a ⊗ₖ (P ⊗ₖ (1:Matrix (Fin d.2) (Fin d.2) ℂ)) =
      liftLast (Fin d.2) (te a ⊗ₖ P) := by
    ext i j
    change te a _ _ * (P _ _ * _) = (te a _ _ * P _ _) * _
    rw [mul_assoc]
    rfl
  rw [hh,lift_trace]
  rfl

theorem readout_recovery : ReadoutRecovery := by
  intro d ε he
  obtain ⟨η,hη,h⟩ := residual_small (Fin d.1) (show 0 < ε^2/4 by positivity)
  refine ⟨η / Real.log 2,div_pos hη log_two_pos,?_⟩
  intro k Z hz L _ P hp
  let X := Z.reindex (rotate d k)
  have hd : deficit X 1 ≤ η := by
    rw [show X = _ from rfl,rotate_deficit]
    exact (le_div_iff₀ log_two_pos).mp hz
  let Y : Density d := ⟨Z.discardRight.mat,Z.discardRight.positive,Z.discardRight.normed⟩
  have := (occupied Y).1
  have := (occupied Y).2
  have ha : instrument (te (a:=d.1)) := ⟨te_gram,te_sum⟩
  have hb : instrument (te (a:=d.2)) := ⟨te_gram,te_sum⟩
  obtain ⟨Q,hq,ht⟩ := recover_law X (tensor_forward hp hb) ha he (h X hd)
  refine ⟨Q,hq,?_⟩
  simp only [outcome_trace,forecast_trace]
  exact ht

theorem squashed_faithful : Faithful squashedEntanglement :=
  faithful_of_recovery readout_recovery

end Faith

end
end Vienna20.Operational
