module

public import Vienna20.OperationalGain
public import Vienna20.BornLink

@[expose] public section


/-! The finite-state distance in the binary-measurement convention and its
contractivity under concrete CPTP maps. -/
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset

variable {d i o : Dim}

def Effect (F : Sq d) : Prop :=
  Quantum.GramPositive F ∧ Quantum.GramPositive (1-F)

theorem gram_trace_product (F X : Sq d)
    (hF : Quantum.GramPositive F) (hX : Quantum.GramPositive X) : 0 ≤ (trace (F * X)).re := by
  obtain ⟨r,U,rfl⟩ := hF
  obtain ⟨s,V,rfl⟩ := hX
  let Z := Uᴴ * V
  have h : trace (U * Uᴴ * (V * Vᴴ)) = trace (Z*Zᴴ) := by
    calc
      _ = trace (U * (Uᴴ * V * Vᴴ)) := by simp only [Matrix.mul_assoc]
      _ = trace ((Uᴴ * V * Vᴴ) * U) := trace_mul_comm _ _
      _ = _ := by simp only [Z, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h]
  exact Quantum.gram_trace_re_nonnegative ⟨_,Z,rfl⟩

theorem effect_expect_bounds (F : Sq d) (h : Effect F) (X : Density d) :
    0 ≤ (trace (F * X.mat)).re ∧ (trace (F * X.mat)).re ≤ 1 := by
  refine ⟨gram_trace_product F X.mat h.1 X.positive, ?_⟩
  have hcompl := gram_trace_product (1-F) X.mat h.2 X.positive
  simpa only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, X.normed, Complex.sub_re,
    Complex.one_re, sub_nonneg] using hcompl

noncomputable def effectDistance (X Y : Density d) : ℝ :=
  sSup {t : ℝ | ∃ F : Sq d, Effect F ∧ t = |(trace (F*X.mat)).re - (trace (F*Y.mat)).re|}

theorem zero_isEffect : Effect (0 : Sq d) := by
  constructor
  · exact ⟨1,0,by simp⟩
  · rw [sub_zero]
    let e := Fintype.equivFin (Wire d)
    let V : Matrix (Wire d) (Fin (Fintype.card (Wire d))) ℂ :=
      fun a k => if e a = k then 1 else 0
    refine ⟨_,V,?_⟩
    ext i j
    simp only [Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    dsimp only [V]
    by_cases h : i = j
    · subst j
      simp [mul_ite]
    · have he : e i ≠ e j := fun hk => h (e.injective hk)
      simp [mul_ite, he, h]

theorem effectDistance_nonempty (X Y : Density d) :
    {t : ℝ | ∃ F : Sq d, Effect F ∧ t = |(trace (F*X.mat)).re - (trace (F*Y.mat)).re|}.Nonempty :=
  ⟨0,0,zero_isEffect,by simp⟩

theorem effectDistance_bound (X Y : Density d) :
    BddAbove {t : ℝ | ∃ F : Sq d, Effect F ∧ t = |(trace (F*X.mat)).re - (trace (F*Y.mat)).re|} := by
  refine ⟨1,?_⟩
  rintro t ⟨F,h,rfl⟩
  obtain ⟨hx₀,hx₁⟩ := effect_expect_bounds F h X
  obtain ⟨hy₀,hy₁⟩ := effect_expect_bounds F h Y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def dualKraus {r : ℕ} (K : Fin r → Matrix (Wire o) (Wire i) ℂ) (F : Sq o) : Sq i :=
  Quantum.krausMap (fun j => (K j)ᴴ) F

theorem dualKraus_isEffect {r : ℕ} (K : Fin r → Matrix (Wire o) (Wire i) ℂ)
    (hK : (∑ j, (K j)ᴴ * K j) = 1) {F : Sq o} (hF : Effect F) :
    Effect (dualKraus K F) := by
  refine ⟨Quantum.krausMap_gramPositive _ hF.1, ?_⟩
  have he : 1 - dualKraus K F = dualKraus K (1-F) := by
    rw [← hK]
    simp only [dualKraus, Quantum.krausMap, conjTranspose_conjTranspose, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, sum_sub_distrib]
  rw [he]
  exact Quantum.krausMap_gramPositive _ hF.2

theorem dualKraus_trace {r : ℕ} (K : Fin r → Matrix (Wire o) (Wire i) ℂ)
    (F : Sq o) (X : Sq i) :
    trace (F * Quantum.krausMap K X) = trace (dualKraus K F * X) := by
  simp only [dualKraus, Quantum.krausMap, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum, conjTranspose_conjTranspose]
  apply sum_congr rfl
  intro j _
  calc
    trace (F * (K j * X * (K j)ᴴ)) = trace ((F * K j * X) * (K j)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = trace ((K j)ᴴ * (F * K j * X)) := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem effectDistance_contracts (L : Channel i o) (X Y : Density i) :
    effectDistance (L.mapDensity X) (L.mapDensity Y) ≤ effectDistance X Y := by
  unfold effectDistance
  apply csSup_le (effectDistance_nonempty _ _)
  rintro v ⟨F,hF,rfl⟩
  obtain ⟨r,K,hK,hact⟩ := L.cptp
  have hX : (L.mapDensity X).mat = Quantum.krausMap K X.mat := hact _
  have hY : (L.mapDensity Y).mat = Quantum.krausMap K Y.mat := hact _
  rw [hX,hY,dualKraus_trace,dualKraus_trace]
  exact le_csSup (effectDistance_bound X Y) ⟨dualKraus K F, dualKraus_isEffect K hK hF, rfl⟩

theorem effectDistance_triangle (X Y Z : Density d) :
    effectDistance X Z ≤ effectDistance X Y + effectDistance Y Z := by
  unfold effectDistance at *
  apply csSup_le (effectDistance_nonempty _ _)
  rintro _ ⟨F,hF,rfl⟩
  exact (abs_sub_le _ _ _).trans (add_le_add
    (le_csSup (effectDistance_bound X Y) ⟨F,hF,rfl⟩)
    (le_csSup (effectDistance_bound Y Z) ⟨F,hF,rfl⟩))

theorem effectDistance_replaced_branch (X Y accepted accepted' reject : Density d)
    {p : ℝ} (hp : 0 ≤ p)
    (hX : X.mat = (p : ℂ) • accepted.mat + ((1-p : ℝ) : ℂ) • reject.mat)
    (hY : Y.mat = (p : ℂ) • accepted'.mat + ((1-p : ℝ) : ℂ) • reject.mat) :
    effectDistance X Y ≤ p := by
  unfold effectDistance
  apply csSup_le (effectDistance_nonempty _ _)
  rintro _ ⟨F,hF,rfl⟩
  have hE : (trace (F * X.mat)).re - (trace (F * Y.mat)).re =
      p * ((trace (F*accepted.mat)).re - (trace (F*accepted'.mat)).re) := by
    rw [hX,hY]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [hE, abs_mul, abs_of_nonneg hp]
  have hx := effect_expect_bounds F hF accepted
  have hy := effect_expect_bounds F hF accepted'
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩) hp).trans_eq
    (mul_one p)

end Vienna20.Operational
