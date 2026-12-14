module

public import Vienna20.TraceDual

@[expose] public section


namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset
variable {d i o : Dim}

def positivePart (x : ℝ) : ℝ := max x 0
def negativePart (x : ℝ) : ℝ := max (-x) 0

theorem signed_part (x : ℝ) : positivePart x - negativePart x = x := by
  unfold positivePart negativePart
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · have hx := le_of_not_ge h
    rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring

theorem abs_part (x : ℝ) : positivePart x + negativePart x = |x| := by
  unfold positivePart negativePart
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  · have hx := le_of_not_ge h
    rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]

theorem abs_sum_parts (ev : Wire d → ℝ) (ht : ∑ i, ev i = 0) :
    (∑ i, positivePart (ev i)) = (∑ i, negativePart (ev i)) ∧
      (∑ i, |ev i|) / 2 = ∑ i, positivePart (ev i) := by
  have hp : (∑ i, positivePart (ev i)) - (∑ i, negativePart (ev i)) = 0 := by
    simp only [← sum_sub_distrib, signed_part, ht]
  have hs : (∑ i, |ev i|) = (∑ i, positivePart (ev i)) + (∑ i, negativePart (ev i)) := by
    simp only [← sum_add_distrib, abs_part]
  constructor <;> linarith

noncomputable def signWeight (x : ℝ) : ℂ := if 0 ≤ x then 1 else -1
noncomputable def posWeight (x : ℝ) : ℂ := if 0 ≤ x then 1 else 0

theorem signWeight_mul (x : ℝ) :
    signWeight x * (x : ℂ) = (|x| : ℝ) := by
  unfold signWeight
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_nonpos (le_of_not_ge h), Complex.ofReal_neg, neg_one_mul]

theorem posWeight_mul (x : ℝ) :
    posWeight x * (x : ℂ) = (positivePart x : ℝ) := by
  unfold posWeight positivePart
  split_ifs with h
  · rw [max_eq_left h, one_mul]
  · rw [max_eq_right (le_of_not_ge h), zero_mul, Complex.ofReal_zero]

theorem signDiagonal_unitary (ev : Wire d → ℝ) :
    IsUnitary (diagonal fun i => signWeight (ev i)) := by
  have hs (x : ℝ) : star (signWeight x) = signWeight x := by unfold signWeight; split_ifs <;> simp
  have hm (x : ℝ) : signWeight x * signWeight x = 1 := by unfold signWeight; split_ifs <;> simp
  have hd : (diagonal (fun i : Wire d => signWeight (ev i)))ᴴ =
      diagonal (fun i : Wire d => signWeight (ev i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.conjTranspose_apply, hs]
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  unfold IsUnitary
  rw [hd, diagonal_mul_diagonal]
  simp only [hm, diagonal_one, and_self]

theorem gram_diagonal_real_projection (f : Wire d → ℂ) (h : ∀ i, f i = 0 ∨ f i = 1) :
    Quantum.GramPositive (diagonal f) := by
  let e := Fintype.equivFin (Wire d)
  let V : Matrix (Wire d) (Fin (Fintype.card (Wire d))) ℂ := fun i k =>
    if e i = k then f i else 0
  refine ⟨_,V,?_⟩
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  dsimp only [V]
  by_cases hi : i = j
  · subst j
    rcases h i with hh | hh <;> simp [hh, mul_ite]
  · have he : e i ≠ e j := fun hk => hi (e.injective hk)
    simp [ite_mul, Ne.symm he, hi]

theorem posDiagonal_effect (ev : Wire d → ℝ) :
    Effect (diagonal fun i => posWeight (ev i)) := by
  constructor
  · apply gram_diagonal_real_projection
    intro i
    unfold posWeight
    split_ifs <;> simp
  · have he : (1 : Sq d) - diagonal (fun i => posWeight (ev i)) =
          diagonal (fun i => 1 - posWeight (ev i)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [he]
    apply gram_diagonal_real_projection
    intro i
    unfold posWeight
    split_ifs <;> simp

theorem conjugate_pullback {W : Sq d} (hW : IsUnitary W) (F : Sq d) :
    Wᴴ * (W * F * Wᴴ) * W = F := by
  calc
    _ = (Wᴴ*W) * F * (Wᴴ*W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW.1, one_mul, Matrix.mul_one]

theorem traceDistance_eq_spectrum {X Y : Density d} {W : Sq d} {ev : Wire d → ℝ}
    (hW : IsUnitary W) (h : X.mat - Y.mat = W * diagonal (fun i => (ev i : ℂ)) * Wᴴ) :
    traceDistance X.mat Y.mat = (∑ i, |ev i|) / 2 := by
  unfold traceDistance
  congr 1
  let S := {v : ℝ | ∃ F : Sq d, Fᴴ * F = 1 ∧ F * Fᴴ = 1 ∧ v = ‖trace (F * (X.mat - Y.mat))‖}
  change sSup S = _
  have hbound (v : ℝ) (hv : v ∈ S) : v ≤ ∑ i, |ev i| := by
    obtain ⟨F,hF₁,hF₂,rfl⟩ := hv
    let R := Wᴴ * F * W
    have hR : IsUnitary R := mul_unitary (mul_unitary (adjoint_unitary hW) ⟨hF₁,hF₂⟩) hW
    rw [h, trace_conjugate, trace_mul_diagonal]
    calc
      _ ≤ ∑ i, ‖R i i * (ev i : ℂ)‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (unitary_entry_norm_le hR i i) (abs_nonneg _)).trans_eq
          (one_mul _)
  have hmem : (∑ i, |ev i|) ∈ S := by
    let D : Sq d := diagonal fun i => signWeight (ev i)
    let F := W * D * Wᴴ
    have hf := mul_unitary (mul_unitary hW (signDiagonal_unitary ev)) (adjoint_unitary hW)
    refine ⟨F,hf.1,hf.2,?_⟩
    rw [h, trace_conjugate, conjugate_pullback hW, trace_mul_diagonal]
    simp only [D, Matrix.diagonal_apply_eq, signWeight_mul, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs]
    exact (abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).symm
  exact le_antisymm (csSup_le ⟨_,hmem⟩ hbound) (le_csSup ⟨_,hbound⟩ hmem)

theorem local_term_between_parts (x q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    -negativePart x ≤ q*x ∧ q*x ≤ positivePart x := by
  unfold negativePart positivePart
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), neg_zero]
    exact ⟨mul_nonneg hq₀ h, mul_le_of_le_one_left h hq₁⟩
  · have hx := le_of_not_ge h
    rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), neg_neg]
    exact ⟨le_mul_of_le_one_left hx hq₁, mul_nonpos_of_nonneg_of_nonpos hq₀ hx⟩

theorem effectDistance_eq_spectrum {X Y : Density d} {W : Sq d} {ev : Wire d → ℝ}
    (hW : IsUnitary W) (ht : ∑ i, ev i = 0)
    (h : X.mat - Y.mat = W * diagonal (fun i => (ev i : ℂ)) * Wᴴ) :
    effectDistance X Y = ∑ i, positivePart (ev i) := by
  have hparts := (abs_sum_parts ev ht).1
  have htrace (F : Sq d) : (trace (F*X.mat)).re - (trace (F*Y.mat)).re =
      ∑ i, ((Wᴴ*F*W) i i).re * ev i := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, h, trace_conjugate, trace_mul_diagonal]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  unfold effectDistance
  apply le_antisymm
  · apply csSup_le (effectDistance_nonempty X Y)
    rintro v ⟨F,hF,rfl⟩
    rw [htrace F, abs_le]
    let q := fun i => ((Wᴴ*F*W) i i).re
    have he := conjugate_effect (adjoint_unitary hW) hF
    have hq (i) : 0 ≤ q i ∧ q i ≤ 1 := by
      simpa only [q, conjTranspose_conjTranspose] using effect_diagonal he i
    refine ⟨?_, sum_le_sum fun i _ => (local_term_between_parts (ev i) (q i) (hq i).1 (hq i).2).2⟩
    rw [hparts, ← sum_neg_distrib]
    exact sum_le_sum fun i _ => (local_term_between_parts (ev i) (q i) (hq i).1 (hq i).2).1
  · apply le_csSup (effectDistance_bound X Y)
    let D : Sq d := diagonal fun i => posWeight (ev i)
    let F := W * D * Wᴴ
    refine ⟨F,conjugate_effect hW (posDiagonal_effect ev),?_⟩
    have hf : (trace (F*X.mat)).re - (trace (F*Y.mat)).re = ∑ i, positivePart (ev i) := by
      rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, h, trace_conjugate,
        conjugate_pullback hW, trace_mul_diagonal]
      simp only [D, Matrix.diagonal_apply_eq, posWeight_mul, Complex.re_sum, Complex.ofReal_re]
    rw [hf, abs_of_nonneg]
    exact sum_nonneg fun i _ => le_max_right (ev i) 0

theorem traceDistance_eq_effectDistance (X Y : Density d) :
    traceDistance X.mat Y.mat = effectDistance X Y := by
  obtain ⟨W,ev,hW,ht,h⟩ := density_diff_spectral X Y
  rw [traceDistance_eq_spectrum hW h, effectDistance_eq_spectrum hW ht h]
  exact (abs_sum_parts ev ht).2

theorem traceDistance_contracts (L : Channel i o) (X Y : Density i) :
    traceDistance (L.mapDensity X).mat (L.mapDensity Y).mat ≤ traceDistance X.mat Y.mat := by
  simp only [traceDistance_eq_effectDistance, effectDistance_contracts]

end Vienna20.Operational
