module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Vienna20
open Filter Finset
open scoped BigOperators Topology

/-- Conditional scalar tomography bound from a finite experiment:
once the bad joint probability is bounded by eta, conditioning on the
pass set of mass p costs at most eta/p in the mean. -/
theorem conditional_tomography_coordinate
    {Ω : Type*} (S : Finset Ω) (good : Ω → Prop) [DecidablePred good]
    (w v : Ω → ℝ) {μ a η : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (ha : 0 ≤ a)
    (hv₀ : ∀ i ∈ S, 0 ≤ v i) (hv₁ : ∀ i ∈ S, v i ≤ 1)
    (hgood : ∀ i ∈ S, good i → |v i - μ| ≤ 2 * a)
    (hbad : (∑ i ∈ S, if good i then 0 else w i) ≤ η)
    (hp : 0 < ∑ i ∈ S, w i) :
    |(∑ i ∈ S, w i * v i) / (∑ i ∈ S, w i) - μ| ≤
      2 * a + η / (∑ i ∈ S, w i) := by
  let p : ℝ := ∑ i ∈ S, w i
  have hRewrite : (∑ i ∈ S, w i * (v i - μ)) / p =
      (∑ i ∈ S, w i * v i) / p - μ := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    change (_ - p * μ) / p = _ / p - μ
    rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hp)]
  rw [← hRewrite, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    |∑ i ∈ S, w i * (v i - μ)| ≤ ∑ i ∈ S, |w i * (v i - μ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, (w i * (2 * a) + (if good i then 0 else w i)) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hw i hi)]
      by_cases h : good i
      · rw [ite_eq_left h, add_zero]
        exact mul_le_mul_of_nonneg_left (hgood i hi h) (hw i hi)
      · rw [ite_eq_right h]
        have h1 : |v i - μ| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hv₀ i hi], by linarith [hv₁ i hi]⟩
        calc
          w i * |v i - μ| ≤ w i * 1 := mul_le_mul_of_nonneg_left h1 (hw i hi)
          _ ≤ w i * (2 * a) + w i := by linarith [mul_nonneg (hw i hi) ha]
    _ ≤ (2 * a + η / p) * p := by
      rw [sum_add_distrib, ← sum_mul]
      change p * (2 * a) + _ ≤ _
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hp), mul_comm (2 * a) p]
      exact add_le_add le_rfl hbad

/-- Asymptotic converse with only lower semicontinuity on the output currency.
The normalized copy count converges to r. The scalar budget on the mean output
marginal for all sufficiently large blocks implies r ≤ source/target. -/
theorem converse_from_eventual_lower_bound
    (copies avg error : ℕ → ℝ) {r source target : ℝ}
    (htarget : 0 < target) (hsource : 0 ≤ source)
    (hcopies : Tendsto copies atTop (𝓝 r)) (herror : Tendsto error atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 ≤ copies n)
    (hbudget : ∀ᶠ n in atTop, copies n * avg n ≤ source + error n)
    (hlsc : ∀ δ > 0, ∀ᶠ n in atTop, target - δ ≤ avg n) :
    r ≤ source / target := by
  apply (le_div_iff₀ htarget).2
  by_contra! h
  have hr' : 0 < r := by
    by_contra! hn
    exact (not_lt_of_ge hsource) (h.trans_le (mul_nonpos_of_nonpos_of_nonneg hn htarget.le))
  let δ := (r * target - source) / (2 * r)
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (mul_pos (by linarith) hr')
  have hl : Tendsto (fun n => copies n * (target - δ)) atTop (𝓝 (r * (target - δ))) :=
    hcopies.mul tendsto_const_nhds
  have hR : Tendsto (fun n => source + error n) atTop (𝓝 source) := by
    simpa using tendsto_const_nhds.add herror
  have hc : r * (target - δ) ≤ source := by
    apply le_of_tendsto_of_tendsto hl hR
    filter_upwards [hpos, hbudget, hlsc δ hδ] with n hn hbn he
    exact (mul_le_mul_of_nonneg_left he hn).trans hbn
  have hδr : r * δ = (r * target - source) / 2 := by
    dsimp [δ]
    field_simp [ne_of_gt hr']
  rw [mul_sub, hδr] at hc
  linarith

end Vienna20
