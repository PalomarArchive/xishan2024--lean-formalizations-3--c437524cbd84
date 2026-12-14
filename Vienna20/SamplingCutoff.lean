module

public import Vienna20.ConditionalTest
public import Vienna20.SamplingBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


/-! Exponential cutoff consequences, with the floor in the sample size and
absolute, rather than merely per-copy, disappearance of the gain budget. -/
namespace Vienna20.Sampling
open Filter
open scoped Topology

theorem tail_bound_of_linear_split {h a γ : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hγ : γ ≤ 1) {n k : ℕ}
    (hn : 0 < n) (hkn : k ≤ n) (hlo : γ * (n : ℝ) / 2 ≤ k)
    (hhi : (k : ℝ) ≤ γ * n) :
    h * (2 * Real.exp (-(k : ℝ) * (((n-k : ℕ) : ℝ) / n * a)^2 / 4)) ≤
      (2*h) * Real.exp (-(γ * ((1-γ)*a)^2/8) * n) := by
  have hfrac : 1 - γ ≤ ((n-k : ℕ) : ℝ) / n := by
    rw [le_div_iff₀ (by exact_mod_cast hn), Nat.cast_sub hkn]
    linarith
  have hsquare : ((1-γ)*a)^2 ≤ (((n-k : ℕ) : ℝ) / n * a)^2 := by
    gcongr
  have hprod := mul_le_mul hlo hsquare (sq_nonneg _) (by positivity : 0 ≤ (k : ℝ))
  have hexp : -(k : ℝ) * (((n-k : ℕ) : ℝ) / n * a)^2 / 4 ≤
      -(γ * ((1-γ)*a)^2/8) * n := by
    nlinarith only [hprod]
  have hex := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity : 0 ≤ 2*h)
  linarith only [hex]

theorem eventually_floor_split {γ : ℝ} (hg : 0 < γ) (hγ : γ < 1) :
    ∀ᶠ n : ℕ in atTop, let k := ⌊γ * (n : ℝ)⌋₊
      0 < n ∧ k ≤ n ∧ γ * (n : ℝ) / 2 ≤ k ∧ (k : ℝ) ≤ γ * n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/γ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hk₁ : (2/γ) < n := hN.trans_le hn'
  have hn₀' : (0:ℝ) < n := (by positivity : (0:ℝ) < 2/γ).trans hk₁
  have hn₀ : 0 < n := by exact_mod_cast hn₀'
  have hk₂ : 2 < γ * (n : ℝ) := by
    have hh := (div_lt_iff₀ hg).mp hk₁
    nlinarith only [hh]
  have hmul : (0:ℝ) ≤ γ * n := by positivity
  have hk₃ := Nat.floor_le hmul
  have hk₄ := Nat.lt_floor_add_one (γ * (n : ℝ))
  refine ⟨hn₀, ?_, by linarith only [hk₂,hk₄], hk₃⟩
  have hkn : (⌊γ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := hk₃.trans (mul_le_of_le_one_left hn₀'.le hγ.le)
  exact_mod_cast hkn

noncomputable def cutoff (b : ℝ) (n : ℕ) : ℝ := Real.exp (-b * (n : ℝ) / 2)

theorem linear_cutoff_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n : ℝ) * cutoff b n) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (b/2) (by positivity)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  refine ht.congr fun n => ?_
  simp only [Function.comp_apply, Real.rpow_one, cutoff]
  congr 2
  ring

theorem cutoff_tendsto {b : ℝ} (hb : 0 < b) : Tendsto (cutoff b) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => (Real.exp_pos _).le) _ (linear_cutoff_tendsto hb)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcast : (1:ℝ) ≤ n := by exact_mod_cast hn
  simpa only [one_mul, cutoff] using mul_le_mul_of_nonneg_right hcast (Real.exp_pos (-b * (n : ℝ) / 2)).le

theorem exp_tail_under_cutoff {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, (2*h) * Real.exp (-b * (n : ℝ)) ≤ a * cutoff b n := by
  have ht : Tendsto (fun n => (2*h) * cutoff b n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (cutoff_tendsto hb)
  filter_upwards [ht.eventually (gt_mem_nhds ha)] with n hn
  have he : Real.exp (-b * (n : ℝ)) = cutoff b n * cutoff b n := by
    rw [cutoff, ← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hn) (Real.exp_pos _).le

/-- The actual finite-sampling tail with a floor sample count lies below
the absolute error budget, and that budget works even after multiplication
by the number of input copies. -/
theorem sampled_tail_cutoff {h a γ : ℝ} (hh : 0 ≤ h) (ha : 0 < a)
    (hg : 0 < γ) (hγ : γ < 1) :
    ∃ κ : ℕ → ℝ, (∀ n, 0 < κ n) ∧ Tendsto κ atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * κ n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, let k := ⌊γ * (n : ℝ)⌋₊
        h * (2 * Real.exp (-(k : ℝ) * (((n-k : ℕ) : ℝ) / n * a)^2 / 4)) ≤ a * κ n := by
  let b := γ * ((1-γ)*a)^2/8
  have hb : 0 < b := by
    have ho : 0 < 1 - γ := sub_pos.mpr hγ
    dsimp [b]
    positivity
  refine ⟨cutoff b, fun n => Real.exp_pos _, cutoff_tendsto hb, linear_cutoff_tendsto hb, ?_⟩
  filter_upwards [eventually_floor_split hg hγ, exp_tail_under_cutoff (h := h) ha hb] with n hs he
  exact (tail_bound_of_linear_split hh ha.le hγ.le hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).trans he

end Vienna20.Sampling
