module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! Scalar end of the manuscript's uniform achievability proof.
The underlying tomography experiment, Hoeffding bound, and quantification over
states and spectators are not derived from quantum-information definitions here. -/

namespace Vienna20

theorem sampled_gain_bound
    {p k m x g : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hx : 0 ≤ x) (hk : 0 ≤ k)
    (hgain : g ≤ p * (m - x))
    (hpay : k ≤ p → m ≤ x) :
    g ≤ m * k := by
  by_cases h : k ≤ p
  · have hn : p * (m - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr (hpay h))
    exact hgain.trans (hn.trans (mul_nonneg hm hk))
  · have hp' := (lt_of_not_ge h).le
    calc
      g ≤ p * (m - x) := hgain
      _ ≤ p * m := mul_le_mul_of_nonneg_left (sub_le_self _ hx) hp
      _ ≤ k * m := mul_le_mul_of_nonneg_right hp' hm
      _ = m * k := mul_comm _ _

/-- The lower bound from discarded entanglement forces a separable input
to have acceptance probability below the cutoff in the large-pay branch. -/
theorem separable_acceptance_lt
    {p k x : ℝ} (hk : 0 < k) (hinput : p * x ≤ 0)
    (hpay : k ≤ p → 0 < x) :
    p < k := by
  by_contra! h
  exact (not_lt_of_ge hinput) (mul_pos (hk.trans_le h) (hpay h))

/-- A witness accepted with probability p at least `k` has a tomography
error bound of 3Ka if the supplied Hoeffding tail is at most a*k.
This is a division-free version of the cutoff estimate, including k > 0. -/
theorem large_probability_tomography
    {p k eta a K : ℝ} (hk : 0 < k) (hpk : k ≤ p)
    (hη : eta ≤ a * k) (ha : 0 ≤ a) (hK : 0 ≤ K) :
    K * (2 * a + eta / p) ≤ 3 * K * a := by
  have hp : 0 < p := hk.trans_le hpk
  have hdiv : eta / p ≤ a := (div_le_iff₀ hp).2
    (hη.trans (mul_le_mul_of_nonneg_left hpk ha))
  have h : K * (2 * a + eta / p) ≤ K * (2 * a + a) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) hK
  linarith

theorem uniform_sampled_gain_bound
    {State : Type*} [Nonempty State] (p x g : State → ℝ) {m k : ℝ}
    (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hp : ∀ a, 0 ≤ p a) (hx : ∀ a, 0 ≤ x a)
    (hgain : ∀ a, g a ≤ p a * (m - x a))
    (hpay : ∀ a, k ≤ p a → m ≤ x a) :
    sSup (Set.range g) ≤ m * k := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  exact sampled_gain_bound (hp a) hm (hx a) hk (hgain a) (hpay a)

/-- Quantitative per-input inequalities imply convergence of the worst-case
gain when the certified cutoff envelope tends to zero. -/
theorem sampled_gain_tendsto_zero
    {State : Type*} [Nonempty State] (p x g : ℕ → State → ℝ) (m k : ℕ → ℝ)
    (hm : ∀ n, 0 ≤ m n) (hk : ∀ n, 0 ≤ k n)
    (hp : ∀ n a, 0 ≤ p n a) (hx : ∀ n a, 0 ≤ x n a)
    (hgain : ∀ n a, g n a ≤ p n a * (m n - x n a))
    (hpay : ∀ᶠ n in Filter.atTop, ∀ a, k n ≤ p n a → m n ≤ x n a)
    (hnonneg : ∀ n, 0 ≤ sSup (Set.range (g n)))
    (hl : Filter.Tendsto (fun n => m n * k n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => sSup (Set.range (g n))) Filter.atTop (nhds 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall hnonneg) _ hl
  filter_upwards [hpay] with n hn
  exact uniform_sampled_gain_bound (p n) (x n) (g n) (hm n) (hk n)
    (hp n) (hx n) (hgain n) hn

/-- Uniform convergence of distance to the separable set follows from the
same detector cutoff.  Here `SepInput` represents separable input states
with any spectator and `dist n a ≤ p n a` is the distance bound obtained
by replacing the output on acceptance with a separable output. -/
theorem sampled_separable_distance_tendsto_zero
    {SepInput : Type*} [Nonempty SepInput]
    (p x dist : ℕ → SepInput → ℝ) (k : ℕ → ℝ)
    (hk : ∀ᶠ n in Filter.atTop, 0 < k n)
    (hinput : ∀ n a, p n a * x n a ≤ 0)
    (hpay : ∀ᶠ n in Filter.atTop, ∀ a, k n ≤ p n a → 0 < x n a)
    (hdist : ∀ n a, dist n a ≤ p n a)
    (hnonneg : ∀ n, 0 ≤ sSup (Set.range (dist n)))
    (hl : Filter.Tendsto k Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => sSup (Set.range (dist n))) Filter.atTop (nhds 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall hnonneg) _ hl
  filter_upwards [hk, hpay] with n hnp hn
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  exact (hdist n a).trans (separable_acceptance_lt hnp (hinput n a) (hn a)).le

end Vienna20
