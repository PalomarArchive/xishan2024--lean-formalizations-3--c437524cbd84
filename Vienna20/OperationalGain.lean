module

public import Vienna20.PhysicalWitnesses

@[expose] public section


namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Filter

theorem reindex_gramPositive {I J : Type*} (e : I ≃ J) {X : Matrix J J ℂ}
    (h : Quantum.GramPositive X) : Quantum.GramPositive (fun i j => X (e i) (e j) : Matrix I I ℂ) := by
  obtain ⟨r,Y,rfl⟩ := h
  refine ⟨r, (fun i k => Y (e i) k), ?_⟩
  ext i j
  rfl

theorem reindex_trace {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (X : Matrix J J ℂ) :
    trace (fun i j => X (e i) (e j) : Matrix I I ℂ) = trace X :=
  e.sum_comp fun j => X j j

/-- The amplified operation maps physical density matrices to density matrices
of the output and spectator, including entangled and correlated inputs. -/
noncomputable def Channel.mapDensityWithSpectators {i o : Dim} (L : Channel i o) (s : Dim)
    (X : Density (tensorDim i s)) : Density (tensorDim o s) where
  mat := L.withSpectators s X.mat
  positive := by
    obtain ⟨r,K,hn,hK⟩ := L.cptp
    let Z : Matrix (Wire i × Wire s) (Wire i × Wire s) ℂ :=
      fun a b => X.mat (joinWire a) (joinWire b)
    have hz : Quantum.GramPositive Z := reindex_gramPositive (splitWireEquiv i s).symm X.positive
    have hout := Quantum.krausMap_gramPositive (fun j => Quantum.amp (Wire s) (K j)) hz
    have h := reindex_gramPositive (splitWireEquiv o s) hout
    have he : L.withSpectators s X.mat =
        (fun a b => (Quantum.krausMap (fun j => Quantum.amp (Wire s) (K j)) Z)
          ((splitWireEquiv o s) a) ((splitWireEquiv o s) b)) := by
      ext a b
      exact L.withSpectators_kraus K hK X.mat a b
    rwa [he]
  normed := by
    obtain ⟨r,K,hn,hK⟩ := L.cptp
    let Z : Matrix (Wire i × Wire s) (Wire i × Wire s) ℂ :=
      fun a b => X.mat (joinWire a) (joinWire b)
    have he : L.withSpectators s X.mat =
        (fun a b => (Quantum.krausMap (fun j => Quantum.amp (Wire s) (K j)) Z)
          ((splitWireEquiv o s) a) ((splitWireEquiv o s) b)) := by
      ext a b
      exact L.withSpectators_kraus K hK X.mat a b
    rw [he, reindex_trace, (Quantum.normalized_kraus_amplification K hn Z).1]
    exact (reindex_trace (splitWireEquiv i s).symm X.mat).trans X.normed

abbrev EntanglementFunctional := State → ℝ

/-- Vanishing absolute gain on the entire block, uniformly over
arbitrary finite local spectators; no per-copy normalization. -/
def UniformlyNoGain (E : EntanglementFunctional) (p : Protocol) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ (s : Dim) (X : Density (tensorDim (p n).input s)),
      E ⟨_,(p n).channel.mapDensityWithSpectators s X⟩ - E ⟨_,X⟩ ≤ ε

/-- Exact operational candidate class C(E), via the equivalent
epsilon versions of the two worst-case limits. -/
def currencyClass (E : EntanglementFunctional) : Set Protocol :=
  {p | UniformlyNoGain E p ∧ UniformlyNonEntangling p}

theorem currencyClass_uniform (E : EntanglementFunctional) :
    ∀ p ∈ currencyClass E, UniformlyNonEntangling p := by
  intro p hp
  exact hp.2

end Vienna20.Operational
