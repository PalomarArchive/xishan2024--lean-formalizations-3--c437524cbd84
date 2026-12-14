module

public import Vienna20.OperationalModel
public import Vienna20.TilesDensity

@[expose] public section


namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix

noncomputable def tilesState : Entangled :=
  ⟨⟨(3,3), ⟨Tiles.tilesDensity, Tiles.tilesDensity_gram, Tiles.tilesDensity_trace⟩⟩,
    Tiles.tilesDensity_not_productGram⟩

theorem tilesState_ppt (a b : Wire (3,3)) :
    tilesState.val.2.mat (a.1,b.2) (b.1,a.2) = tilesState.val.2.mat a b :=
  Tiles.tilesDensity_ppt a b

def splitWireEquiv (d s : Dim) : Wire (tensorDim d s) ≃ Wire d × Wire s where
  toFun := splitWire
  invFun := joinWire
  left_inv a := by
    rcases a with ⟨a,b⟩
    exact Prod.ext (finProdFinEquiv.apply_symm_apply a) (finProdFinEquiv.apply_symm_apply b)
  right_inv a := by
    rcases a with ⟨⟨a,b⟩,⟨c,d'⟩⟩
    simp [splitWire,joinWire]

/-- Exact verification that the operational block definition is the
usual Kraus channel tensored with the identity, on every matrix entry. -/
theorem Channel.withSpectators_kraus {i o s : Dim} (L : Channel i o)
    {r : ℕ} (K : Fin r → Matrix (Wire o) (Wire i) ℂ)
    (hK : ∀ X, L.action X = Quantum.krausMap K X)
    (X : Sq (tensorDim i s)) (a b : Wire (tensorDim o s)) :
    L.withSpectators s X a b =
      Quantum.krausMap (fun j => Quantum.amp (Wire s) (K j))
        (fun a b : Wire i × Wire s => X (joinWire a) (joinWire b))
        (splitWire a) (splitWire b) := by
  have h := Quantum.spectatorBlock_krausMap K
    (fun a b : Wire i × Wire s => X (joinWire a) (joinWire b))
    (splitWire (d:=o) (s:=s) a).2 (splitWire (d:=o) (s:=s) b).2
  have hi := congrArg (fun M : Sq o =>
    M (splitWire (d:=o) (s:=s) a).1 (splitWire (d:=o) (s:=s) b).1) h.symm
  rw [← hK] at hi
  exact hi

def Channel.mapDensity {i o : Dim} (L : Channel i o) (X : Density i) : Density o where
  mat := L.action X.mat
  positive := by
    obtain ⟨r,K,_,hK⟩ := L.cptp
    rw [hK]
    exact Quantum.krausMap_gramPositive K X.positive
  normed := by
    obtain ⟨r,K,hn,hK⟩ := L.cptp
    rw [hK, Quantum.krausMap_trace_preserving K hn, X.normed]

end Vienna20.Operational
