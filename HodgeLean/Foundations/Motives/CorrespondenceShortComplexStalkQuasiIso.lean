module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafStalkHomology

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Stalks jointly detect quasi-isomorphisms of short complexes of additive sheaves. -/
theorem additiveSheafShortComplex_quasiIso_of_stalk (Y : TopCat.{0})
    {A B : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} Y)} (φ : A ⟶ B)
    (h : ∀ x : Y, ShortComplex.QuasiIso ((additiveSheafStalkFunctor Y x).mapShortComplex.map φ)) :
    ShortComplex.QuasiIso φ := by
  let γ : ShortComplex.LeftHomologyMapData φ A.leftHomologyData B.leftHomologyData := default
  rw [γ.quasiIso_iff]
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso γ.φH).mpr
  intro x
  exact (γ.quasiIso_map_iff (F := additiveSheafStalkFunctor Y x)).mp (h x)

end HodgeLean.Foundations.Motives
