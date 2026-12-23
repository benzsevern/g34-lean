module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorLift
public import HodgeLean.Foundations.Library.Singular.Cup
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain

@[expose] public section

/-! # The actual Alexander--Whitney product on singular cochain presheaves
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The existing Alexander--Whitney cochain product is natural over open subsets and hence gives a tensor presheaf map. -/
def singularCochainPresheafProduct (R : Type) [CommRing R] (Y : TopCat.{0}) (p q : ℕ) :
    additiveTensorPresheaf (AlgebraicTopology.Singular.singularCochainPresheaf R Y p)
      (AlgebraicTopology.Singular.singularCochainPresheaf R Y q) ⟶
        AlgebraicTopology.Singular.singularCochainPresheaf R Y (p + q) :=
  additiveTensorPresheafLift _ _ _
    (fun U => (HodgeLean.Foundations.Singular.cupCochain (R := R)
      ((Opens.toTopCat Y).obj U.unop) p q).restrictScalars₁₂ ℤ ℤ)
    (fun {U V} i a b => HodgeLean.Foundations.Singular.cupCochain_naturality
      ((Opens.toTopCat Y).obj U.unop) ((Opens.toTopCat Y).map i.unop) p q a b)

end HodgeLean.Foundations.Motives
