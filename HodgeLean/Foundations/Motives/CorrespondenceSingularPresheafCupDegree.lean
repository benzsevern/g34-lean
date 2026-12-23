module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafCup
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCochainProductNaturality

@[expose] public section

/-! # Indexed multiplication of actual singular cochain presheaves
-/
noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The actual singular tensor presheaf product with its output degree supplied explicitly. -/
def singularCochainPresheafProductOf (R : Type) [CommRing R] (Y : TopCat.{0})
    {p q k : ℕ} (h : p + q = k) :
    additiveTensorPresheaf (AlgebraicTopology.Singular.singularCochainPresheaf R Y p)
      (AlgebraicTopology.Singular.singularCochainPresheaf R Y q) ⟶
        AlgebraicTopology.Singular.singularCochainPresheaf R Y k :=
  additiveTensorPresheafLift _ _ _
    (fun U => (singularCochainProductOf R ((Opens.toTopCat Y).obj U.unop) h).restrictScalars₁₂ ℤ ℤ)
    (fun i a b => singularCochainProductOf_naturality R ((Opens.toTopCat Y).map i.unop) h a b)

end HodgeLean.Foundations.Motives
