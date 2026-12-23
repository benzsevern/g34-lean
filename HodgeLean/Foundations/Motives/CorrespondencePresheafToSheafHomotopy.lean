module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexToSheaf
public import Mathlib.Algebra.Homology.Homotopy

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual presheaf-to-sheaf complex comparison preserves homotopies of its sheaf target map. -/
def additivePresheafComplexToSheafHomotopy (Y : TopCat.{0})
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    {I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    {f g : (additiveSheafificationComplexFunctor Y).obj K ⟶ I} (h : Homotopy f g) :
    Homotopy (additivePresheafComplexToSheaf Y K I f)
      (additivePresheafComplexToSheaf Y K I g) :=
  ((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomotopy h).compLeft
    (additivePresheafComplexSheafificationUnit Y K)

end HodgeLean.Foundations.Motives
