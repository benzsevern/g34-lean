module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveSheafStalk
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveStalkFunctor
public import Mathlib.Algebra.Homology.Additive

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Every stalk term of a termwise injective additive sheaf complex is injective. -/
theorem injectiveAdditiveSheafComplex_stalk_term_injective (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    [∀ n, Injective (I.X n)] (x : Y) (n : ℕ) :
    Injective ((additivePresheafStalkFunctor Y x).obj
      ((((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)).obj I).X n)) :=
  injectiveAdditiveSheaf_stalk Y (I.X n) x

end HodgeLean.Foundations.Motives
