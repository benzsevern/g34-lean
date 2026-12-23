module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparison
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveSheafComplexStalk
public import HodgeLean.Foundations.Motives.CorrespondencePresheafToSheafStalkQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceSheafifiedTensorQuasiIso

@[expose] public section

/-! # Quasi-isomorphisms for actual presheaf tensor comparisons
-/
noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Sources with injective stalk terms have an actual tensor comparison quasi-isomorphism to injective sheaf replacements. -/
theorem additivePresheafTensorComparison_quasiIso (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    [∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (K.X n))]
    [∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (L.X n))]
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    [∀ n, Injective (I.X n)] [∀ n, Injective (J.X n)]
    (f : (additiveSheafificationComplexFunctor Y).obj K ⟶ I)
    (g : (additiveSheafificationComplexFunctor Y).obj L ⟶ J)
    [QuasiIso f] [QuasiIso g] :
    QuasiIso (additivePresheafTensorComparison Y K L I J f g) := by
  let U := (TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)
  letI : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj ((U.obj I).X n)) :=
    fun x n => injectiveAdditiveSheafComplex_stalk_term_injective Y I x n
  letI : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj ((U.obj J).X n)) :=
    fun x n => injectiveAdditiveSheafComplex_stalk_term_injective Y J x n
  exact additiveSheafifiedTensorComplexMap_quasiIso Y
    (additivePresheafComplexToSheaf Y K I f) (additivePresheafComplexToSheaf Y L J g)
    (fun x => additivePresheafComplexToSheaf_stalk_quasiIso Y K I f x)
    (fun x => additivePresheafComplexToSheaf_stalk_quasiIso Y L J g x)

end HodgeLean.Foundations.Motives
