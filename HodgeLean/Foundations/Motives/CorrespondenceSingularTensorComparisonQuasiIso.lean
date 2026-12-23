module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparisonQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceSingularPresheafStalkInjective

@[expose] public section

/-! # Actual singular tensor comparisons to injective replacements
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- Actual singular tensor sources compare by quasi-isomorphism with any specified injective sheaf replacements. -/
theorem singularCochainTensorComparison_quasiIso (R : Type) [Field R] [CharZero R] (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    [∀ n, Injective (I.X n)] [∀ n, Injective (J.X n)]
    (f : AlgebraicTopology.Singular.singularCochainSheafComplex R Y ⟶ I)
    (g : AlgebraicTopology.Singular.singularCochainSheafComplex R Y ⟶ J)
    [QuasiIso f] [QuasiIso g] :
    QuasiIso (additivePresheafTensorComparison Y
      (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y)
      (AlgebraicTopology.Singular.singularCochainPresheafComplex R Y) I J f g) := by
  let K := AlgebraicTopology.Singular.singularCochainPresheafComplex R Y
  letI : ∀ (x : Y) n, Injective ((additivePresheafStalkFunctor Y x).obj (K.X n)) :=
    fun x n => singularCochainPresheaf_stalk_injective R Y n x
  exact additivePresheafTensorComparison_quasiIso Y K K I J f g

end HodgeLean.Foundations.Motives
