module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveResolutionMap
public import HodgeLean.Foundations.Motives.CorrespondenceHypercohomologyHomotopy

@[expose] public section

/-! # Source maps on resolution hypercohomology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- A lifted source map induces the original source map after the replacement equivalences. -/
theorem nonnegativeInjectiveComplexResolutionMap_hypercohomology
    (X : Over (Spec ↧ℂ)) {K L : CochainComplex (AnalyticAdditiveSheaf X) ℕ}
    (R : NonnegativeInjectiveComplexResolution K)
    (S : NonnegativeInjectiveComplexResolution L) (f : K ⟶ L) (n : ℤ)
    (α : ℍ^n(X; K.extend ComplexShape.embeddingUpNat)) :
    hypercohomologyMap X
      (HomologicalComplex.extendMap (nonnegativeInjectiveComplexResolutionMap R S f)
        ComplexShape.embeddingUpNat) n
      (hypercohomologyMap X (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat) n α) =
    hypercohomologyMap X (HomologicalComplex.extendMap S.ι ComplexShape.embeddingUpNat) n
      (hypercohomologyMap X (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat) n α) := by
  have h := (nonnegativeInjectiveComplexResolutionMapHomotopy R S f).extend
    ComplexShape.embeddingUpNat
  have he := hypercohomologyMap_eq_of_homotopy X h n
  rw [← hypercohomologyMap_comp_apply,
    ← HomologicalComplex.extendMap_comp R.ι
      (nonnegativeInjectiveComplexResolutionMap R S f) ComplexShape.embeddingUpNat,
    ← hypercohomologyMap_comp_apply,
    ← HomologicalComplex.extendMap_comp f S.ι ComplexShape.embeddingUpNat]
  exact congrArg (fun F => F α) he

end HodgeLean.Foundations.Motives
