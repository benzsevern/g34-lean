module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafDifferentialDegree
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafGlobalSection
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafMapEvaluation

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Tensoring a closed section with a differential section on the right gives a signed total differential. -/
theorem additiveTensorPresheafGlobalSection_right_boundary (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (a : (K.X p).obj (op ⊤)) (b : (L.X q).obj (op ⊤))
    (ha : (K.d p (p + 1)).app (op ⊤) a = 0) :
    ((additiveTensorPresheafComplex Y K L).d (p + q) (p + (q + 1))).app (op ⊤)
      (additiveTensorPresheafGlobalSection Y K L p q a b) =
    ((-1 : ℤˣ) ^ p) • additiveTensorPresheafGlobalSection Y K L p (q + 1) a
      ((L.d q (q + 1)).app (op ⊤) b) := by
  have h := congrArg
    (fun f : additiveTensorPresheaf (K.X p) (L.X q) ⟶
      (additiveTensorPresheafComplex Y K L).X (p + (q + 1)) => f.app (op ⊤) (a ⊗ₜ[ℤ] b))
    (additiveTensorPresheafComplexInclusion_differentialOf Y K L p q (p + (q + 1)) (by omega))
  have hleft : (additiveTensorPresheafMap (K.d p (p + 1)) (𝟙 (L.X q))).app (op ⊤)
      (a ⊗ₜ[ℤ] b) = 0 := by
    rw [additiveTensorPresheafMap_tmul, ha, TensorProduct.zero_tmul]
  have hright : (additiveTensorPresheafMap (𝟙 (K.X p)) (L.d q (q + 1))).app (op ⊤)
      (a ⊗ₜ[ℤ] b) = a ⊗ₜ[ℤ] (L.d q (q + 1)).app (op ⊤) b :=
    additiveTensorPresheafMap_tmul _ _ _ _ _
  simpa [additiveTensorPresheafGlobalSection, Units.smul_def,
    AddCommGrpCat.hom_zsmul, hleft, hright] using h

end HodgeLean.Foundations.Motives
