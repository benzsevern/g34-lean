module

public import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifferenceDefs
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarActions
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.InverseContractionComparisons
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorAssociatorNaturalityProofs
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorSymmetrySections

/-! # Evaluation and the denominator of the actual tensor-difference lift -/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles

namespace HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference

local notation "tensorModule" => HodgeLean.Foundations.Curves.Picard.LineBundles.tensor

private theorem cancelTensorRight_tensorIso {X : Scheme} (A B Q : Line X)
    (e : A.module ≅ B.module) :
    cancelTensorRight A B Q (tensorIso e (Iso.refl Q.module)) = e := by
  have hcontract : tensorMap e.hom (𝟙 (tensorModule Q.module Q.dual.module)) ≫
        tensorMap (𝟙 B.module) Q.contraction.hom =
      tensorMap (𝟙 A.module) Q.contraction.hom ≫ tensorMap e.hom (𝟙 (unit X)) := by
    simp only [tensorMap_comp, Category.comp_id, Category.id_comp]
  have hassoc := A.tensorAssociator_naturality_left B Q Q.dual e.hom
  have hcancel : tensorMap (tensorMap e.hom (𝟙 Q.module)) (𝟙 Q.dual.module) ≫
        (tensorRightCancellation B Q).hom = (tensorRightCancellation A Q).hom ≫ e.hom := by
    simp only [tensorRightCancellation, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
      Category.assoc]
    rw [← Category.assoc _ (B.tensorAssociator Q Q.dual).hom, hassoc]
    simp only [Category.assoc]
    rw [← Category.assoc (tensorMap e.hom (𝟙 (tensorModule Q.module Q.dual.module))),
      hcontract]
    simp only [Category.assoc, tensorRightUnit_naturality]
  apply Iso.ext
  simp only [cancelTensorRight, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    Category.assoc, hcancel, Iso.inv_hom_id_assoc]

/-- The denominator factor of the actual difference lift preserves evaluation with the
denominator lift and the structure-module pullback comparison. -/
theorem tensorDifference_denominator_respects_evaluation {Y : Scheme} (M : Line Y)
    (i : Y ⟶ Y) (φ : (Scheme.Modules.pullback i).obj M.module ≅ M.module) :
    let A := M.dual.pullback i
    let v := tensorSymmetry M.dual.module M.module ≪≫ M.contraction
    let ψ := cancelTensorRight A M.dual M
      (tensorIso (Iso.refl A.module) φ.symm ≪≫ M.pullbackDualContraction i ≪≫ v.symm)
    tensorIso ψ φ ≪≫ v = M.pullbackDualContraction i := by
  intro A v ψ
  let p := M.pullbackDualContraction i
  let u := tensorIso (Iso.refl A.module) φ.symm ≪≫ p
  let sA := tensorSymmetry A.module M.module
  let sB := tensorSymmetry M.dual.module M.module
  let u' := sA.symm ≪≫ u
  let v' := sB.symm ≪≫ v
  let e := inverseContractionIso M A M.dual u' v'
  have he' : tensorMap (𝟙 M.module) e.hom ≫ v'.hom = u'.hom :=
    inverseContractionIso_respects M A M.dual u' v'
  have hswap : tensorMap e.hom (𝟙 M.module) ≫ v.hom =
      sA.hom ≫ tensorMap (𝟙 M.module) e.hom ≫ v'.hom := by
    have h := congrArg (fun k ↦ k ≫ sB.inv ≫ v.hom)
      (tensorSymmetry_naturality e.hom (𝟙 M.module))
    simpa only [sA, sB, v', Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc] using h
  have he : tensorIso e (Iso.refl M.module) ≪≫ v = u := by
    apply Iso.ext
    rw [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, hswap, he']
    simp only [u', Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have hcancel : ψ = e := by
    have h := congrArg (fun k ↦ k ≪≫ v.symm) he
    have h' : tensorIso e (Iso.refl M.module) = u ≪≫ v.symm := by
      simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h
    change cancelTensorRight A M.dual M (u ≪≫ v.symm) = e
    rw [← h', cancelTensorRight_tensorIso]
  have h₁ : tensorIso (Iso.refl A.module) φ ≪≫ tensorIso e (Iso.refl M.module) =
      tensorIso e φ := by
    apply Iso.ext
    simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, tensorMap_comp,
      Category.id_comp, Category.comp_id]
  have h₂ : tensorIso (Iso.refl A.module) φ ≪≫ tensorIso (Iso.refl A.module) φ.symm =
      Iso.refl _ := by
    apply Iso.ext
    simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
      tensorMap_comp, Category.id_comp, Iso.hom_inv_id, tensorMap_id]
  change tensorIso ψ φ ≪≫ v = p
  rw [hcancel, ← h₁, Iso.trans_assoc, he]
  have hrest : (tensorIso (Iso.refl A.module) φ ≪≫
      tensorIso (Iso.refl A.module) φ.symm) ≪≫ p = p :=
    (congrArg (fun q ↦ q ≪≫ p) h₂).trans (Iso.refl_trans p)
  exact (Iso.trans_assoc (tensorIso (Iso.refl A.module) φ)
    (tensorIso (Iso.refl A.module) φ.symm) p).symm.trans hrest

/-- A structure-module automorphism acts by conjugation in a specified frame. -/
theorem scalarActionIso_in_frame {X : Scheme} {M : X.Modules} (e : M ≅ unit X)
    (d : unit X ≅ unit X) : scalarActionIso M d = e ≪≫ d ≪≫ e.symm := by
  apply Iso.ext
  apply (cancel_mono e.hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, scalarActionIso_naturality, scalarActionIso_unit]

private theorem scalarActionIso_tensor_left {X : Scheme} (M N : X.Modules)
    (a : unit X ≅ unit X) :
    tensorMap (scalarActionIso M a).hom (𝟙 N) = (scalarActionIso (tensorModule M N) a).hom := by
  apply (cancel_mono (tensorSymmetry M N).hom).1
  rw [tensorSymmetry_naturality, scalarActionIso_tensor_right, scalarActionIso_naturality]

/-- The tensor of two scalar actions is their composition on the tensor module. -/
theorem tensorIso_scalarActions {X : Scheme} (M N : X.Modules)
    (a b : unit X ≅ unit X) :
    tensorIso (scalarActionIso M a) (scalarActionIso N b) =
      scalarActionIso (tensorModule M N) a ≪≫ scalarActionIso (tensorModule M N) b := by
  apply Iso.ext
  simp only [Iso.trans_hom, ← scalarActionIso_tensor_left M N a,
    ← scalarActionIso_tensor_right M N b, tensorMap_comp, Category.comp_id, Category.id_comp,
    tensorIso_hom]

/-- A trivial action on the tensor gives the inverse scalar action on its first factor. -/
theorem tensorIso_first_action_eq_inverse_scalar {X : Scheme} (A Q : Line X)
    (a : A.module ≅ A.module) (b : Q.module ≅ Q.module) (e : Q.module ≅ unit X)
    (h : tensorIso a b = Iso.refl _) :
    a = scalarActionIso A.module (e.symm ≪≫ b.symm ≪≫ e) := by
  let u := e.symm ≪≫ b.symm ≪≫ e
  have hu : scalarActionIso Q.module u = b.symm := by
    rw [scalarActionIso_in_frame e u]
    simp only [u, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]
  have h₁ : tensorIso a (Iso.refl Q.module) = tensorIso (Iso.refl A.module) b.symm := by
    calc
      _ = tensorIso a b ≪≫ tensorIso (Iso.refl A.module) b.symm := by
        apply Iso.ext
        simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, tensorMap_comp,
          Category.comp_id, Iso.hom_inv_id]
      _ = _ := by rw [h, Iso.refl_trans]
  have h₂ : tensorIso (scalarActionIso A.module u) (Iso.refl Q.module) =
      tensorIso (Iso.refl A.module) b.symm := by
    apply Iso.ext
    rw [← hu, tensorIso_hom, tensorIso_hom, Iso.refl_hom, Iso.refl_hom,
      scalarActionIso_tensor_left, scalarActionIso_tensor_right]
  have hc := congrArg (cancelTensorRight A A Q) (h₁.trans h₂.symm)
  simpa only [cancelTensorRight_tensorIso] using hc

/-- An actual tensor frame transports the tensor of two scalar actions. -/
theorem tensorIso_scalarActions_transport {X : Scheme} {L M N : X.Modules}
    (f : L ≅ tensorModule M N) (a b : unit X ≅ unit X) :
    f ≪≫ tensorIso (scalarActionIso M a) (scalarActionIso N b) =
      (scalarActionIso L a ≪≫ scalarActionIso L b) ≪≫ f := by
  rw [tensorIso_scalarActions]
  apply Iso.ext
  simp only [Iso.trans_hom, Category.assoc]
  rw [scalarActionIso_naturality b f.hom, ← Category.assoc (scalarActionIso L a).hom,
    scalarActionIso_naturality a f.hom, Category.assoc]


/-- The scalar of the inverse structure-module automorphism is the inverse unit. -/
theorem frameScalar_symm_of_unit {X : Scheme} (a : unit X ≅ unit X) (V : X.Opens) :
    frameScalar a.symm V = (frameScalar a V)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← frameScalar_trans, Iso.self_symm_id, frameScalar_refl]

#print axioms tensorIso_scalarActions_transport
#print axioms frameScalar_symm_of_unit
#print axioms tensorDifference_denominator_respects_evaluation
#print axioms scalarActionIso_in_frame
#print axioms tensorIso_scalarActions
#print axioms tensorIso_first_action_eq_inverse_scalar

end HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference
