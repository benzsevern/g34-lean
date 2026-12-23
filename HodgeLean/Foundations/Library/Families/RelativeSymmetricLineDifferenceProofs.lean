module

public import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifferenceDefs
import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifferenceFixedEvaluationProofs

/-! # Scalar of an induced tensor-difference lift -/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion

namespace HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference

theorem fixedLineAction_tensorDifference_scalar_aux {Y : Scheme} (L M : Line Y) (i : Y ⟶ Y)
    (φL : (Scheme.Modules.pullback i).obj L.module ≅ L.module)
    (φM : (Scheme.Modules.pullback i).obj M.module ≅ M.module)
    (x : Spec ↧ℂ ⟶ Y) (hx : x ≫ i = x)
    (eL : (L.pullback x).module ≅ unit (Spec ↧ℂ))
    (eM : (M.pullback x).module ≅ unit (Spec ↧ℂ))
    (eD : ((L.tensor M.dual).pullback x).module ≅ unit (Spec ↧ℂ)) :
    complexFrameScalar eD (fixedLineAction (L.tensor M.dual) i x hx
      (tensorDifferenceLift L M i φL φM)) =
      complexFrameScalar eL (fixedLineAction L i x hx φL) *
        (complexFrameScalar eM (fixedLineAction M i x hx φM))⁻¹ := by
  let A := M.dual.pullback i
  let ev := tensorSymmetry M.dual.module M.module ≪≫ M.contraction
  let ψ := cancelTensorRight A M.dual M
    (tensorIso (Iso.refl A.module) φM.symm ≪≫ M.pullbackDualContraction i ≪≫ ev.symm)
  let l := fixedLineAction L i x hx φL
  let m := fixedLineAction M i x hx φM
  let u := eL.symm ≪≫ l ≪≫ eL
  let v := eM.symm ≪≫ m ≪≫ eM
  let t : ((L.tensor M.dual).pullback x).module ≅
      tensor (L.pullback x).module (M.dual.pullback x).module := pullbackTensorIso x L M.dual
  let d := fixedLineAction (L.tensor M.dual) i x hx (tensorDifferenceLift L M i φL φM)
  have hdual : tensorIso (fixedLineAction M.dual i x hx ψ) m = Iso.refl _ :=
    tensorDifference_denominator_fixed_actions M i x hx φM
  have hinv : fixedLineAction M.dual i x hx ψ = scalarActionIso (M.dual.pullback x).module v.symm := by
    simpa only [v, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc] using
      tensorIso_first_action_eq_inverse_scalar (M.dual.pullback x) (M.pullback x) _ m eM hdual
  have hl : l = scalarActionIso (L.pullback x).module u := by
    rw [scalarActionIso_in_frame eL u]
    simp only [u, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]
  have ht : d ≪≫ t = t ≪≫ tensorIso l (fixedLineAction M.dual i x hx ψ) :=
    fixedLineAction_tensor L M.dual i x hx φL ψ
  rw [hl, hinv] at ht
  have hd : d = scalarActionIso ((L.tensor M.dual).pullback x).module u ≪≫
      scalarActionIso ((L.tensor M.dual).pullback x).module v.symm := by
    have h := congrArg (fun q ↦ q ≪≫ t.symm)
      (ht.trans (tensorIso_scalarActions_transport t u v.symm))
    simpa only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl] using h
  change complexFrameScalar eD d = complexFrameScalar eL l * (complexFrameScalar eM m)⁻¹
  have hframe : eD.symm ≪≫ d ≪≫ eD = u ≪≫ v.symm := by
    rw [hd, scalarActionIso_in_frame eD u, scalarActionIso_in_frame eD v.symm]
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  simp only [complexFrameScalar, hframe, frameScalar_trans, frameScalar_symm_of_unit, map_mul,
    map_inv, u, v]

#print axioms fixedLineAction_tensorDifference_scalar_aux

end HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference
