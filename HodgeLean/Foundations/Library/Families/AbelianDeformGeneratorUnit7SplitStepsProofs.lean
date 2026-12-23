module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Tangent
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7TransportProofs

/-! # Proofs for the Unit 7 composite-summand steps

Two one-step statements behind `invariant_degreeOne_composite_summands_aux` (S5): the joint
coordinate of a class is determined by its comparison after a common refinement, and this
coordinate carries the chart pullback and the coefficient differential to the coherent and Lie
operators.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7SplitSteps

open AbelianDeformCohomology (CechPullback structureCech)
open AbelianDeformPolarisation (Lie tangentPoint)
open AbelianDeformGeneratorUnit7Tangent (groupLaw tangentDifferential
  tangentPoint_tangentDifferential)
open AbelianDeformGeneratorUnit7Coherent (IsPullbackOperator)
open AbelianDeformUnpolarized.AbelianDeformGeneratorUnit7TransportProofs
  (coverTransport coverTransport_spec coverTransport_trans
    coverTransport_self coverTransport_eq_onH onH_eq_coverTransport_pullbackOperator)

universe u


/-- The joint coordinate `(H¹ ⊗ Lie) ⊗ I` of a class with coefficients `T`: identify `T` with
`Lie ⊗ I` and transport the coherent factor to the cover `K₀`. -/
noncomputable def coverLieTransport {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
    [GrpObj Y] [IsSeparated Y.hom] {I T : Type u} [AddCommGroup I] [Module k I]
    [AddCommGroup T] [Module k T] (eL : (Lie Y (groupLaw Y) ⊗[k] I) ≃ₗ[k] T)
    (A K₀ : Y.left.OrderedAffineCover) :
    ((structureCech Y A).homology 1 ⊗[k] T) →ₗ[k]
      (((structureCech Y K₀).homology 1 ⊗[k] Lie Y (groupLaw Y)) ⊗[k] I) :=
  TensorProduct.map (TensorProduct.map (coverTransport A K₀).toLinearMap LinearMap.id)
    LinearMap.id ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
      eL.symm.toLinearMap.lTensor _

theorem eq_coverLieTransport_of_refinement_aux
    {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
    [GrpObj Y] [IsSeparated Y.hom] {I T : Type u} [AddCommGroup I] [Module k I]
    [AddCommGroup T] [Module k T] (eL : (Lie Y (groupLaw Y) ⊗[k] I) ≃ₗ[k] T)
    {A K₀ R : Y.left.OrderedAffineCover}
    (P₁ : CechPullback (𝟙 Y) A R) (P₂ : CechPullback (𝟙 Y) K₀ R)
    (t : (structureCech Y A).homology 1 ⊗[k] T)
    (o : ((structureCech Y K₀).homology 1 ⊗[k] Lie Y (groupLaw Y)) ⊗[k] I)
    (h : TensorProduct.map (TensorProduct.map (P₂.onH 1) LinearMap.id) LinearMap.id o =
      TensorProduct.map (TensorProduct.map (P₁.onH 1) LinearMap.id) LinearMap.id
        ((TensorProduct.assoc k _ _ _).symm (eL.symm.toLinearMap.lTensor _ t))) :
    o = coverLieTransport eL A K₀ t := by
  have hrefine :
      TensorProduct.map (TensorProduct.map (P₂.onH 1) LinearMap.id) LinearMap.id
          (coverLieTransport eL A K₀ t) =
        TensorProduct.map (TensorProduct.map (P₁.onH 1) LinearMap.id) LinearMap.id
          ((TensorProduct.assoc k _ _ _).symm (eL.symm.toLinearMap.lTensor _ t)) := by
    clear h
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a t =>
      have h := coverTransport_spec P₁ P₂ a
      have ht (w : Lie Y (groupLaw Y) ⊗[k] I) :
          TensorProduct.map (TensorProduct.map (P₂.onH 1) LinearMap.id) LinearMap.id
            (TensorProduct.map (TensorProduct.map (coverTransport A K₀).toLinearMap LinearMap.id)
              LinearMap.id ((TensorProduct.assoc k _ _ _).symm (a ⊗ₜ[k] w))) =
          TensorProduct.map (TensorProduct.map (P₁.onH 1) LinearMap.id) LinearMap.id
            ((TensorProduct.assoc k _ _ _).symm (a ⊗ₜ[k] w)) := by
        induction w using TensorProduct.inductionOn with
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | tmul l i =>
          simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearEquiv.coe_coe, h]
      simpa only [coverLieTransport, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe] using ht (eL.symm t)
  have hinj : Function.Injective (TensorProduct.map
      (TensorProduct.map (P₂.onH 1) (LinearMap.id : Lie Y (groupLaw Y) →ₗ[k] _))
      (LinearMap.id : I →ₗ[k] I)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _
      (Module.Flat.rTensor_preserves_injective_linearMap _
        (AbelianDeformCohomology.structureCech_affineRefinement_bijective Y P₂ 1 one_pos).1)
  exact hinj (h.trans hrefine.symm)

theorem coverLieTransport_pullback_and_differential_aux
    {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
    [GrpObj Y] [IsSeparated Y.hom] {I T : Type u} [AddCommGroup I] [Module k I]
    [AddCommGroup T] [Module k T] (eL : (Lie Y (groupLaw Y) ⊗[k] I) ≃ₗ[k] T)
    {A A' K₀ : Y.left.OrderedAffineCover} (m : Y ⟶ Y)
    (hm : (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y) ≫ m = 1)
    (P : CechPullback m A A') (Q : CechPullback (𝟙 Y) A A')
    (c : (structureCech Y K₀).homology 1 →ₗ[k] (structureCech Y K₀).homology 1)
    (hc : IsPullbackOperator K₀ m c)
    (l : Lie Y (groupLaw Y) →ₗ[k] Lie Y (groupLaw Y))
    (hl : ∀ v, (tangentPoint Y (groupLaw Y) (l v)).val =
      (tangentPoint Y (groupLaw Y) v).val ≫ m.left)
    (t : (structureCech Y A).homology 1 ⊗[k] T) :
    coverLieTransport eL A' K₀ ((P.onH 1).rTensor T t) =
        TensorProduct.map (TensorProduct.map c LinearMap.id) LinearMap.id
          (coverLieTransport eL A K₀ t) ∧
      coverLieTransport eL A' K₀
          ((eL.toLinearMap ∘ₗ (tangentDifferential m hm).rTensor I ∘ₗ
            eL.symm.toLinearMap).lTensor _ ((Q.onH 1).rTensor T t)) =
        TensorProduct.map (TensorProduct.map LinearMap.id l) LinearMap.id
          (coverLieTransport eL A K₀ t) := by
  have hP (x : (structureCech Y A).homology 1) :
      coverTransport A' K₀ (P.onH 1 x) = c (coverTransport A K₀ x) := by
    rw [onH_eq_coverTransport_pullbackOperator hc P x, coverTransport_trans, coverTransport_self]
  have hQ (x : (structureCech Y A).homology 1) :
      coverTransport A' K₀ (Q.onH 1 x) = coverTransport A K₀ x := by
    rw [← coverTransport_eq_onH Q, coverTransport_trans]
  have hLie : tangentDifferential m hm = l := by
    refine LinearMap.ext fun w => (tangentPoint Y (groupLaw Y)).injective (Subtype.ext ?_)
    exact (tangentPoint_tangentDifferential m hm w).trans (hl w).symm
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, and_self]
  | add x y hx hy => simp only [map_add, hx.1, hx.2, hy.1, hy.2, and_self]
  | tmul a t =>
    have hpure (B : Y.left.OrderedAffineCover) (b : (structureCech Y B).homology 1) (x : T) :
        coverLieTransport eL B K₀ (b ⊗ₜ[k] x) =
          TensorProduct.map (TensorProduct.map (coverTransport B K₀).toLinearMap LinearMap.id)
            LinearMap.id ((TensorProduct.assoc k _ _ _).symm (b ⊗ₜ[k] eL.symm x)) := rfl
    have hw (w : Lie Y (groupLaw Y) ⊗[k] I) :
        TensorProduct.map (TensorProduct.map (coverTransport A' K₀).toLinearMap LinearMap.id)
            LinearMap.id ((TensorProduct.assoc k _ _ _).symm (P.onH 1 a ⊗ₜ[k] w)) =
          TensorProduct.map (TensorProduct.map c LinearMap.id) LinearMap.id
            (TensorProduct.map (TensorProduct.map (coverTransport A K₀).toLinearMap LinearMap.id)
              LinearMap.id ((TensorProduct.assoc k _ _ _).symm (a ⊗ₜ[k] w))) ∧
        TensorProduct.map (TensorProduct.map (coverTransport A' K₀).toLinearMap LinearMap.id)
            LinearMap.id ((TensorProduct.assoc k _ _ _).symm (Q.onH 1 a ⊗ₜ[k] l.rTensor I w)) =
          TensorProduct.map (TensorProduct.map LinearMap.id l) LinearMap.id
            (TensorProduct.map (TensorProduct.map (coverTransport A K₀).toLinearMap LinearMap.id)
              LinearMap.id ((TensorProduct.assoc k _ _ _).symm (a ⊗ₜ[k] w))) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero, and_self]
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, hx.1, hx.2, hy.1, hy.2, and_self]
      | tmul v i =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, LinearEquiv.coe_coe, hP, hQ, and_self]
    have hd : eL.symm ((eL.toLinearMap ∘ₗ (tangentDifferential m hm).rTensor I ∘ₗ
        eL.symm.toLinearMap) t) = l.rTensor I (eL.symm t) := by
      rw [hLie]
      exact eL.symm_apply_apply _
    refine ⟨(hpure _ _ _).trans ((hw (eL.symm t)).1.trans (congrArg _ (hpure _ _ _).symm)), ?_⟩
    exact ((hpure _ _ _).trans (congrArg (fun x => TensorProduct.map (TensorProduct.map
      (coverTransport A' K₀).toLinearMap LinearMap.id) LinearMap.id
        ((TensorProduct.assoc k _ _ _).symm (Q.onH 1 a ⊗ₜ[k] x))) hd)).trans
      ((hw (eL.symm t)).2.trans (congrArg _ (hpure _ _ _).symm))

#print axioms eq_coverLieTransport_of_refinement_aux
#print axioms coverLieTransport_pullback_and_differential_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7SplitSteps
