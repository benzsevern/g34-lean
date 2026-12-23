module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7SplitStepsProofs

/-! # The Unit 7 composite-summand steps

Two one-step statements behind `invariant_degreeOne_composite_summands_aux` (S5): the joint
coordinate of a class is determined by its comparison after a common refinement, and this
coordinate carries the chart pullback and the coefficient differential to the coherent and Lie
operators.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7SplitSteps

open AbelianDeformCohomology (CechPullback structureCech)
open AbelianDeformPolarisation (Lie tangentPoint)
open AbelianDeformGeneratorUnit7Tangent (groupLaw tangentDifferential)
open AbelianDeformGeneratorUnit7Coherent (IsPullbackOperator)

universe u

/-- A joint coordinate that agrees with `t` after one common refinement is the canonical
transport of `t`. Consumer: `closedFibre_composite_summands`
(AbelianDeformGeneratorUnit7SplitProofs.lean), step behind S5.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD (Čech refinement, as in
`coverTransport_spec`). -/
theorem eq_coverLieTransport_of_refinement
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
    o = coverLieTransport eL A K₀ t :=
  eq_coverLieTransport_of_refinement_aux eL P₁ P₂ t o h

/-- The canonical transport carries the chart pullback of `m` to the coherent operator, and the
coefficient form of the differential of `m` to the Lie operator. Consumer:
`closedFibre_composite_summands` (AbelianDeformGeneratorUnit7SplitProofs.lean). Source: G34 v1.5
§2.1, TeX lines 149–160 (moduli setting, checked against source). -/
theorem coverLieTransport_pullback_and_differential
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
          (coverLieTransport eL A K₀ t) :=
  coverLieTransport_pullback_and_differential_aux eL m hm P Q c hc l hl t

#print axioms eq_coverLieTransport_of_refinement
#print axioms coverLieTransport_pullback_and_differential

end HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7SplitSteps
