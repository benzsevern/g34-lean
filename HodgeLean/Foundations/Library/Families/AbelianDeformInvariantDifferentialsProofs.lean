module

public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSteps
public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Ported.Hironaka.Algebra.RegularSmooth.SmoothAt
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportYoneda

/-!
# Proof targets for invariant differentials and the translation-coordinate form

Both bodies are assemblies of the one-step statements of
`AbelianDeformInvariantDifferentialsSteps.lean`: the bijectivity lemma
`kaehlerLift_bijective_of_isTranslationDerivative` (step Y4′) comes from the
Yoneda criterion with its two halves `exists_translationDerivation_factor_D`
and `translationDerivation_factor_eq_zero`; the body of (b) applies it to the
family of the support lemma `kaehlerDifferential_affine_equiv_invariant_of_bijective`;
the body of (a) glues the coordinates of (b) over the affine opens.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

open AbelianDeformCohomology (structureSections)
open AbelianDeformGluing (derivationPresheaf)
open AbelianDeformPolarisation (Lie identityStalkAlgebra)

universe u

set_option maxHeartbeats 400000 in
/-- Step Y4′: on an affine open, the Kähler lift of a derivation with the
translation clause is bijective. -/
private theorem kaehlerLift_bijective_of_isTranslationDerivative
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ E : Derivation k Γ(X.left, W.1) (Γ(X.left, W.1) ⊗[k] IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))),
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E f)))) →
      Function.Bijective E.liftKaehlerDifferential := by
  let _ := identityStalkAlgebra X G
  let _ := X.hom.sectionsAlgebra W.1
  intro E hE
  exact AbelianDeformInvariantDifferentialsSupportYoneda.liftKaehlerDifferential_bijective E
    (exists_translationDerivation_factor_D X G W E hE)
    (fun N _ _ _ _ ψ hψ => translationDerivation_factor_eq_zero X G W E hE N ψ hψ)

set_option maxHeartbeats 400000 in
theorem kaehlerDifferential_affine_equiv_invariant_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (G : RelativeGroupLaw k X.hom) :
    letI := identityStalkAlgebra X G
    ∃ e : ∀ W : X.left.affineOpens,
        letI := X.hom.sectionsAlgebra W.1
        Ω[Γ(X.left, W.1)⁄k] ≃ₗ[Γ(X.left, W.1)] Γ(X.left, W.1) ⊗[k]
          IsLocalRing.CotangentSpace (X.left.presheaf.stalk
            (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))),
      (∀ (W W' : X.left.affineOpens) (h : W'.1 ≤ W.1) (f : Γ(X.left, W.1)),
        letI := X.hom.sectionsAlgebra W.1
        letI := X.hom.sectionsAlgebra W'.1
        e W' (KaehlerDifferential.D k _ (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f)) =
          TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h).toLinearMap
            LinearMap.id (e W (KaehlerDifferential.D k _ f))) ∧
      ∀ (v : Lie X G) (W : X.left.affineOpens),
        IsTranslationDerivative X G v W.1 (fun f =>
          letI := X.hom.sectionsAlgebra W.1
          TensorProduct.rid k Γ(X.left, W.1)
            (TensorProduct.map LinearMap.id v (e W (KaehlerDifferential.D k _ f)))) := by
  refine AbelianDeformInvariantDifferentialsSupportAffine.kaehlerDifferential_affine_equiv_invariant_of_bijective
    X G ?_
  intro e he W
  let _ := X.hom.sectionsAlgebra W.1
  have hb := kaehlerLift_bijective_of_isTranslationDerivative X G W
    ((e W).compDer (KaehlerDifferential.D k _)) (fun v => he v W)
  have heq : ((e W).compDer (KaehlerDifferential.D k _)).liftKaehlerDifferential = e W :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.liftKaehlerDifferential_comp _)
  rwa [heq] at hb

set_option maxHeartbeats 400000 in
theorem translation_trivializes_derivationPresheaf_exp_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (G : RelativeGroupLaw k X.hom) :
    ∃ θ : derivationPresheaf X.hom k ≅
        structureSections X ⋙ MonoidalCategory.tensorRight (ModuleCat.of k (Lie X G)),
      ∀ (v : Lie X G) (W : X.left.affineOpens) (f : Γ(X.left, W.1)),
        ∃ δ : Γ(X.left, W.1) → Γ(X.left, W.1), IsTranslationDerivative X G v W.1 δ ∧
          ∀ g : Γ(X.left, W.1),
            letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
            TensorProduct.rid k Γ(X.left, W.1)
              (((θ.inv.app (Opposite.op W.1)).hom
                ((f ⊗ₜ[k] v : Γ(X.left, W.1) ⊗[k] Lie X G))).1 ⟨W.1, le_rfl, W.2⟩ g) =
              f * δ g := by
  let _ := identityStalkAlgebra X G
  obtain ⟨e, he₁, he₂⟩ := kaehlerDifferential_affine_equiv_invariant_aux X G
  have : FiniteDimensional k (IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))) :=
    finiteDimensional_cotangentSpace_of_section X (G.one (𝟙 _)).val (G.one (𝟙 _)).2
  choose Φ hΦ using fun W : X.left.affineOpens =>
    letI := X.hom.sectionsAlgebra W.1
    exists_derivation_tensor_dual_equiv (e W)
  obtain ⟨θ, hθ⟩ := exists_derivationPresheaf_iso_of_affine X (Lie X G) Φ
    (fun W W' h f l g =>
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'.1
      restrictIdealCoefficient_translationFormula X _ h (e W).toLinearMap (e W').toLinearMap
        (he₁ W W' h) f l (Φ W (f ⊗ₜ[k] l))
        (Φ W' (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f ⊗ₜ[k] l))
        (hΦ W f l) (hΦ W' _ l) g)
  refine ⟨θ, fun v W f => ⟨_, he₂ v W, fun g => ?_⟩⟩
  rw [hθ W]
  exact hΦ W f v g

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials
