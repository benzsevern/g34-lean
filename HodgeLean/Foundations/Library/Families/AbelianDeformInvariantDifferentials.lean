module

public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsProofs

/-!
# Invariant differentials and translation coordinates

Two statements for a scheme locally of finite type over a field with a group
law, both phrased with the first-order translation derivative
`IsTranslationDerivative`.

The first is the implication from a group law to a trivialization of Kähler
differentials on affine opens: on every affine open `W`, `Ω[Γ(W)⁄k]` is
`Γ(W) ⊗ ω`, with `ω` the cotangent space at the identity. The family is
compatible with restriction, and contracting the image of `d f` with a
tangent vector `v` gives the derivative of right translation by `v`. It uses
the Kähler-differential sections API of the Hironaka port (`sectionsAlgebra`
on affine opens).

The second is the translation-coordinate form of the derivation presheaf: an isomorphism `θ` from
derivations to structure sections tensored with the Lie space, under which `f ⊗ v` on an affine open
corresponds to `f` times the translation derivative in the direction `v`. It implies the
`translation_trivializes_derivationPresheaf`.

Not claimed: the Atiyah-class form of the line obstruction, and any
statement about cohomology.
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
/-- For a group law on a scheme locally of finite type over a field `k`, the
Kähler differentials of the sections over each affine open `W` are
`Γ(W) ⊗[k] ω`, with `ω` the cotangent space at the identity. The family is
compatible with restriction, and contracting the image of `d f` with a
tangent vector `v` gives the first-order derivative of right translation by
`v`.
Source: Edixhoven–van der Geer–Moonen, *Abelian Varieties* (2011), Ch. III, Prop. 3.15
(invariant differentials, as cited for `translation_trivializes_derivationPresheaf`;
no local copy, not re-checked);
Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Lemma 4.5 and
Prop. 3.6 (liftings differ by derivations, and derivations are maps out of
the differentials; checked against source). -/
theorem kaehlerDifferential_affine_equiv_invariant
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
            (TensorProduct.map LinearMap.id v (e W (KaehlerDifferential.D k _ f)))) :=
  kaehlerDifferential_affine_equiv_invariant_aux X G

set_option maxHeartbeats 400000 in
/-- For a group law on a scheme locally of finite type over a field `k`, there
is an isomorphism `θ` from the derivation presheaf to the structure sections
tensored with the Lie space such that, on each affine open `W`, `θ⁻¹ (f ⊗ v)`
is `f` times the first-order derivative of right translation by `v`.
Source: Edixhoven–van der Geer–Moonen, *Abelian Varieties* (2011), Ch. III, Prop. 3.15
(invariant differentials, as cited for `translation_trivializes_derivationPresheaf`;
no local copy, not re-checked);
Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Prop. 3.6
(derivations are maps out of the differentials, checked against source). -/
theorem translation_trivializes_derivationPresheaf_exp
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
              f * δ g :=
  translation_trivializes_derivationPresheaf_exp_aux X G

#print axioms kaehlerDifferential_affine_equiv_invariant
#print axioms translation_trivializes_derivationPresheaf_exp

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials
