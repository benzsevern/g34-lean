module

public import HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechNaturalityStepsProofs

/-!
# Naturality of the closed-fibre comparison of ideal Čech cohomology

Piece 17a of unit 17 of the SM.b split gives, for a flat thickening along a small ideal
`I = ker π`, a comparison `H^n(idealCech i K) ≃ H^n(closed fibre, K₀) ⊗[k] I` pinned down by
its value on representatives. This module states that the comparison is functorial: an
ideal Čech pullback `F` along `h : Y' ⟶ Y` over `R'`, covered on the closed fibres by a
structure-sheaf Čech pullback `F₀` along `h₀` with matching charts, carries the comparison
of the source to the comparison of the target, `Θ' ∘ F^* = (F₀^* ⊗ id) ∘ Θ`. It is stated
for any two comparisons with the representative property, so it applies to the ones
obtained from `idealCech_homology_equiv_closedFibre_tensor`.

Consumer: `rosatiCechCoordinates_markedTwist_idealFields_step` (private step of
`exists_rosatiCechCoordinates_markedTwist`, piece 17b), for the five ideal pullbacks
`D₉.addition`, `D₉.firstProjection`, `D₉.secondProjection`, `Pj` and `Pconj`.

Not claimed: independence of the chart choice (the charts are matched by hypothesis), any
statement about sheaf cohomology, and naturality in the coefficient ideal.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechSteps

open AbelianDeformCohomology (structureCech structureSections CechPullback)
open AbelianDeformLine (idealCech idealPresheaf IdealCechPullback)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

/-- Functoriality of the closed-fibre comparison of piece 17a: for an ideal Čech pullback
`F` along `h : Y' ⟶ Y` with `h ≫ g = g'`, and a structure-sheaf Čech pullback `F₀` of the
closed fibres along `h₀` with `h₀ ≫ φ ≫ i = φ' ≫ i' ≫ h` and charts matched through `e`,
`e'`, any two comparisons `Θ`, `Θ'` with the representative property of
`idealCech_homology_equiv_closedFibre_tensor` satisfy `Θ' (F^* x) = (F₀^* ⊗ id) (Θ x)`.
Consumer: `rosatiCechCoordinates_markedTwist_idealFields_step`
(`AbelianDeformRosatiCoordinatesStepsProofs.lean`, piece 17b), whose three commuting
identities apply it to `D₉.addition`, `D₉.firstProjection`, `D₉.secondProjection`, `Pj`
and `Pconj` with the closed-fibre pullbacks along `μ`, the two projections, `𝟙 × generator`
and `([b] − generator) × 𝟙`.
Source: G34 v1.5 Theorem `thm:transfer` (TeX l.364–371, checked against source), whose
proof transports the line obstruction along pullbacks of the family; the paper does not
spell out this coefficient naturality. -/
theorem idealCech_homology_equiv_closedFibre_tensor_naturality
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R')) [Flat g]
    (i : X ⟶ Y) (hi : IsPullback i f g σ[(π : R' →+* R)])
    (X₀ : Over (Spec (CommRingCat.of k))) (φ : X₀.left ⟶ X)
    (hφ : IsPullback φ X₀.hom f σ[(ρ : R →+* k)])
    (K : Y.OrderedAffineCover)
    (hAff : ∀ {m : ℕ} (s : Fin (m + 1) → K.ι), IsAffineOpen (inter K.U s))
    (K₀ : X₀.left.OrderedAffineCover) (e : K₀.ι ≃ K.ι)
    (hpre : ∀ a, K₀.U a = (φ ≫ i) ⁻¹ᵁ K.U (e a))
    (g' : Y' ⟶ Spec (CommRingCat.of R')) (i' : X' ⟶ Y')
    (X₀' : Over (Spec (CommRingCat.of k))) (φ' : X₀'.left ⟶ X')
    (K' : Y'.OrderedAffineCover) (K₀' : X₀'.left.OrderedAffineCover) (e' : K₀'.ι ≃ K'.ι)
    (hpre' : ∀ a, K₀'.U a = (φ' ≫ i') ⁻¹ᵁ K'.U (e' a))
    {h : Y' ⟶ Y} (hg : h ≫ g = g') (F : IdealCechPullback i i' h K K')
    {h₀ : X₀' ⟶ X₀} (hh₀ : h₀.left ≫ φ ≫ i = φ' ≫ i' ≫ h)
    (F₀ : CechPullback h₀ K₀ K₀') (hchart : ∀ a, e (F₀.chart a) = F.chart (e' a))
    (n : ℕ) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∀ (Θ : (idealCech i K).homology n ≃ₗ[ℤ]
        (structureCech X₀ K₀).homology n ⊗[k] RingHom.ker (π : R' →+* R))
      (Θ' : (idealCech i' K').homology n ≃ₗ[ℤ]
        (structureCech X₀' K₀').homology n ⊗[k] RingHom.ker (π : R' →+* R)),
      (∀ (z : (structureCech X₀ K₀).cycles n) (w : (idealCech i K).cycles n)
          (a : RingHom.ker (π : R' →+* R))
          (y : ∀ s : Fin (n + 1) → K₀.ι, Γ(Y, inter K.U (e ∘ s))),
          (∀ s, ((φ ≫ i).appLE (inter K.U (e ∘ s)) (inter K₀.U s) (by
              rw [funext hpre,
                AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter]
              exact le_rfl)).hom (y s) =
            (cechπ K₀.U (structureSections X₀) n s).hom
              (((structureCech X₀ K₀).iCycles n).hom z)) →
          (∀ s, ((cechπ K.U (idealPresheaf i) n (e ∘ s)).hom
              (((idealCech i K).iCycles n).hom w)).val =
            letI := sectionAlg g (inter K.U (e ∘ s))
            y s * algebraMap R' Γ(Y, inter K.U (e ∘ s)) (a : R')) →
          Θ (((idealCech i K).homologyπ n).hom w) =
            ((structureCech X₀ K₀).homologyπ n).hom z ⊗ₜ[k] a) →
      (∀ (z : (structureCech X₀' K₀').cycles n) (w : (idealCech i' K').cycles n)
          (a : RingHom.ker (π : R' →+* R))
          (y : ∀ s : Fin (n + 1) → K₀'.ι, Γ(Y', inter K'.U (e' ∘ s))),
          (∀ s, ((φ' ≫ i').appLE (inter K'.U (e' ∘ s)) (inter K₀'.U s) (by
              rw [funext hpre',
                AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter]
              exact le_rfl)).hom (y s) =
            (cechπ K₀'.U (structureSections X₀') n s).hom
              (((structureCech X₀' K₀').iCycles n).hom z)) →
          (∀ s, ((cechπ K'.U (idealPresheaf i') n (e' ∘ s)).hom
              (((idealCech i' K').iCycles n).hom w)).val =
            letI := sectionAlg g' (inter K'.U (e' ∘ s))
            y s * algebraMap R' Γ(Y', inter K'.U (e' ∘ s)) (a : R')) →
          Θ' (((idealCech i' K').homologyπ n).hom w) =
            ((structureCech X₀' K₀').homologyπ n).hom z ⊗ₜ[k] a) →
      ∀ x, Θ' (F.onH n x) = TensorProduct.map (F₀.onH n) LinearMap.id (Θ x) :=
  idealCech_homology_equiv_closedFibre_tensor_naturality_aux π ρ hsmall f g i hi X₀ φ hφ K hAff
    K₀ e hpre g' i' X₀' φ' K' K₀' e' hpre' hg F hh₀ F₀ hchart n

#print axioms idealCech_homology_equiv_closedFibre_tensor_naturality

end HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechSteps
