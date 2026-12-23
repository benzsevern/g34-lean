module

public import HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechStepsProofs

/-!
# Closed-fibre comparison of ideal Čech cohomology

Piece 17a of unit 17 of the SM.b split. For a flat scheme over `R'` and a small
square-zero ideal `I = ker π` (so `I · ker (ρ ∘ π) = 0`), the Čech complex of the
ideal of the reduction on a cover with affine tuple intersections has, in every
degree, the cohomology of the structure-sheaf Čech complex of the closed fibre on the
preimage cover, tensored over the residue field with `I`. The comparison is
specified on representatives: a cycle whose components are `y_s · a`, with `y_s` a
lift of the closed-fibre cycle's component on the same intersection, maps to the
class of that cycle tensored with `a`; and every closed-fibre cycle and every `a` have
such lifts and such an ideal cycle.

Consumer: `exists_rosatiCechCoordinates_markedTwist` (piece 17b), which builds the
`line` coordinate of `RosatiCechCoordinates` for `exists_compatible_twist_coordinates`
(`AbelianDeformTwistHandoff.lean`) from the degree-two case.

Not claimed: naturality under pullback of thickenings as a separate statement (it
follows from the formula on representatives together with the lift clause), any
comparison with sheaf cohomology,
or any statement about the product cover. Implication from flatness and smallness of
the extension to the coefficient comparison.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechSteps

open AbelianDeformCohomology (structureCech structureSections)
open AbelianDeformLine (idealCech idealPresheaf)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

/-- For a flat thickening along a small ideal `I = ker π`, the ideal Čech cohomology of
the reduction is, in every degree `n`, the structure-sheaf Čech cohomology of the closed
fibre on the preimage cover tensored over `k` with `I`. A cycle whose component on each
tuple is a lift `y_s` of the closed-fibre component times `a ∈ I` goes to the class of
the closed-fibre cycle tensored with `a`, and every closed-fibre cycle `z` and every `a`
have lifts `y` and an ideal cycle `w` with these components, so every generator
`[z] ⊗ a` has such a representative. Consumer: `exists_rosatiCechCoordinates_markedTwist`
(piece 17b), in degree two with `i := L.reduction`, `K := B.cover`, `X₀ := P.fibre`,
`K₀ := P.cover`, `e := P.index`.
Source: G34 v1.5 §2.1 `subsec:moduli` (TeX l.149, moduli setting) and Theorem
`thm:transfer` (TeX l.364–371), both checked against source; the paper does not spell out
this coefficient comparison. For a flat module `M`, `I ⊗ M → M` is injective
(Mathlib v4.36.0, `Module.Flat.lTensor_preserves_injective_linearMap`). -/
theorem idealCech_homology_equiv_closedFibre_tensor
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R')) [Flat g]
    (i : X ⟶ Y) (hi : IsPullback i f g σ[(π : R' →+* R)])
    (X₀ : Over (Spec (CommRingCat.of k))) (φ : X₀.left ⟶ X)
    (hφ : IsPullback φ X₀.hom f σ[(ρ : R →+* k)])
    (K : Y.OrderedAffineCover)
    (hAff : ∀ {m : ℕ} (s : Fin (m + 1) → K.ι), IsAffineOpen (inter K.U s))
    (K₀ : X₀.left.OrderedAffineCover) (e : K₀.ι ≃ K.ι)
    (hpre : ∀ a, K₀.U a = (φ ≫ i) ⁻¹ᵁ K.U (e a)) (n : ℕ) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∃ Θ : (idealCech i K).homology n ≃ₗ[ℤ]
        (structureCech X₀ K₀).homology n ⊗[k] RingHom.ker (π : R' →+* R),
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
            ((structureCech X₀ K₀).homologyπ n).hom z ⊗ₜ[k] a) ∧
      (∀ (z : (structureCech X₀ K₀).cycles n) (a : RingHom.ker (π : R' →+* R)),
        ∃ (y : ∀ s : Fin (n + 1) → K₀.ι, Γ(Y, inter K.U (e ∘ s)))
          (w : (idealCech i K).cycles n),
          (∀ s, ((φ ≫ i).appLE (inter K.U (e ∘ s)) (inter K₀.U s) (by
              rw [funext hpre,
                AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter]
              exact le_rfl)).hom (y s) =
            (cechπ K₀.U (structureSections X₀) n s).hom
              (((structureCech X₀ K₀).iCycles n).hom z)) ∧
          (∀ s, ((cechπ K.U (idealPresheaf i) n (e ∘ s)).hom
              (((idealCech i K).iCycles n).hom w)).val =
            letI := sectionAlg g (inter K.U (e ∘ s))
            y s * algebraMap R' Γ(Y, inter K.U (e ∘ s)) (a : R'))) :=
  idealCech_homology_equiv_closedFibre_tensor_aux π ρ hsmall f g i hi X₀ φ hφ K hAff K₀ e hpre n

#print axioms idealCech_homology_equiv_closedFibre_tensor

end HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechSteps
