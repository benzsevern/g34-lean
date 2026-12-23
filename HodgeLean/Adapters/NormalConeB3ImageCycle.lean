module

public import HodgeLean.Adapters.NormalConeB3ConeChart
public import HodgeLean.Adapters.NormalConeB2Cycle

@[expose] public section

/-! # Diagonal cone coefficient: coefficients of image cycles

The fundamental cycle of the image of a closed immersion `g : Z ⟶ N` has, at the image of a generic
point `ζ` of a component of `Z`, the length of the local ring of `Z` at `ζ`, and it vanishes off the
image of `g`. In a cone chart the local ring of the zero fibre at a point is the localization of
the normal cone ring at the corresponding prime.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

section image
variable {Z N : Scheme.{u}} (g : Z ⟶ N) [IsClosedImmersion g] (hN : IsNoetherian N)

/-- The image cycle at the image of a generic point is the length of the local ring there.
Source: Fulton, *Intersection Theory*, second edition, §1.5; theorems `a3b2_idealCycle_apply` and
`a3b2_homeomorph_mem_genericPoints`. -/
theorem a3b3_imageCycle_apply (ζ : Z)
    (hζ : closure ({ζ} : Set Z) ∈ irreducibleComponents Z) :
    a3b3_imageCycle g hN (g ζ) = ((Module.length (Z.presheaf.stalk ζ)
      (Z.presheaf.stalk ζ)).toNat : ℚ) := by
  set J := g.ker
  set w := g.toImage ζ
  have hgw : J.subschemeι w = g ζ := by
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
  have hw : w ∈ genericPoints J.subscheme :=
    (a3b2_homeomorph_mem_genericPoints (Scheme.homeoOfIso (asIso g.toImage)) ζ).2 hζ
  unfold a3b3_imageCycle
  rw [← hgw, a3b2_idealCycle_apply J _ _ ⟨w, hw⟩]
  congr 1
  apply Nat.cast_injective (R := ℕ∞)
  rw [a3b2_genericLength, ENat.natCast_lift]
  have hl : Module.length (J.subscheme.presheaf.stalk w) (J.subscheme.presheaf.stalk w) =
      Module.length (Z.presheaf.stalk ζ) (Z.presheaf.stalk ζ) :=
    a3b2_length_eq_of_ringEquiv (asIso (g.toImage.stalkMap ζ)).commRingCatIsoToRingEquiv
  rw [hl, ENat.natCast_toNat]
  rw [← hl]
  exact a3b2_length_ne_top_of_isLocallyNoetherian J w hw

/-- The image cycle vanishes off the image.
Source: theorem `a3b2_idealCycle_apply_eq_zero`. -/
theorem a3b3_imageCycle_eq_zero (y : N) (hy : y ∉ Set.range g) :
    a3b3_imageCycle g hN y = 0 := by
  refine a3b2_idealCycle_apply_eq_zero _ _ _ y fun y' _ h => hy ⟨inv g.toImage y', ?_⟩
  have e : inv g.toImage ≫ g = g.ker.subschemeι := by
    rw [← cancel_epi g.toImage, IsIso.hom_inv_id_assoc, Scheme.Hom.toImage_imageι]
  rw [← h, ← Scheme.Hom.comp_apply, e]

end image

section stalk

/-- The local ring of `Spec R` at a point has the length of the localization at the prime. -/
theorem a3b3_length_stalk_spec (R : CommRingCat.{u}) (x : PrimeSpectrum R) :
    Module.length ((Spec R).presheaf.stalk x) ((Spec R).presheaf.stalk x) =
      Module.length (Localization.AtPrime x.asIdeal) (Localization.AtPrime x.asIdeal) :=
  a3b2_length_eq_of_ringEquiv (StructureSheaf.stalkIso R x).toRingEquiv.symm

/-- The local ring of a scheme at a point of an open isomorphic to `Spec R` has the length of the
localization of `R` at the corresponding prime. -/
theorem a3b3_length_stalk_of_iso {X : Scheme.{u}} (U : X.Opens) {R : CommRingCat.{u}}
    (c : U.toScheme ≅ Spec R) (y : U.toScheme) :
    Module.length (X.presheaf.stalk y.1) (X.presheaf.stalk y.1) =
      Module.length (Localization.AtPrime (show PrimeSpectrum R from c.hom y).asIdeal)
        (Localization.AtPrime (show PrimeSpectrum R from c.hom y).asIdeal) := by
  rw [← a3b3_length_stalk_spec R (c.hom y)]
  have : IsOpenImmersion c.hom := IsOpenImmersion.of_isIso c.hom
  have : IsIso (c.hom.stalkMap y) := inferInstance
  exact (a3b2_length_eq_of_ringEquiv (U.stalkIso y).commRingCatIsoToRingEquiv).symm.trans
    (a3b2_length_eq_of_ringEquiv (asIso (c.hom.stalkMap y)).commRingCatIsoToRingEquiv).symm

end stalk

end HodgeLean.Adapters
