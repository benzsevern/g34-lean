module

public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback

@[expose] public section

open AlgebraicGeometry

namespace HodgeLean.Foundations.Program.G34Native.G34HModForgetFrameCarrier

/-- **The theta-type predicate is stable under base change**, in the form of the binder `hQ` of
`PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme.thetaTypeLocally_of_isPullback` (P3 layer 2; checked against source). -/
theorem thetaTypeLocally_stable {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] :
    ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → PolarisedAbelianScheme.ThetaTypeLocally δ S u →
        PolarisedAbelianScheme.ThetaTypeLocally δ S' u' :=
  fun _ _ _ _ φ u u' h hu ↦ PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ φ u u' h hu

/-- **A level `n ≥ 3` is a unit of `ℂ`**, the binder `hn'` of
`PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily` at `𝒪 := ℂ`.
Source: Mathlib `isUnit_iff_ne_zero`, `Nat.cast_ne_zero` (characteristic zero). -/
theorem isUnit_natCast_of_three_le {n : ℕ} (hn : 3 ≤ n) : IsUnit ((n : ℕ) : ℂ) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))

#print axioms thetaTypeLocally_stable
#print axioms isUnit_natCast_of_three_le

end HodgeLean.Foundations.Program.G34Native.G34HModForgetFrameCarrier
