module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationAmpleInjectiveProofs

/-! # Ample injectivity over an algebraically closed field

Two one-step suppliers of `ample_translation_tangent_injective`. A point that stabilizes a line up
to a local isomorphism over the base stabilizes every tensor power of that line. A line whose global
sections give a closed immersion into projective space, on an abelian variety over an algebraically
closed field, has nonzero Čech Euler characteristic on every ordered affine cover; this is the
hypothesis of the ported finite stabilizer theorem.

Not claimed here: finiteness or étaleness of the stabilizer, the tangent
comparison, or any statement in positive relative dimension beyond the Euler
characteristic.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

/-- Translations stabilizing a line stabilize its tensor powers. Source: Mumford, Abelian Varieties,
2nd ed. (1974), §6, the group `K(L)` of points whose translation fixes the class of `L` (citation
not checked against the text); Edixhoven–van der Geer–Moonen, Abelian Varieties (book draft), Ch. 2,
Lemma (2.17)(i); FLT 6e837e75, `Scheme.Modules.pullbackTensorPowIso` (pullback commutes with tensor
powers). -/
theorem isInStabilizer_tensorPow_of_isInStabilizer
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (L : A.Modules) (hInv : Scheme.Modules.IsInvertible L) (n : ℕ)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f)
    (hx : G.IsInStabilizer L t x) :
    G.IsInStabilizer (L.tensorPow n) t x :=
  isInStabilizer_tensorPow_of_isInStabilizer_aux G L hInv n t x hx

/-- A very ample invertible sheaf on an abelian variety over an algebraically
closed field has nonzero Euler characteristic.
Source: Mumford, Abelian Varieties, 2nd ed. (1974), §16, the vanishing theorem (citation not checked
against the text, as cited at `WeilModuliU2RRSteps.lean`); FLT 6e837e75,
`Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed` and
`Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections`. -/
theorem eulerChar_ne_zero_of_closedImmersionBySections
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (G : RelativeGroupLaw k f) (hc : G.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (hCI : Scheme.Modules.ClosedImmersionBySections M f) (𝒦 : A.OrderedAffineCover) :
    (OModulePresheaf.ofModules f M).eulerChar 𝒦 ≠ 0 :=
  eulerChar_ne_zero_of_closedImmersionBySections_aux k f G hc hA M hM hCI 𝒦

#print axioms isInStabilizer_tensorPow_of_isInStabilizer
#print axioms eulerChar_ne_zero_of_closedImmersionBySections

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
