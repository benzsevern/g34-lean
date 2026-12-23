module

public import HodgeLean.Foundations.Library.ChernWhitney.Sections
public import HodgeLean.Foundations.Library.ChernWhitney.SupportRestriction

@[expose] public section

/-! # Euler vanishing for a nowhere-zero section

This applies to the selected, chart-normalized Thom class of the actual bundle.
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular Bundle
open HodgeLean.Foundations.BundleThom HodgeLean.Foundations.BundleResolution
namespace HodgeLean.Foundations.Library.ChernWhitney

variable {B : Type} [TopologicalSpace B] {k : ℕ} (E : I1ComplexBundle B k)

/-- Restriction along the zero section kills every supported class when a
nowhere-zero continuous section exists.
Source: Milnor–Stasheff, Characteristic Classes, §9. -/
theorem zeroPullback_eq_zero_of_section
    (s : C(B, TotalSpace (Fin k → ℂ) E.fibre))
    (hs : ∀ b, (s b).proj = b) (hne : ∀ b, (s b).2 ≠ 0)
    (u : i1_supportedClass k E.fibre) :
    i1_zeroPullback k E.fibre u = 0 := by
  change cohomologyMap ℚ (2 * k) (TopCat.ofHom (i1_zeroSection k E.fibre))
    (forgetSupport ℚ (i1_totalSpace k E.fibre) (i1_zeroSupport k E.fibre) (2 * k) u) = 0
  rw [section_cohomology_pullback E s hs]
  exact forgetSupport_pullback_zero (i1_zeroSupport k E.fibre) (TopCat.ofHom s) hne _ u

/-- The actual rational Euler class vanishes in the presence of a nowhere-zero
continuous section.
Source: Milnor–Stasheff, Characteristic Classes, §9. -/
theorem bundleEuler_eq_zero_of_section [CompactSpace B] [T2Space B]
    (s : C(B, TotalSpace (Fin k → ℂ) E.fibre))
    (hs : ∀ b, (s b).proj = b) (hne : ∀ b, (s b).2 ≠ 0) :
    i1_bundleEuler k E.fibre = 0 :=
  zeroPullback_eq_zero_of_section E s hs hne (i1_bundleThom k E.fibre)

end HodgeLean.Foundations.Library.ChernWhitney
