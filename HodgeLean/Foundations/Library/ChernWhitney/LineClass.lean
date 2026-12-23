module

public import HodgeLean.Foundations.Library.ChernWhitney.PullbackNaturality
public import HodgeLean.Foundations.Library.ChernWhitney.EulerVanishing

@[expose] public section

/-! # First Chern class of a complex line bundle

The class is the Euler operation for the complex orientation. It is defined
from the selected Thom class, without a supplied cohomology class.
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular Bundle
open HodgeLean.Foundations.BundleThom HodgeLean.Foundations.BundleResolution
namespace HodgeLean.Foundations.Library.ChernWhitney

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]

/-- First Chern class of an actual complex line bundle, with rational coefficients.
Source: Milnor–Stasheff, Characteristic Classes, §14, Theorem 14.10. -/
def lineFirstChern (L : I1ComplexBundle B 1) : Cohomology ℚ (TopCat.of B) 2 :=
  i1_bundleEuler 1 L.fibre

/-- The first Chern class commutes with pullback of actual complex line bundles.
Source: Milnor–Stasheff, Characteristic Classes, §14, naturality. -/
theorem lineFirstChern_pullback {C : Type} [TopologicalSpace C] [CompactSpace C] [T2Space C]
    (L : I1ComplexBundle C 1) (g : C(B, C)) :
    lineFirstChern (pullbackBundle L g) =
      cohomologyMap ℚ 2 (TopCat.ofHom g) (lineFirstChern L) :=
  bundleEuler_pullback L g

/-- A nowhere-zero continuous section makes the line's first Chern class zero.
Source: Milnor–Stasheff, Characteristic Classes, §14, Theorem 14.10 and §9. -/
theorem lineFirstChern_eq_zero_of_section (L : I1ComplexBundle B 1)
    (s : C(B, TotalSpace (Fin 1 → ℂ) L.fibre))
    (hs : ∀ b, (s b).proj = b) (hne : ∀ b, (s b).2 ≠ 0) :
    lineFirstChern L = 0 :=
  bundleEuler_eq_zero_of_section L s hs hne

end HodgeLean.Foundations.Library.ChernWhitney
