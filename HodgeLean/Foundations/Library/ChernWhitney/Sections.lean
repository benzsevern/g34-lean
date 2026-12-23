module

public import HodgeLean.Foundations.Library.ChernWhitney.ZeroSection
public import HodgeLean.Foundations.Library.BundleResolution.ChernTotalSpaceHomotopyHelpers
public import Other.AlgebraicTopology.Singular.SupportNaturality

@[expose] public section

/-! # Sections and the Euler operation

A section is homotopic to the zero section by fibrewise scalar multiplication.
The supported class restricts to zero on the complement of its support.
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular Bundle
open HodgeLean.Foundations.BundleThom HodgeLean.Foundations.BundleResolution
namespace HodgeLean.Foundations.Library.ChernWhitney

variable {B : Type} [TopologicalSpace B] {k : ℕ} (E : I1ComplexBundle B k)

/-- Scalar interpolation from the zero section to any continuous section.
Source: Milnor–Stasheff, Characteristic Classes, §9, Euler class. -/
def sectionHomotopy (s : C(B, TotalSpace (Fin k → ℂ) E.fibre))
    (hs : ∀ b, (s b).proj = b) :
    ContinuousMap.Homotopy (i1_zeroSection k E.fibre) s where
  toFun p := ⟨(s p.2).proj, ((p.1 : ℝ) : ℂ) • (s p.2).2⟩
  continuous_toFun := (i1_totalSpace_smul_continuous E).comp
    ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk
        (s.continuous.comp continuous_snd))
  map_zero_left b := by
    change (⟨(s b).proj, (0 : ℂ) • (s b).2⟩ : TotalSpace (Fin k → ℂ) E.fibre) = ⟨b, 0⟩
    rw [zero_smul]
    exact congrArg (fun b => (⟨b, 0⟩ : TotalSpace (Fin k → ℂ) E.fibre)) (hs b)
  map_one_left b := by
    change (⟨(s b).proj, (1 : ℂ) • (s b).2⟩ : TotalSpace (Fin k → ℂ) E.fibre) = s b
    rw [one_smul]

/-- Every continuous section has the zero section's pullback on singular cohomology.
Source: Milnor–Stasheff, Characteristic Classes, §9, Euler class. -/
theorem section_cohomology_pullback
    (s : C(B, TotalSpace (Fin k → ℂ) E.fibre)) (hs : ∀ b, (s b).proj = b)
    (n : ℕ) (u : Cohomology ℚ (i1_totalSpace k E.fibre) n) :
    cohomologyMap ℚ n (TopCat.ofHom (i1_zeroSection k E.fibre)) u =
      cohomologyMap ℚ n (TopCat.ofHom s) u :=
  LinearMap.congr_fun (cohomologyMap_eq_of_homotopy ℚ n (sectionHomotopy E s hs)) u

end HodgeLean.Foundations.Library.ChernWhitney
