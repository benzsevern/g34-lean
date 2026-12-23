module

public import HodgeLean.Foundations.Program.G34Native.PrintedFactorRank
public import HodgeLean.Foundations.Program.G34Native.AttachedQuadraticCharacters

@[expose] public section

/-! # The quadratic dimension of the actual primitive factor -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers
open HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native
variable (D : GaloisCurveCover PrintedReflectionGroup 20)
  (hD : g34h_Nielsen (fun i => printedMatrix (D.root i)))
local instance factorQuadraticDimensionPeriodsFinite : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
local instance factorQuadraticDimensionPeriodsFree : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
include hD

/-- The first rational cohomology of the actual primitive factor has dimension sixteen.
Source: G34 v1.5, Lemma 9.1; Birkenhake–Lange, §§1.2, 12.1;
`printedCurveFactor_lattice_rank`. -/
theorem printedCurveFactor_H1_finrank :
    Module.finrank ℚ (HQ ((printedCurveFactor D).fiber D).X 1) = 16 := by
  let L := (printedCurveFactor D).lattice D
  let b := Module.finBasis ℤ L
  let e : (Fin (Module.finrank ℤ L) → ℚ) ≃ₗ[ℚ] (L →+ ℚ) :=
    (b.constr ℚ).trans (addMonoidHomLequivInt ℚ).symm
  rw [((printedCurveFactor D).h1 D).finrank_eq, ← e.finrank_eq,
    Module.finrank_fin_fun]
  exact printedCurveFactor_lattice_rank D hD

/-- The original J makes the same retained factor eight-dimensional over ℚ(√-3).
Source: G34 v1.5, Lemmas 3.3 and 9.1; `finrank_withJ`. -/
theorem printedCurveFactor_quadratic_finrank :
    Module.finrank (QuadraticAlgebra ℚ (-3) 0)
      (WithJ (HQ ((printedCurveFactor D).fiber D).X 1)
        ⟨((printedCurveFactor D).fiber D).W.J, ((printedCurveFactor D).fiber D).W.J_sq⟩) = 8 := by
  let hT := torusCohomology_cupProductOf ((printedCurveFactor D).fiber D).X
  letI := hT.finite
  have hh := finrank_withJ
    (V := HQ ((printedCurveFactor D).fiber D).X 1)
    ⟨((printedCurveFactor D).fiber D).W.J, ((printedCurveFactor D).fiber D).W.J_sq⟩
  rw [printedCurveFactor_H1_finrank D hD] at hh
  omega

#print axioms printedCurveFactor_H1_finrank
#print axioms printedCurveFactor_quadratic_finrank
end HodgeLean.Foundations.Program.G34Native
