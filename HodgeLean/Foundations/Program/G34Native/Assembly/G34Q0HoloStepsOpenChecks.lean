module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0HoloSteps
public import HodgeLean.Foundations.Library.Analytic.Analytification
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceRemmertProper

/-! # Applications of the holomorphy steps of the G34 ordinary classifier (L3.3')

`transfer_of_pointMap` composes H2 with `f4_map_isHom` into the statement of L3.3'(ii), for any two
ordinary models. `continuous_chosenModel_paperClassifyingMap` applies H1. Imports open code; it does
not merge before the steps are filled.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Papers HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.G34Q0HoloStepsOpenChecks

open G34PaperHmwc G34PaperModuli G34PaperModuliA2W G34Q0HoloSteps

local notation "B" => wtr_Domain 4

/-- H2 with the holomorphy of morphisms gives the statement of L3.3'(ii): holomorphy of the
paper classifying map transfers between two ordinary models.
Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 148–150 (checked against source); Serre, GAGA
(1956), §2 (`f4_map_isHom`). -/
theorem transfer_of_pointMap {n : ℕ} (M M' : OrdinaryModel n) (D : MarkedFibres n)
    [LocallyOfFiniteType (Over.mk M.πM).hom] [QuasiCompact (Over.mk M.πM).hom]
    [IsSeparated (Over.mk M.πM).hom]
    [LocallyOfFiniteType (Over.mk M'.πM).hom] [QuasiCompact (Over.mk M'.πM).hom]
    [IsSeparated (Over.mk M'.πM).hom]
    (h : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk M.πM))
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType)) :
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk M'.πM))
      (G34PDBridge.paperClassifyingMap M'.pt D.obj D.thetaType) := by
  obtain ⟨f, hf⟩ := exists_pointMap_paperClassifyingMap_eq M.fine M'.fine D.obj D.thetaType
  rw [hf]
  exact anrem_isHom_comp _ _ _ h (f4_map_isHom f)

/-- H1 at the chosen model gives continuity of the paper classifying map.
Source: G34 v1.5, §6 proof of Theorem `thm:transfer`, TeX 369 (checked against source). -/
theorem continuous_chosenModel_paperClassifyingMap {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n)
    (hchart : ∀ b : B, Nonempty (CTrimClassifyingChart D b)) :
    Continuous (G34PDBridge.paperClassifyingMap (g34ChosenOrdinaryModel n hn).pt D.obj
      D.thetaType) :=
  (chosenModel_paperClassifyingMap_affineEvaluations hn D hchart).1

#print axioms transfer_of_pointMap
#print axioms continuous_chosenModel_paperClassifyingMap

end HodgeLean.Foundations.Program.G34Native.G34Q0HoloStepsOpenChecks
