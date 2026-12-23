module

public import HodgeLean.Foundations.Program.G34Native.PrintedCellularFactorMap

@[expose] public section

/-! # Rational components of the original root-coordinate factor map -/
set_option maxHeartbeats 200000
noncomputable section
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native
variable {r : ℕ} (D : GaloisCurveCover PrintedReflectionGroup r)
  (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
  (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
  (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
  (hd : ∀ (h : PrintedReflectionGroup) ε,
    (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
      (F.edge ε) = F.edge (hg2_actEdge h ε))

/-- The imaginary root coordinate evaluates the original rational factor class.
Source: G34 v1.5, Proposition 7.1; the coefficient-one quadratic character marking. -/
theorem printedCellularFactorMap_rational_character
    (c : hg_eqH1 printedParabolicRepresentation D.root) (z : hg2_H1 ℤ D.root) :
    (printedCurveFactor D).toCellularCharacters D F hv he ht
      (WithJ.equiv ⟨((printedCurveFactor D).fiber D).W.J,
        ((printedCurveFactor D).fiber D).W.J_sq⟩
        (printedCellularFactorMap D F hv he ht hd c)) z =
      (printedRootCharacter D.root c z).im := by
  exact congrArg (fun χ : hg2_H1 ℤ D.root →+ ParabolicK => (χ z).im)
    (printedCellularFactorMap_character D F hv he ht hd c)

/-- The real root coordinate evaluates the same class after the original J action.
Source: G34 v1.5, Lemma 3.3 and Proposition 7.1; quadratic character coordinates. -/
theorem printedCellularFactorMap_translated_character
    (c : hg_eqH1 printedParabolicRepresentation D.root) (z : hg2_H1 ℤ D.root) :
    (printedCurveFactor D).toCellularCharacters D F hv he ht
      (((printedCurveFactor D).fiber D).W.J
        (WithJ.equiv ⟨((printedCurveFactor D).fiber D).W.J,
          ((printedCurveFactor D).fiber D).W.J_sq⟩
          (printedCellularFactorMap D F hv he ht hd c))) z =
      (printedRootCharacter D.root c z).re := by
  exact congrArg (fun χ : hg2_H1 ℤ D.root →+ ParabolicK => (χ z).re)
    (printedCellularFactorMap_character D F hv he ht hd c)

end HodgeLean.Foundations.Program.G34Native
