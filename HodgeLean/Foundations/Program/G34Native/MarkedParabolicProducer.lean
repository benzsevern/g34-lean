module

public import HodgeLean.Foundations.Program.G34Native.PolarizedCoverCellularSplit
public import HodgeLean.Foundations.Program.G34Native.ParabolicBraidIsometry
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverCellularComparison
public import HodgeLean.Foundations.Program.G34Native.MarkedSelectedCellEndpoints
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicPolarization

@[expose] public section

/-! # Parabolic polarization of the marked geometric family -/
set_option maxHeartbeats 200000
noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native

/-- The retained geometric family has the parabolic polarization used by `hpar`.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2, Appendix A;
Deligne–Mostow, Publ. Math. IHES 63 (1986), §§2–3. -/
theorem marked_geometric_parabolic_polarization (s : PrintedCoverIndex) :
    g34b_ParabolicPolarization
      (g34h_fiber_polarized markedPrintedGeometricPrymFamily.toPrymFamily s) := by
  let P := (printedCurveFactor (markedPrintedCover s)).fiber (markedPrintedCover s)
  have hP : wtr_PolarizedWeil 4 P :=
    g34h_fiber_polarized markedPrintedGeometricPrymFamily.toPrymFamily s
  change g34b_ParabolicPolarization (P := P) hP
  obtain ⟨F, hv, he, ht, hd⟩ := marked_selected_cover_attachments
    (by omega : 2 ≤ 20) printedMonodromy_nielsen printedMonodromy_nontrivial s
  obtain ⟨c, hc, hlin | hanti⟩ := reflection_factor_cellular_polarization_split
    (markedPrintedCover s) (markedPrintedGeometricPrymFamily.nielsen s) F hv he ht hd
  all_goals
    obtain ⟨b, hb⟩ := printedCoverParabolic_to_base
      (parabolic_braid_isometry_aux printedParabolicRepresentation
        printedParabolicRepresentation_unitary) s
    apply parabolic_polarization_of_similarity
    refine ⟨c * (Fintype.card PrintedReflectionGroup : ℚ),
      printedCoverCellular_scale_ne_zero c hc, ?_⟩
  · obtain ⟨e, he⟩ := hlin
    refine Or.inl ⟨(e.trans (printedTupleCellularEquiv s (markedPrintedCover s).root (markedPrintedCover_root_eq s)).symm).trans b, ?_⟩
    intro x y
    change _ = ((c * (Fintype.card PrintedReflectionGroup : ℚ) : ℚ) : ParabolicK) *
      printedParabolicHermitian (b ((printedTupleCellularEquiv s (markedPrintedCover s).root (markedPrintedCover_root_eq s)).symm (e x)))
        (b ((printedTupleCellularEquiv s (markedPrintedCover s).root (markedPrintedCover_root_eq s)).symm (e y)))
    refine (he x y).trans ?_
    rw [hb ((printedTupleCellularEquiv s (markedPrintedCover s).root (markedPrintedCover_root_eq s)).symm (e x))
      ((printedTupleCellularEquiv s (markedPrintedCover s).root (markedPrintedCover_root_eq s)).symm (e y))]
    rw [printedTupleCellular_cup s (markedPrintedCover s).root (markedPrintedCover_root_eq s) (e x) (e y)]
    simp only [Rat.cast_mul, Rat.cast_natCast]
    simp only [mul_assoc]
  · obtain ⟨e, he⟩ := hanti
    refine Or.inr ⟨(e.trans (printedTupleCellularEquiv s (markedPrintedCover s).root (markedPrintedCover_root_eq s)).symm).trans b, ?_⟩
    intro x y
    change _ = ((c * (Fintype.card PrintedReflectionGroup : ℚ) : ℚ) : ParabolicK) *
      star (printedParabolicHermitian (b ((printedTupleCellularEquiv s (markedPrintedCover s).root (markedPrintedCover_root_eq s)).symm (e x)))
        (b ((printedTupleCellularEquiv s (markedPrintedCover s).root (markedPrintedCover_root_eq s)).symm (e y))))
    refine (he x y).trans ?_
    rw [hb ((printedTupleCellularEquiv s (markedPrintedCover s).root (markedPrintedCover_root_eq s)).symm (e x))
      ((printedTupleCellularEquiv s (markedPrintedCover s).root (markedPrintedCover_root_eq s)).symm (e y))]
    refine (congrArg (fun z : ParabolicK => (c : ParabolicK) * star z)
      (printedTupleCellular_cup s (markedPrintedCover s).root
        (markedPrintedCover_root_eq s) (e x) (e y))).trans ?_
    simp only [Rat.cast_mul, Rat.cast_natCast]
    simp only [star_mul, star_natCast]
    ac_rfl

#print axioms marked_geometric_parabolic_polarization
end HodgeLean.Foundations.Program.G34Native
