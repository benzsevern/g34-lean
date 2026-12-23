module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetProofs

/-! Implication from based loop agreement to comparison with a centred chart.
The finite separation statement supplies a radius at each parameter. The
centre presentation laws identify the slit chart on the positive locus and
the selected path presentation elsewhere. -/

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet

open MarkedFullBaseChart (position)
open MarkedFullBaseDescent (Configuration infinitySection)
open MarkedFullBaseCentredChart

namespace MarkedFullBaseGlobalSheetDefs

local notation "plumbingExponent" => markedRootPlumbingExponent
local notation "slitParameter(" c ", " hc ")" =>
  (Subtype.mk (fun j ↦ (markedRootPlumbingRadius : ℂ) * (Subtype.val (c : boundary_punctured 17)) j)
    (marked_root_plumbing_radius_mem plumbingExponent c hc) :
      marked_smoothing_domain (markedRootPlumbingChart plumbingExponent))

/-- On the positive locus, the centre uses the shared slit presentation.
Source: `centrePresentation` and `markedPlumbingBasePresentation`. -/
theorem centrePresentation_positive
    (c : boundary_punctured 17) (hc : ∀ j, 0 < (c.val j).re) :
    centrePresentation c = markedPlumbingBasePresentation plumbingExponent (slitParameter(c, hc)) :=
  centrePresentation_positive_aux c hc

example
    (c : boundary_punctured 17) (hc : ∀ j, 0 < (c.val j).re) :
    centrePresentation c = markedPlumbingBasePresentation plumbingExponent (slitParameter(c, hc)) :=
  centrePresentation_positive c hc

/-- Outside the positive locus, the centre uses the selected path transport.
Source: `centrePresentation` and `centrePresentationAwayFromReference`. -/
theorem centrePresentation_nonpositive
    (c : boundary_punctured 17) (hc : ¬ ∀ j, 0 < (c.val j).re) :
    letI := boundary_punctured_pathConnectedSpace 17
    centrePresentation c =
      centrePathPresentation (PathConnectedSpace.somePath referenceParameter c) :=
  centrePresentation_nonpositive_aux c hc

example
    (c : boundary_punctured 17) (hc : ¬ ∀ j, 0 < (c.val j).re) :
    letI := boundary_punctured_pathConnectedSpace 17
    centrePresentation c =
      centrePathPresentation (PathConnectedSpace.somePath referenceParameter c) :=
  centrePresentation_nonpositive c hc

/-- Along a positive path, the retained basepoint follows the shared slit chart
rebased at the boundary reference.
Source: `markedPlumbingBasePresentation` and `OrderedBranchPresentation.move`. -/
theorem centrePresentation_y_along_positive_path
    {c : boundary_punctured 17} (p : Path referenceParameter c)
    (hp : ∀ u j, 0 < ((p u).val j).re) (u : unitInterval) :
    let T := markedPlumbingBaseChart plumbingExponent
    let r := slitParameter(referenceParameter, marked_root_plumbing_reference_pos)
    let t := slitParameter(p u, hp u)
    (centrePresentation (p u)).y =
      T.move t ((T.move r).symm (centrePresentation referenceParameter).y) :=
  centrePresentation_y_along_positive_path_aux p hp u

example
    {c : boundary_punctured 17} (p : Path referenceParameter c)
    (hp : ∀ u j, 0 < ((p u).val j).re) (u : unitInterval) :
    let T := markedPlumbingBaseChart plumbingExponent
    let r := slitParameter(referenceParameter, marked_root_plumbing_reference_pos)
    let t := slitParameter(p u, hp u)
    (centrePresentation (p u)).y =
      T.move t ((T.move r).symm (centrePresentation referenceParameter).y) :=
  centrePresentation_y_along_positive_path p hp u

end MarkedFullBaseGlobalSheetDefs

/-- The finite minimum gives a positive radius for centred radial motion at each powered configuration.
Source: marked_plumbing_distinct and the finite minimum of positive pairwise distances. -/
theorem powered_positions_separated
    (c : boundary_punctured 17) :
    0 < radius c ∧ ∀ i j, i ≠ j → 3 * radius c ≤ dist (position c i) (position c j) :=
  powered_positions_separated_aux c

example (c : boundary_punctured 17) :
    0 < radius c ∧ ∀ i j, i ≠ j → 3 * radius c ≤ dist (position c i) (position c j) :=
  powered_positions_separated c

/-- On a parameter component of the centred window, equality of the based loop subgroups identifies
the existing static chart covering with the restriction of the global quotient.
Source: covering_conjugacy_of_range_le and the path construction in Hatcher,
Algebraic Topology, §1.3. -/
theorem centred_sheet_restriction
    (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R)
    [PathConnectedSpace (ComponentChartTotal c b)]
    [LocallyPathConnectedSpace (ComponentChartTotal c b)]
    [PathConnectedSpace (RestrictedTotal c b)] [LocallyPathConnectedSpace (RestrictedTotal c b)]
    (hcover : IsCoveringMap projection)
    (z : ComponentChartTotal c b)
    (a : Path.Homotopic.Quotient referenceConfiguration (componentChartProjection c hR hsep b z).val)
    (hloops : ∀ l : FundamentalGroup (windowComponent c b) (componentChartProjection c hR hsep b z),
      l ∈ (FundamentalGroup.map (componentChartProjection c hR hsep b) z).range ↔
        FundamentalGroup.fromPath
          ((a.trans (l.toPath.map ⟨Subtype.val, continuous_subtype_val⟩)).trans a.symm) ∈
            sheetSubgroup) :
    ∃ e : (ComponentChartTotal c b) ≃ₜ RestrictedTotal c b,
      (e z).val = PathSubgroupCover.sheet sheetSubgroup a ∧
      ∀ w, restrictedProjection c b (e w) = componentChartProjection c hR hsep b w :=
  centred_sheet_restriction_aux c hR hsep b hcover z a hloops

example
    (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R)
    [PathConnectedSpace (ComponentChartTotal c b)]
    [LocallyPathConnectedSpace (ComponentChartTotal c b)]
    [PathConnectedSpace (RestrictedTotal c b)] [LocallyPathConnectedSpace (RestrictedTotal c b)]
    (hcover : IsCoveringMap projection)
    (z : ComponentChartTotal c b)
    (a : Path.Homotopic.Quotient referenceConfiguration (componentChartProjection c hR hsep b z).val)
    (hloops : ∀ l : FundamentalGroup (windowComponent c b) (componentChartProjection c hR hsep b z),
      l ∈ (FundamentalGroup.map (componentChartProjection c hR hsep b) z).range ↔
        FundamentalGroup.fromPath
          ((a.trans (l.toPath.map ⟨Subtype.val, continuous_subtype_val⟩)).trans a.symm) ∈
            sheetSubgroup) :
    ∃ e : (ComponentChartTotal c b) ≃ₜ RestrictedTotal c b,
      (e z).val = PathSubgroupCover.sheet sheetSubgroup a ∧
      ∀ w, restrictedProjection c b (e w) = componentChartProjection c hR hsep b w :=
  centred_sheet_restriction c hR hsep b hcover z a hloops

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
