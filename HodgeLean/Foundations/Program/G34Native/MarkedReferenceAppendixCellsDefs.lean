module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotion
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverCellularComparison
public import HodgeLean.Foundations.Program.G34Native.MarkedSelectedCellEndpoints
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
public import HodgeLean.Foundations.Program.G34Native.PrintedFactorCellularEquiv
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
public import HodgeLean.Foundations.Program.G34Native.PeripheralBaseCells
public import HodgeLean.Foundations.Program.G34Native.CellIndexTransport

/-! # Explicitly specified Appendix A cells on the printed reference cover

`markedReferencePrymParabolicCoordinates` reads its cells from `Classical.choose` of
`marked_selected_cover_attachments`, whose conditions do not pin the cells. This file specifies the
cells instead:

- the basepoint `appendixBasepoint` and the classes `appendixBaseClasses` are the point at
  infinity and the powered Appendix lassos `poweredAppendixClasses` of the reference fibre, pulled
  back to the printed cover along the one reference move `referenceMove` (no rebase);
- an `AppendixCells` is a lift of a sphere decomposition with exactly those based arc classes,
  started at a sheet over the basepoint with the printed root monodromy, projecting edge by edge and
  triangle by triangle onto the base decomposition, and deck equivariant;
- `AppendixCells.coordinatesOf` reads the Appendix A coordinates through these cells, by the same
  composite as `markedReferencePrymParabolicCoordinates`.

No `Classical.choose` is used. Nothing here asserts that an `AppendixCells` exists or that the
cell conditions hold; those are the statements of `MarkedReferenceAppendixCells.lean`.

Import closure: this module and the statement modules above it do not import
`MarkedReferencePrymCoordinatesDefs`, so the module defining `markedReferencePrymParabolicCoordinates`
can import them. The punctured move is `puncturedMoveAt`, the body of
`MarkedReferencePrymEndpoint.puncturedMove` restated below the coordinates; the two agree by `rfl`
(`puncturedMove_eq_puncturedMoveAt`, module `MarkedReferenceAppendixCellsLassos`).
-/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs
open HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

local notation "e" => markedRootPlumbingExponent
local notation "Slit" => marked_smoothing_domain (markedRootPlumbingChart e)
local notation "C₀" => markedPrintedCover printedCoverBase
local notation "Cref" => centreCover referenceParameter
local notation "P" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)

/-- The slit point of the boundary reference parameter at the standard radius.
Source: G34 v1.5, Appendix A (the reference configuration);
`marked_root_plumbing_radius_mem` and `marked_root_plumbing_reference_pos`. -/
def referenceSlit : marked_smoothing_domain (markedRootPlumbingChart e) :=
  ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * referenceParameter.val j,
    marked_root_plumbing_radius_mem e referenceParameter marked_root_plumbing_reference_pos⟩

example (j : Fin 17) :
    referenceSlit.val j = (markedRootPlumbingRadius : ℂ) * referenceParameter.val j := rfl

/-- The reference cover is the printed-family cover at `referenceSlit`.
Source: `MarkedFullBaseGlobalSheetDefs.centreIndex_eq_rootPlumbingSelector`. -/
theorem centre_eq_referenceSlit :
    Cref = markedPrintedGeometricPrymFamily.cover (markedRootPlumbingSelector e referenceSlit) :=
  congrArg markedPrintedGeometricPrymFamily.cover
    (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreIndex_eq_rootPlumbingSelector
      referenceParameter marked_root_plumbing_reference_pos)

set_option maxHeartbeats 400000 in
/-- The ambient move restricted to the punctured covers, at a slit point: the body of
`MarkedReferencePrymEndpoint.puncturedMove`, stated in a module below the Appendix A coordinates.
Source: `MarkedReferencePrymMotion.ambient`, `BranchConfigurationChart.ofAmbient` and
`markedPrintedCover_marking`. -/
def puncturedMoveAt (t : Slit) : (C₀).puncturedBase ≃ₜ
    ((markedPrintedGeometricPrymFamily).cover (markedRootPlumbingSelector e t)).puncturedBase := by
  have hc (t : Slit) : ((markedPrintedGeometricPrymFamily).cover
      (markedRootPlumbingSelector e t)).branch = markedPlumbingBaseBranches e t :=
    (markedPrintedCover_marking (markedRootPlumbingSelector e t)).2
  have h₀ : (C₀).branch = markedPlumbingBaseBranches e (markedPlumbingBaseReference e) :=
    (congrArg (fun i : PrintedCoverIndex ↦ ((markedPrintedGeometricPrymFamily).cover i).branch)
      (marked_root_plumbing_selector_reference e (markedPlumbingBaseReference e).property)).symm.trans
      (hc _)
  let T := BranchConfigurationChart.ofAmbient (MarkedReferencePrymMotion.ambient e).val
    (MarkedReferencePrymMotion.ambient e).property.1
    (MarkedReferencePrymMotion.ambient e).property.2.1
    (MarkedReferencePrymMotion.ambient e).property.2.2
  let c (u v : Fin 20 → OnePoint ℂ) (h : u = v) : ↥(Set.range u)ᶜ ≃ₜ ↥(Set.range v)ᶜ :=
    Homeomorph.setCongr (congrArg (fun a : Fin 20 → OnePoint ℂ ↦ (Set.range a)ᶜ) h)
  exact (c _ _ h₀).trans ((T.move t).trans (c _ _ (hc t).symm))

example (t : Slit) (y : (C₀).puncturedBase) : (puncturedMoveAt t).symm (puncturedMoveAt t y) = y :=
  (puncturedMoveAt t).symm_apply_apply y

/-- The punctured comparison from the printed cover to the reference fibre, with no anchor datum:
the ambient move at `referenceSlit`.
Source: G34 v1.5, Appendix A; `puncturedMoveAt` (equal to
`MarkedReferencePrymEndpoint.puncturedMove referenceSlit`), as in
`MarkedReferenceMeridianGeometry.referencePuncturedMove`. -/
def referenceMove : (C₀).puncturedBase ≃ₜ (Cref).puncturedBase :=
  centre_eq_referenceSlit.symm ▸ puncturedMoveAt referenceSlit

example (y : (C₀).puncturedBase) : referenceMove.symm (referenceMove y) = y :=
  referenceMove.symm_apply_apply y

/-- The basepoint of the explicit cells: the point at infinity of the reference fibre, pulled back
to the printed cover.
Source: G34 v1.5, Appendix A (lassos based at infinity); `centreInfinity`. -/
def appendixBasepoint : (C₀).puncturedBase :=
  referenceMove.symm (centreInfinity referenceParameter)

example : referenceMove appendixBasepoint = centreInfinity referenceParameter :=
  referenceMove.apply_symm_apply _

/-- The based classes of the explicit cells: the powered Appendix A lassos, pulled back along the
inverse reference move. No rebase path enters.
Source: G34 v1.5, Appendix A, the positive peripheral lassos; `poweredAppendixClasses`. -/
def appendixBaseClasses : Fin 20 → FundamentalGroup (C₀).puncturedBase appendixBasepoint :=
  fun i ↦ FundamentalGroup.map ⟨referenceMove.symm, referenceMove.symm.continuous⟩
    (centreInfinity referenceParameter) (poweredAppendixClasses i)

example (i : Fin 20) :
    appendixBaseClasses i = FundamentalGroup.map ⟨referenceMove.symm, referenceMove.symm.continuous⟩
      (centreInfinity referenceParameter) (poweredAppendixClasses i) := rfl

/-- Explicitly specified Appendix A cells on the printed reference cover: a sphere decomposition
`base` whose consecutive arcs read exactly `appendixBaseClasses` at `appendixBasepoint`, a sheet over
the basepoint with the printed root monodromy on those classes, and a `Δ`-map that starts at that
sheet, lies over `base` edge by edge and triangle by triangle, and is deck equivariant.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A; Hatcher, Algebraic Topology,
§§1.3, 2.1 (lifts of cells through a covering, unique once the start sheet is fixed). -/
structure AppendixCells where
  /-- The sphere decomposition with the Appendix lassos as consecutive arc classes. -/
  base : PeripheralBaseCells (C₀).branch appendixBasepoint appendixBaseClasses
  /-- The start sheet over the basepoint. -/
  sheet : (C₀).puncturedMap ⁻¹' {appendixBasepoint}
  /-- The start sheet reads the printed roots on the Appendix lassos. -/
  monodromy : ∀ j, (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite sheet
    (appendixBaseClasses j) = MulOpposite.op ((C₀).root j)
  /-- The lifted cells. -/
  cells : hg8_DeltaMap (C₀).root (C₀).C
  /-- The vertex of sheet `1` over the basepoint is the start sheet. -/
  starts : cells.vert (Sum.inl 1) = ((sheet : (C₀).puncturedSurface) : (C₀).C)
  /-- Every edge lies over its base edge. -/
  projects : ∀ ε t, (C₀).map (cells.edge ε t) =
    base.base.edge ((edgeSheetEquiv PrintedReflectionGroup 20 ε).1) t
  /-- Every triangle lies over its base triangle. -/
  projects_tri : ∀ τ a, (C₀).map (cells.tri τ a) =
    base.base.tri ((triangleSheetEquiv PrintedReflectionGroup 20 τ).1) a
  /-- The deck group permutes the edges by its action on labels. -/
  deck : ∀ (g : PrintedReflectionGroup) ε,
    (⟨fun x : (C₀).C => g • x, ((C₀).holomorphic_action g).continuous⟩ :
      C((C₀).C, (C₀).C)).comp (cells.edge ε) = cells.edge (hg2_actEdge g ε)

example (A : AppendixCells) (i : Fin 20) :
    FundamentalGroup.fromPath
      ⟦(A.base.arc i).trans (A.base.arc (finRotate 20 i)).symm⟧ = appendixBaseClasses i :=
  A.base.arc_class i

set_option maxHeartbeats 400000 in
/-- The Appendix A coordinates read through explicit cells, given the cell conditions of
`marked_selected_cover_attachments` for them. The composite is the body of
`markedReferencePrymParabolicCoordinates` with its chosen cells replaced by `A.cells`.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A;
`printedFactorCellularEquiv` and `printedParabolicBasis`. -/
def AppendixCells.coordinatesOf (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    WithJ (a := -3) (HQ (P).X 1) ⟨(P).W.J, (P).W.J_sq⟩ ≃ₗ[ParabolicK]
      ((Fin 4 ⊕ Fin 4) → ParabolicK) := by
  let geometric := printedFactorCellularEquiv C₀
    (markedPrintedGeometricPrymFamily.nielsen printedCoverBase) A.cells hv he ht A.deck
  let cellular := printedTupleCellularEquiv printedCoverBase (C₀).root
    (markedPrintedCover_root_eq printedCoverBase)
  exact ((geometric.trans cellular.symm).trans
    (parabolicTupleEqEquiv printedCoverParabolicTuple_base)).trans printedParabolicBasis.equivFun

example (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    A.coordinatesOf hv he ht 0 = 0 := map_zero _

/-- The single rebase path of the explicit cells: the constant path at infinity, read through
`MarkedReferenceMeridianGeometry.referencePuncturedMove` once it agrees with `referenceMove`.
Source: G34 v1.5, Appendix A (lassos based at infinity); `referenceMove`. -/
def appendixRebase (m : (C₀).puncturedBase ≃ₜ (Cref).puncturedBase) (hm : m = referenceMove) :
    Path.Homotopic.Quotient (centreInfinity referenceParameter) (m appendixBasepoint) :=
  ⟦(Path.refl (centreInfinity referenceParameter)).cast rfl
    (by rw [hm]; exact referenceMove.apply_symm_apply _)⟧

example : appendixRebase referenceMove rfl =
    ⟦(Path.refl (centreInfinity referenceParameter)).cast rfl
      (referenceMove.apply_symm_apply _)⟧ := rfl

#print axioms referenceMove
#print axioms appendixBaseClasses
#print axioms AppendixCells
#print axioms AppendixCells.coordinatesOf
#print axioms appendixRebase

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
