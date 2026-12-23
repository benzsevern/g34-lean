module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometryDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs
open HodgeLean.Foundations.WeilHermitian
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedReferencePrymEndpoint (anchor boundaryAnchor centre_eq index puncturedMove)

local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "C₀" => markedPrintedCover printedCoverBase
local notation "Cref" => centreCover referenceParameter

/-- The punctured comparison from the printed coordinates to the literal reference fibre.
Source: `MarkedReferencePrymEndpoint.puncturedMove` and `MarkedReferencePrymEndpoint.centre_eq`. -/
def referencePuncturedMove (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) : (C₀).puncturedBase ≃ₜ (Cref).puncturedBase :=
  let hc : Cref = (GeometricPrymFamily.cover markedPrintedGeometricPrymFamily (index D)) :=
    href ▸ centre_eq D hr
  hc.symm ▸ puncturedMove (anchor D)

example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) (y : (C₀).puncturedBase) :
    (referencePuncturedMove D hr href).symm (referencePuncturedMove D hr href y) = y :=
  (referencePuncturedMove D hr href).symm_apply_apply y

/-- Based classes carried by a cell decomposition that computes the fixed reference coordinates.
The edge equations tie the paths to the same cells used in the coordinate equality.
Source: G34 v1.5, Proposition 7.1, Lemma 7.2 and Appendix A;
`PeripheralBaseCells.arc_class` and `markedReferencePrymParabolicCoordinates`. -/
structure SelectedCellAppendixLassos (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) where
  basepoint : (C₀).puncturedBase
  classes : Fin 20 → FundamentalGroup (C₀).puncturedBase basepoint
  baseCells : PeripheralBaseCells (C₀).branch basepoint classes
  cells : hg8_DeltaMap (C₀).root (C₀).C
  vertices : Function.Injective cells.vert
  edges : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 cells : Set (hg8_skel1 cells))
    hg8_Iends (hg8_edge1 cells)
  faces : hg8_Cells (hg8_skel1 cells) hg8_bd cells.tri
  deck : ∀ (g : PrintedReflectionGroup) ε,
    (⟨fun x : (C₀).C => g • x, ((C₀).holomorphic_action g).continuous⟩ :
      C((C₀).C, (C₀).C)).comp (cells.edge ε) = cells.edge (hg2_actEdge g ε)
  projects : ∀ ε t, (C₀).map (cells.edge ε t) =
    baseCells.base.edge ((edgeSheetEquiv PrintedReflectionGroup 20 ε).1) t
  coordinates :
    let geometric := printedFactorCellularEquiv C₀
      (markedPrintedGeometricPrymFamily.nielsen printedCoverBase) cells vertices edges faces deck
    let cellular := printedTupleCellularEquiv printedCoverBase (C₀).root
      (markedPrintedCover_root_eq printedCoverBase)
    ((geometric.trans cellular.symm).trans
      (parabolicTupleEqEquiv printedCoverParabolicTuple_base)).trans printedParabolicBasis.equivFun =
      markedReferencePrymParabolicCoordinates
  rebase : Path.Homotopic.Quotient (centreInfinity referenceParameter)
    (referencePuncturedMove D hr href basepoint)
  appendix : ∀ i,
    let m := referencePuncturedMove D hr href
    FundamentalGroup.fromPath ((rebase.trans
      ((FundamentalGroup.map ⟨m, m.continuous⟩ basepoint (classes i)).asHom)).trans rebase.symm) =
      poweredAppendixClasses i

example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : SelectedCellAppendixLassos D hr href) (i : Fin 20) :
    ∃ rebase : Path.Homotopic.Quotient (centreInfinity referenceParameter)
        (referencePuncturedMove D hr href A.basepoint),
      FundamentalGroup.fromPath ((rebase.trans
        ((FundamentalGroup.map
          ⟨referencePuncturedMove D hr href, (referencePuncturedMove D hr href).continuous⟩
          A.basepoint (A.classes i)).asHom)).trans rebase.symm) = poweredAppendixClasses i :=
  ⟨A.rebase, A.appendix i⟩

#print axioms referencePuncturedMove
#print axioms SelectedCellAppendixLassos

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
