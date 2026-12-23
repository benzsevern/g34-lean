module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbingDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
public import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricCover
public import HodgeLean.Foundations.Program.BraidBridgesThreeIsotopy

@[expose] public section

noncomputable section
open Set HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseChart

/-- Affine leaf positions after the powered change of coordinates on the punctured base.
Source: G34 v1.5, Lemma 8.2 and Appendix A, and `marked_plumbing_branches`. -/
def position (b : boundary_punctured 17) (j : Fin 20) : ℂ :=
  MarkedPlumbingAtlasDefs.plumbingPosition
    (fun k ↦ ((markedRootPlumbingRadius : ℂ) * b.val k) ^ markedRootPlumbingExponent k)
    j.val (MarkedPlumbingAtlasDefs.plumbingChain j)

-- Checks the radius rescaling and the direction of the coordinate power against the atlas.
example (b : boundary_punctured 17) (j : Fin 20) :
    (position b j : OnePoint ℂ) =
      marked_plumbing_branches
        (fun k ↦ ((markedRootPlumbingRadius : ℂ) * b.val k) ^ markedRootPlumbingExponent k) j :=
  rfl

/-- The preimage of the small motion chart about the printed configuration.
Source: `b65x_pushList_centre`; the printed centres have pairwise distance at least one. -/
abbrev Parameters :=
  {b : boundary_punctured 17 // ∀ j : Fin 20, ‖position b j - (j.val : ℂ)‖ < (1 / 4 : ℝ)}

-- Checks the permitted displacement at each label.
example (b : Parameters) (j : Fin 20) : ‖position b.val j - (j.val : ℂ)‖ < (1 / 4 : ℝ) :=
  b.property j

/-- Move the reference sphere by radial pushes in label order.
Source: `b65x_pushList` and `small_sphere_motion`. -/
def sphereMove (b : Parameters) : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.map (b65x_pushList (fun j : Fin 20 ↦ (j.val : ℂ))
    (fun j ↦ position b.val j - (j.val : ℂ)) (1 / 4) (List.finRange 20))

-- Checks the fixed point of the chart motion.
example (b : Parameters) : sphereMove b OnePoint.infty = OnePoint.infty := rfl

/-- The moving complement on this powered chart.
Source: `PuncturedCoverConfiguration` uses the same complement of branch graphs. -/
abbrev Configuration :=
  {p : Parameters × OnePoint ℂ //
    p.2 ∉ Set.range (fun j : Fin 20 ↦ (position p.1.val j : OnePoint ℂ))}

-- Checks that every moving branch label is excluded.
example (p : Configuration) (j : Fin 20) :
    p.val.2 ≠ (position p.val.1.val j : OnePoint ℂ) :=
  fun h ↦ p.property ⟨j, h.symm⟩

/-- The graph of chart transport applied to the actual reference punctured cover.
Source: `markedPrintedGeometricPrymFamily_slit_presentation` and
`coverConfigurationModelProjection`. -/
abbrev Total :=
  {p : Configuration × (markedPrintedGeometricPrymFamily.cover printedCoverBase).puncturedSurface //
    p.1.val.2 = sphereMove p.1.val.1
      ((markedPrintedGeometricPrymFamily.cover printedCoverBase).puncturedMap p.2).val}

/-- Project the chart total space to its moving punctured configuration.
Source: `puncturedConfigurationMap` supplies the corresponding coordinates after filling. -/
def projection (z : Total) : Configuration := z.val.1

-- Checks the projection on both the base coordinate and the transported reference point.
example (z : Total) :
    (projection z).val =
      ((z.val.1).val.1, sphereMove (z.val.1).val.1
        ((markedPrintedGeometricPrymFamily.cover printedCoverBase).puncturedMap z.val.2).val) :=
  Prod.ext rfl z.property

-- Checks that the total graph records the transport equation.
example (z : Total) :
    z.val.1.val.2 = sphereMove z.val.1.val.1
      ((markedPrintedGeometricPrymFamily.cover printedCoverBase).puncturedMap z.val.2).val :=
  z.property

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseChart
