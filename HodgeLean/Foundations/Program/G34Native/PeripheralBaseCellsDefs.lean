module

public import HodgeLean.Foundations.Program.PrymParabolicSkeletaModels
public import HodgeLean.Foundations.Program.PrymParabolicSkeletaCells
public import HodgeLean.Foundations.Program.G34Native.MarkedPeripheralPresentation
public import HodgeLean.Foundations.Program.G34Native.LiftedDeltaMap

@[expose] public section

/-! # A geometric sphere decomposition retaining the peripheral basis -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Data of a sphere decomposition and its regular arcs, with exact based classes.
This is geometric data in `Type`, including the characteristic maps and paths.
Source: Hatcher, Algebraic Topology, §§1.2, 2.2, sphere cuts and characteristic maps. -/
structure PeripheralBaseCells {r : ℕ} (b : Fin r → OnePoint ℂ)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (γ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y) where
  base : hg8_DeltaMap (fun _ : Fin r => (1 : Unit)) (OnePoint ℂ)
  injective_vertices : Function.Injective base.vert
  edge_cells : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 base : Set (hg8_skel1 base))
    hg8_Iends (hg8_edge1 base)
  triangle_cells : hg8_Cells (hg8_skel1 base) hg8_bd base.tri
  first_vertex : base.vert (Sum.inl ()) = (y : OnePoint ℂ)
  branch_vertex : ∀ i, base.vert (Sum.inr (Sum.inr ⟨i, QuotientGroup.mk (1 : Unit)⟩)) = b i
  interior_avoid : ∀ τ a, a ∈ hg5_P → base.tri τ a ∉ Set.range b
  other : {z : OnePoint ℂ // z ∉ Set.range b}
  other_vertex : base.vert (Sum.inr (Sum.inl ())) = (other : OnePoint ℂ)
  arc : Fin r → Path y other
  arc_projection : ∀ i t, (arc i t : OnePoint ℂ) = base.edge (Sum.inr (Sum.inl (i, ()))) t
  arc_class : ∀ i, FundamentalGroup.fromPath
    ⟦(arc i).trans (arc (finRotate r i)).symm⟧ = γ i

end HodgeLean.Foundations.Program.G34Native
