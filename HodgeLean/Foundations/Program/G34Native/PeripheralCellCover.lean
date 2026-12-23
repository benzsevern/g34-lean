module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCellFaces
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-! # A finite triangular cover from retained sphere cells -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Every retained edge point is a point of a retained triangle, with the same
face parameter. -/
theorem peripheral_cell_edge_in_triangle {G T : Type} [Group G] [TopologicalSpace T]
    {r : ℕ} {g : Fin r → G} (F : hg8_DeltaMap g T) (e : hg2_Edge G r) (t : unitInterval) :
    ∃ τ : hg2_Tri G r, ∃ u : StdSimplex ℝ (Fin 3), F.tri τ u = F.edge e t := by
  rcases e with ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · exact ⟨Sum.inl (i, x), hg8_facePt 2 t, DFunLike.congr_fun (F.faces _).2.2 t⟩
  · exact ⟨Sum.inl (i, x), hg8_facePt 1 t, DFunLike.congr_fun (F.faces _).2.1 t⟩
  · exact ⟨Sum.inl (i, x), hg8_facePt 0 t, DFunLike.congr_fun (F.faces _).1 t⟩

/-- At any positive puncture count every combinatorial vertex is an edge endpoint. -/
theorem peripheral_cell_vertex_endpoint {G : Type} [Group G] {r : ℕ} (hr : 0 < r)
    (g : Fin r → G) (v : hg2_Vert g) :
    ∃ e : hg2_Edge G r, hg2_src g e = v ∨ hg2_tgt g e = v := by
  let i : Fin r := ⟨0, hr⟩
  rcases v with x | z | ⟨j, c⟩
  · exact ⟨Sum.inl (i, x), Or.inl rfl⟩
  · refine ⟨Sum.inr (Sum.inl (i, z)), Or.inr ?_⟩
    simp [hg2_tgt, hg2_Q, i, Fin.lt_def]
  · refine ⟨Sum.inl (j, c.out), Or.inr ?_⟩
    simp [hg2_tgt]

/-- The disjoint union of retained triangular characteristic maps. -/
def peripheralCellCoverMap {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    {δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
    (C : PeripheralBaseCells b y δ) :
    C((Σ _ : hg2_Tri Unit r, StdSimplex ℝ (Fin 3)), OnePoint ℂ) where
  toFun p := C.base.tri p.1 p.2
  continuous_toFun := continuous_sigma (fun τ => (C.base.tri τ).continuous)

/-- The retained triangles cover the entire sphere, including its edge and vertex skeleta. -/
theorem peripheral_cell_triangle_cover {r : ℕ} (hr : 0 < r) {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    {δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
    (C : PeripheralBaseCells b y δ) : Function.Surjective (peripheralCellCoverMap C) := by
  intro x
  by_cases hx : x ∈ hg8_skel1 C.base
  · rcases hx with hx | hx
    · obtain ⟨v, rfl⟩ := hx
      obtain ⟨e, he | he⟩ := peripheral_cell_vertex_endpoint hr (fun _ => (1 : Unit)) v
      · obtain ⟨τ, u, hu⟩ := peripheral_cell_edge_in_triangle C.base e 0
        exact ⟨⟨τ, u⟩, hu.trans ((C.base.ends e).1.trans (congrArg C.base.vert he))⟩
      · obtain ⟨τ, u, hu⟩ := peripheral_cell_edge_in_triangle C.base e 1
        exact ⟨⟨τ, u⟩, hu.trans ((C.base.ends e).2.trans (congrArg C.base.vert he))⟩
    · obtain ⟨e, t, ht⟩ := Set.mem_iUnion.mp hx
      obtain ⟨τ, u, hu⟩ := peripheral_cell_edge_in_triangle C.base e t
      exact ⟨⟨τ, u⟩, hu.trans ht⟩
  · obtain ⟨τ, u, hu⟩ := C.triangle_cells.cov x hx
    exact ⟨⟨τ, u⟩, hu⟩

/-- The finite compact triangular cover is a quotient map onto the actual sphere. -/
theorem peripheral_cell_cover_quotient {r : ℕ} (hr : 0 < r) {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    {δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
    (C : PeripheralBaseCells b y δ) : Topology.IsQuotientMap (peripheralCellCoverMap C) := by
  exact (peripheralCellCoverMap C).continuous.isClosedMap.isQuotientMap
    (peripheralCellCoverMap C).continuous (peripheral_cell_triangle_cover hr C)

end HodgeLean.Foundations.Program.G34Native
