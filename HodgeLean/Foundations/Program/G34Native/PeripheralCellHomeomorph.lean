module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCellCover
public import HodgeLean.Foundations.Program.G34Native.PeripheralCellCoordinateComparison
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-! # Comparing retained sphere decompositions through characteristic coordinates -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

variable {r : ℕ} {b d : Fin r → OnePoint ℂ}
  {y : {z : OnePoint ℂ // z ∉ Set.range b}}
  {z : {w : OnePoint ℂ // w ∉ Set.range d}}
  {δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
  {ε : Fin r → FundamentalGroup ((Set.range d)ᶜ : Set (OnePoint ℂ)) z}

/-- Send a point to the same characteristic coordinate in the other retained decomposition.
Source: Hatcher, Algebraic Topology, §2.2, finite regular cell characteristic maps. -/
def peripheralCellCoordinateMap (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells d z ε) (x : OnePoint ℂ) :
    OnePoint ℂ :=
  let p := Classical.choose (peripheral_cell_triangle_cover hr C x)
  D.base.tri p.1 p.2

/-- Every characteristic coordinate is retained, independently of the selected
triangle containing the source point. -/
theorem peripheral_cell_coordinate_map_triangle (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells d z ε)
    (τ : hg2_Tri Unit r) (u : StdSimplex ℝ (Fin 3)) :
    peripheralCellCoordinateMap hr C D (C.base.tri τ u) = D.base.tri τ u := by
  let p := Classical.choose (peripheral_cell_triangle_cover hr C (C.base.tri τ u))
  have hp := Classical.choose_spec (peripheral_cell_triangle_cover hr C (C.base.tri τ u))
  change C.base.tri p.1 p.2 = C.base.tri τ u at hp
  change D.base.tri p.1 p.2 = D.base.tri τ u
  exact peripheral_cell_triangle_eq_transfer C D p.1 τ p.2 u hp

/-- The comparison map is continuous through the finite compact triangular quotient. -/
theorem peripheral_cell_coordinate_map_continuous (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells d z ε) :
    Continuous (peripheralCellCoordinateMap hr C D) := by
  apply (peripheral_cell_cover_quotient hr C).continuous_iff.mpr
  have hcomp : peripheralCellCoordinateMap hr C D ∘ peripheralCellCoverMap C =
      peripheralCellCoverMap D := by
    funext p
    exact peripheral_cell_coordinate_map_triangle hr C D p.1 p.2
  rw [hcomp]
  exact (peripheralCellCoverMap D).continuous

/-- Reversing the two retained decompositions gives the literal inverse coordinate map. -/
theorem peripheral_cell_coordinate_map_leftInverse (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells d z ε) :
    Function.LeftInverse (peripheralCellCoordinateMap hr D C) (peripheralCellCoordinateMap hr C D) := by
  intro x
  obtain ⟨⟨τ, u⟩, rfl⟩ := peripheral_cell_triangle_cover hr C x
  change peripheralCellCoordinateMap hr D C
    (peripheralCellCoordinateMap hr C D (C.base.tri τ u)) = C.base.tri τ u
  rw [peripheral_cell_coordinate_map_triangle, peripheral_cell_coordinate_map_triangle]

/-- The actual sphere homeomorphism matching the characteristic coordinates of
two retained decompositions.
Source: Hatcher, Algebraic Topology, §2.2, finite regular cell characteristic maps. -/
def peripheralCellCoordinateHomeomorph (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells d z ε) : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := peripheralCellCoordinateMap hr C D
  invFun := peripheralCellCoordinateMap hr D C
  left_inv := peripheral_cell_coordinate_map_leftInverse hr C D
  right_inv := peripheral_cell_coordinate_map_leftInverse hr D C
  continuous_toFun := peripheral_cell_coordinate_map_continuous hr C D
  continuous_invFun := peripheral_cell_coordinate_map_continuous hr D C

/-- The homeomorphism retains every triangular coordinate literally. -/
theorem peripheral_cell_homeomorph_triangle (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells d z ε)
    (τ : hg2_Tri Unit r) (u : StdSimplex ℝ (Fin 3)) :
    peripheralCellCoordinateHomeomorph hr C D (C.base.tri τ u) = D.base.tri τ u :=
  peripheral_cell_coordinate_map_triangle hr C D τ u

/-- The comparison homeomorphism retains every edge parameter, including the endpoints. -/
theorem peripheral_cell_homeomorph_edge (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells d z ε)
    (e : hg2_Edge Unit r) (t : unitInterval) :
    peripheralCellCoordinateHomeomorph hr C D (C.base.edge e t) = D.base.edge e t := by
  have hf (τ : hg2_Tri Unit r) (k : Fin 3) :
      peripheralCellCoordinateHomeomorph hr C D
        (C.base.edge (peripheralCellFace (fun _ : Fin r => (1 : Unit)) τ k) t) =
      D.base.edge (peripheralCellFace (fun _ : Fin r => (1 : Unit)) τ k) t := by
    rw [← peripheral_cell_face_edge C.base τ k t, ← peripheral_cell_face_edge D.base τ k t]
    exact peripheral_cell_homeomorph_triangle hr C D τ (hg8_facePt k t)
  rcases e with ⟨i, u⟩ | ⟨i, u⟩ | ⟨i, u⟩
  · exact hf (Sum.inl (i, u)) 2
  · exact hf (Sum.inl (i, u)) 1
  · exact hf (Sum.inl (i, u)) 0

/-- The comparison homeomorphism retains every combinatorial vertex. -/
theorem peripheral_cell_homeomorph_vertex (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells d z ε)
    (v : hg2_Vert (fun _ : Fin r => (1 : Unit))) :
    peripheralCellCoordinateHomeomorph hr C D (C.base.vert v) = D.base.vert v := by
  obtain ⟨e, he | he⟩ := peripheral_cell_vertex_endpoint hr (fun _ => (1 : Unit)) v
  · have h := peripheral_cell_homeomorph_edge hr C D e 0
    rw [(C.base.ends e).1, (D.base.ends e).1, he] at h
    exact h
  · have h := peripheral_cell_homeomorph_edge hr C D e 1
    rw [(C.base.ends e).2, (D.base.ends e).2, he] at h
    exact h

end HodgeLean.Foundations.Program.G34Native
