module

public import HodgeLean.Foundations.Program.G34Native.PeripheralTriangleLifts
public import HodgeLean.Foundations.Program.G34Native.CellIndexTransport

@[expose] public section

/-! # Triangles with the retained peripheral sheet labels -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

theorem GaloisCurveCover.peripheral_triangles
    {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) (y : D.puncturedBase)
    (x : D.puncturedMap ⁻¹' {y})
    (γ : Fin r → FundamentalGroup D.puncturedBase y)
    (B : PeripheralBaseCells D.branch y γ) :
    ∃ L : hg2_Tri G r → C(StdSimplex ℝ (Fin 3), D.C),
      hg8_Cells (D.map ⁻¹' hg8_skel1 B.base) hg8_bd L ∧
      (∀ τ a, D.map (L τ a) = B.base.tri ((triangleSheetEquiv G r τ).1) a) ∧
      (∀ τ, L τ (StdSimplex.single 0) = (triangleSheetEquiv G r τ).2 •
        ((x : D.puncturedSurface) : D.C)) ∧
      ∀ h τ a, L (hg2_actTri h τ) a = h • L τ a := by
  have hx : D.map ((x : D.puncturedSurface) : D.C) = (y : OnePoint ℂ) :=
    congrArg Subtype.val x.2
  obtain ⟨M, hc, hp, h0, hd⟩ := D.triangle_cells_exists B.base.tri
    B.triangle_cells B.branch_mem_skeleton B.interior_avoid x.val
    (fun τ => (B.triangle_zero τ).trans hx.symm)
  refine ⟨fun τ => M (triangleSheetEquiv G r τ),
    cells_reindex hc (triangleSheetEquiv G r), ?_, ?_, ?_⟩
  · intro τ a
    exact hp _ _ a
  · intro τ
    exact h0 _ _
  · intro h τ a
    rcases τ with ⟨i, g⟩ | ⟨i, g⟩ <;> exact hd h _ g a

#print axioms GaloisCurveCover.peripheral_triangles
end HodgeLean.Foundations.Program.G34Native
