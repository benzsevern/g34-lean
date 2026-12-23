module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBaseCellsDefs
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # A single retained index for each triangular face -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Select the retained edge at a triangular face index. -/
def peripheralCellFace {G : Type} [Group G] {r : ℕ} (g : Fin r → G)
    (τ : hg2_Tri G r) (k : Fin 3) : hg2_Edge G r :=
  if k = 0 then hg2_face0 g τ else if k = 1 then hg2_face1 τ else hg2_face2 τ

/-- Face coordinates agree literally with their retained edge coordinates. -/
theorem peripheral_cell_face_edge {G T : Type} [Group G] [TopologicalSpace T]
    {r : ℕ} {g : Fin r → G} (F : hg8_DeltaMap g T)
    (τ : hg2_Tri G r) (k : Fin 3) (t : unitInterval) :
    F.tri τ (hg8_facePt k t) = F.edge (peripheralCellFace g τ k) t := by
  fin_cases k
  · exact DFunLike.congr_fun (F.faces τ).1 t
  · exact DFunLike.congr_fun (F.faces τ).2.1 t
  · exact DFunLike.congr_fun (F.faces τ).2.2 t

end HodgeLean.Foundations.Program.G34Native
