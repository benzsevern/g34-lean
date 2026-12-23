module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPunctureAvoidance
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardEdgeCoordinates
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardVertices

@[expose] public section

/-! # Regularity of open standard edges -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- An open edge avoids every puncture. -/
theorem peripheral_standard_open_edge_avoids (n : ℕ) (ε : hg2_Edge Unit (n + 2))
    (s : unitInterval) (hs : s ∈ Set.Ioo 0 1) :
    (peripheralStandardDelta n).edge ε s ∉ Set.range (peripheralStandardBranch n) := by
  have hs1 : (s : ℝ) < 1 := hs.2
  rcases ε with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
  · apply peripheral_standard_triangle_avoids n (Sum.inl (i, ()))
      (StdSimplex.map (2 : Fin 3).succAbove (StdSimplex.homeomorphI.symm s))
    simpa only [hg5_face_w1, Fin.reduceEq, ite_false] using hs1
  · apply peripheral_standard_triangle_avoids n (Sum.inl (i, ()))
      (StdSimplex.map (1 : Fin 3).succAbove (StdSimplex.homeomorphI.symm s))
    rw [hg5_face_w1]
    norm_num
  · apply peripheral_standard_triangle_avoids n (Sum.inl (i, ()))
      (StdSimplex.map (0 : Fin 3).succAbove (StdSimplex.homeomorphI.symm s))
    simp only [hg5_face_w1, Fin.reduceEq, ite_true]
    have h : 0 < (s : ℝ) := hs.1
    linarith

/-- The finite height of an open edge differs from both regular vertex heights. -/
theorem peripheral_standard_open_edge_heights (n : ℕ) (ε : hg2_Edge Unit (n + 2))
    (s : unitInterval) (hs : s ∈ Set.Ioo 0 1) :
    ∃ w : ℂ, (peripheralStandardDelta n).edge ε s = (w : OnePoint ℂ) ∧
      w.im ≠ 10 ∧ w.im ≠ -10 := by
  obtain ⟨w, hw, h⟩ := peripheral_standard_edge_coordinates n ε s hs
  refine ⟨w, hw, ?_⟩
  have hs0 : 0 < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have e1 : 10 < 10 / (1 - (s : ℝ)) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have e2 : 10 < 10 / (s : ℝ) := by rw [lt_div_iff₀ hs0]; linarith
  rcases ε with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ <;>
    dsimp only at h <;> (try split_ifs at h) <;> (try simp only [neg_div] at h) <;> casesm* _ ∧ _ <;>
    constructor <;> intro heq <;> linarith

/-- No open edge meets any of the actual standard vertices. -/
theorem peripheral_standard_open_edge_vertex_ne (n : ℕ) (ε : hg2_Edge Unit (n + 2))
    (s : unitInterval) (hs : s ∈ Set.Ioo 0 1)
    (v : hg2_Vert (fun _ : Fin (n + 2) => (1 : Unit))) :
    (peripheralStandardDelta n).edge ε s ≠ (peripheralStandardDelta n).vert v := by
  intro heq
  have hnm := peripheral_standard_open_edge_avoids n ε s hs
  obtain ⟨w, hw, htop, hbottom⟩ := peripheral_standard_open_edge_heights n ε s hs
  have hv := peripheral_standard_vertex_coordinates n
  rcases v with ⟨⟩ | ⟨⟩ | ⟨i, c⟩
  · rw [hv.1, hw] at heq
    have him := congrArg Complex.im (OnePoint.coe_injective heq)
    exact htop (by simpa [mr_basePoint, mr_centre] using him)
  · rw [hv.2.1, hw] at heq
    have him := congrArg Complex.im (OnePoint.coe_injective heq)
    exact hbottom (by simpa [hg3_bottom, mr_centre] using him)
  · exact hnm ⟨i, (hv.2.2 i c).symm.trans heq.symm⟩

#print axioms peripheral_standard_open_edge_avoids
#print axioms peripheral_standard_open_edge_heights
#print axioms peripheral_standard_open_edge_vertex_ne
end HodgeLean.Foundations.Program.G34Native
