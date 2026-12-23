module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardDeltaMap

@[expose] public section

/-! # Exact formulas for all standard characteristic edges -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Finite upper edges are the profile segments from the upper vertex to their mark. -/
theorem peripheral_standard_edge_E (n : ℕ) (i : Fin (n + 2)) (hi : i.val < n + 1)
    (t : unitInterval) :
    (peripheralStandardDelta n).edge (Sum.inl (i, ())) t =
      ((((-11 / 2 + (t : ℝ) * (peripheralStandardMark n ⟨i.val, hi⟩ + 11 / 2) : ℝ) : ℂ) +
        ((10 * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
  simp only [peripheralStandardDelta, liftedDeltaMap, liftedEdge, peripheralStandardTriangle,
    dif_pos hi, hg5_face_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    hg5_wedge_face2]

/-- Finite lower edges are the profile segments from their mark to the lower vertex. -/
theorem peripheral_standard_edge_H (n : ℕ) (i : Fin (n + 2)) (hi : i.val < n + 1)
    (t : unitInterval) :
    (peripheralStandardDelta n).edge (Sum.inr (Sum.inr (i, ()))) t =
      ((((-11 / 2 + (1 - (t : ℝ)) * (peripheralStandardMark n ⟨i.val, hi⟩ + 11 / 2) : ℝ) : ℂ) +
        ((-10 * (t : ℝ) : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
  simp only [peripheralStandardDelta, liftedDeltaMap, liftedEdge, peripheralStandardTriangle,
    dif_pos hi, hg5_face_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    hg5_wedge_face0]

/-- Every arc edge has its waist profile, including the outer arc. -/
theorem peripheral_standard_edge_F (n : ℕ) (i : Fin (n + 2)) (t : unitInterval) :
    (peripheralStandardDelta n).edge (Sum.inr (Sum.inl (i, ()))) t =
      ((((-11 / 2 + (peripheralStandardWaist n i + 11 / 2) *
        (1 - |1 - 2 * (t : ℝ)|) : ℝ) : ℂ) +
        ((10 * (1 - 2 * (t : ℝ)) : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
  have h := congrArg (fun f : C(unitInterval, OnePoint ℂ) => f t)
    (peripheral_standard_arc_faces n i).1
  change hg5_face (peripheralStandardTriangle n (Sum.inl (i, ()))) 1 t = _
  rw [h]
  simp only [peripheralStandardArc, hg5_face_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, hg5_wedge_face1]

/-- The upper exterior ray is independent of the fan width. -/
theorem peripheral_standard_edge_E_outer (n : ℕ) (i : Fin (n + 2))
    (hi : ¬ i.val < n + 1) (t : unitInterval) :
    (peripheralStandardDelta n).edge (Sum.inl (i, ())) t = hg5_edgeE 12 t := by
  simp only [peripheralStandardDelta, liftedDeltaMap, liftedEdge, peripheralStandardTriangle,
    dif_neg hi, hg5_face_apply, peripheralStandardCone, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, hg5_coneFun_face2, hg5_edgeE_12]

/-- The lower exterior ray is independent of the fan width. -/
theorem peripheral_standard_edge_H_outer (n : ℕ) (i : Fin (n + 2))
    (hi : ¬ i.val < n + 1) (t : unitInterval) :
    (peripheralStandardDelta n).edge (Sum.inr (Sum.inr (i, ()))) t = hg5_edgeH 12 t := by
  simp only [peripheralStandardDelta, liftedDeltaMap, liftedEdge, peripheralStandardTriangle,
    dif_neg hi, hg5_face_apply, peripheralStandardCone, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, hg5_coneFun_face0, hg5_edgeH_12]

#print axioms peripheral_standard_edge_E
#print axioms peripheral_standard_edge_H
#print axioms peripheral_standard_edge_F
#print axioms peripheral_standard_edge_E_outer
#print axioms peripheral_standard_edge_H_outer
end HodgeLean.Foundations.Program.G34Native
