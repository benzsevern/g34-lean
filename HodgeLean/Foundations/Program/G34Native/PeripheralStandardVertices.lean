module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardRegularArcs

@[expose] public section

/-! # Coordinates of the standard sphere vertices -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- The two regular vertices and every branch vertex have their prescribed coordinates. -/
theorem peripheral_standard_vertex_coordinates (n : ℕ) :
    (peripheralStandardDelta n).vert (Sum.inl ()) = ((mr_basePoint : ℂ) : OnePoint ℂ) ∧
      (peripheralStandardDelta n).vert (Sum.inr (Sum.inl ())) =
        ((hg3_bottom : ℂ) : OnePoint ℂ) ∧
      ∀ (i : Fin (n + 2)) (c : Unit ⧸ Subgroup.zpowers (1 : Unit)),
        (peripheralStandardDelta n).vert (Sum.inr (Sum.inr ⟨i, c⟩)) =
          peripheralStandardBranch n i := by
  constructor
  · simp [peripheralStandardDelta, liftedDeltaMap, liftedVert, peripheralStandardTriangle,
      hg5_wedge, mr_basePoint, mr_centre]
  constructor
  · simp [peripheralStandardDelta, liftedDeltaMap, liftedVert, peripheralStandardTriangle,
      hg5_wedge, hg3_bottom, mr_centre]
    ring
  intro i c
  by_cases hi : i.val < n + 1
  · simp [peripheralStandardDelta, liftedDeltaMap, liftedVert, peripheralStandardTriangle,
      peripheralStandardBranch, hi, hg5_wedge]
    ring
  · simp [peripheralStandardDelta, liftedDeltaMap, liftedVert, peripheralStandardTriangle,
      peripheralStandardBranch, hi, peripheralStandardCone, hg5_coneFun, hg5_chartInv_zero]

/-- The two regular vertices are distinct and avoid every standard mark. -/
theorem peripheral_standard_regular_vertices (n : ℕ) :
    ((mr_basePoint : ℂ) : OnePoint ℂ) ≠ ((hg3_bottom : ℂ) : OnePoint ℂ) ∧
      ((mr_basePoint : ℂ) : OnePoint ℂ) ∉ Set.range (peripheralStandardBranch n) ∧
      ((hg3_bottom : ℂ) : OnePoint ℂ) ∉ Set.range (peripheralStandardBranch n) := by
  have h0 : peripheralStandardArc n ⟨0, by omega⟩ 0 = ((mr_basePoint : ℂ) : OnePoint ℂ) := by
    norm_num [peripheralStandardArc, hg5_face_apply, hg5_wedge, mr_basePoint, mr_centre]
  have h1 : peripheralStandardArc n ⟨0, by omega⟩ 1 = ((hg3_bottom : ℂ) : OnePoint ℂ) := by
    norm_num [peripheralStandardArc, hg5_face_apply, hg5_wedge, hg3_bottom, mr_centre]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have him := congrArg Complex.im (OnePoint.coe_injective h)
    norm_num [mr_basePoint, hg3_bottom, mr_centre] at him
  · simpa only [h0] using peripheral_standard_arc_avoids n ⟨0, by omega⟩ 0
  · simpa only [h1] using peripheral_standard_arc_avoids n ⟨0, by omega⟩ 1

/-- The entire standard vertex map is injective, including its inertia-coset vertices. -/
theorem peripheral_standard_vertices_injective (n : ℕ) :
    Function.Injective (peripheralStandardDelta n).vert := by
  have hc := peripheral_standard_vertex_coordinates n
  obtain ⟨hne, htop, hbottom⟩ := peripheral_standard_regular_vertices n
  rintro (⟨⟩ | ⟨⟩ | ⟨i, c⟩) (⟨⟩ | ⟨⟩ | ⟨j, d⟩) h <;>
    simp only [hc.1, hc.2.1, hc.2.2] at h
  · rfl
  · exact False.elim (hne h)
  · exact False.elim (htop ⟨j, h.symm⟩)
  · exact False.elim (hne h.symm)
  · rfl
  · exact False.elim (hbottom ⟨j, h.symm⟩)
  · exact False.elim (htop ⟨i, h⟩)
  · exact False.elim (hbottom ⟨i, h⟩)
  · have hij := peripheral_standard_branch_injective n h
    subst j
    have hcd : c = d := by
      refine Quotient.inductionOn₂' c d ?_
      rintro ⟨⟩ ⟨⟩
      rfl
    subst d
    rfl

#print axioms peripheral_standard_vertices_injective
#print axioms peripheral_standard_regular_vertices
#print axioms peripheral_standard_vertex_coordinates

end HodgeLean.Foundations.Program.G34Native
