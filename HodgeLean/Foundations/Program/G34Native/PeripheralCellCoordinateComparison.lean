module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCellFaces

@[expose] public section

/-! # Coordinate identifications in retained sphere cell decompositions -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

variable {r : ℕ} {b d : Fin r → OnePoint ℂ}
  {y : {z : OnePoint ℂ // z ∉ Set.range b}}
  {z : {w : OnePoint ℂ // w ∉ Set.range d}}
  {δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
  {ε : Fin r → FundamentalGroup ((Set.range d)ᶜ : Set (OnePoint ℂ)) z}

/-- Edge-coordinate identifications depend only on the retained combinatorial
endpoints, not on the sphere in which the cells are embedded.
Source: Hatcher, Algebraic Topology, §2.2, regular cell characteristic maps. -/
theorem peripheral_cell_edge_eq_transfer (C : PeripheralBaseCells b y δ)
    (D : PeripheralBaseCells d z ε) (e f : hg2_Edge Unit r) (s t : unitInterval)
    (h : C.base.edge e s = C.base.edge f t) : D.base.edge e s = D.base.edge f t := by
  have hinterior (e : hg2_Edge Unit r) (s : unitInterval) (hs : s ∉ hg8_Iends)
      (v : hg2_Vert (fun _ : Fin r => (1 : Unit))) :
      C.base.edge e s ≠ C.base.vert v := by
    intro hv
    apply C.edge_cells.int e s hs
    change C.base.edge e s ∈ hg8_skel0 C.base
    exact ⟨v, hv.symm⟩
  by_cases hs : s ∈ hg8_Iends
  · by_cases ht : t ∈ hg8_Iends
    · change s = 0 ∨ s = 1 at hs
      change t = 0 ∨ t = 1 at ht
      rcases hs with rfl | rfl
      · rcases ht with rfl | rfl
        · rw [(C.base.ends e).1, (C.base.ends f).1] at h
          rw [(D.base.ends e).1, (D.base.ends f).1, C.injective_vertices h]
        · rw [(C.base.ends e).1, (C.base.ends f).2] at h
          rw [(D.base.ends e).1, (D.base.ends f).2, C.injective_vertices h]
      · rcases ht with rfl | rfl
        · rw [(C.base.ends e).2, (C.base.ends f).1] at h
          rw [(D.base.ends e).2, (D.base.ends f).1, C.injective_vertices h]
        · rw [(C.base.ends e).2, (C.base.ends f).2] at h
          rw [(D.base.ends e).2, (D.base.ends f).2, C.injective_vertices h]
    · change s = 0 ∨ s = 1 at hs
      rcases hs with rfl | rfl
      · exact False.elim (hinterior f t ht _ (h.symm.trans (C.base.ends e).1))
      · exact False.elim (hinterior f t ht _ (h.symm.trans (C.base.ends e).2))
  · by_cases ht : t ∈ hg8_Iends
    · change t = 0 ∨ t = 1 at ht
      rcases ht with rfl | rfl
      · exact False.elim (hinterior e s hs _ (h.trans (C.base.ends f).1))
      · exact False.elim (hinterior e s hs _ (h.trans (C.base.ends f).2))
    · have hef := C.edge_cells.disj e f s t hs ht (Subtype.ext h)
      subst f
      have hst := (C.edge_cells.emb e).injective (Subtype.ext h)
      subst t
      rfl

/-- Every boundary coordinate is a point on one retained model face. -/
theorem peripheral_cell_boundary_face (a : StdSimplex ℝ (Fin 3)) (ha : a ∈ hg8_bd) :
    ∃ k : Fin 3, ∃ t : unitInterval, hg8_facePt k t = a := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨u, hu⟩ := hg8_face_preimage a k hk
  refine ⟨k, StdSimplex.homeomorphI u, ?_⟩
  dsimp only [hg8_facePt]
  rw [StdSimplex.homeomorphI.symm_apply_apply]
  exact hu

/-- Matching triangular coordinates have the same identifications in any two
retained sphere cell decompositions, including all boundary intersections. -/
theorem peripheral_cell_triangle_eq_transfer (C : PeripheralBaseCells b y δ)
    (D : PeripheralBaseCells d z ε) (τ υ : hg2_Tri Unit r)
    (u v : StdSimplex ℝ (Fin 3)) (h : C.base.tri τ u = C.base.tri υ v) :
    D.base.tri τ u = D.base.tri υ v := by
  by_cases hu : u ∈ hg8_bd
  · have hv : v ∈ hg8_bd := by
      by_contra hv
      apply C.triangle_cells.int υ v hv
      rw [← h]
      exact C.triangle_cells.bdry τ u hu
    obtain ⟨i, s, rfl⟩ := peripheral_cell_boundary_face u hu
    obtain ⟨j, t, rfl⟩ := peripheral_cell_boundary_face v hv
    rw [peripheral_cell_face_edge, peripheral_cell_face_edge] at h ⊢
    exact peripheral_cell_edge_eq_transfer C D _ _ _ _ h
  · have hv : v ∉ hg8_bd := by
      intro hv
      apply C.triangle_cells.int τ u hu
      rw [h]
      exact C.triangle_cells.bdry υ v hv
    have hτυ := C.triangle_cells.disj τ υ u v hu hv h
    subst υ
    have huv := (C.triangle_cells.emb τ).injective h
    subst v
    rfl

end HodgeLean.Foundations.Program.G34Native
