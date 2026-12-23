module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDiagonalVHS
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualMonodromy
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProductTransport
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFiniteDiagonalLog

@[expose] public section

/-! # Actual diagonal transport and logarithm -/
noncomputable section
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- The actual diagonal monodromy is the ordered product of the coordinate monodromies,
with the same reference fibre used in B's simultaneous untwist.
Source: Schmid, Invent. Math. 22 (1973), §4; Hatcher, Proposition 1.12.
-/
theorem boundary_diagonal_T {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (z₀ : ℍ) :
    (List.ofFn fun j : Fin n ↦ (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap).prod =
      e1_T (boundary_diagonalVHS V hw h0) z₀ := by
  have h := boundary_product_transport n (V.L.pullback (boundary_product_punctured n))
    (fun _ ↦ e1_cover z₀) (fun _ ↦ Path.Homotopic.Quotient.mk (e1_loop z₀))
  have hp : (Path.Homotopic.pi (fun _ : Fin n ↦
      Path.Homotopic.Quotient.mk (e1_loop z₀))).map (boundary_product_punctured n) =
      (Path.Homotopic.Quotient.mk (e1_loop z₀)).map (boundary_diagonalDisc n) := by
    rw [Path.Homotopic.pi_lift, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map]
    exact eq_of_heq (Path.Homotopic.hpath_hext (fun t ↦ rfl))
  have ht := congrArg (fun δ ↦ (V.L.transport δ).toLinearMap) hp
  simp only [boundary_coordinateT_actual, d1_LocalSystem.pullback_transport] at h
  exact h.trans ht

/-- A finite product of commuting unipotent operators is unipotent.
Source: Bourbaki, Groupes et algèbres de Lie, ch. II, §6, no. 1.
-/
theorem boundary_unipotent_list_prod {H : Type*} [AddCommGroup H] [Module ℚ H]
    [Module.Finite ℚ H] (l : List (Module.End ℚ H))
    (hu : ∀ A ∈ l, IsNilpotent (A - 1))
    (hc : ∀ A ∈ l, ∀ B ∈ l, Commute A B) : IsNilpotent (l.prod - 1) := by
  have hn : ∀ A ∈ l.map e1_logUnipotent, IsNilpotent A := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
    exact e1_logUnipotent_isNilpotent_aux (hu B hB)
  have hcomm : ∀ A ∈ l.map e1_logUnipotent, ∀ B ∈ l.map e1_logUnipotent,
      Commute A B := by
    intro A hA B hB
    obtain ⟨A', hA', rfl⟩ := List.mem_map.mp hA
    obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hB
    exact boundary_commute_logs (hc A' hA' B' hB')
  have he : e1_expNil (l.map e1_logUnipotent).sum = l.prod := by
    rw [boundary_exp_list_sum _ hn hcomm, List.map_map]
    congr 1
    calc
      _ = l.map id := List.map_congr_left (fun A hA ↦ e1_expNil_logUnipotent_aux (hu A hA))
      _ = l := List.map_id l
  rw [← he, e1_la1_expNil_eq_exp (boundary_nilpotent_list_sum _ hn hcomm)]
  exact IsNilpotent.isNilpotent_exp_sub_one (boundary_nilpotent_list_sum _ hn hcomm)

/-- E1's diagonal logarithm is the sum of the actual coordinate logarithms.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_diagonal_N {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (z₀ : ℍ)
    (hu : ∀ j, IsNilpotent ((boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap - 1)) :
    e1_N (boundary_diagonalVHS V hw h0) z₀ =
      ∑ j, e1_monodromyLog (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap := by
  let l := List.ofFn fun j : Fin n ↦ (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap
  have hul : ∀ A ∈ l, IsNilpotent (A - 1) := by
    intro A hA
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
    exact hu j
  have hcl : ∀ A ∈ l, ∀ B ∈ l, Commute A B := by
    intro A hA B hB
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hB
    exact boundary_actual_monodromy_commute V _ i j
  have he : e1_monodromyLog l.prod = e1_logUnipotent l.prod := by
    have h := e1_monodromyLog_eq (K := ℚ) (T := l.prod) (m := 1) one_pos
      (by simpa only [pow_one] using boundary_unipotent_list_prod l hul hcl)
    calc
      _ = _ := h
      _ = _ := by ext x; simp
  have hj : ∀ j, e1_monodromyLog (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap =
      e1_logUnipotent (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap := by
    intro j
    have h := e1_monodromyLog_eq (K := ℚ) (T := (boundary_monodromy V (fun _ ↦ z₀) j).toLinearMap)
      (m := 1) one_pos (by simpa only [pow_one] using hu j)
    calc
      _ = _ := h
      _ = _ := by ext x; simp
  rw [e1_N, ← boundary_diagonal_T V hw h0 z₀]
  exact he.trans ((boundary_log_list_prod l hul hcl).trans (by
    simp only [l, List.map_ofFn, List.sum_ofFn, Function.comp_def, hj]))

end HodgeLean.Foundations.Program
