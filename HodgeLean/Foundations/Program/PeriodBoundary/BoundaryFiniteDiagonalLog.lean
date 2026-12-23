module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryDiagonalLog

@[expose] public section

/-! # Finite simultaneous monodromy, with retained multiplication order -/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [Module.Finite K V]

local instance : Module ℚ (Module.End K V) :=
  Module.compHom _ ((algebraMap K (Module.End K V)).comp (algebraMap ℚ K))

/-- Commutation with each term gives commutation with their sum.
Source: Schmid, Invent. Math. 22 (1973), §4, commuting logarithms.
-/
theorem boundary_commute_list_sum (A : Module.End K V) (l : List (Module.End K V))
    (hc : ∀ B ∈ l, Commute A B) : Commute A l.sum := by
  induction l with
  | nil => exact Commute.zero_right A
  | cons B l ih =>
    exact (hc B (by simp only [List.mem_cons, true_or])).add_right
      (ih fun C hC ↦ hc C (List.mem_cons_of_mem B hC))

/-- A finite sum of commuting nilpotent logarithms is nilpotent.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
theorem boundary_nilpotent_list_sum (l : List (Module.End K V))
    (hn : ∀ A ∈ l, IsNilpotent A)
    (hc : ∀ A ∈ l, ∀ B ∈ l, Commute A B) : IsNilpotent l.sum := by
  induction l with
  | nil => exact IsNilpotent.zero
  | cons A l ih =>
    have hA := hn A (List.mem_cons_self ..)
    have hL := ih (fun B hB ↦ hn B (List.mem_cons_of_mem A hB))
      (fun B hB C hC ↦ hc B (List.mem_cons_of_mem A hB)
        C (List.mem_cons_of_mem A hC))
    exact (boundary_commute_list_sum A l (fun B hB ↦
      hc A (List.mem_cons_self ..) B (List.mem_cons_of_mem A hB))).isNilpotent_add hA hL

/-- Simultaneous exponential as an ordered product of the individual exponentials.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_exp_list_sum (l : List (Module.End K V))
    (hn : ∀ A ∈ l, IsNilpotent A)
    (hc : ∀ A ∈ l, ∀ B ∈ l, Commute A B) :
    e1_expNil l.sum = (l.map e1_expNil).prod := by
  induction l with
  | nil =>
    simp only [List.sum_nil, List.map_nil, List.prod_nil]
    rw [e1_la1_expNil_eq_exp IsNilpotent.zero, IsNilpotent.exp_zero]
  | cons A l ih =>
    have hnL : ∀ B ∈ l, IsNilpotent B := fun B hB ↦ hn B (List.mem_cons_of_mem A hB)
    have hcL : ∀ B ∈ l, ∀ C ∈ l, Commute B C := fun B hB C hC ↦
      hc B (List.mem_cons_of_mem A hB) C (List.mem_cons_of_mem A hC)
    rw [List.sum_cons, boundary_exp_add
      (boundary_commute_list_sum A l (fun B hB ↦
        hc A (List.mem_cons_self ..) B (List.mem_cons_of_mem A hB)))
      (hn A (List.mem_cons_self ..)) (boundary_nilpotent_list_sum l hnL hcL),
      ih hnL hcL]
    rfl

/-- Diagonal unipotent transport has logarithm equal to the sum of the coordinate logs.
The list retains the coordinate order; commutation makes that order immaterial algebraically.
Source: Schmid, Invent. Math. 22 (1973), §4 (restriction to the diagonal).
-/
theorem boundary_log_list_prod (l : List (Module.End K V))
    (hu : ∀ A ∈ l, IsNilpotent (A - 1))
    (hc : ∀ A ∈ l, ∀ B ∈ l, Commute A B) :
    e1_logUnipotent l.prod = (l.map e1_logUnipotent).sum := by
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
    rw [boundary_exp_list_sum _ hn hcomm]
    congr 1
    rw [List.map_map]
    calc
      _ = l.map id := List.map_congr_left (fun A hA ↦
        e1_expNil_logUnipotent_aux (hu A hA))
      _ = l := List.map_id l
  rw [← he]
  exact boundary_log_exp (boundary_nilpotent_list_sum _ hn hcomm)

end HodgeLean.Foundations.Program
