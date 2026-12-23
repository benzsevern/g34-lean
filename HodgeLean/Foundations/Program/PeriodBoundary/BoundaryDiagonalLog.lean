module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCommutingLogs

@[expose] public section

/-! # The logarithm of simultaneous commuting transport -/
noncomputable section
namespace HodgeLean.Foundations.Program

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [Module.Finite K V]

local instance : Module ℚ (Module.End K V) :=
  Module.compHom _ ((algebraMap K (Module.End K V)).comp (algebraMap ℚ K))

/-- Finite exponential commutes with the operator being exponentiated.
Source: Schmid, Invent. Math. 22 (1973), §4 (finite exponential).
-/
theorem boundary_commute_exp (N : Module.End K V) : Commute N (e1_expNil N) := by
  unfold e1_expNil
  apply Commute.sum_right
  intro j _
  exact ((Commute.refl N).pow_right j).smul_right _

/-- The finite logarithm recovers a nilpotent operator from its exponential.
Source: Schmid, Invent. Math. 22 (1973), §4 (unipotent exponential and logarithm).
-/
theorem boundary_log_exp {N : Module.End K V} (hN : IsNilpotent N) :
    e1_logUnipotent (e1_expNil N) = N := by
  have hu : IsNilpotent (e1_expNil N - 1) := by
    rw [e1_la1_expNil_eq_exp hN]
    exact IsNilpotent.isNilpotent_exp_sub_one hN
  have hl := e1_logUnipotent_isNilpotent_aux hu
  apply e1_la2_exp_injective_of_commute
    (boundary_commute_log_right (boundary_commute_exp N)).symm hl hN
  rw [← e1_la1_expNil_eq_exp hl, e1_expNil_logUnipotent_aux hu,
    e1_la1_expNil_eq_exp hN]

/-- For commuting nilpotent operators the finite exponential takes sums to products.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
theorem boundary_exp_add {N M : Module.End K V} (hc : Commute N M)
    (hN : IsNilpotent N) (hM : IsNilpotent M) :
    e1_expNil (N + M) = e1_expNil N * e1_expNil M := by
  rw [e1_la1_expNil_eq_exp (hc.isNilpotent_add hN hM),
    e1_la1_expNil_eq_exp hN, e1_la1_expNil_eq_exp hM]
  exact IsNilpotent.exp_add_of_commute hc hN hM

/-- The logarithm of a product of two commuting unipotent monodromies is the sum of logs.
Source: Schmid, Invent. Math. 22 (1973), §4 (diagonal monodromy).
-/
theorem boundary_log_mul {A B : Module.End K V} (hc : Commute A B)
    (hA : IsNilpotent (A - 1)) (hB : IsNilpotent (B - 1)) :
    e1_logUnipotent (A * B) = e1_logUnipotent A + e1_logUnipotent B := by
  have hLA := e1_logUnipotent_isNilpotent_aux hA
  have hLB := e1_logUnipotent_isNilpotent_aux hB
  have hcomm := boundary_commute_logs hc
  have hsum := hcomm.isNilpotent_add hLA hLB
  have he : e1_expNil (e1_logUnipotent A + e1_logUnipotent B) = A * B := by
    rw [boundary_exp_add hcomm hLA hLB,
      e1_expNil_logUnipotent_aux hA, e1_expNil_logUnipotent_aux hB]
  rw [← he]
  exact boundary_log_exp hsum

end HodgeLean.Foundations.Program
