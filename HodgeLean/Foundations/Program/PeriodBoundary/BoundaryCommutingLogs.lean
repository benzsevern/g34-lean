module

public import HodgeLean.Foundations.Program.MonodromyLinearProofs

@[expose] public section

/-!
# Commuting boundary logarithms

Finite logarithms retain the commutation of coordinate monodromies.
-/
noncomputable section
namespace HodgeLean.Foundations.Program

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Commutation with an operator passes to its finite logarithm.
Source: Schmid, Invent. Math. 22 (1973), §4, finite unipotent logarithms.
-/
theorem boundary_commute_log_right {A B : Module.End K V} (h : Commute A B) :
    Commute A (e1_logUnipotent B) := by
  unfold e1_logUnipotent
  apply Commute.sum_right
  intro j _
  exact ((h.sub_right (Commute.one_right A)).pow_right (j + 1)).smul_right _

/-- Coordinate monodromies that commute have commuting finite logarithms.
Source: Schmid, Invent. Math. 22 (1973), §4, commuting monodromy logarithms.
-/
theorem boundary_commute_logs {A B : Module.End K V} (h : Commute A B) :
    Commute (e1_logUnipotent A) (e1_logUnipotent B) := by
  exact (boundary_commute_log_right (boundary_commute_log_right h).symm).symm

/-- The logarithms of unipotent commuting coordinate monodromies are nilpotent and commute.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
theorem boundary_coordinate_logs [Module.Finite K V] {ι : Type*} (T : ι → Module.End K V)
    (hT : ∀ i, IsNilpotent (T i - 1))
    (hc : Pairwise (fun i j ↦ Commute (T i) (T j))) :
    (∀ i, IsNilpotent (e1_logUnipotent (T i))) ∧
      Pairwise (fun i j ↦ Commute (e1_logUnipotent (T i)) (e1_logUnipotent (T j))) := by
  exact ⟨fun i ↦ e1_logUnipotent_isNilpotent_aux (hT i),
    fun i j hij ↦ boundary_commute_logs (hc hij)⟩

end HodgeLean.Foundations.Program
