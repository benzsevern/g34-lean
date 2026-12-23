module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryMarkedEndomorphisms
import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

theorem boundary_untwisted_stable_of_flat_aux {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (p : ℤ) (z₀ z : Fin n → ℍ)
    (hF : ∀ x ∈ V.F p (boundary_cover n z),
      (J (boundary_cover n z)).baseChange ℂ x ∈ V.F p (boundary_cover n z)) :
    ∀ x ∈ boundary_untwisted V z₀ z p,
      (J (boundary_cover n z₀)).baseChange ℂ x ∈ boundary_untwisted V z₀ z p := by
  letI := boundary_simplyConnected_pi (fun _ : Fin n ↦ ℍ)
  have hLifted : ∀ y ∈ boundary_lifted V z₀ z p,
      (J (boundary_cover n z₀)).baseChange ℂ y ∈ boundary_lifted V z₀ z p :=
    boundary_marking_stable_subspace V.L (boundary_cover n) J hJ z₀ z
      (V.F p (boundary_cover n z)) hF
  let J₀ := J (boundary_cover n z₀)
  have hLog (j : Fin n) : Commute
      (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap) J₀ := by
    let T := (boundary_monodromy V z₀ j).toLinearMap
    have hT : Commute J₀ T := by
      rw [commute_iff_eq]
      apply LinearMap.ext
      intro y
      exact (hJ (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)) y).symm
    change Commute (e1_monodromyLog T) J₀
    apply Commute.symm
    unfold e1_monodromyLog
    split
    · apply Commute.smul_right
      unfold e1_logUnipotent
      apply Commute.sum_right
      intro k _
      apply Commute.smul_right
      exact ((hT.pow_right _).sub_right (Commute.one_right J₀)).pow_right _
    · exact Commute.zero_right J₀
  let N := ∑ j, (z j : ℂ) •
    (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ
  have hN : Commute N (J₀.baseChange ℂ) := by
    apply Commute.sum_left
    intro j _
    apply Commute.smul_left
    rw [commute_iff_eq, ← LinearMap.baseChange_mul, (hLog j).eq, LinearMap.baseChange_mul]
  have hExp := LimitMixedHodgeTop2.commute_expNil hN
  intro x hx
  change x ∈ (boundary_lifted V z₀ z p).map (e1_expNil N) at hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  exact Submodule.mem_map.mpr ⟨J₀.baseChange ℂ y, hLifted y hy,
    LinearMap.congr_fun hExp.eq y⟩

theorem submodule_eq_sup_inf_eigenspaces_of_quadratic_aux {K M : Type*}
    [Field K] [AddCommGroup M] [Module K M]
    (A : Module.End K M) (a b : K) (hab : a ≠ b)
    (P : Submodule K M) (hP : ∀ x ∈ P, A x ∈ P)
    (hquad : ∀ x ∈ P, A (A x - b • x) = a • (A x - b • x)) :
    P = (P ⊓ A.eigenspace a) ⊔ (P ⊓ A.eigenspace b) := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro x hx
  let y := (a - b)⁻¹ • (A x - b • x)
  have hy : y ∈ P := P.smul_mem _ (P.sub_mem (hP x hx) (P.smul_mem b hx))
  have hay : A y = a • y := by
    change A ((a - b)⁻¹ • (A x - b • x)) = a • ((a - b)⁻¹ • (A x - b • x))
    rw [map_smul, hquad x hx, smul_comm]
  have hdiff : (a - b) • y = A x - b • x := by
    change (a - b) • ((a - b)⁻¹ • (A x - b • x)) = A x - b • x
    rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hab), one_smul]
  have hAx : A x = (a - b) • y + b • x := by
    rw [hdiff, sub_add_cancel]
  have hb : A (x - y) = b • (x - y) := by
    rw [map_sub, hay, hAx]
    module
  have hsum := Submodule.add_mem_sup
    (S := P ⊓ A.eigenspace a) (T := P ⊓ A.eigenspace b)
    ⟨hy, Module.End.mem_eigenspace_iff.mpr hay⟩
    ⟨P.sub_mem hx hy, Module.End.mem_eigenspace_iff.mpr hb⟩
  rw [← add_sub_assoc, add_sub_cancel_left] at hsum
  exact hsum

#print axioms boundary_untwisted_stable_of_flat_aux
#print axioms submodule_eq_sup_inf_eigenspaces_of_quadratic_aux

end HodgeLean.Foundations.Program
