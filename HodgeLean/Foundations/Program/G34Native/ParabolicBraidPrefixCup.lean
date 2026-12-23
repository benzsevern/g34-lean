module

public import HodgeLean.Foundations.Program.G34Native.ParabolicBraidQuotient

@[expose] public section

/-! # The two cup summands with an arbitrary incoming prefix -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- The local cup identity with the full incoming cocycle value and prefix action retained.
Source: Dettweiler–Wewers (2006), §2; `parabolicBraid_local_cup`. -/
theorem parabolicBraid_prefix_cup (A B : V ≃ₗ[K] V) (P : V →ₗ[K] V)
    (H : V →ₗ⋆[K] V →ₗ[K] K)
    (hA : ∀ x y, H (A x) (A y) = H x y)
    (hB : ∀ x y, H (B x) (B y) = H x y)
    (hP : ∀ x y, H (P x) (P y) = H x y) (f u v s t : V) :
    let C := A.symm.trans (B.trans A)
    let U := u - A u + A v
    let S := s - A s + A t
    H (f + P U) (P (S - C S)) +
      H (f + P (U - C U) + P (C u)) (P (C (s - A s))) =
      H (f + P u) (P (s - A s)) +
        H (f + P (u - A u) + P (A v)) (P (A (t - B t))) := by
  intro C U S
  have hC := parabolicBraid_conjugate_isometry A B H hA hB
  have hl := parabolicBraid_local_cup A B H hA hB u v s t
  have hp := congrArg (fun z => H f (P z)) (parabolicBraid_pair_relation A B s t)
  change H f (P ((S - C S) + C (s - A s))) =
    H f (P ((s - A s) + A (t - B t))) at hp
  simp only [map_add] at hp
  change H U (S - C S) + H (U - C U) (C (s - A s)) =
    H (u - A u) (A (t - B t)) + H v (t - B t) at hl
  have hc : H (C u) (C (s - A s)) = H u (s - A s) := hC _ _
  simp only [map_add, LinearMap.add_apply, hP, hc, hA]
  linear_combination hp + hl

#print axioms parabolicBraid_prefix_cup
end HodgeLean.Foundations.Program.G34Native
