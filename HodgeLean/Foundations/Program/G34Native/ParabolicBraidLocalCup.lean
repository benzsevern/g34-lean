module

public import HodgeLean.Foundations.Program.G34Native.ParabolicBraidCoordinates
public import HodgeLean.Foundations.Program.G34Native.ParabolicComponentTransport

@[expose] public section

/-! # The two-slot cup identity for an adjacent Hurwitz move -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- Conjugating an isometry by another isometry preserves the same fibre pairing.
Source: Bourbaki, Algebra, Ch. IX, §1; Dettweiler–Wewers (2006), §2. -/
theorem parabolicBraid_conjugate_isometry (A B : V ≃ₗ[K] V)
    (H : V →ₗ⋆[K] V →ₗ[K] K)
    (hA : ∀ x y, H (A x) (A y) = H x y) (hB : ∀ x y, H (B x) (B y) = H x y)
    (x y : V) :
    H ((A.symm.trans (B.trans A)) x) ((A.symm.trans (B.trans A)) y) = H x y := by
  simp only [LinearEquiv.trans_apply]
  rw [hA, hB]
  simpa only [LinearEquiv.apply_symm_apply] using (hA (A.symm x) (A.symm y)).symm

/-- After cancelling the incoming-prefix terms using the pair relation, the two affected
cup summands are unchanged. This identity retains both local fixed-space contributions.
Source: G34 v1.5, Lemma 7.2; Dettweiler–Wewers (2006), §2, adjacent braid action. -/
theorem parabolicBraid_local_cup (A B : V ≃ₗ[K] V)
    (H : V →ₗ⋆[K] V →ₗ[K] K)
    (hA : ∀ x y, H (A x) (A y) = H x y) (hB : ∀ x y, H (B x) (B y) = H x y)
    (u v s t : V) :
    let C := A.symm.trans (B.trans A)
    let U := u - A u + A v
    let S := s - A s + A t
    H U (S - C S) + H (U - C U) (C (s - A s)) =
      H (u - A u) (A (t - B t)) + H v (t - B t) := by
  intro C U S
  have hC := parabolicBraid_conjugate_isometry A B H hA hB
  have hr : (S - C S) + C (s - A s) = (s - A s) + A (t - B t) :=
    parabolicBraid_pair_relation A B s t
  calc
    _ = H U ((S - C S) + C (s - A s)) - H (C U) (C (s - A s)) := by
      simp only [map_add, map_sub, LinearMap.sub_apply]
      ring
    _ = H U ((s - A s) + A (t - B t)) - H U (s - A s) := by rw [hr, hC]
    _ = H U (A (t - B t)) := by rw [map_add]; ring
    _ = H (u - A u) (A (t - B t)) + H (A v) (A (t - B t)) := by
      change H ((u - A u) + A v) _ = _
      rw [map_add, LinearMap.add_apply]
    _ = _ := by rw [hA]

#print axioms parabolicBraid_conjugate_isometry
#print axioms parabolicBraid_local_cup
end HodgeLean.Foundations.Program.G34Native
