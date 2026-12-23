module

public import HodgeLean.Foundations.Motives.CorrespondenceTrace

@[expose] public section

/-! # Complementary pairings at the endpoints of the grading
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Every functional on degree zero is represented by a unique top-degree class. -/
theorem perfect_pairing_right_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) :
    ∀ l : HQ X 0 →ₗ[ℚ] ℚ, ∃! a : HQ X (2 * n),
      ∀ b : HQ X 0, pairing X n n 0 (by omega) a b = l b := by
  intro l
  let u : HQ X 0 := cupUnit X
  let e0 := cupProductOf_zeroEquiv X
  obtain ⟨I, hI⟩ := exists_normalized_top_coordinate X n hX
  let a := I.symm (l u)
  have ha : trace X n a = l u := by
    rw [← eq_trace_of_point_normalization X n hX I.toLinearMap hI]
    exact I.apply_symm_apply _
  have hscalar (b : HQ X 0) : b = e0.symm b • u := (e0.apply_symm_apply b).symm
  have hprop (b : HQ X 0) : pairing X n n 0 (by omega) a b = l b := by
    rw [hscalar b]
    change trace X n (((cupProductOf X).cup (Nat.add_zero (2 * n)) a)
      (e0.symm b • u)) = l (e0.symm b • u)
    have hunit : ((cupProductOf X).cup (Nat.add_zero (2 * n)) a) u = a :=
      (cupProductOf X).cup_one a
    have hcup : ((cupProductOf X).cup (Nat.add_zero (2 * n)) a) (e0.symm b • u) =
        e0.symm b • a :=
      (((cupProductOf X).cup (Nat.add_zero (2 * n)) a).map_smul (e0.symm b) u).trans
        (congrArg (fun x : HQ X (2 * n) => e0.symm b • x) hunit)
    calc
      _ = trace X n (e0.symm b • a) := congrArg (trace X n) hcup
      _ = e0.symm b • trace X n a := (trace X n).map_smul _ _
      _ = e0.symm b • l u := congrArg (fun t : ℚ => e0.symm b • t) ha
      _ = l (e0.symm b • u) := (l.map_smul _ _).symm
  refine ⟨a, hprop, fun b hb => ?_⟩
  apply trace_injective X n hX
  have hbtrace : trace X n b = l u := by
    simpa only [pairing, u, cupUnit, (cupProductOf X).cup_one] using hb u
  exact hbtrace.trans ha.symm

/-- Every functional on top degree is represented by a unique degree-zero class. -/
theorem perfect_pairing_left_zero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : dim X.left = n) :
    ∀ l : HQ X (2 * n) →ₗ[ℚ] ℚ, ∃! a : HQ X 0,
      ∀ b : HQ X (2 * n), pairing X n 0 n (by omega) a b = l b := by
  intro l
  let u : HQ X 0 := cupUnit X
  let e0 := cupProductOf_zeroEquiv X
  obtain ⟨I, hI⟩ := exists_normalized_top_coordinate X n hX
  let v := I.symm 1
  have hIv : I v = 1 := I.apply_symm_apply _
  have htI (b : HQ X (2 * n)) : trace X n b = I b :=
    congrArg (fun t : HQ X (2 * n) →ₗ[ℚ] ℚ => t b)
      (eq_trace_of_point_normalization X n hX I.toLinearMap hI).symm
  have hv : trace X n v = 1 := (htI v).trans hIv
  have hrep (b : HQ X (2 * n)) : b = I b • v := by
    apply I.injective
    rw [map_smul, hIv, smul_eq_mul, mul_one]
  have hl (b : HQ X (2 * n)) : l b = I b • l v :=
    (congrArg l (hrep b)).trans (l.map_smul _ _)
  have hscalar (b : HQ X 0) : b = e0.symm b • u := (e0.apply_symm_apply b).symm
  have hcup (r : ℚ) (b : HQ X (2 * n)) :
      ((cupProductOf X).cup (Nat.zero_add (2 * n))) (r • u) b = r • b := by
    have hunit : ((cupProductOf X).cup (Nat.zero_add (2 * n))) u b = b :=
      (cupProductOf X).one_cup b
    calc
      _ = (r • ((cupProductOf X).cup (Nat.zero_add (2 * n))) u) b :=
        congrArg (fun f : HQ X (2 * n) →ₗ[ℚ] HQ X (2 * n) => f b)
          (((cupProductOf X).cup (Nat.zero_add (2 * n))).map_smul r u)
      _ = r • (((cupProductOf X).cup (Nat.zero_add (2 * n))) u b) := rfl
      _ = r • b := congrArg (fun x : HQ X (2 * n) => r • x) hunit
  have hpair (r : ℚ) (b : HQ X (2 * n)) :
      pairing X n 0 n (by omega) (r • u) b = r • trace X n b := by
    change trace X n (((cupProductOf X).cup (Nat.zero_add (2 * n))) (r • u) b) = _
    exact (congrArg (trace X n) (hcup r b)).trans ((trace X n).map_smul _ _)
  refine ⟨l v • u, fun b => ?_, fun c hc => ?_⟩
  · rw [hpair, htI]
    exact (mul_comm (l v) (I b)).trans (hl b).symm
  · have hcoeff := hc v
    rw [hscalar c, hpair, hv, smul_eq_mul, mul_one] at hcoeff
    rw [hscalar c, hcoeff]

end HodgeLean.Foundations.Motives
