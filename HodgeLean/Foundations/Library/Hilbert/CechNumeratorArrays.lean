module

public import HodgeLean.Foundations.Library.Hilbert.CechUniformCocycles
public import HodgeLean.Foundations.Library.Hilbert.CechFiniteKoszul

@[expose] public section

/-! # Ordered Čech numerator arrays indexed by finite coordinate sets -/
noncomputable section
open ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Extend an increasing-tuple array by zero away from its cardinality. -/
def nativeNumeratorArray {n i : ℕ} {M : Type*} [Zero M] (m : Idx n i → M)
    (S : Finset (Fin (n + 1))) : M :=
  if hS : S.card = i + 1 then m (Twist.altOfFinset S hS) else 0

theorem nativeNumeratorArray_img {n i : ℕ} {M : Type*} [Zero M]
    (m : Idx n i → M) (s : Idx n i) : nativeNumeratorArray m (Idx.img n s) = m s := by
  classical
  rw [nativeNumeratorArray, dif_pos (Idx.card_img n s)]
  congr 1
  apply Twist.idx_eq_of_img
  exact Twist.img_altOfFinset _ _

theorem nativeNumeratorArray_off_card {n i : ℕ} {M : Type*} [Zero M]
    (m : Idx n i → M) (S : Finset (Fin (n + 1))) (hS : S.card ≠ i + 1) :
    nativeNumeratorArray m S = 0 := by exact dif_neg hS

/-- Increasing-tuple position agrees with the finite-set incidence sign. -/
theorem finiteCechSign_idx {n i : ℕ} (s : Idx n i) (j : Fin (i + 1)) :
    finiteCechSign (R := ℂ) (Idx.img n s) (s.1 j) = (-1 : ℂ) ^ (j : ℕ) := by
  unfold finiteCechSign
  have h := Twist.altPos_eq_card s (s.1 j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [Twist.altPos_val] at h
  rw [← h]

/-- Checked: the finite-set numerator differential is exactly the native
increasing-tuple alternating sum, including its orientation signs.
Source: Hartshorne III.4, the ordered Čech complex. -/
theorem nativeNumeratorArray_differential {n i : ℕ} (D : GradedModule ℂ n)
    (A : Fin (n + 1) → D.M →ₗ[ℂ] D.M) (m : Idx n i → D.M) (s : Idx n (i + 1)) :
    (∑ j ∈ Idx.img n s, finiteCechSign (R := ℂ) (Idx.img n s) j •
      A j (nativeNumeratorArray m ((Idx.img n s).erase j))) =
    ∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) • A (s.1 j) (m (Idx.face n s j)) := by
  classical
  rw [Idx.img, Finset.sum_image (by intro a _ b _ h; exact s.2.injective h)]
  apply Finset.sum_congr rfl
  intro j _
  change finiteCechSign (R := ℂ) (Idx.img n s) (s.1 j) •
    A (s.1 j) (nativeNumeratorArray m ((Idx.img n s).erase (s.1 j))) = _
  rw [finiteCechSign_idx, ← Twist.img_face s j, nativeNumeratorArray_img]

/-- The finite-set differential of an arbitrary set array agrees with the
increasing-tuple differential on each fixed cardinality. -/
theorem nativeSetArray_differential {n i : ℕ} (D : GradedModule ℂ n)
    (A : Fin (n + 1) → D.M →ₗ[ℂ] D.M) (f : Finset (Fin (n + 1)) → D.M)
    (s : Idx n (i + 1)) :
    (∑ j ∈ Idx.img n s, finiteCechSign (R := ℂ) (Idx.img n s) j •
      A j (f ((Idx.img n s).erase j))) =
    ∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) • A (s.1 j) (f (Idx.img n (Idx.face n s j))) := by
  classical
  rw [Idx.img, Finset.sum_image (by intro a _ b _ h; exact s.2.injective h)]
  apply Finset.sum_congr rfl
  intro j _
  change finiteCechSign (R := ℂ) (Idx.img n s) (s.1 j) •
    A (s.1 j) (f ((Idx.img n s).erase (s.1 j))) = _
  rw [finiteCechSign_idx, ← Twist.img_face s j]

/-- A uniform numerator array retains its homogeneous degree when reindexed
by finite sets; the other cardinalities contribute zero. -/
theorem nativeNumeratorArray_grade {n i : ℕ} (D : GradedModule ℂ n) (N : ℕ)
    (m : ∀ s : Idx n i, D.grade (∑ k, (nativeUniformExponent (Idx.img n s) N k : ℤ)))
    (S : Finset (Fin (n + 1))) :
    nativeNumeratorArray (fun s => (m s).1) S ∈ D.grade ((S.card : ℤ) * N) := by
  classical
  by_cases hS : S.card = i + 1
  · rw [nativeNumeratorArray, dif_pos hS]
    have h := (m (Twist.altOfFinset S hS)).2
    simpa only [Twist.img_altOfFinset, nativeUniformExponent_sum] using h
  · rw [nativeNumeratorArray_off_card _ _ hS]
    exact Submodule.zero_mem _

#print axioms nativeNumeratorArray
#print axioms nativeNumeratorArray_img
#print axioms nativeNumeratorArray_off_card
#print axioms finiteCechSign_idx
#print axioms nativeNumeratorArray_differential
#print axioms nativeNumeratorArray_grade
#print axioms nativeSetArray_differential
end HodgeLean.Foundations.Library.Hilbert
