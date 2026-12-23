module

public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionGroup
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitSpanning
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate0
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate1
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate2
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate3
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate4
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate5
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate6
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate7
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate8
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitCertificate9

@[expose] public section

/-! # Finiteness from a faithful action on the stored vector set -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Every generator preserves the finite set of stored vectors.
Source: G34 v1.5, Appendix A; integer reflection certificates. -/
theorem reflectionOrbitVector_invariant (i : Fin 10) (j : Fin 756) :
    ∃ k : Fin 756, (g34h_refl skelg34_omega i).mulVec (reflectionOrbitVector j) =
      reflectionOrbitVector k := by
  fin_cases i
  · obtain ⟨hb, he⟩ := reflectionOrbitCertificate0 j
    refine ⟨⟨reflectionOrbitTransition0[j.val]!, hb⟩, ?_⟩
    funext k
    have h := congrArg reflectionEvaluation (he k)
    rw [map_mul, map_ofNat, reflectionEvaluation_numerator] at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h).symm
  · obtain ⟨hb, he⟩ := reflectionOrbitCertificate1 j
    refine ⟨⟨(reflectionOrbitTransition1 j.val), hb⟩, ?_⟩
    funext k
    have h := congrArg reflectionEvaluation (he k)
    rw [map_mul, map_ofNat, reflectionEvaluation_numerator] at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h).symm
  · obtain ⟨hb, he⟩ := reflectionOrbitCertificate2 j
    refine ⟨⟨(reflectionOrbitTransition2 j.val), hb⟩, ?_⟩
    funext k
    have h := congrArg reflectionEvaluation (he k)
    rw [map_mul, map_ofNat, reflectionEvaluation_numerator] at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h).symm
  · obtain ⟨hb, he⟩ := reflectionOrbitCertificate3 j
    refine ⟨⟨(reflectionOrbitTransition3 j.val), hb⟩, ?_⟩
    funext k
    have h := congrArg reflectionEvaluation (he k)
    rw [map_mul, map_ofNat, reflectionEvaluation_numerator] at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h).symm
  · obtain ⟨hb, he⟩ := reflectionOrbitCertificate4 j
    refine ⟨⟨(reflectionOrbitTransition4 j.val), hb⟩, ?_⟩
    funext k
    have h := congrArg reflectionEvaluation (he k)
    rw [map_mul, map_ofNat, reflectionEvaluation_numerator] at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h).symm
  · obtain ⟨hb, he⟩ := reflectionOrbitCertificate5 j
    refine ⟨⟨(reflectionOrbitTransition5 j.val), hb⟩, ?_⟩
    funext k
    have h := congrArg reflectionEvaluation (he k)
    rw [map_mul, map_ofNat, reflectionEvaluation_numerator] at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h).symm
  · obtain ⟨hb, he⟩ := reflectionOrbitCertificate6 j
    refine ⟨⟨(reflectionOrbitTransition6 j.val), hb⟩, ?_⟩
    funext k
    have h := congrArg reflectionEvaluation (he k)
    rw [map_mul, map_ofNat, reflectionEvaluation_numerator] at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h).symm
  · obtain ⟨hb, he⟩ := reflectionOrbitCertificate7 j
    refine ⟨⟨(reflectionOrbitTransition7 j.val), hb⟩, ?_⟩
    funext k
    have h := congrArg reflectionEvaluation (he k)
    rw [map_mul, map_ofNat, reflectionEvaluation_numerator] at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h).symm
  · obtain ⟨hb, he⟩ := reflectionOrbitCertificate8 j
    refine ⟨⟨(reflectionOrbitTransition8 j.val), hb⟩, ?_⟩
    funext k
    have h := congrArg reflectionEvaluation (he k)
    rw [map_mul, map_ofNat, reflectionEvaluation_numerator] at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h).symm
  · obtain ⟨hb, he⟩ := reflectionOrbitCertificate9 j
    refine ⟨⟨(reflectionOrbitTransition9 j.val), hb⟩, ?_⟩
    funext k
    have h := congrArg reflectionEvaluation (he k)
    rw [map_mul, map_ofNat, reflectionEvaluation_numerator] at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h).symm

/-- Every element of the generated monoid preserves the same finite set.
Source: closure induction from `reflectionOrbitVector_invariant`. -/
theorem reflectionOrbitVector_monoid_invariant (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hM : M ∈ g34h_G) :
    ∀ j : Fin 756, ∃ k : Fin 756, M.mulVec (reflectionOrbitVector j) =
      reflectionOrbitVector k := by
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact reflectionOrbitVector_invariant i
  | one => exact fun j ↦ ⟨j, Matrix.one_mulVec _⟩
  | mul x y hx hy ihx ihy =>
    intro j
    obtain ⟨k, hk⟩ := ihy j
    obtain ⟨l, hl⟩ := ihx k
    exact ⟨l, by rw [← Matrix.mulVec_mulVec, hk, hl]⟩

/-- The ten printed reflection matrices generate a finite group.
Source: G34 v1.5, Section 9 and Appendix A; the finite invariant vector set and separation. -/
instance printedReflectionGroup_finite : Finite PrintedReflectionGroup := by
  let V := Set.range reflectionOrbitVector
  have hV : V.Finite := Set.finite_range _
  letI : Finite V := hV.to_subtype
  let act : PrintedReflectionGroup → (V → V) := fun g v ↦
    ⟨(printedMatrix g).mulVec v.val, by
      obtain ⟨j, hj⟩ := v.property
      obtain ⟨k, hk⟩ := reflectionOrbitVector_monoid_invariant (printedMatrix g)
        (by change printedMatrix g ∈ (g34h_G : Set _); rw [← printedMatrix_range]; exact ⟨g, rfl⟩) j
      exact ⟨k, by rw [← hj, hk]⟩⟩
  apply Finite.of_injective act
  intro g h he
  apply printedMatrix_injective
  apply reflectionOrbitVector_separates
  intro j
  exact congrArg Subtype.val (congrFun he ⟨reflectionOrbitVector j, ⟨j, rfl⟩⟩)

/-- Enumeration of the concrete finite group for group-ring operations.
Source: `printedReflectionGroup_finite`. -/
noncomputable instance printedReflectionGroup_fintype : Fintype PrintedReflectionGroup :=
  Fintype.ofFinite _

/-- A finite group with exactly the faithful six-dimensional realization.
Source: G34 v1.5, Section 9 and Appendix A; `printedMatrix_range`. -/
theorem printed_finite_reflection_realization :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (matrix : G →* Matrix (Fin 6) (Fin 6) ℂ),
      Function.Injective matrix ∧ Set.range matrix = (g34h_G : Set _) :=
  ⟨PrintedReflectionGroup, inferInstance, inferInstance, printedMatrix,
    printedMatrix_injective, printedMatrix_range⟩

#print axioms reflectionOrbitVector_invariant
#print axioms reflectionOrbitVector_monoid_invariant
#print axioms printedReflectionGroup_finite
end HodgeLean.Foundations.Program.G34Native
