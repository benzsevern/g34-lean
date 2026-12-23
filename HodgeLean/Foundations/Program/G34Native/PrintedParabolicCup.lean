module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicCocycles

@[expose] public section

/-! # The parabolic cup product on the retained root-line cocycles -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Partial transported values in the printed root-line coordinates.
Source: G34 v1.5, Lemma 7.2, Fᵢ = Σⱼ₍ⱼ₍ᵢ₎ Qⱼcⱼ. -/
def parabolicPartial (a : Fin 20 → ParabolicK) (i : Fin 20) : Fin 6 → ParabolicK :=
  ∑ j ∈ Finset.univ.filter (· < i), parabolicSignedValues a j

/-- The finite cup formula in the paired reflection coordinates.
Source: G34 v1.5, Lemma 7.2, after transporting both arguments by Qᵢ. -/
def parabolicFiniteCup (a b : Fin 20 → ParabolicK) : ParabolicK :=
  ∑ i, star (parabolicPartial a i + (1/2 : ParabolicK) • parabolicSignedValues a i) ⬝ᵥ
    parabolicSignedValues b i

/-- The prefix transports half a root-line value to half its signed value.
Source: G34 v1.5, Lemma 7.2 and Appendix A. -/
theorem parabolicParameters_Qa (a : Fin 20 → ParabolicK) (i : Fin 20) :
    pc_Q printedParabolicTuple i *ᵥ parabolicParameters a i =
      (1/2 : ParabolicK) • parabolicSignedValues a i := by
  rw [printedParabolicTuple_prefix]
  unfold parabolicParameters parabolicSignedValues parabolicRootAt
  split_ifs with hi
  · rw [Matrix.one_mulVec, smul_smul]
    congr 1
    ring
  · change g34h_refl g34b_ω _ *ᵥ ((a i / 2) • g34h_root g34b_ω _) = _
    rw [Matrix.mulVec_smul, parabolic_reflection_root]
    simp only [smul_neg, smul_smul, neg_smul]
    congr 1
    ring

/-- The partial root-line sum is the actual Fᵢ of the parameter model.
Source: G34 v1.5, Lemma 7.2; `parabolicParameters_Qc`. -/
theorem parabolicParameters_F (a : Fin 20 → ParabolicK) (i : Fin 20) :
    pc_F printedParabolicTuple (parabolicParameters a) i = parabolicPartial a i := by
  rw [pc_F]
  unfold parabolicPartial
  simp only [parabolicParameters_Qc]

/-- The finite root-line computation is the existing parabolic cup formula.
Source: G34 v1.5, Lemma 7.2; `pc_S_eq_invFree`. -/
theorem parabolicFiniteCup_eq (a b : Fin 20 → ParabolicK) :
    parabolicFiniteCup a b =
      pc_S printedParabolicTuple 1 (parabolicParameters a) (parabolicParameters b) := by
  rw [pc_S_eq_invFree printedParabolicTuple 1 printedParabolicTuple_product
    printedParabolicTuple_unitary]
  unfold parabolicFiniteCup
  rw [pc_SInvFree]
  simp only [parabolicParameters_F, parabolicParameters_Qa,
    parabolicParameters_Qc, Matrix.one_mulVec]

/-- The finite computation evaluates the pairing of the specified quotient classes.
Source: G34 v1.5, Lemma 7.2 and Appendix A; `pc_SPar_mk`. -/
theorem printedParabolicCocycle_cup (i j : Fin 4 ⊕ Fin 4) :
    pc_SPar printedParabolicTuple 1 (printedParabolicCocycle i) (printedParabolicCocycle j) =
      parabolicFiniteCup (printedParabolicLambda i) (printedParabolicLambda j) := by
  rw [printedParabolicCocycle, printedParabolicCocycle, pc_SPar_mk
    printedParabolicTuple 1 printedParabolicTuple_product (by simp)
    printedParabolicTuple_unitary]
  exact (parabolicFiniteCup_eq _ _).symm

#print axioms parabolicParameters_Qa
#print axioms parabolicParameters_F
#print axioms parabolicFiniteCup_eq
#print axioms printedParabolicCocycle_cup
end HodgeLean.Foundations.Program.G34Native
