module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicCup

@[expose] public section

/-! # Exact cup matrix in the eight Appendix A cocycles -/
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

private theorem gram_row_0 : ∀ j : Fin 4 ⊕ Fin 4,
    parabolicFiniteCup (printedParabolicLambda (Sum.inl 0)) (printedParabolicLambda j) =
      g34b_S (Sum.inl 0) j := by decide +kernel

private theorem gram_row_1 : ∀ j : Fin 4 ⊕ Fin 4,
    parabolicFiniteCup (printedParabolicLambda (Sum.inl 1)) (printedParabolicLambda j) =
      g34b_S (Sum.inl 1) j := by decide +kernel

private theorem gram_row_2 : ∀ j : Fin 4 ⊕ Fin 4,
    parabolicFiniteCup (printedParabolicLambda (Sum.inl 2)) (printedParabolicLambda j) =
      g34b_S (Sum.inl 2) j := by decide +kernel

private theorem gram_row_3 : ∀ j : Fin 4 ⊕ Fin 4,
    parabolicFiniteCup (printedParabolicLambda (Sum.inl 3)) (printedParabolicLambda j) =
      g34b_S (Sum.inl 3) j := by decide +kernel

private theorem gram_row_4 : ∀ j : Fin 4 ⊕ Fin 4,
    parabolicFiniteCup (printedParabolicLambda (Sum.inr 0)) (printedParabolicLambda j) =
      g34b_S (Sum.inr 0) j := by decide +kernel

private theorem gram_row_5 : ∀ j : Fin 4 ⊕ Fin 4,
    parabolicFiniteCup (printedParabolicLambda (Sum.inr 1)) (printedParabolicLambda j) =
      g34b_S (Sum.inr 1) j := by decide +kernel

private theorem gram_row_6 : ∀ j : Fin 4 ⊕ Fin 4,
    parabolicFiniteCup (printedParabolicLambda (Sum.inr 2)) (printedParabolicLambda j) =
      g34b_S (Sum.inr 2) j := by decide +kernel

private theorem gram_row_7 : ∀ j : Fin 4 ⊕ Fin 4,
    parabolicFiniteCup (printedParabolicLambda (Sum.inr 3)) (printedParabolicLambda j) =
      g34b_S (Sum.inr 3) j := by decide +kernel

/-- The parabolic cup product in the retained cocycles is the printed skew-Hermitian matrix.
Source: G34 v1.5, Lemma 7.2 and Appendix A, the basis table and matrix S. -/
theorem printedParabolicCocycle_gram (i j : Fin 4 ⊕ Fin 4) :
    pc_SPar printedParabolicTuple 1 (printedParabolicCocycle i) (printedParabolicCocycle j) =
      g34b_S i j := by
  rw [printedParabolicCocycle_cup]
  cases i with
  | inl i =>
    fin_cases i
    · exact gram_row_0 j
    · exact gram_row_1 j
    · exact gram_row_2 j
    · exact gram_row_3 j
  | inr i =>
    fin_cases i
    · exact gram_row_4 j
    · exact gram_row_5 j
    · exact gram_row_6 j
    · exact gram_row_7 j

/-- Multiplication by √-3 gives the printed Hermitian matrix, with coefficient one.
Source: G34 v1.5, Section 7, h = ϑ𝒮, and Appendix A. -/
theorem printedParabolicCocycle_hermitian_gram (i j : Fin 4 ⊕ Fin 4) :
    (QuadraticAlgebra.omega : ParabolicK) *
      pc_SPar printedParabolicTuple 1 (printedParabolicCocycle i) (printedParabolicCocycle j) =
        g34b_hGram i j := by
  rw [printedParabolicCocycle_gram]
  rfl

#print axioms printedParabolicCocycle_gram
#print axioms printedParabolicCocycle_hermitian_gram
end HodgeLean.Foundations.Program.G34Native
