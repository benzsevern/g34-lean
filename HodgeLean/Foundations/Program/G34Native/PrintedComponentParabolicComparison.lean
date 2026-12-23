module

public import HodgeLean.Foundations.Program.G34Native.ParabolicComponentTransport
public import HodgeLean.Foundations.Program.G34Native.PrintedCoverCellularComparison
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicBasis

@[expose] public section

/-! # Transport to the original printed cup space on the retained component -/
set_option maxHeartbeats 200000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual cover root tuples belong to the component of the selected base cover.
Source: Völklein, Groups as Galois Groups, Ch. 10; the stored `PrintedCoverIndex.component`. -/
theorem printedCover_root_component (s : PrintedCoverIndex) :
    b4_SameComponent (printedCover s).root (printedCover printedCoverBase).root := by
  rw [(printedCover_marking s).1, (printedCover_marking printedCoverBase).1]
  exact Relation.EqvGen.symm _ _ s.component

/-- Equality of tuples transports the same parabolic quotient, without choosing coordinates.
Source: substitution in the existing parameter quotient. -/
def parabolicTupleEqEquiv {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {r : ℕ} {T U : Fin r → Matrix ι ι K} (h : T = U) : pc_Vpar T ≃ₗ[K] pc_Vpar U :=
  h ▸ LinearEquiv.refl K (pc_Vpar T)

/-- Equality transport retains the descended cup pairing.
Source: substitution in `pc_SPar`. -/
theorem parabolicTupleEqEquiv_cup {K ι : Type*} [Field K] [StarRing K]
    [Fintype ι] [DecidableEq ι] {r : ℕ} {T U : Fin r → Matrix ι ι K}
    (h : T = U) (x y : pc_Vpar T) :
    pc_SPar U 1 (parabolicTupleEqEquiv h x) (parabolicTupleEqEquiv h y) = pc_SPar T 1 x y := by
  subst U
  rfl

/-- The component adapter transports the pairing to the original Appendix A space.
Its input is the general adjacent-braid isometry, not a fibrewise geometric comparison.
Source: Dettweiler–Wewers, Israel J. Math. 156 (2006), §2;
G34 v1.5, Sections 7 and 9; `parabolic_component_isometry`. -/
theorem printedCoverParabolic_to_base
    (hbraid : ∀ (g : Fin 20 → PrintedReflectionGroup), b4_Nielsen g →
      ∀ a b : Fin 20, b.val = a.val + 1 →
        ∃ e : pc_Vpar (pc_tuple printedParabolicRepresentation g) ≃ₗ[ParabolicK]
            pc_Vpar (pc_tuple printedParabolicRepresentation (b4_braid a b g)),
          ∀ x y, pc_SPar (pc_tuple printedParabolicRepresentation (b4_braid a b g)) 1 (e x) (e y) =
            pc_SPar (pc_tuple printedParabolicRepresentation g) 1 x y)
    (s : PrintedCoverIndex) :
    ∃ e : pc_Vpar (printedCoverParabolicTuple s) ≃ₗ[ParabolicK] pc_Vpar printedParabolicTuple,
      ∀ x y, printedParabolicHermitian (e x) (e y) = printedCoverParabolicHermitian s x y := by
  obtain ⟨e, he⟩ := parabolic_component_isometry printedParabolicRepresentation
    printedParabolicRepresentation_unitary hbraid (printedCover_root_component s)
      (printedMatrix_nielsen (printedCover_matrix_nielsen s))
  let b := parabolicTupleEqEquiv printedCoverParabolicTuple_base
  refine ⟨e.trans b, ?_⟩
  intro x y
  change (QuadraticAlgebra.omega : ParabolicK) *
      pc_SPar printedParabolicTuple 1 (b (e x)) (b (e y)) =
    (QuadraticAlgebra.omega : ParabolicK) * pc_SPar (printedCoverParabolicTuple s) 1 x y
  exact congrArg (fun z : ParabolicK => (QuadraticAlgebra.omega : ParabolicK) * z)
    ((parabolicTupleEqEquiv_cup printedCoverParabolicTuple_base (e x) (e y)).trans (he x y))

#print axioms parabolicTupleEqEquiv
#print axioms parabolicTupleEqEquiv_cup
#print axioms printedCover_root_component
#print axioms printedCoverParabolic_to_base
end HodgeLean.Foundations.Program.G34Native
