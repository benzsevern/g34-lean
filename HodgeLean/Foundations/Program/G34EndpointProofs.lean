module

public import HodgeLean.Foundations.Program.G34TheoremBFromA
public import HodgeLean.Papers.G34QuasiInverse
public import HodgeLean.Papers.PapersLefschetz
public import HodgeLean.Papers.PapersWeilCup

@[expose] public section

/-! # G34 endpoint refresh: auxiliary statements -/

noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
namespace HodgeLean.Foundations.Program

theorem g34e_theoremB_of_premises_aux (B : g34q_premises) (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] :
    G34TheoremBStatement A := by
  exact g34f_theoremB_of_theoremA A (fun X => g34q_theoremA_of_premises B X)

theorem g34e_skelg34_theoremC_aux (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (B : g34q_premises) :
    type_of% (fun {L : Type*} [Field L] [Algebra ℚ L]
      {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ} =>
      skelg34_theoremC (A := A) (L := L) (Y := Y) (r := r)
        (hB := g34f_theoremB_of_theoremA A (fun X => g34q_theoremA_of_premises B X))) := by
  exact fun {_} _ _ {_} _ _ _ _ _ {_} =>
    skelg34_theoremC (A := A) (hB := g34e_theoremB_of_premises_aux B A)

theorem g34e_papl_skelg34_theoremC_aux (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (B : g34q_premises) :
    type_of% (fun {L : Type*} [Field L] [Algebra ℚ L]
      {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ} =>
      papl_skelg34_theoremC (A := A) (L := L) (Y := Y) (r := r)
        (hB := g34f_theoremB_of_theoremA A (fun X => g34q_theoremA_of_premises B X))) := by
  exact fun {_} _ _ {_} _ _ _ _ _ {_} =>
    papl_skelg34_theoremC (A := A) (hB := g34e_theoremB_of_premises_aux B A)

theorem g34e_papw_skelg34_theoremC_aux (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (B : g34q_premises) :
    type_of% (fun {L : Type*} [Field L] [Algebra ℚ L]
      {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ} =>
      papw_skelg34_theoremC (A := A) (L := L) (Y := Y) (r := r)
        (hB := g34f_theoremB_of_theoremA A (fun X => g34q_theoremA_of_premises B X))) := by
  exact fun {_} _ _ {_} _ _ _ _ _ {_} =>
    papw_skelg34_theoremC (A := A) (hB := g34e_theoremB_of_premises_aux B A)

end HodgeLean.Foundations.Program
