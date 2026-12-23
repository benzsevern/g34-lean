module

public import HodgeLean.Foundations.Program.G34EndpointProofs

@[expose] public section

/-! # G34 endpoint refresh: Theorem B and C wrappers without `hComp`

This module records an implication from the quasi-inverse premise bundle `g34q_premises` to
G34 Theorem B for every polarized Weil sixfold, and from the same bundle to the three G34
Theorem C consumers. It applies `g34f_theoremB_of_theoremA` to the global Theorem A family
`fun X => g34q_theoremA_of_premises B X`; the compensation input that
`g34q_theoremB_of_premises`, `g34n_theoremB_of_premises` and `g34a_theoremB_of_premises`
take as `hComp` is supplied inside `g34f_theoremB_of_theoremA` by
`cqa_weilClassesAlgebraic` and `cp_surface_weilClassesAlgebraic`.

Each new endpoint keeps exactly the bundle `B : g34q_premises`, the abelian variety `A` and
its five ambient instances; the C wrappers additionally keep every binder of the paper
consumer they wrap except `hB`. The conclusions are the existing `G34TheoremBStatement A`
and the existing C conclusions, unchanged.

The module does not construct an inhabitant of `g34q_premises`: the universal family, the
Prym family, Proposition 4.6, the boundary period map, parabolic polarizations, spreading
and the quasi-inverse premise all remain inputs carried by `B`.
-/

noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
namespace HodgeLean.Foundations.Program

/-- G34 Theorem B from the quasi-inverse premise bundle, with compensation supplied
internally: `g34f_theoremB_of_theoremA` applied to the global family
`fun X => g34q_theoremA_of_premises B X`.
Source: G34 v1.5 (21 October 2026), Theorem B and Proposition 10.2;
`g34f_theoremB_of_theoremA`; `g34q_theoremA_of_premises`. -/
theorem g34e_theoremB_of_premises (B : g34q_premises) (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] :
    G34TheoremBStatement A :=
  g34e_theoremB_of_premises_aux B A

/-- Unfolded at a polarized Weil sixfold, the endpoint gives the actual-cycle field. -/
example (B : g34q_premises) (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (W : letI := (finiteBetti_abelian A).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure A) 3)
    (hW : letI := (finiteBetti_abelian A).finite 1; W.IsWeilType)
    (pol : HQ A 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol))
    (hRos : letI := (finiteBetti_abelian A).finite 1;
      IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf A) pol) W.J)
    (hPos : PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hη)
    (hDim : TopologicalSpace.dim A.left = 6) :
    WeilClassesAlgebraic (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
      (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) W hW :=
  g34e_theoremB_of_premises B A W hW pol hη hRos hPos hDim

/-- The general G34 Theorem C consumer from the quasi-inverse premise bundle, with its
Theorem B input supplied by the named B result and no compensation binder.
Source: G34 v1.5, Theorems B and C; `skelg34_theoremC`; `g34e_theoremB_of_premises`. -/
theorem g34e_skelg34_theoremC (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (B : g34q_premises) :
    type_of% (fun {L : Type*} [Field L] [Algebra ℚ L]
      {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ} =>
      skelg34_theoremC (A := A) (L := L) (Y := Y) (r := r)
        (hB := g34f_theoremB_of_theoremA A (fun X => g34q_theoremA_of_premises B X))) :=
  g34e_skelg34_theoremC_aux A B

/-- The same wrapper, read through the named B result. -/
example (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (B : g34q_premises) :
    type_of% (fun {L : Type*} [Field L] [Algebra ℚ L]
      {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ} =>
      skelg34_theoremC (A := A) (L := L) (Y := Y) (r := r)
        (hB := g34e_theoremB_of_premises B A)) :=
  g34e_skelg34_theoremC A B

/-- The Lefschetz-specialized G34 Theorem C consumer from the quasi-inverse premise bundle,
with no compensation binder.
Source: G34 v1.5, Theorems B and C; `papl_skelg34_theoremC`; `g34e_theoremB_of_premises`. -/
theorem g34e_papl_skelg34_theoremC (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (B : g34q_premises) :
    type_of% (fun {L : Type*} [Field L] [Algebra ℚ L]
      {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ} =>
      papl_skelg34_theoremC (A := A) (L := L) (Y := Y) (r := r)
        (hB := g34f_theoremB_of_theoremA A (fun X => g34q_theoremA_of_premises B X))) :=
  g34e_papl_skelg34_theoremC_aux A B

/-- The same wrapper, read through the named B result. -/
example (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (B : g34q_premises) :
    type_of% (fun {L : Type*} [Field L] [Algebra ℚ L]
      {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ} =>
      papl_skelg34_theoremC (A := A) (L := L) (Y := Y) (r := r)
        (hB := g34e_theoremB_of_premises B A)) :=
  g34e_papl_skelg34_theoremC A B

/-- The narrow cup-input G34 Theorem C consumer from the quasi-inverse premise bundle,
with no compensation binder.
Source: G34 v1.5, Theorems B and C; `papw_skelg34_theoremC`; `g34e_theoremB_of_premises`. -/
theorem g34e_papw_skelg34_theoremC (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (B : g34q_premises) :
    type_of% (fun {L : Type*} [Field L] [Algebra ℚ L]
      {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ} =>
      papw_skelg34_theoremC (A := A) (L := L) (Y := Y) (r := r)
        (hB := g34f_theoremB_of_theoremA A (fun X => g34q_theoremA_of_premises B X))) :=
  g34e_papw_skelg34_theoremC_aux A B

/-- The same wrapper, read through the named B result. -/
example (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (B : g34q_premises) :
    type_of% (fun {L : Type*} [Field L] [Algebra ℚ L]
      {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left]
      [Smooth Y.hom] [IsProjective Y.hom] {r : ℕ} =>
      papw_skelg34_theoremC (A := A) (L := L) (Y := Y) (r := r)
        (hB := g34e_theoremB_of_premises B A)) :=
  g34e_papw_skelg34_theoremC A B

end HodgeLean.Foundations.Program
