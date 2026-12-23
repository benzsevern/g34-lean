module

public import HodgeLean.Papers.SkeletonG32Defs
public import HodgeLean.Adapters.AbelianHomPullbackDefs
public import HodgeLean.Adapters.CycleClassPullbackDefs
public import HodgeLean.Foundations.AnalyticSubset
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section

/-! # G32 Theorem A, the transfer layer: definitions

The final step of G32 v0.16 (Section 7, Theorem 7.2 and the proof of Theorem A) passes from a
family of sixfolds whose Weil classes are algebraic, and whose image in the moduli space contains
a nonempty open set, to every polarized sixfold of Weil type for `ℚ(√-3)` with discriminant
`[-2]`. This file records the carriers of that step:

* `g32t_Sixfold`: a complex abelian variety with the five instances of `G32TheoremAStatement`,
  a rational Weil action of `ℚ(√-3)` on `H¹` and a degree-two class, bundled;
* `g32t_IsMember`, `g32t_WeilAlg`: membership in `M = (3, ℚ(√-3), [-2])` and algebraicity of the
  Weil classes, read through `IsMemberOfM` and `WeilClassesAlgebraic`;
* `g32t_PolarizedWeil`: membership without the discriminant clause;
* `g32t_KIsog`: a `K`-linear isogeny multiplying the polarization by a positive rational;
* `G32TransferDatum`: the outputs of the earlier stages and the literature premises that the
  transfer step consumes, each as a field.

Nothing here asserts Theorem A, and no field states it.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj Manifold ContDiff
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Foundations.HermitianForm HodgeLean.Adapters

namespace HodgeLean.Papers

attribute [instance] g32t_Sixfold.grp g32t_Sixfold.comm g32t_Sixfold.integral
  g32t_Sixfold.smooth g32t_Sixfold.projective

/-- On a member, `g32t_WeilAlg` is the conclusion of `G32TheoremAStatement` for that member. -/
example (P : g32t_Sixfold) (hP : g32t_IsMember P) (h : g32t_WeilAlg P) :
    WeilClassesAlgebraic (finiteBetti_abelian P.X) (spec_bettiDeRhamIso_abelian P.X)
      (hodgeDecomposition_of_abelian P.X) (torusCohomology_cupProductOf P.X) P.W
      hP.isWeilType :=
  h _

example (P : g32t_Sixfold) (h : g32t_PolarizedWeil P) (hd : g32t_disc h = classNegTwo) :
    g32t_IsMember P :=
  (g32t_isMember_iff P).2 ⟨h, hd⟩

/-- The intertwining clause for `J_Q` and `J_P` gives the same clause for the conjugate actions
`-J_Q` and `-J_P`. -/
example (P Q : g32t_Sixfold) (f : P.X ⟶ Q.X) :
    letI := (torusCohomology_cupProductOf P.X).finite
    letI := (torusCohomology_cupProductOf Q.X).finite
    (∀ x, homPullback f 1 (Q.W.J x) = P.W.J (homPullback f 1 x)) →
      ∀ x, homPullback f 1 (-Q.W.J x) = -P.W.J (homPullback f 1 x) := by
  intro h x
  rw [map_neg, h]

attribute [instance] G32TransferDatum.topM G32TransferDatum.t2M G32TransferDatum.connM
  G32TransferDatum.chartM G32TransferDatum.manifoldM

/-- The fields fit together: a fibre over a point of the dominant open set transports its
algebraicity to the universal fibre over that point. -/
example (D : G32TransferDatum) (m : D.M) (s : D.S) (h : g32t_KIsog (D.fiber s) (D.univ m)) :
    g32t_WeilAlg (D.univ m) :=
  (D.transport _ _ h).1 (D.fiber_alg s)

end HodgeLean.Papers
