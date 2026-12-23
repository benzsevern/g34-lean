module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyRefinementStepsProofs

/-! The cochain prism equation and the restriction to an affine subcover.
These statements give the two comparison steps for structure sheaf Čech
cohomology over a field. -/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

/-- The signed mixed-chart prism supplies the cochain homotopy equation
for two choices of charts over the same scheme morphism.
Source: The Stacks Project (2026), §20.25, calculation following Eq. (20.25.0.2),
Tag 01FP (checked against source). -/
theorem structureCech_chartPrism_comm {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) (n : ℕ) :
    F.cochain.f n =
      dNext (C := structureCech X K) (D := structureCech Y L) n (structureCech_chartPrism F G) +
        prevD (C := structureCech X K) (D := structureCech Y L) n (structureCech_chartPrism F G) + G.cochain.f n :=
  structureCech_chartPrism_comm_aux F G n

/-- Restriction along an inclusion of an affine subcover induces a bijection
on positive-degree structure sheaf Čech cohomology over a separated base morphism.
Source: The Stacks Project (2026), Lemma 30.2.6, Tag 01XD, and
Lemma 20.15.1, Tag 01FD (checked against source). -/
theorem structureCech_affineSubcover_bijective (X : Over B) [IsSeparated X.hom]
    {K L : X.left.OrderedAffineCover} (R : CechPullback (𝟙 X) K L)
    (hinj : Function.Injective R.chart) (hopen : ∀ i, L.U i = K.U (R.chart i))
    (n : ℕ) (hn : 0 < n) :
    Function.Bijective (R.onH n) :=
  structureCech_affineSubcover_bijective_aux X R hinj hopen n hn

#print axioms structureCech_chartPrism_comm
#print axioms structureCech_affineSubcover_bijective

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
