module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupLawsProofs

/-! Cup algebra laws on the affine Čech model of structure sheaf cohomology
(Unit 8.9). Claimed: Čech pullbacks are multiplicative for any two cup products on
the source and target covers, and one cup product is associative, has the class
of `constantOneCycle` as a left unit, and is graded commutative when one factor
has degree one. Not claimed: graded commutativity for two factors of degree at
least two, independence of the cover, or comparison with derived functor
cohomology. -/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

/-- Čech pullbacks are multiplicative for the cup product on cohomology.
Source: The Stacks Project (2026), §20.25, Eq. (20.25.3.2), Tag 07MB
(checked against source): the cup is the product of front and back face
restrictions, and pullback acts by a ring map on every component. -/
theorem CechPullback.onH_cup
    {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F : CechPullback f K L) (cX : CechCup X K) (cY : CechCup Y L)
    (a b : ℕ) (x : (structureCech X K).homology a) (y : (structureCech X K).homology b) :
    F.onH (a + b) (cX.cup a b x y) = cY.cup a b (F.onH a x) (F.onH b y) :=
  CechPullback.onH_cup_aux F cX cY a b x y

/-- Associativity, the unit, and the graded sign for a degree-one factor.
Source: The Stacks Project (2026), §20.25, Eq. (20.25.3.2), Tag 07MB, and the
associativity and graded commutativity paragraphs of §20.25 that follow it
(checked against source). -/
theorem CechCup.cup_laws
    {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K : X.left.OrderedAffineCover}
    (c : CechCup X K) (one : (structureCech X K).homology 0)
    (hone : one = ((structureCech X K).homologyπ 0).hom (constantOneCycle X K)) :
    (∀ a b d x y z, c.cup (a + b) d (c.cup a b x y) z =
        (Nat.add_assoc a b d).symm ▸ c.cup a (b + d) x (c.cup b d y z)) ∧
    (∀ a x, c.cup 0 a one x = (Nat.zero_add a).symm ▸ x) ∧
    (∀ n (x : (structureCech X K).homology 1) (y : (structureCech X K).homology n),
        c.cup 1 n x y = (-1 : k) ^ n • (Nat.add_comm n 1) ▸ c.cup n 1 y x) :=
  CechCup.cup_laws_aux c one hone

example {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F : CechPullback f K L) (cX : CechCup X K) (cY : CechCup Y L)
    (x y : (structureCech X K).homology 1) :
    F.onH (1 + 1) (cX.cup 1 1 x y) = cY.cup 1 1 (F.onH 1 x) (F.onH 1 y) :=
  F.onH_cup cX cY 1 1 x y

example {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {K : X.left.OrderedAffineCover} (c : CechCup X K) (x : (structureCech X K).homology 0) :
    c.cup 0 0 (((structureCech X K).homologyπ 0).hom (constantOneCycle X K)) x =
      (Nat.zero_add 0).symm ▸ x :=
  (c.cup_laws _ rfl).2.1 0 x

#print axioms CechPullback.onH_cup
#print axioms CechCup.cup_laws

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
