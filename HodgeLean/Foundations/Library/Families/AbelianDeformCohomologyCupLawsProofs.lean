module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupLawsDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupProofs

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

theorem CechPullback.onH_cup_aux
    {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F : CechPullback f K L) (cX : CechCup X K) (cY : CechCup Y L)
    (a b : ℕ) (x : (structureCech X K).homology a) (y : (structureCech X K).homology b) :
    F.onH (a + b) (cX.cup a b x y) = cY.cup a b (F.onH a x) (F.onH b y) :=
  AbelianDeformCohomologyCupProofs.cup_pullback F cX cY a b x y

theorem CechCup.cup_laws_aux
    {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K : X.left.OrderedAffineCover}
    (c : CechCup X K) (one : (structureCech X K).homology 0)
    (hone : one = ((structureCech X K).homologyπ 0).hom (constantOneCycle X K)) :
    (∀ a b d x y z, c.cup (a + b) d (c.cup a b x y) z =
        (Nat.add_assoc a b d).symm ▸ c.cup a (b + d) x (c.cup b d y z)) ∧
    (∀ a x, c.cup 0 a one x = (Nat.zero_add a).symm ▸ x) ∧
    (∀ n (x : (structureCech X K).homology 1) (y : (structureCech X K).homology n),
        c.cup 1 n x y = (-1 : k) ^ n • (Nat.add_comm n 1) ▸ c.cup n 1 y x) := by
  -- Moving a degree cast across an equation of classes.
  have flip : ∀ {m m' : ℕ} (h : m = m') (v : (structureCech X K).homology m)
      (w : (structureCech X K).homology m'),
      (h ▸ v : (structureCech X K).homology m') = w →
        v = (h.symm ▸ w : (structureCech X K).homology m) := by
    intro m m' h v w hv
    subst h
    exact hv
  subst hone
  refine ⟨fun a b d x y z => ?_, fun a x => ?_, fun n x y =>
    AbelianDeformCohomologyCupProofs.cup_degreeOne_comm c n x y⟩
  · exact flip _ _ _ (AbelianDeformCohomologyCupProofs.cup_associative c x y z)
  · rw [← AbelianDeformCohomologyCupProofs.structureZeroClass_one X K]
    exact flip _ _ _ (AbelianDeformCohomologyCupProofs.cup_units c a x).1

#print axioms CechPullback.onH_cup_aux
#print axioms CechCup.cup_laws_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
