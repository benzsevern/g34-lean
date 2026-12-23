module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.GroupTheory.Divisible

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives

/-- Integer division in sections gives integer division in stalks. -/
@[instance_reducible] def additivePresheafStalkDivisible
    (Y : TopCat.{0}) (F : TopCat.Presheaf AddCommGrpCat.{0} Y)
    [∀ U, DivisibleBy (F.obj U) ℤ] (x : Y) : DivisibleBy (F.stalk x) ℤ :=
  divisibleByOfSMulRightSurj (F.stalk x) ℤ fun {n} hn a => by
    obtain ⟨U, hx, s, rfl⟩ := F.exists_germ_eq a
    obtain ⟨t, ht⟩ := DivisibleBy.surjective_smul (F.obj (op U)) ℤ hn s
    refine ⟨F.germ U x hx t, ?_⟩
    exact (map_zsmul (F.germ U x hx).hom n t).symm.trans
      (congrArg (F.germ U x hx) ht)

end HodgeLean.Foundations.Motives
