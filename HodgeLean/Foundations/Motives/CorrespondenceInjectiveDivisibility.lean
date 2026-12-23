module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Category.Grp.EpiMono

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Multiplication by a nonzero integer is surjective on an injective abelian group. -/
theorem injectiveAdditiveGroup_zsmul_surjective (A : AddCommGrpCat.{0})
    [Injective A] (n : ℤ) (hn : n ≠ 0) :
    Function.Surjective (fun a : A => n • a) := by
  intro a
  let f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
    AddCommGrpCat.ofHom ((LinearMap.mul ℤ ℤ n).toAddMonoidHom)
  have hf : Function.Injective f := by
    intro x y h
    change n * x = n * y at h
    exact mul_left_cancel₀ hn h
  haveI : Mono f := (AddCommGrpCat.mono_iff_injective f).mpr hf
  let g : AddCommGrpCat.of ℤ ⟶ A :=
    AddCommGrpCat.ofHom (zmultiplesHom A a)
  obtain ⟨h, hh⟩ := Injective.factors g f
  refine ⟨h 1, ?_⟩
  have he := congrArg (fun k : AddCommGrpCat.of ℤ ⟶ A => k 1) hh
  change h (n * 1) = (1 : ℤ) • a at he
  calc
    n • h 1 = h (n • (1 : ℤ)) := (map_zsmul h.hom n 1).symm
    _ = a := by simpa using he

end HodgeLean.Foundations.Motives
