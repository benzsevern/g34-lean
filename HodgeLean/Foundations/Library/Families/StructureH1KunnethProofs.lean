module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1Defs
import HodgeLean.Foundations.Library.Families.StructureCechProduct
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_OrderedAffineCover_nonempty_of_compactSpace
import all HodgeLean.Foundations.Library.Families.StructureCechProductCover

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace HodgeLean.Foundations.Library.Families.StructureH1Kunneth

open WeilModuliSmallLiftAxisH1
  (StructureH1 structureH1Pullback structureCechCocycles IsStructureCechCocycle)
open StructureCechProduct
open scoped TensorProduct

/-- The degree-one external sum for a fiber product with universally trivial degree zero.
Source: Stacks Project (2026), Lemma 36.23.1 (Tag 0FLQ), applied to the unit in each
structure sheaf and the two projections. -/
theorem structureH1_projection_sum_surjective_aux {S X Y P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g]
    [QuasiCompact f] [QuasiCompact g] [IsSeparated f] [IsSeparated g]
    (p : P ⟶ X) (q : P ⟶ Y) (sq : IsPullback p q f g)
    (hf : ∀ {T : Scheme.{u}} (t : T ⟶ S),
      Function.Bijective (Limits.pullback.snd f t).appTop)
    (hg : ∀ {T : Scheme.{u}} (t : T ⟶ S),
      Function.Bijective (Limits.pullback.snd g t).appTop) :
    Function.Surjective (fun z : StructureH1 X × StructureH1 Y =>
      structureH1Pullback p z.1 + structureH1Pullback q z.2) := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  obtain ⟨K⟩ := Scheme.OrderedAffineCover.nonempty_of_compactSpace X
  obtain ⟨L⟩ := Scheme.OrderedAffineCover.nonempty_of_compactSpace Y
  let M := StructureCechProductCover.productCover sq K L
  let left (a : M.ι) : K.ι := (ofLex a).1
  let right (a : M.ι) : L.ι := (ofLex a).2
  have hl (a : M.ι) : M.U a ≤ p ⁻¹ᵁ K.U (left a) := inf_le_left
  have hr (a : M.ι) : M.U a ≤ q ⁻¹ᵁ L.U (right a) := inf_le_right
  obtain ⟨compare, hsurj, hker, hnat⟩ := structureCechH1_affineCover_surjective.{u}
  obtain ⟨⟨cupLeft, cupRight, hleft, hright, leftCocycle, rightCocycle, _, _⟩, hdecomp⟩ :=
    structureCechProduct_degreeOne f g p q sq K L M left right hl hr
  intro w
  obtain ⟨z, hz⟩ := hsurj P M w
  obtain ⟨x, y, hdiff⟩ := hdecomp hf hg z
  have hx : IsStructureCechCocycle M.U (cupLeft (x.1 ⊗ₜ (1 : Γ(Y, ⊤)))) :=
    leftCocycle x.1 (1 : Γ(Y, ⊤)) x.2
  have hy : IsStructureCechCocycle M.U (cupRight ((1 : Γ(X, ⊤)) ⊗ₜ y.1)) :=
    rightCocycle (1 : Γ(X, ⊤)) y.1 y.2
  have ex : cupLeft (x.1 ⊗ₜ (1 : Γ(Y, ⊤))) =
      refinedPullbackOneCochain p K M left hl x.1 := by
    funext a b
    simpa only [map_one, mul_one] using hleft x.1 (1 : Γ(Y, ⊤)) a b
  have ey : cupRight ((1 : Γ(X, ⊤)) ⊗ₜ y.1) =
      refinedPullbackOneCochain q L M right hr y.1 := by
    funext a b
    simpa only [map_one, one_mul] using hright (1 : Γ(X, ⊤)) y.1 a b
  rw [ex] at hx
  rw [ey] at hy
  let xp : structureCechCocycles M.U := ⟨_, hx⟩
  let yq : structureCechCocycles M.U := ⟨_, hy⟩
  have hzero : compare P M (z - (xp + yq)) = 0 := (hker P M _).2 hdiff
  rw [map_sub, map_add, sub_eq_zero, hz] at hzero
  have hxp : compare P M xp = structureH1Pullback p (compare X K x) :=
    hnat p K M left hl x hx
  have hyq : compare P M yq = structureH1Pullback q (compare Y L y) :=
    hnat q L M right hr y hy
  rw [hxp, hyq] at hzero
  exact ⟨(compare X K x, compare Y L y), hzero.symm⟩

#print axioms structureH1_projection_sum_surjective_aux

end HodgeLean.Foundations.Library.Families.StructureH1Kunneth
