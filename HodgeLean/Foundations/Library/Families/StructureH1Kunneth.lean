module

public import HodgeLean.Foundations.Library.Families.StructureH1KunnethProofs

/-! # Degree-one structure sheaf cohomology of a fiber product -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopCat.SheafCohomology
open Stacks.Cohomology.AbelianColimit (sheafPullback)

universe u

namespace HodgeLean.Foundations.Library.Families.StructureH1Kunneth

open WeilModuliSmallLiftAxisH1 (StructureH1 structureAdditiveSheaf structureH1Pullback)

/-- Over an affine base with universal degree zero, the two projection pullbacks generate
the structure sheaf cohomology of the fiber product in degree one.
Source: Stacks Project (2026), Lemma 36.23.1 (Tag 0FLQ). -/
theorem structureH1_projection_sum_surjective {S X Y P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g]
    [QuasiCompact f] [QuasiCompact g] [IsSeparated f] [IsSeparated g]
    (p : P ⟶ X) (q : P ⟶ Y) (sq : IsPullback p q f g)
    (hf : ∀ {T : Scheme.{u}} (t : T ⟶ S),
      Function.Bijective (Limits.pullback.snd f t).appTop)
    (hg : ∀ {T : Scheme.{u}} (t : T ⟶ S),
      Function.Bijective (Limits.pullback.snd g t).appTop) :
    Function.Surjective (fun z : StructureH1 X × StructureH1 Y =>
      structureH1Pullback p z.1 + structureH1Pullback q z.2) :=
  structureH1_projection_sum_surjective_aux f g p q sq hf hg

private def structurePush {X Y : Scheme.{u}} (g : X ⟶ Y) :
    structureAdditiveSheaf Y ⟶ (sheafPushforward g.base).obj (structureAdditiveSheaf X) :=
  ⟨Functor.whiskerRight g.c (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)⟩

private def structureInvImage {X Y : Scheme.{u}} (g : X ⟶ Y) :
    (sheafPullback g.base).obj (structureAdditiveSheaf Y) ⟶ structureAdditiveSheaf X :=
  ((pullbackAdjunction g.base).homEquiv _ _).symm (structurePush g)

private theorem pullback_apply {X Y : Scheme.{u}} (g : X ⟶ Y) (z : StructureH1 Y) :
    structureH1Pullback g z =
      Sheaf.H.map (structureInvImage g) 1 (cohomologyPullback g.base (structureAdditiveSheaf Y) 1 z) :=
  rfl

private theorem structurePush_comp {X Y Z : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Z) :
    structurePush (g ≫ f) = structurePush f ≫ (sheafPushforward f.base).map (structurePush g) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact Functor.map_comp (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) _ _

private theorem structureInvImage_comp {X Y Z : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Z) :
    (pullbackCompIso f.base g.base).hom.app (structureAdditiveSheaf Z) ≫
      (sheafPullback g.base).map (structureInvImage f) ≫ structureInvImage g =
      structureInvImage (g ≫ f) := by
  let Gf := sheafPushforward f.base
  let Gg := sheafPushforward g.base
  let F := structureAdditiveSheaf Z
  have hg : (pullbackAdjunction g.base).unit.app ((sheafPullback f.base).obj F) ≫
      Gg.map ((sheafPullback g.base).map (structureInvImage f) ≫ structureInvImage g) =
      structureInvImage f ≫ structurePush g := by
    change (pullbackAdjunction g.base).homEquiv _ _
      ((sheafPullback g.base).map (structureInvImage f) ≫ structureInvImage g) = _
    simp only [Adjunction.homEquiv_naturality_left, structureInvImage, Equiv.apply_symm_apply]
  have hcomp : (pullbackAdjunction (g.base ≫ f.base)).unit.app F ≫
      (sheafPushforward (g.base ≫ f.base)).map
        ((pullbackCompIso f.base g.base).hom.app F ≫
          (sheafPullback g.base).map (structureInvImage f) ≫ structureInvImage g) =
      structurePush f ≫ Gf.map (structurePush g) := by
    rw [Functor.map_comp, ← Category.assoc, pullbackCompIso_unit]
    change ((pullbackAdjunction f.base).unit.app F ≫
        Gf.map ((pullbackAdjunction g.base).unit.app ((sheafPullback f.base).obj F))) ≫
          Gf.map (Gg.map ((sheafPullback g.base).map (structureInvImage f) ≫ structureInvImage g)) = _
    rw [Category.assoc, ← Functor.map_comp, hg, Functor.map_comp, ← Category.assoc]
    change (pullbackAdjunction f.base).homEquiv _ _ (structureInvImage f) ≫
      Gf.map (structurePush g) = _
    rw [structureInvImage, Equiv.apply_symm_apply]
  let adj := pullbackAdjunction (g ≫ f).base
  apply (adj.homEquiv _ _).injective
  exact hcomp.trans ((structurePush_comp g f).symm.trans
    ((adj.homEquiv _ _).apply_symm_apply (structurePush (g ≫ f))).symm)

private theorem structureInvImage_id {X : Scheme.{u}} :
    structureInvImage (𝟙 X) = (pullbackIdIso (X : TopCat)).hom.app (structureAdditiveSheaf X) := by
  let F := structureAdditiveSheaf X
  let adj := pullbackAdjunction (𝟙 (X : TopCat))
  have h : adj.homEquiv F F ((pullbackIdIso (X : TopCat)).hom.app F) = 𝟙 F :=
    pullbackIdIso_unit F
  apply (adj.homEquiv F F).injective
  exact ((adj.homEquiv F F).apply_symm_apply (structurePush (𝟙 X))).trans h.symm

private theorem pullback_id {X : Scheme.{u}} (z : StructureH1 X) :
    structureH1Pullback (𝟙 X) z = z := by
  let T : TopCat := X
  let F := structureAdditiveSheaf X
  let φ : (sheafPullback (𝟙 T)).obj F ⟶ F := structureInvImage (𝟙 X)
  have hφ : φ = (pullbackIdIso T).hom.app F := structureInvImage_id
  change Sheaf.H.map φ 1 (cohomologyPullback (𝟙 T) F 1 z) = z
  rw [hφ, cohomologyPullback_id, ← Sheaf.H.map_comp_apply, Iso.inv_hom_id_app,
    Sheaf.H.map_id_apply]

private theorem pullback_comp {X Y Z : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Z)
    (z : StructureH1 Z) :
    structureH1Pullback (g ≫ f) z = structureH1Pullback g (structureH1Pullback f z) := by
  let F := structureAdditiveSheaf Z
  let i := pullbackCompIso f.base g.base
  let φ : (sheafPullback (g.base ≫ f.base)).obj F ⟶ structureAdditiveSheaf X :=
    structureInvImage (g ≫ f)
  have hφ : i.inv.app F ≫ φ =
      (sheafPullback g.base).map (structureInvImage f) ≫ structureInvImage g := by
    have h : i.hom.app F ≫
        (sheafPullback g.base).map (structureInvImage f) ≫ structureInvImage g = φ :=
      structureInvImage_comp g f
    rw [← h, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  change Sheaf.H.map φ 1 (cohomologyPullback (g.base ≫ f.base) F 1 z) = _
  rw [cohomologyPullback_comp, ← Sheaf.H.map_comp_apply, hφ, Sheaf.H.map_comp_apply,
    pullback_apply g, pullback_apply f, cohomologyPullback_map]

/-- A projection decomposition detects classes on the two pointed axes.
The mixed projection factors through the opposite axis as expressed by `hcross`.
Source: Stacks Project (2026), Lemma 36.23.1 (Tag 0FLQ), with the section identities. -/
theorem axisRestrictions_injective_of_projection_sum {X Y P : Scheme.{u}}
    (p : P ⟶ X) (q : P ⟶ Y) (a : X ⟶ P) (b : Y ⟶ P)
    (ha : a ≫ p = 𝟙 X) (hb : b ≫ q = 𝟙 Y)
    (hcross : p ≫ a ≫ q = q ≫ (b ≫ p) ≫ a ≫ q)
    (hs : Function.Surjective (fun z : StructureH1 X × StructureH1 Y =>
      structureH1Pullback p z.1 + structureH1Pullback q z.2)) :
    Function.Injective ((structureH1Pullback a).prod (structureH1Pullback b)) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  rw [AddSubgroup.eq_bot_iff_forall]
  intro z hz
  have haz : structureH1Pullback a z = 0 := congrArg Prod.fst hz
  have hbz : structureH1Pullback b z = 0 := congrArg Prod.snd hz
  obtain ⟨⟨x, y⟩, hxy⟩ := hs z
  change structureH1Pullback p x + structureH1Pullback q y = z at hxy
  rw [← hxy, map_add, ← pullback_comp a p, ha, pullback_id] at haz
  rw [← hxy, map_add, ← pullback_comp b p, ← pullback_comp b q, hb, pullback_id] at hbz
  rw [← pullback_comp a q] at haz
  have hx := eq_neg_of_add_eq_zero_left haz
  have hmixed := congrArg (structureH1Pullback (b ≫ p)) hx
  rw [map_neg] at hmixed
  rw [← hxy, hx, map_neg, ← pullback_comp p (a ≫ q), hcross, pullback_comp q,
    pullback_comp (b ≫ p), ← map_neg, ← map_add, ← hmixed, hbz, map_zero]

#print axioms structureH1_projection_sum_surjective
#print axioms axisRestrictions_injective_of_projection_sum

end HodgeLean.Foundations.Library.Families.StructureH1Kunneth
