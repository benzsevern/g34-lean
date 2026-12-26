/- ADDED FOR g34-lean (2026) by Benjamin Severn. Not a file of https://github.com/Paul-Lez/HodgeConjecture at commit 2ead713179628a3c738197d5996f51c8a9c886ac; written to build that project with Lean v4.36.0. -/ module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Functors

/-! # Sheaf instance compatibility -/

public section

open CategoryTheory TopologicalSpace

namespace CategoryTheory

instance evaluation_preservesZeroMorphisms
    {D : Type*} [Category* D] (C : Type*) [Category* C] [Preadditive C] (V : D) :
    ((evaluation D C).obj V).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance sheafToPresheaf_preservesZeroMorphisms
    {D : Type*} [Category* D] (J : GrothendieckTopology D)
    (C : Type*) [Category* C] [Abelian C] [HasSheafify J C] :
    (sheafToPresheaf J C).PreservesZeroMorphisms where
  map_zero _ _ := rfl

end CategoryTheory

namespace TopCat.Sheaf

universe u

/-- Prefer the universe of the opens and coefficients when inferring the Ext universe
for sheaves of abelian groups. -/
instance (priority := high) hasExtAddCommGrpCat (X : TopCat.{u}) :
    HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.hasExt _

instance opensEvaluation_preservesZeroMorphisms
    {T : Type*} [TopologicalSpace T]
    (C : Type*) [Category* C] [Preadditive C] (V : (Opens T)ᵒᵖ) :
    ((evaluation (Opens T)ᵒᵖ C).obj V).PreservesZeroMorphisms :=
  CategoryTheory.evaluation_preservesZeroMorphisms C V

variable (C : Type*) [Category* C] [Abelian C]

instance forget_preservesZeroMorphisms (X : TopCat)
    [HasSheafify (Opens.grothendieckTopology X) C] :
    (forget C X).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance pushforward_preservesZeroMorphisms {X Y : TopCat}
    [HasSheafify (Opens.grothendieckTopology X) C]
    [HasSheafify (Opens.grothendieckTopology Y) C] (f : X ⟶ Y) :
    (pushforward C f).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Register the direct image of a continuous map between unbundled spaces for instance search. -/
instance pushforwardOfHom_preservesZeroMorphisms
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (pushforward AddCommGrpCat.{u} (TopCat.ofHom f)).PreservesZeroMorphisms :=
  pushforward_preservesZeroMorphisms AddCommGrpCat.{u} (TopCat.ofHom f)

/-- Direct image along a continuous map adds sheaf morphisms pointwise. -/
instance pushforwardOfHom_additive
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (pushforward AddCommGrpCat.{u} (TopCat.ofHom f)).Additive where
  map_add := by intros; rfl

instance forgetOf_preservesZeroMorphisms (T : Type*) [TopologicalSpace T]
    [HasSheafify (Opens.grothendieckTopology (TopCat.of T)) C] :
    (forget C (TopCat.of T)).PreservesZeroMorphisms :=
  forget_preservesZeroMorphisms C (TopCat.of T)

instance forgetEvaluation_preservesZeroMorphisms (X : TopCat)
    [HasSheafify (Opens.grothendieckTopology X) C] (V : (Opens X)ᵒᵖ) :
    (forget C X ⋙ (evaluation (Opens X)ᵒᵖ C).obj V).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance opensInclusion_pushforward_preservesZeroMorphisms {X : TopCat}
    (U : Opens X)
    [HasSheafify (Opens.grothendieckTopology ((Opens.toTopCat X).obj U)) C]
    [HasSheafify (Opens.grothendieckTopology X) C] :
    (pushforward C U.inclusion').PreservesZeroMorphisms :=
  pushforward_preservesZeroMorphisms C U.inclusion'

instance opensInclusionOf_pushforward_preservesZeroMorphisms
    {T : Type*} [TopologicalSpace T] (U : Opens T)
    [HasSheafify (Opens.grothendieckTopology ((Opens.toTopCat (TopCat.of T)).obj U)) C]
    [HasSheafify (Opens.grothendieckTopology (TopCat.of T)) C] :
    (pushforward C (@Opens.inclusion' (TopCat.of T) U)).PreservesZeroMorphisms :=
  opensInclusion_pushforward_preservesZeroMorphisms C (X := TopCat.of T) U

end TopCat.Sheaf

namespace Topology.IsOpenEmbedding

universe w

instance sheafPullback_preservesZeroMorphisms {X Y : TopCat} {f : X ⟶ Y}
    (hf : IsOpenEmbedding f) (C : Type*) [Category* C] [Abelian C]
    [HasSheafify (Opens.grothendieckTopology X) C]
    [HasSheafify (Opens.grothendieckTopology Y) C] :
    (hf.sheafPullback C).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance opensInclusionOf_sheafPullback_preservesZeroMorphisms
    {T : Type w} [TopologicalSpace T] (U : Opens T)
    (C : Type*) [Category.{w} C] [Abelian C]
    [HasSheafify (Opens.grothendieckTopology ((Opens.toTopCat (TopCat.of T)).obj U)) C]
    [HasSheafify (Opens.grothendieckTopology (TopCat.of T)) C] :
    (sheafPullback C (f := @Opens.inclusion' (TopCat.of T) U)
      (@Opens.isOpenEmbedding (TopCat.of T) U)).PreservesZeroMorphisms :=
  sheafPullback_preservesZeroMorphisms
    (f := @Opens.inclusion' (TopCat.of T) U) (@Opens.isOpenEmbedding (TopCat.of T) U) C

end Topology.IsOpenEmbedding
