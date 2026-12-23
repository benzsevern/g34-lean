module

public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeClosedImmersionProofs

/-! # Comparison through an affine morphism

Implication from base change on a composite to base change on an
affine direct image, together with base change for affine morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules (pushforwardBaseChangeMap)

namespace AlgebraicGeometry.Scheme.Modules

/-- In a pair of pasted squares, base change for the composite projection
gives base change for the ambient projection on a module pushed forward
along an affine morphism.
Source: Stacks Project, Cohomology of Schemes, Lemma 30.5.1 (Tag 02KG),
and compatibility of degree-zero base-change maps with composition.
-/
theorem pushforwardBaseChangeMap_isIso_of_affine_composite
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    {Z Z' : Scheme.{0}} (i : Z ⟶ X) (i' : Z' ⟶ X') (c : Z' ⟶ Z)
    [IsAffineHom i] (hi : IsPullback i' c a i)
    (L : Z.Modules) (hL : L.IsQuasicoherent)
    (e : N ≅ (Scheme.Modules.pushforward i).obj L)
    (hcomp : IsIso (pushforwardBaseChangeMap (i ≫ p) (i' ≫ p') c b
      (by rw [Category.assoc, w, ← Category.assoc, hi.w, Category.assoc]) L)) :
    IsIso (pushforwardBaseChangeMap p p' a b w N) :=
  pushforwardBaseChangeMap_isIso_of_affine_composite_aux p p' a b w N i i' c hi L hL e hcomp

example
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    {Z Z' : Scheme.{0}} (i : Z ⟶ X) (i' : Z' ⟶ X') (c : Z' ⟶ Z)
    [IsAffineHom i] (hi : IsPullback i' c a i)
    (L : Z.Modules) (hL : L.IsQuasicoherent)
    (e : N ≅ (Scheme.Modules.pushforward i).obj L)
    (hcomp : IsIso (pushforwardBaseChangeMap (i ≫ p) (i' ≫ p') c b
      (by rw [Category.assoc, w, ← Category.assoc, hi.w, Category.assoc]) L)) :
    IsIso (pushforwardBaseChangeMap p p' a b w N) :=
  pushforwardBaseChangeMap_isIso_of_affine_composite p p' a b w N i i' c hi L hL e hcomp

/-- A cartesian square with affine projection gives invertible base change
for a quasi-coherent module.
Source: Stacks Project, Cohomology of Schemes, Lemma 30.5.1 (Tag 02KG).
-/
theorem pushforwardBaseChangeMap_isIso_of_affine
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    [IsAffineHom p] (h : IsPullback p' a b p)
    (M : X.Modules) (hM : M.IsQuasicoherent) :
    IsIso (pushforwardBaseChangeMap p p' a b h.w M) :=
  pushforwardBaseChangeMap_isIso_of_affine_aux p p' a b h M hM

example
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    [IsAffineHom p] (h : IsPullback p' a b p)
    (M : X.Modules) (hM : M.IsQuasicoherent) :
    IsIso (pushforwardBaseChangeMap p p' a b h.w M) :=
  pushforwardBaseChangeMap_isIso_of_affine p p' a b h M hM

end AlgebraicGeometry.Scheme.Modules
