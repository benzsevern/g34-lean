module
-- shake: keep-all

public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
public import Mathlib.AlgebraicGeometry.RelativeGluing

@[expose] public section

/-! # Affine-local data of a relative abelian scheme (H-mod A2u-1): definitions

The data from which a relative abelian scheme over a non-affine base `S` is glued: on the directed
cover of `S` by all its affine opens (Mathlib `Scheme.directedAffineCover`), a relative gluing
datum (Mathlib `Scheme.Cover.RelativeGluingData`, Stacks Tag 01LH) whose pieces are commutative
group schemes that are smooth, proper and geometrically integral over the affine opens, with
transition maps respecting unit and multiplication.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families

/-- Affine-local data of a relative abelian scheme over `S` on the directed cover of `S` by all its affine opens:
a relative gluing datum `X_U ⟶ U` whose pieces are abelian schemes over `U`, the transition maps `X_U ⟶ X_V`
(pullback squares over `U ≤ V`) respecting unit and multiplication. Source: Stacks Project, Tag 01LH (relative
gluing; Mathlib `Scheme.Cover.RelativeGluingData`, checked against Mathlib source); Mumford, *Abelian Varieties*,
2nd ed. (1974), §6 (abelian schemes; citation not checked against the text). -/
structure AffineLocalAbelianData (S : Scheme.{0}) where
  glue : Scheme.Cover.RelativeGluingData S.directedAffineCover
  group : ∀ U, GrpObj (Over.mk (glue.natTrans.app U))
  commutative : ∀ U, letI := group U; IsCommMonObj (Over.mk (glue.natTrans.app U))
  smooth : ∀ U, Smooth (glue.natTrans.app U)
  proper : ∀ U, IsProper (glue.natTrans.app U)
  geometricallyIntegral : ∀ U, GeometricallyIntegral (glue.natTrans.app U)
  one_transition : ∀ {U V} (h : U ⟶ V), letI := group U; letI := group V;
    (η[Over.mk (glue.natTrans.app U)]).left ≫ glue.functor.map h =
      S.directedAffineCover.trans h ≫ (η[Over.mk (glue.natTrans.app V)]).left
  mul_transition : ∀ {U V} (h : U ⟶ V), letI := group U; letI := group V;
    (μ[Over.mk (glue.natTrans.app U)]).left ≫ glue.functor.map h =
      pullback.map _ _ _ _ (glue.functor.map h) (glue.functor.map h) (S.directedAffineCover.trans h)
        (glue.natTrans.naturality h).symm (glue.natTrans.naturality h).symm ≫
        (μ[Over.mk (glue.natTrans.app V)]).left

example {S : Scheme.{0}} (D : AffineLocalAbelianData S) (U : S.directedAffineCover.I₀) :
    D.glue.natTrans.app U ≫ S.directedAffineCover.f U =
      colimit.ι D.glue.functor U ≫ D.glue.toBase :=
  (D.glue.isPullback_natTrans_ι_toBase U).w

end HodgeLean.Foundations.Library.Families
