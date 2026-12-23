module

public import HodgeLean.Foundations.Program.FoundationVocabDefs
public import HodgeLean.Foundations.ComplexPointGroup

@[expose] public section

/-! # relative abelian schemes: definitions

Base change, scheme-theoretic fibres and fibres over complex points of a
`RelativeAbelianScheme`, all **constructed** by pullback. The group law of a base change is the
image of the group law under the braided functor `Over.pullback g` (Mathlib's
`Functor.grpObjObj`, `Functor.isCommMonObj_obj`); smoothness, properness and geometric
integrality are Mathlib's base-change instances. No field stores what a statement claims.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program

universe u

variable {S T : Scheme.{u}}

/-- The group law of a relative abelian scheme, as an instance.
Source: Mumford, *Abelian Varieties*, Ch. 6 (an abelian scheme is a group scheme). -/
instance b1_grpObj (A : RelativeAbelianScheme S) : GrpObj A.total := A.group

/-- Commutativity of the group law of a relative abelian scheme, as an instance.
Source: Mumford, *Geometric Invariant Theory*, Cor. 6.5 (abelian schemes are commutative). -/
instance b1_isCommMonObj (A : RelativeAbelianScheme S) : IsCommMonObj A.total := A.commutative

/-- Smoothness of a relative abelian scheme, as an instance.
Source: Mumford, *Geometric Invariant Theory*, Def. 6.1. -/
instance b1_smooth (A : RelativeAbelianScheme S) : Smooth A.total.hom := A.smooth

/-- Properness of a relative abelian scheme, as an instance.
Source: Mumford, *Geometric Invariant Theory*, Def. 6.1. -/
instance b1_isProper (A : RelativeAbelianScheme S) : IsProper A.total.hom := A.proper

/-- Geometric integrality of a relative abelian scheme, as an instance.
Source: Mumford, *Geometric Invariant Theory*, Def. 6.1 (geometrically connected fibres; a
smooth connected group over a field is integral). -/
instance b1_geometricallyIntegral (A : RelativeAbelianScheme S) :
    GeometricallyIntegral A.total.hom := A.geometricallyIntegral

example (A : RelativeAbelianScheme S) : CommMonoid (A.total ⟶ A.total) := inferInstance

/-- **The trivial relative abelian scheme** `S ⟶ S` (the terminal object of `Over S`, with its
unique group law). Its pullback along any `Spec K ⟶ S` is isomorphic to `Spec K`, hence integral. It
is the satisfiable instance used. Source: Mumford, *Abelian Varieties*, §4 (the zero abelian
variety); Mathlib `IsPullback.isIso_snd_of_isIso`, `IsIntegral.of_isIso`. -/
def b1_trivial (S : Scheme.{u}) : RelativeAbelianScheme S where
  total := MonoidalCategory.tensorUnit (Over S)
  smooth := by dsimp; infer_instance
  proper := by dsimp; infer_instance
  group := inferInstance
  commutative := inferInstance
  geometricallyIntegral := ⟨fun _ _ _ _ _ snd h ↦
    have := h.isIso_snd_of_isIso (by dsimp; infer_instance)
    IsIntegral.of_isIso (inv snd)⟩

example (S : Scheme.{u}) : (b1_trivial S).total.hom = 𝟙 S := rfl

/-- **Base change.** The pullback `A ×_S T` along `g : T ⟶ S`, with the base change of the
group law (the image under the braided functor `Over.pullback g`), and smoothness, properness
and geometric integrality transported by Mathlib's base-change instances.
Source: Mumford, *Geometric Invariant Theory*, §6.1 (base change of abelian schemes);
Mathlib `Over.instBraidedPullback`, `Functor.grpObjObj`. -/
def b1_baseChange (A : RelativeAbelianScheme S) (g : T ⟶ S) : RelativeAbelianScheme T where
  total := (Over.pullback g).obj A.total
  smooth := by dsimp; infer_instance
  proper := by dsimp; infer_instance
  group := Functor.grpObjObj (F := Over.pullback g)
  commutative := Functor.isCommMonObj_obj (F := Over.pullback g)
  geometricallyIntegral := by dsimp; infer_instance

example (A : RelativeAbelianScheme S) (g : T ⟶ S) :
    (b1_baseChange A g).total.left = pullback A.total.hom g := rfl

example (A : RelativeAbelianScheme S) (g : T ⟶ S) :
    ι[(b1_baseChange A g).total] = (Over.pullback g).map ι[A.total] := rfl

/-- **The fibre** of `A` at a point `s : S`: the base change along `Spec κ(s) ⟶ S`. Its
underlying scheme is Mathlib's `A.total.hom.fiber s` and its structure map is
`fiberToSpecResidueField`.
Source: Mumford, *Geometric Invariant Theory*, §6.1; Mathlib `Scheme.Hom.fiber`. -/
def b1_fiber (A : RelativeAbelianScheme S) (s : S) : RelativeAbelianScheme (Spec (S.residueField s)) :=
  b1_baseChange A (S.fromSpecResidueField s)

example (A : RelativeAbelianScheme S) (s : S) :
    (b1_fiber A s).total.left = A.total.hom.fiber s := rfl

example (A : RelativeAbelianScheme S) (s : S) :
    (b1_fiber A s).total.hom = A.total.hom.fiberToSpecResidueField s := rfl

/-- **The fibre over a complex point.** For `S` over `Spec ℂ` and a complex point `σ` of `S`,
the base change of `A` along `σ : Spec ℂ ⟶ S`, a relative abelian scheme over `Spec ℂ`, so its
total space is an `Over (Spec ℂ)` with the repository's `ComplexPoint`.
Source: Mumford, *Abelian Varieties*, §4 and §6; upstream `ComplexPoint` at `2ead713`. -/
def b1_complexFiber {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left)
    (σ : ComplexPoint S) : RelativeAbelianScheme (Spec ↧ℂ) :=
  b1_baseChange A σ.left

example {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S) :
    CommGroup (ComplexPoint (b1_complexFiber A σ).total) := inferInstance

/-- **The complex point of a closed point.** For `S` locally of finite type over `ℂ` and a
closed point `s`, the complex point `Spec ℂ ≅ Spec κ(s) ⟶ S` (Mathlib's `pointOfClosedPoint`).
Source: Hartshorne, *Algebraic Geometry*, II.2.6 and Ex. II.2.7 (Nullstellensatz);
Mathlib `AlgebraicGeometry.pointOfClosedPoint`. -/
def b1_closedPoint (S : Over (Spec ↧ℂ)) [LocallyOfFiniteType S.hom] (s : S.left)
    (hs : IsClosed {s}) : ComplexPoint S :=
  Over.homMk (pointOfClosedPoint S.hom s hs) (by simp)

example (S : Over (Spec ↧ℂ)) [LocallyOfFiniteType S.hom] (s : S.left) (hs : IsClosed {s}) :
    (b1_closedPoint S s hs).left (IsLocalRing.closedPoint ℂ) = s :=
  pointOfClosedPoint_apply S.hom s hs _

/-- **Complex points of the complex fibre as sections.** A complex point `P` of the fibre over
`σ` gives the `S`-morphism `Spec ℂ ⟶ A` (with `Spec ℂ` over `S` through `σ`) obtained by
composing with the projection `A ×_S Spec ℂ ⟶ A`.
Source: the universal property of the pullback (Hartshorne, *Algebraic Geometry*, II.3.3). -/
def b1_complexFiberPointMap {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left)
    (σ : ComplexPoint S) (P : ComplexPoint (b1_complexFiber A σ).total) :
    Over.mk σ.left ⟶ A.total :=
  let p : Spec ↧ℂ ⟶ pullback A.total.hom σ.left := P.left
  have hP : p ≫ pullback.snd A.total.hom σ.left = 𝟙 _ := Over.w P
  Over.homMk (p ≫ pullback.fst A.total.hom σ.left)
    ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ.left) hP).trans
        (Category.id_comp _)))))

example {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S)
    (P : ComplexPoint (b1_complexFiber A σ).total) :
    (b1_complexFiberPointMap A σ P).left = P.left ≫ pullback.fst A.total.hom σ.left := rfl

end HodgeLean.Foundations.Program
