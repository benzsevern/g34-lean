module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyChartPrismTuple
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne

/-! The signed cochain prism for two subordinate chart assignments. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SimplexCategory
open scoped Simplicial
open Stacks.CategoryTheory.CechComplex (inter π lift)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

/-- Pullback of sections from a mixed coarse intersection to a fine intersection.
Source: The Stacks Project (2026), §20.25, calculation following Eq. (20.25.0.2),
Tag 01FP (checked against source).
Tag 01FP treats refinements of one space; the morphism case is the same
calculation with pullback on sections. -/
noncomputable def chartPrismPullSections {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L)
    {a b : ℕ} (r : ⦋a⦌ ⟶ ⦋b⦌) (c : ⦋a⦌ ⟶ ⦋1⦌)
    (s : Fin (b + 1) → L.ι) :
    (structureSections X).obj (op (inter K.U (chartPrismTuple F.chart G.chart r c s))) ⟶
      (structureSections Y).obj (op (inter L.U s)) :=
  letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom
    (inter K.U (chartPrismTuple F.chart G.chart r c s))
  letI := Scheme.TwoAffineOpenCover.algebraOfHom Y.hom (inter L.U s)
  ModuleCat.ofHom
    (AbelianDeformMorphism.pullSections f.left f.w (chartPrism_mapsTo F G r c s)).toLinearMap

/-- The cochain map attached to a simplex map and a map to the interval.
Source: The Stacks Project (2026), §20.25, calculation following Eq. (20.25.0.2),
Tag 01FP (checked against source).
Tag 01FP treats refinements of one space; the morphism case is the same
calculation with pullback on sections. -/
noncomputable def chartPrismMap {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L)
    {a b : ℕ} (r : ⦋a⦌ ⟶ ⦋b⦌) (c : ⦋a⦌ ⟶ ⦋1⦌) :
    (structureCech X K).X a ⟶ (structureCech Y L).X b :=
  lift (A := ModuleCat.{u} k) L.U (structureSections Y) (n := b)
    (T := (structureCech X K).X a) fun s =>
      π (A := ModuleCat.{u} k) K.U (structureSections X) a (chartPrismTuple F.chart G.chart r c s) ≫
        chartPrismPullSections F G r c s

/-- The signed mixed chart map at position `t` of the prism from degree `j + 1`
to degree `j`: the vertex `t` is repeated, its first copy uses the first
assignment and the vertices after it use the second.
Source: The Stacks Project (2026), §20.25, calculation following Eq. (20.25.0.2),
Tag 01FP (checked against source).
Tag 01FP treats refinements of one space; the morphism case is the same
calculation with pullback on sections. -/
noncomputable def chartPrismSummand {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) (j : ℕ) (t : Fin (j + 1)) :
    (structureCech X K).X (j + 1) ⟶ (structureCech Y L).X j :=
  ((-1 : ℤ) ^ (t : ℕ)) •
    chartPrismMap F G (SimplexCategory.σ t) (SimplexCategory.toMk₁ t.castSucc.succ)

/-- The negative alternating sum of the mixed chart maps from degree `j + 1`
to degree `j`.
Source: The Stacks Project (2026), §20.25, calculation following Eq. (20.25.0.2),
Tag 01FP (checked against source).
Tag 01FP treats refinements of one space; the morphism case is the same
calculation with pullback on sections. -/
noncomputable def chartPrismSum {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L) (j : ℕ) :
    (structureCech X K).X (j + 1) ⟶ (structureCech Y L).X j :=
  -(Finset.univ.sum fun t : Fin (j + 1) => chartPrismSummand F G j t)

/-- The degree-lowering prism is the negative alternating sum of the mixed
chart maps. Each summand uses the first assignment through the repeated vertex
and the second assignment from its second copy onward.
Source: The Stacks Project (2026), §20.25, calculation following Eq. (20.25.0.2),
Tag 01FP (checked against source). -/
noncomputable def structureCech_chartPrism {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L)
    (i j : ℕ) : (structureCech X K).X i ⟶ (structureCech Y L).X j :=
  if h : j + 1 = i then
    eqToHom (congrArg (structureCech X K).X h.symm) ≫ chartPrismSum F G j
  else 0

#print axioms structureCech_chartPrism

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
