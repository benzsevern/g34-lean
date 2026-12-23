module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs

/-! The open inclusions for the mixed chart tuples of the Čech prism. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SimplexCategory
open scoped Simplicial
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

/-- The mixed chart tuple of a prism simplex: a vertex sent to `0` in the interval
takes its chart from the first assignment, and the other vertices from the second.
Source: The Stacks Project (2026), §20.25, calculation following Eq. (20.25.0.2),
Tag 01FP (checked against source): the index tuple of the summand at position `a` of
the homotopy. -/
def chartPrismTuple {I J : Type u} (first second : I → J)
    {a b : ℕ} (r : ⦋a⦌ ⟶ ⦋b⦌) (c : ⦋a⦌ ⟶ ⦋1⦌)
    (s : Fin (b + 1) → I) : Fin (a + 1) → J :=
  fun j => if c.toOrderHom j = 0 then first (s (r.toOrderHom j)) else second (s (r.toOrderHom j))

/-- A fine intersection maps into the coarse intersection of its mixed chart tuple.
Source: The Stacks Project (2026), §20.25, calculation following Eq. (20.25.0.2),
Tag 01FP (checked against source).
Tag 01FP treats refinements of one space; the morphism case is the same
calculation with pullback on sections. -/
theorem chartPrism_mapsTo {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F G : CechPullback f K L)
    {a b : ℕ} (r : ⦋a⦌ ⟶ ⦋b⦌) (c : ⦋a⦌ ⟶ ⦋1⦌)
    (s : Fin (b + 1) → L.ι) :
    inter L.U s ≤ f.left ⁻¹ᵁ inter K.U (chartPrismTuple F.chart G.chart r c s) := by
  rw [inter_eq_iInf, inter_eq_iInf]
  intro y hy
  change y ∈ ((⨅ j, L.U (s j) : Y.left.Opens) : Set Y.left) at hy
  change f.left y ∈
    ((⨅ j, K.U (chartPrismTuple F.chart G.chart r c s j) : X.left.Opens) : Set X.left)
  rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter] at hy ⊢
  intro j
  by_cases hc : c.toOrderHom j = 0
  · simp only [chartPrismTuple, if_pos hc]
    exact F.mapsTo (s (r.toOrderHom j)) (hy (r.toOrderHom j))
  · simp only [chartPrismTuple, if_neg hc]
    exact G.mapsTo (s (r.toOrderHom j)) (hy (r.toOrderHom j))

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
