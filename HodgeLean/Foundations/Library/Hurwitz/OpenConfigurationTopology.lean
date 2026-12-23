module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.OpenConfigurationTopologyProofs

/-! Implication from continuity to openness of a finite moving complement, and from open
normed-space charts to loop-null neighbourhoods. -/

public section

namespace HodgeLean.Foundations.Library.Hurwitz

/-- Excluding the graphs of finitely many continuous coordinates gives an open subset.
Source: Mathlib's `isOpen_ne_fun` and `isOpen_iInter_of_finite`. -/
theorem isOpen_movingGraphComplement {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    [T2Space Y] {ι : Type*} [Finite ι] (branch : ι → B → Y)
    (hbranch : ∀ j, Continuous (branch j)) :
    IsOpen {p : B × Y | p.2 ∉ Set.range (fun j ↦ branch j p.1)} :=
  isOpen_movingGraphComplement_aux branch hbranch

example : IsOpen {p : ℝ × ℝ | p.2 ∉ Set.range (fun _ : Unit ↦ p.1)} :=
  isOpen_movingGraphComplement (fun _ : Unit ↦ id) (fun _ ↦ continuous_id)

/-- A small chart ball in an open subset kills every based loop in that ball.
Source: Hatcher, Algebraic Topology, §1.3, semilocal simple connectivity of manifolds;
Mathlib's `convex_ball` and `Convex.contractibleSpace`. -/
theorem openSubset_loopNullNeighborhood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {s : Set X} (hs : IsOpen s) :
    ∀ x : s, ∃ U : TopologicalSpace.Opens s, ∃ hx : x ∈ U,
      ∀ l : FundamentalGroup U ⟨x, hx⟩,
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, s)) ⟨x, hx⟩ l = 1 :=
  openSubset_loopNullNeighborhood_aux (E := E) hs

example (s : Set ℝ) (hs : IsOpen s) (x : s) :
    ∃ U : TopologicalSpace.Opens s, ∃ hx : x ∈ U,
      ∀ l : FundamentalGroup U ⟨x, hx⟩,
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, s)) ⟨x, hx⟩ l = 1 :=
  openSubset_loopNullNeighborhood (E := ℝ) hs x

end HodgeLean.Foundations.Library.Hurwitz
