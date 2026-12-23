module

public import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingAtlas
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

namespace MarkedPlumbingAtlasDefs

/-- First label of each interval.
Source: G34 v1.5, Appendix A, interval table. -/
def plumbingLeft : Fin 17 → ℕ :=
  ![1, 1, 2, 3, 4, 5, 5, 7, 9, 9, 9, 9, 9, 11, 13, 13, 15]

example : plumbingLeft 5 = 5 := rfl

/-- Last label of each interval.
Source: G34 v1.5, Appendix A, interval table. -/
def plumbingRight : Fin 17 → ℕ :=
  ![8, 18, 8, 8, 8, 6, 8, 8, 10, 12, 16, 17, 18, 12, 14, 16, 16]

example : plumbingRight 5 = 6 := rfl

/-- Midpoint when label one has affine coordinate zero.
Source: G34 v1.5, Lemma 8.2 and Appendix A. -/
def plumbingCenter (j : Fin 17) : ℂ :=
  ((plumbingLeft j : ℂ) + (plumbingRight j : ℂ)) / 2 - 1

example (j : Fin 17) :
    plumbingCenter j = ((plumbingLeft j : ℂ) + (plumbingRight j : ℂ)) / 2 - 1 := rfl

/-- The strict containment chain from the root to each leaf, excluding the root.
Source: G34 v1.5, Appendix A, interval table. -/
def plumbingChain : Fin 20 → List (Fin 17) :=
  ![[1, 0], [1, 0, 2], [1, 0, 2, 3], [1, 0, 2, 3, 4],
    [1, 0, 2, 3, 4, 6, 5], [1, 0, 2, 3, 4, 6, 5],
    [1, 0, 2, 3, 4, 6, 7], [1, 0, 2, 3, 4, 6, 7],
    [1, 12, 11, 10, 9, 8], [1, 12, 11, 10, 9, 8],
    [1, 12, 11, 10, 9, 13], [1, 12, 11, 10, 9, 13],
    [1, 12, 11, 10, 15, 14], [1, 12, 11, 10, 15, 14],
    [1, 12, 11, 10, 15, 16], [1, 12, 11, 10, 15, 16],
    [1, 12, 11], [1, 12], [], []]

example : plumbingChain 4 = [1, 0, 2, 3, 4, 6, 5] := rfl

/-- Compose affine scales about the centres in a given chain.
Source: G34 v1.5, Lemma 8.2, plumbing coordinates. -/
def plumbingPosition (q : Fin 17 → ℂ) (leaf : ℂ) : List (Fin 17) → ℂ
  | [] => leaf
  | j :: tail => plumbingCenter j + q j * (plumbingPosition q leaf tail - plumbingCenter j)

example (q : Fin 17 → ℂ) (leaf : ℂ) : plumbingPosition q leaf [] = leaf := rfl

theorem plumbingPosition_continuous (leaf : ℂ) (chain : List (Fin 17)) :
    Continuous (fun q => plumbingPosition q leaf chain) := by
  induction chain with
  | nil => exact continuous_const
  | cons j tail ih =>
    exact continuous_const.add ((continuous_apply j).mul (ih.sub continuous_const))

/-- Every affine scale in the chain acts as the identity at unit scale.
Source: G34 v1.5, Lemma 8.2 and Appendix A, plumbing coordinates. -/
theorem plumbingPosition_one (leaf : ℂ) (chain : List (Fin 17)) :
    plumbingPosition 1 leaf chain = leaf := by
  induction chain with
  | nil => rfl
  | cons j tail ih =>
    rw [plumbingPosition, Pi.one_apply, one_mul, ih]
    abel

end MarkedPlumbingAtlasDefs

/-- The ordered branch evaluations obtained by composing the affine scales about
the interval midpoints, from the root to each labelled leaf.
Source: G34 v1.5, Lemma 8.2 and Appendix A (the seventeen intervals). -/
def marked_plumbing_branches : C((Fin 17 → ℂ), (Fin 20 → OnePoint ℂ)) where
  toFun q i := (MarkedPlumbingAtlasDefs.plumbingPosition q i.val
    (MarkedPlumbingAtlasDefs.plumbingChain i) : ℂ)
  continuous_toFun := continuous_pi fun i =>
    OnePoint.continuous_coe.comp
      (MarkedPlumbingAtlasDefs.plumbingPosition_continuous i.val
        (MarkedPlumbingAtlasDefs.plumbingChain i))

example : marked_plumbing_branches 1 = printedCoverBase.branch :=
  funext fun i => congrArg (fun z : ℂ => (z : OnePoint ℂ))
    (MarkedPlumbingAtlasDefs.plumbingPosition_one i.val
      (MarkedPlumbingAtlasDefs.plumbingChain i))

/-- A polydisc containing both the central parameter and the all-ones reference.
Source: G34 v1.5, Lemma 8.2; the radius is chosen using the Appendix A interval gaps. -/
def marked_plumbing_neighborhood : TopologicalSpace.Opens (Fin 17 → ℂ) :=
  ⟨⋂ j : Fin 17, {q : Fin 17 → ℂ | ‖q j‖ < (1001 / 1000 : ℝ)},
    isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).norm continuous_const⟩

example : (0 : Fin 17 → ℂ) ∈ marked_plumbing_neighborhood := by
  apply Set.mem_iInter.mpr
  intro j
  change ‖(0 : ℂ)‖ < (1001 / 1000 : ℝ)
  norm_num

/-- The all-ones parameter in the punctured plumbing polydisc.
Source: G34 v1.5, Lemma 8.2 and Appendix A, with the affine scales set to one. -/
def marked_plumbing_basepoint :
    {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0} := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · apply Set.mem_iInter.mpr
    intro j
    change ‖(1 : ℂ)‖ < (1001 / 1000 : ℝ)
    norm_num
  · intro j
    exact one_ne_zero

example : marked_plumbing_basepoint.val.val = 1 := rfl

end HodgeLean.Foundations.Program.G34Native
