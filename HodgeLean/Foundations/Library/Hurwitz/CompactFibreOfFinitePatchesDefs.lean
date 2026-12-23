module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraphDefs

import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.CompactFibreOfFinitePatches

open MarkedFullBaseChart (position)
open MarkedFullBaseGlobalSheet (radius referenceParameter powered_positions_separated)

local notation "B" => boundary_punctured 17

/-- The open inner branch window associated to a labelled position.
Source: the affine sphere chart and the degree-two coordinate in
`MarkedCompactTotalProofs.baseMap_patchMap`. -/
def branchWindow (b : B) (j : Fin 20) : Set (OnePoint ℂ) :=
  (fun z : ℂ ↦ (z : OnePoint ℂ)) '' Metric.ball (position b j) (radius b / 4)

/-- The inverse image of the closed regular region, including the window boundaries.
Source: the complement of the twenty open inner branch windows. -/
def regularRegion (b : B) : Set (CompactFibre b) :=
  {y | (baseMap y.val).2 ∉ ⋃ j, branchWindow b j}

/-- The distinct closed half-disc images among patches based at the fibre parameter.
Indexing by images removes repetitions from based comparisons with the same image.
Source: `attachedFibreDisc` and the degree-two coordinate in
`MarkedCompactTotalProofs.baseMap_patchMap`. -/
def canonicalPatches (b : B) : Set (Set (CompactFibre b)) :=
  {K | ∃ (a : Patch) (u : pathComponent a.parameter) (hu : u.val.val = b),
    a.centre = b ∧
    K = attachedFibreDisc a u hu '' {z | ‖z.val‖ ≤ (1 / 2 : ℝ)}}

example :
    (OnePoint.infty : OnePoint ℂ) ∉ ⋃ j, branchWindow referenceParameter j := by
  intro h
  obtain ⟨j, hj⟩ := mem_iUnion.mp h
  obtain ⟨z, _, hz⟩ := hj
  exact OnePoint.coe_ne_infty z hz

example :
    (position referenceParameter 0 : OnePoint ℂ) ∈ branchWindow referenceParameter 0 :=
  ⟨_, Metric.mem_ball_self (div_pos (powered_positions_separated referenceParameter).1
    (by norm_num)), rfl⟩

example (b : B) (a : Patch) (u : pathComponent a.parameter)
    (hu : u.val.val = b) (ha : a.centre = b) :
    (attachedFibreDisc a u hu '' {z | ‖z.val‖ ≤ (1 / 2 : ℝ)}) ∈ canonicalPatches b :=
  ⟨a, u, hu, ha, rfl⟩

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.CompactFibreOfFinitePatches
