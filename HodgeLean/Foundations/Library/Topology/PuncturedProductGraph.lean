module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Topology.PuncturedProductGraphProofs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! Implication from two-sided graph coverage in a common parameter window to a filled product. -/

public section

open Set Topology

namespace HodgeLean.Foundations.Library

/-- The local graphs on both sides give a single filled product over the parameter window.
Source: continuity and inversion are local on open chart sources and targets.
The parameter equation extends to the closure by the Hausdorff diagonal criterion.
-/
theorem openPartialHomeomorph_of_punctured_product_graph {X B C : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [T2Space B] [TopologicalSpace C]
    (p : X → B) (hp : Continuous p) (U : Set B) (R : Set (X × (B × C)))
    (hnonempty : (p ⁻¹' U).Nonempty) (hbase : ∀ q ∈ R, q.2.1 = p q.1)
    (h : PuncturedProductGraphAtlas p U R) :
    ∃ e : OpenPartialHomeomorph X (B × C),
      e.source = p ⁻¹' U ∧ e.target = U ×ˢ (univ : Set C) ∧
      (∀ x ∈ e.source, (e x).1 = p x) ∧
      ∀ x ∈ e.source, ∀ y ∈ e.target, ((x, y) ∈ closure R ↔ e x = y) :=
  openPartialHomeomorph_of_punctured_product_graph_aux p hp U R hnonempty hbase h

-- The label of a nonzero sheet survives closure and differs from the unsigned rule.
example :
    let R : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
      {q | q.1.2 ≠ 0 ∧ q.2 = (q.1.1, -q.1.2)}
    (((3, 1 / 2), (3, -(1 / 2))) ∈ closure R) ∧
      (fun x : ℂ × ℂ ↦ (x.1, -x.2)) (3, 1 / 2) = (3, -(1 / 2)) ∧
      (((3, 1 / 2), (3, 1 / 2)) ∉ closure R) := by
  dsimp only
  refine ⟨subset_closure ⟨by norm_num, rfl⟩, rfl, ?_⟩
  have hclosed : IsClosed {q : (ℂ × ℂ) × (ℂ × ℂ) | q.2.2 = -q.1.2} :=
    isClosed_eq (continuous_snd.comp continuous_snd)
      ((continuous_snd.comp continuous_fst).neg)
  intro h
  have hsub : {q : (ℂ × ℂ) × (ℂ × ℂ) | q.1.2 ≠ 0 ∧ q.2 = (q.1.1, -q.1.2)} ⊆
      {q | q.2.2 = -q.1.2} := by
    intro q hq
    exact congrArg Prod.snd hq.2
  have he := closure_minimal hsub hclosed h
  change (1 / 2 : ℂ) = -(1 / 2) at he
  norm_num at he

end HodgeLean.Foundations.Library
