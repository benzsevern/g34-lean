module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.ContinuousOn

public import HodgeLean.Foundations.Program.SchoenTransferQ3FibreChartsProofs

@[expose] public section

/-! Implication from an embedded level and ambient product coordinates to a topological chart with
exact normal-coordinate target. The comparison with the smooth locus and stalk dimensions of a
scheme pullback is not proved in this file. -/
open Topology Function Set
namespace HodgeLean.Foundations.Program

/-- Restrict an ambient product chart to an embedded level.
Source: de Cataldo–Migliorini, Ann. ENS 35 (2002), §3.2, p. 768,
paragraph preceding Lemma 3.2.5. -/
theorem embedded_fibre_normal_chart
    {M N E F : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace E] [TopologicalSpace F]
    (j : N → M) (hj : IsEmbedding j)
    (e : OpenPartialHomeomorph M (E × F)) (a : E)
    (hlevel : ∀ m ∈ e.source, m ∈ Set.range j ↔ (e m).1 = a)
    (point : N) :
    ∃ c : OpenPartialHomeomorph N F,
      c.source = j ⁻¹' e.source ∧
      c.target = {v | (a, v) ∈ e.target} ∧
      ∀ n, c n = (e (j n)).2 :=
  embedded_fibre_normal_chart_aux j hj e a hlevel point

example
    {M N E F : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace E] [TopologicalSpace F]
    (j : N → M) (hj : IsEmbedding j)
    (e : OpenPartialHomeomorph M (E × F)) (a : E)
    (hlevel : ∀ m ∈ e.source, m ∈ Set.range j ↔ (e m).1 = a)
    (point : N) :
    ∃ c : OpenPartialHomeomorph N F,
      c.source = j ⁻¹' e.source ∧
      c.target = {v | (a, v) ∈ e.target} ∧
      ∀ n, c n = (e (j n)).2 :=
  embedded_fibre_normal_chart j hj e a hlevel point

/-- Restricting an ambient product chart to an embedded tangential level
set gives a chart with precisely the ambient normal coordinates. -/
theorem s4_q3_embedded_fibre_normal_chart
    {M N E F : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace E] [TopologicalSpace F]
    (j : N → M) (hj : IsEmbedding j) (e : OpenPartialHomeomorph M (E × F)) (a : E)
    (hlevel : ∀ m ∈ e.source, m ∈ Set.range j ↔ (e m).1 = a)
    (x : N) (hx : j x ∈ e.source) :
    ∃ es : OpenPartialHomeomorph N F,
      es.source = j ⁻¹' e.source ∧ x ∈ es.source ∧
        ∀ n, es n = (e (j n)).2 := by
  obtain ⟨es, hsource, _, hnormal⟩ := embedded_fibre_normal_chart j hj e a hlevel x
  refine ⟨es, hsource, ?_, hnormal⟩
  rw [hsource]
  exact hx

end HodgeLean.Foundations.Program
