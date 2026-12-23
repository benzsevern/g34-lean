module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Topology.PuncturedProductGraphDefs

public section

open Set Topology

namespace HodgeLean.Foundations.Library

theorem openPartialHomeomorph_of_punctured_product_graph_aux {X B C : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [T2Space B] [TopologicalSpace C]
    (p : X → B) (hp : Continuous p) (U : Set B) (R : Set (X × (B × C)))
    (hnonempty : (p ⁻¹' U).Nonempty) (hbase : ∀ q ∈ R, q.2.1 = p q.1)
    (h : PuncturedProductGraphAtlas p U R) :
    ∃ e : OpenPartialHomeomorph X (B × C),
      e.source = p ⁻¹' U ∧ e.target = U ×ˢ (univ : Set C) ∧
      (∀ x ∈ e.source, (e x).1 = p x) ∧
      ∀ x ∈ e.source, ∀ y ∈ e.target, ((x, y) ∈ closure R ↔ e x = y) := by
  classical
  let S := p ⁻¹' U
  let T := U ×ˢ (univ : Set C)
  let Good (e : OpenPartialHomeomorph X (B × C)) : Prop :=
    e.source ⊆ S ∧ e.target ⊆ T ∧
      ∀ x ∈ S, ∀ y ∈ T, (x ∈ e.source ∨ y ∈ e.target) →
        ((x, y) ∈ closure R ↔ x ∈ e.source ∧ e x = y)
  have hsource (x : S) : ∃ e : Subtype Good, x.val ∈ e.val.source := by
    obtain ⟨e, he, hx⟩ := h.1 x.val x.property
    exact ⟨⟨e, he⟩, hx⟩
  have htarget (y : T) : ∃ e : Subtype Good, y.val ∈ e.val.target := by
    obtain ⟨e, he, hy⟩ := h.2 y.val y.property
    exact ⟨⟨e, he⟩, hy⟩
  choose sourceChart source_mem using hsource
  choose targetChart target_mem using htarget
  obtain ⟨x₀, hx₀⟩ := hnonempty
  let f (x : X) : B × C :=
    if hx : x ∈ S then (sourceChart ⟨x, hx⟩).val x else (sourceChart ⟨x₀, hx₀⟩).val x₀
  let g (y : B × C) : X :=
    if hy : y ∈ T then (targetChart ⟨y, hy⟩).val.symm y else x₀
  have hf_eq {x : X} (hx : x ∈ S) : f x = (sourceChart ⟨x, hx⟩).val x :=
    dite_eq_left hx
  have hg_eq {y : B × C} (hy : y ∈ T) : g y = (targetChart ⟨y, hy⟩).val.symm y :=
    dite_eq_left hy
  have hf {x : X} (hx : x ∈ S) : f x ∈ T := by
    rw [hf_eq hx]
    exact (sourceChart ⟨x, hx⟩).property.2.1
      ((sourceChart ⟨x, hx⟩).val.map_source (source_mem ⟨x, hx⟩))
  have hg {y : B × C} (hy : y ∈ T) : g y ∈ S := by
    rw [hg_eq hy]
    exact (targetChart ⟨y, hy⟩).property.1
      ((targetChart ⟨y, hy⟩).val.map_target (target_mem ⟨y, hy⟩))
  have row {x : X} {y : B × C} (hx : x ∈ S) (hy : y ∈ T) :
      (x, y) ∈ closure R ↔ f x = y := by
    rw [hf_eq hx]
    have hm := source_mem ⟨x, hx⟩
    exact ((sourceChart ⟨x, hx⟩).property.2.2 x hx y hy (Or.inl hm)).trans
      (and_iff_right hm)
  have col {x : X} {y : B × C} (hx : x ∈ S) (hy : y ∈ T) :
      (x, y) ∈ closure R ↔ g y = x := by
    rw [hg_eq hy]
    let e := (targetChart ⟨y, hy⟩).val
    have hm : y ∈ e.target := target_mem ⟨y, hy⟩
    refine ((targetChart ⟨y, hy⟩).property.2.2 x hx y hy (Or.inr hm)).trans ?_
    change x ∈ e.source ∧ e x = y ↔ e.symm y = x
    constructor
    · rintro ⟨hxs, he⟩
      rw [← he]
      exact e.left_inv hxs
    · intro he
      rw [← he]
      exact ⟨e.map_target hm, e.right_inv hm⟩
  have hS : (⋃ e : Subtype Good, e.val.source) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨e, he⟩ := mem_iUnion.mp hx
      exact e.property.1 he
    · intro hx
      exact mem_iUnion.mpr ⟨sourceChart ⟨x, hx⟩, source_mem ⟨x, hx⟩⟩
  have hT : (⋃ e : Subtype Good, e.val.target) = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨e, he⟩ := mem_iUnion.mp hy
      exact e.property.2.1 he
    · intro hy
      exact mem_iUnion.mpr ⟨targetChart ⟨y, hy⟩, target_mem ⟨y, hy⟩⟩
  have hcf : ContinuousOn f S := by
    rw [← hS]
    refine ContinuousOn.iUnion_of_isOpen ?_ (fun e : Subtype Good ↦ e.val.open_source)
    intro e
    refine e.val.continuousOn.congr ?_
    intro x hx
    have hxS := e.property.1 hx
    have hyT := e.property.2.1 (e.val.map_source hx)
    exact (row hxS hyT).mp ((e.property.2.2 x hxS (e.val x) hyT (Or.inl hx)).mpr
      ⟨hx, rfl⟩)
  have hcg : ContinuousOn g T := by
    rw [← hT]
    refine ContinuousOn.iUnion_of_isOpen ?_ (fun e : Subtype Good ↦ e.val.open_target)
    intro e
    refine e.val.continuousOn_symm.congr ?_
    intro y hy
    have hx := e.val.map_target hy
    have hxS := e.property.1 hx
    have hyT := e.property.2.1 hy
    exact (col hxS hyT).mp ((e.property.2.2 (e.val.symm y) hxS y hyT (Or.inr hy)).mpr
      ⟨hx, e.val.right_inv hy⟩)
  let e : OpenPartialHomeomorph X (B × C) :=
    { toFun := f
      invFun := g
      source := S
      target := T
      map_source' := fun _ hx ↦ hf hx
      map_target' := fun _ hy ↦ hg hy
      left_inv' := fun _ hx ↦ (col hx (hf hx)).mp ((row hx (hf hx)).mpr rfl)
      right_inv' := fun _ hy ↦ (row (hg hy) hy).mp ((col (hg hy) hy).mpr rfl)
      open_source := hS ▸ isOpen_iUnion (fun c ↦ c.val.open_source)
      open_target := hT ▸ isOpen_iUnion (fun c ↦ c.val.open_target)
      continuousOn_toFun := hcf
      continuousOn_invFun := hcg }
  have hclosed : IsClosed {q : X × (B × C) | q.2.1 = p q.1} :=
    isClosed_eq (continuous_fst.comp continuous_snd) (hp.comp continuous_fst)
  refine ⟨e, rfl, rfl, ?_, fun _ hx _ hy ↦ row hx hy⟩
  intro x hx
  have hsubset : R ⊆ {q : X × (B × C) | q.2.1 = p q.1} :=
    fun q hq ↦ hbase q hq
  exact closure_minimal hsubset hclosed ((row hx (hf hx)).mpr rfl)

#print axioms openPartialHomeomorph_of_punctured_product_graph_aux

end HodgeLean.Foundations.Library
