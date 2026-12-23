module

public import HodgeLean.Foundations.Motives.CorrespondenceCenteredNormalCoordinates

@[expose] public section

/-! # Actual graph support pulled back to a flattened target normal disk
-/
noncomputable section
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Pulling an original graph support back along the literal normal disk
leaves exactly its original source fibre over the marked point, at disk coordinate zero.
Source: Fulton, Intersection Theory, §19.1, transverse normal-disk calculation. -/
theorem graph_support_preimage_normal_disk
    {A M : Type} [TopologicalSpace M] (r p : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : M) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (V : Set (Fin p → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
    (f : A → M) (T : Set A) (hf : ∀ a ∈ T, f a ∈ S) :
    (fun a : A × V => (a.1, e.symm ((e x).1, a.2.val))) ⁻¹'
        {b : A × M | b.1 ∈ T ∧ f b.1 = b.2} =
      {a : A | a ∈ T ∧ f a = x} ×ˢ {v : V | v.val = 0} := by
  have hzero : e.symm ((e x).1, (0 : Fin p → ℂ)) = x := by
    have he : ((e x).1, (0 : Fin p → ℂ)) = e x := Prod.ext rfl hx0.symm
    rw [he, e.left_inv hx]
  ext a
  change (a.1 ∈ T ∧ f a.1 = e.symm ((e x).1, a.2.val)) ↔
    (a.1 ∈ T ∧ f a.1 = x) ∧ a.2.val = 0
  constructor
  · rintro ⟨ha, hmap⟩
    have hvS : e.symm ((e x).1, a.2.val) ∈ S := hmap ▸ hf a.1 ha
    have hv0 := (hS _ (e.map_target (hV a.2.val a.2.property))).mp hvS
    rw [e.right_inv (hV a.2.val a.2.property)] at hv0
    change a.2.val = 0 at hv0
    exact ⟨⟨ha, hmap.trans (by rw [hv0, hzero])⟩, hv0⟩
  · rintro ⟨⟨ha, hmap⟩, hv0⟩
    exact ⟨ha, hmap.trans (by rw [hv0, hzero])⟩

/-- An actual finite source fibre gives finite graph support after the literal
normal-disk pullback, in the original product with that disk.
Source: Fulton, Intersection Theory, §19.1, transverse normal-disk calculation. -/
theorem finite_graph_support_preimage_normal_disk
    {A M : Type} [TopologicalSpace M] (r p : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : M) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (V : Set (Fin p → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target)
    (f : A → M) (T : Set A) (hf : ∀ a ∈ T, f a ∈ S)
    (hfinite : {a : A | a ∈ T ∧ f a = x}.Finite) :
    ((fun a : A × V => (a.1, e.symm ((e x).1, a.2.val))) ⁻¹'
      {b : A × M | b.1 ∈ T ∧ f b.1 = b.2}).Finite := by
  rw [graph_support_preimage_normal_disk r p e x hx hx0 S hS V hV f T hf]
  have hz : Set.Subsingleton {v : V | v.val = 0} := by
    intro v hv w hw
    exact Subtype.ext (hv.trans hw.symm)
  exact hfinite.prod hz.finite

/-- The actual graph points over the normal disk are in bijection with the
original source fibre, retaining the original source point under projection.
Source: Fulton, Intersection Theory, §19.1, transverse normal-disk calculation. -/
def graphNormalDiskFibreEquiv
    {A M : Type} [TopologicalSpace M] (r p : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : M) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (V : Set (Fin p → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target) (h0V : 0 ∈ V)
    (f : A → M) (T : Set A) (hf : ∀ a ∈ T, f a ∈ S) :
    ((fun a : A × V => (a.1, e.symm ((e x).1, a.2.val))) ⁻¹'
      {b : A × M | b.1 ∈ T ∧ f b.1 = b.2}) ≃ {a : A | a ∈ T ∧ f a = x} := by
  let Z := (fun a : A × V => (a.1, e.symm ((e x).1, a.2.val))) ⁻¹'
    {b : A × M | b.1 ∈ T ∧ f b.1 = b.2}
  let F := {a : A | a ∈ T ∧ f a = x}
  have he : Z = F ×ˢ {v : V | v.val = 0} :=
    graph_support_preimage_normal_disk r p e x hx hx0 S hS V hV f T hf
  let E : Z ≃ F :=
    { toFun := fun a => ⟨a.val.1, by
        exact ((Set.ext_iff.mp he a.val).mp a.property).1⟩
      invFun := fun a => ⟨(a.val, ⟨0, h0V⟩), by
        rw [he]
        exact ⟨a.property, rfl⟩⟩
      left_inv := by
        intro a
        apply Subtype.ext
        change (a.val.1, (⟨0, h0V⟩ : V)) = a.val
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact ((Set.ext_iff.mp he a.val).mp a.property).2.symm
      right_inv := fun a => Subtype.ext rfl }
  exact E

/-- The literal graph pullback to the normal disk retains exactly the cardinality
of the original source fibre, including the original zero disk coordinate.
Source: Fulton, Intersection Theory, §19.1, transverse normal-disk calculation. -/
theorem card_graph_support_preimage_normal_disk
    {A M : Type} [TopologicalSpace M] (r p : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ)))
    (x : M) (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (V : Set (Fin p → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target) (h0V : 0 ∈ V)
    (f : A → M) (T : Set A) (hf : ∀ a ∈ T, f a ∈ S) :
    Nat.card ((fun a : A × V => (a.1, e.symm ((e x).1, a.2.val))) ⁻¹'
      {b : A × M | b.1 ∈ T ∧ f b.1 = b.2}) =
      Nat.card {a : A | a ∈ T ∧ f a = x} := by
  exact Nat.card_congr (graphNormalDiskFibreEquiv r p e x hx hx0 S hS V hV h0V f T hf)

end HodgeLean.Foundations.Motives
