module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSliceFibreCardinality
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-! # Constructing exact finite slice supports from their original fibres
-/
noncomputable section
namespace HodgeLean.Foundations.Motives

/-- A slice with finite marked fibre and zero normal parameter has an exact
finite support, retaining every point and the original fibre cardinality.
Source: Fulton, Intersection Theory, §1.4, finite fibres. -/
theorem finite_slice_support
    {A D Z : Type*} (d : D) (F : A × D → Z) (T : Set Z)
    (hzero : ∀ z, F z ∈ T → z.2 = d)
    (hfinite : {a : A | F (a, d) ∈ T}.Finite) :
    ∃ S : Finset (A × D),
      (∀ z, F z ∈ T ↔ z ∈ S) ∧ (∀ z ∈ S, z.2 = d) ∧
      S.card = Nat.card {a : A | F (a, d) ∈ T} := by
  classical
  have hset : F ⁻¹' T = {a : A | F (a, d) ∈ T} ×ˢ ({d} : Set D) := by
    ext z
    change F z ∈ T ↔ F (z.1, d) ∈ T ∧ z.2 = d
    constructor
    · intro hz
      have hd := hzero z hz
      exact ⟨by simpa only [← hd] using hz, hd⟩
    · rintro ⟨hz, hd⟩
      simpa only [← hd] using hz
  have hpre : (F ⁻¹' T).Finite := by
    rw [hset]
    exact hfinite.prod (Set.finite_singleton d)
  let S := hpre.toFinset
  have hF : ∀ z, F z ∈ T ↔ z ∈ S := fun z => hpre.mem_toFinset.symm
  have hS0 : ∀ z ∈ S, z.2 = d := fun z hz => hzero z ((hF z).mpr hz)
  exact ⟨S, hF, hS0, finite_slice_fibre_cardinality d F T S hS0 hF⟩

-- The actual finite support has three points; the zero mutation fails.
example : ∃ S : Finset (Fin 3 × Unit),
    (∀ z, id z ∈ (Set.univ : Set (Fin 3 × Unit)) ↔ z ∈ S) ∧
      S.card = 3 ∧ S.card ≠ 0 := by
  obtain ⟨S, hF, _, hcard⟩ := finite_slice_support () id (Set.univ : Set (Fin 3 × Unit))
    (fun z _ => Subsingleton.elim _ _) (Set.toFinite _)
  have hcard' : S.card = 3 := by
    simpa [Nat.card_eq_fintype_card] using hcard
  exact ⟨S, hF, hcard', by omega⟩

end HodgeLean.Foundations.Motives
