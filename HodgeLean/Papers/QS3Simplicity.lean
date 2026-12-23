module

public import HodgeLean.Papers.QS3Transport

@[expose] public section

/-! Opposite-pair transport for QS3 supplier data.
-/
set_option maxHeartbeats 200000
noncomputable section
namespace HodgeLean.Papers

theorem qs3_simple_perm {m : ℕ} {α β : List ℕ} (h : α.Perm β) :
    IsSimpleExps m α ↔ IsSimpleExps m β := by
  constructor
  · rintro ⟨L, hL, hp⟩
    exact ⟨L, hL.trans h, hp⟩
  · rintro ⟨L, hL, hp⟩
    exact ⟨L, hL.trans h.symm, hp⟩

theorem qs3_simple_map {m : ℕ} [NeZero m] (a : (ZMod m)ˣ) {α : List ℕ}
    (h : IsSimpleExps m α) :
    IsSimpleExps m (α.map fun n : ℕ => ((a : ZMod m) * (n : ZMod m)).val) := by
  obtain ⟨L, hL, hp⟩ := h
  let f : ℕ → ℕ := fun n : ℕ => ((a : ZMod m) * (n : ZMod m)).val
  refine ⟨L.map (fun p => (f p.1, f p.2)), ?_, ?_⟩
  · simpa only [List.flatMap_map, List.map_flatMap, List.map_cons, List.map_nil,
      Function.comp_def] using hL.map f
  · intro p hmem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
    have hz : ((q.1 + q.2 : ℕ) : ZMod m) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero (hp q hq)
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change ((f q.1 + f q.2 : ℕ) : ZMod m) = 0
    simp only [Nat.cast_add, f, ZMod.natCast_zmod_val]
    rw [← mul_add, ← Nat.cast_add, hz, mul_zero]

theorem qs3_simple_multiset_forward {m : ℕ} [NeZero m] (a : (ZMod m)ˣ)
    (M : Multiset (ZMod m)) (h : IsSimpleExps m (M.map ZMod.val).toList) :
    IsSimpleExps m ((M.map (fun x => (a : ZMod m) * x)).map ZMod.val).toList := by
  have hs := qs3_simple_map a h
  have hp : ((M.map ZMod.val).toList.map
      (fun n : ℕ => ((a : ZMod m) * (n : ZMod m)).val)).Perm
      ((M.map (fun x => (a : ZMod m) * x)).map ZMod.val).toList := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.map_coe, Multiset.coe_toList]
    simp only [ Multiset.coe_toList, Multiset.map_map, Function.comp_def,
      ZMod.natCast_zmod_val]
  exact (qs3_simple_perm hp).mp hs

theorem qs3_simple_multiset {m : ℕ} [NeZero m] (a : (ZMod m)ˣ)
    (M : Multiset (ZMod m)) :
    IsSimpleExps m (M.map ZMod.val).toList ↔
      IsSimpleExps m ((M.map (fun x => (a : ZMod m) * x)).map ZMod.val).toList := by
  constructor
  · exact qs3_simple_multiset_forward a M
  · intro h
    have hi := qs3_simple_multiset_forward a⁻¹ _ h
    simpa only [Multiset.map_map, Function.comp_def, ← mul_assoc, Units.inv_mul,
      one_mul, Multiset.map_id] using hi

end HodgeLean.Papers
