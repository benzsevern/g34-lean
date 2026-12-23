module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeBoundary

@[expose] public section

/-! # The canonical sphere tuple in the indexed free group -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Append the inverse reversed boundary to the free basis. -/
def peripheralFreeSphereTuple (n : ℕ) : Fin (n + 1) → FreeGroup (Fin n) :=
  Fin.lastCases (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod⁻¹ FreeGroup.of

/-- The canonical tuple satisfies the sphere relation in the retained order. -/
theorem peripheral_free_sphere_relation (n : ℕ) :
    (List.ofFn (peripheralFreeSphereTuple n)).reverse.prod = 1 := by
  rw [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
    List.prod_append, List.prod_singleton]
  simp only [peripheralFreeSphereTuple, Fin.lastCases_last, Fin.lastCases_castSucc,
    inv_mul_cancel]

/-- The canonical tuple has the full sphere presentation universal property. -/
theorem peripheral_free_sphere_universal (n : ℕ) (H : Type) [Group H]
    (v : Fin (n + 1) → H) (hv : (List.ofFn v).reverse.prod = 1) :
    ∃! φ : FreeGroup (Fin n) →* H, ∀ j, φ (peripheralFreeSphereTuple n j) = v j := by
  refine ⟨FreeGroup.lift (fun j => v j.castSucc), ?_, ?_⟩
  · intro j
    induction j using Fin.lastCases with
    | last =>
        simp only [peripheralFreeSphereTuple, Fin.lastCases_last, map_inv,
          map_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def,
          FreeGroup.lift_apply_of]
        exact (peripheral_last_eq v hv).symm
    | cast j => simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc, FreeGroup.lift_apply_of]
  · intro f hf
    apply FreeGroup.ext_hom
    intro j
    rw [FreeGroup.lift_apply_of]
    simpa only [peripheralFreeSphereTuple, Fin.lastCases_castSucc] using hf j.castSucc

/-- The indexed free basis retains the final puncture as well as the free generators. -/
theorem peripheral_free_sphere_equiv_on_tuple {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 1) → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (e : A ≃* FreeGroup (Fin n))
    (he : ∀ j, e (δ j.castSucc) = FreeGroup.of j) (j : Fin (n + 1)) :
    e (δ j) = peripheralFreeSphereTuple n j := by
  induction j using Fin.lastCases with
  | last => simpa only [peripheralFreeSphereTuple, Fin.lastCases_last] using
      peripheral_free_basis_last δ hp e he
  | cast j => simpa only [peripheralFreeSphereTuple, Fin.lastCases_castSucc] using he j

end HodgeLean.Foundations.Program.G34Native
