module

public import HodgeLean.Foundations.Program.G34Native.PrintedPrimitiveNumerator

@[expose] public section

/-! # The integral primitive rank on the conjugate reflection representation -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
/-- Conjugation preserves the rank of the same integral group-ring action.
Source: Serre, Linear Representations of Finite Groups, §6. -/
theorem printedBarPrimitive_val (v : HurwitzPrymRex_Bar (Fin 6 → ℂ)) :
    ((∑ g : PrintedReflectionGroup, (printedPrimitiveCoefficient g : ℂ) •
      HurwitzPrymRex_barRep printedRepresentation g) v).val =
      (∑ g : PrintedReflectionGroup, (printedPrimitiveCoefficient g : ℂ) • printedRepresentation g) v.val := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  change HurwitzPrymRex_Bar.addEquiv (∑ g : PrintedReflectionGroup,
    (printedPrimitiveCoefficient g : ℂ) • HurwitzPrymRex_barRep printedRepresentation g v) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g hg
  change star (printedPrimitiveCoefficient g : ℂ) • printedRepresentation g v.val = _
  simp only [star_intCast]

/-- Conjugation preserves the rank of the same integral group-ring action.
Source: Serre, Linear Representations of Finite Groups, §6. -/
theorem printedBarPrimitive_rank :
    Module.finrank ℂ (LinearMap.range (∑ g : PrintedReflectionGroup, (printedPrimitiveCoefficient g : ℂ) •
      HurwitzPrymRex_barRep printedRepresentation g)) = 1 := by
  let A := ∑ g : PrintedReflectionGroup, (printedPrimitiveCoefficient g : ℂ) • printedRepresentation g
  let B := ∑ g : PrintedReflectionGroup, (printedPrimitiveCoefficient g : ℂ) •
    HurwitzPrymRex_barRep printedRepresentation g
  have hv (v : HurwitzPrymRex_Bar (Fin 6 → ℂ)) : (B v).val = A v.val :=
    printedBarPrimitive_val v
  let j : LinearMap.range B ≃+ LinearMap.range A :=
    { toFun := fun x ↦ ⟨x.val.val, by
        obtain ⟨v, h⟩ := x.property
        exact ⟨v.val, (hv v).symm.trans (congrArg HurwitzPrymRex_Bar.val h)⟩⟩
      invFun := fun x ↦ ⟨HurwitzPrymRex_Bar.of x.val, by
        obtain ⟨v, h⟩ := x.property
        refine ⟨HurwitzPrymRex_Bar.of v, ?_⟩
        apply HurwitzPrymRex_Bar.ext
        exact (hv (HurwitzPrymRex_Bar.of v)).trans h⟩
      left_inv := fun x ↦ Subtype.ext (HurwitzPrymRex_Bar.ext rfl)
      right_inv := fun x ↦ Subtype.ext rfl
      map_add' := fun x y ↦ Subtype.ext rfl }
  have hr := rank_eq_of_equiv_equiv (fun c : ℂ ↦ star c) j
    (Function.Involutive.bijective (f := fun c : ℂ ↦ star c) star_star)
    (fun _ _ ↦ rfl)
  have hf : Module.finrank ℂ (LinearMap.range B) = Module.finrank ℂ (LinearMap.range A) := by
    simp only [Module.finrank, hr]
  exact hf.trans printedPrimitiveCoefficient_rank

#print axioms printedBarPrimitive_val
#print axioms printedBarPrimitive_rank
end HodgeLean.Foundations.Program.G34Native
