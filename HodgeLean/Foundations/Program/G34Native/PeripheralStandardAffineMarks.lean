module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPaths
public import HodgeLean.Foundations.Program.G34Native.PeripheralSpherePresentation

@[expose] public section

/-! # A common affine chart putting the standard base below the real punctures -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The standard finite marks in the holomorphic coordinate `z ↦ -z`. -/
def peripheralStandardAffineMark (n : ℕ) (j : Fin (n + 1)) : ℂ :=
  -(peripheralStandardMark n j : ℂ)

/-- The affine coordinate identifies exactly the finite punctures. -/
theorem peripheral_standard_affine_mark_mem (n : ℕ) (z : ℂ) :
    z ∈ Set.range (peripheralStandardAffineMark n) ↔
      ((-z : ℂ) : OnePoint ℂ) ∈ Set.range (peripheralStandardBranch n) := by
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j.castSucc, ?_⟩
    simp [peripheralStandardBranch, peripheralStandardAffineMark, j.isLt]
  · rintro ⟨i, hi⟩
    by_cases hfin : i.val < n + 1
    · have hz : (peripheralStandardMark n ⟨i.val, hfin⟩ : ℂ) = -z := by
        apply OnePoint.coe_injective
        simpa only [peripheralStandardBranch, dif_pos hfin] using hi
      refine ⟨⟨i.val, hfin⟩, ?_⟩
      dsimp [peripheralStandardAffineMark]
      rw [hz, neg_neg]
    · have h := hi
      simp only [peripheralStandardBranch, dif_neg hfin] at h
      exact False.elim (OnePoint.coe_ne_infty (-z) h.symm)

/-- Negation followed by affine inclusion gives the same punctured sphere. -/
theorem peripheral_standard_affine_homeomorph (n : ℕ) :
    ∃ J : {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)} ≃ₜ
        {z : OnePoint ℂ // z ∉ Set.range (peripheralStandardBranch n)},
      ∀ z, (J z : OnePoint ℂ) = ((-(z : ℂ) : ℂ) : OnePoint ℂ) := by
  have hinfty : OnePoint.infty ∈ Set.range (peripheralStandardBranch n) := by
    refine ⟨Fin.last (n + 1), ?_⟩
    simp [peripheralStandardBranch]
  obtain ⟨E, hE⟩ := RiemannRochTop_affine_complement_homeomorph
    (Set.range (peripheralStandardBranch n)) hinfty
  let N : {z : ℂ // z ∉ Set.range (peripheralStandardAffineMark n)} ≃ₜ
      {z : ℂ // (z : OnePoint ℂ) ∉ Set.range (peripheralStandardBranch n)} :=
    (Homeomorph.neg ℂ).subtype (fun z => by
      exact not_congr (peripheral_standard_affine_mark_mem n z))
  exact ⟨N.trans E, fun z => hE (N z)⟩

#print axioms peripheralStandardAffineMark
#print axioms peripheral_standard_affine_mark_mem
#print axioms peripheral_standard_affine_homeomorph
end HodgeLean.Foundations.Program.G34Native
