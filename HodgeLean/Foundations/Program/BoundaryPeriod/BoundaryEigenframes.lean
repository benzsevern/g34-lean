module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryCommonFrames

@[expose] public section

/-!
# Both embedding summands in the limiting Hodge frame

The full frame splits into two eigenspace frames with distinct eigenvalues.
This retains the conjugate summand while computing the selected rank.
-/

noncomputable section
open Module

namespace HodgeLean.Foundations.Program
variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- B5: intersecting a split eigenframe with one eigenspace selects exactly
that part of the frame. The other embedding summand remains in the input.
Source: G34 v1.5, Lemma 8.3; semisimplicity of the imaginary quadratic action. -/
theorem boundary_eigenframe_intersection {r s : ℕ}
    (σ : Fin r ⊕ Fin s → H) (A : Module.End ℂ H) (a₁ a₂ : ℂ) (hne : a₁ ≠ a₂)
    (hleft : ∀ i, A (σ (Sum.inl i)) = a₁ • σ (Sum.inl i))
    (hright : ∀ j, A (σ (Sum.inr j)) = a₂ • σ (Sum.inr j)) :
    Submodule.span ℂ (Set.range σ) ⊓ A.eigenspace a₁ =
      Submodule.span ℂ (Set.range fun i ↦ σ (Sum.inl i)) := by
  let P := Submodule.span ℂ (Set.range fun i ↦ σ (Sum.inl i))
  let Q := Submodule.span ℂ (Set.range fun j ↦ σ (Sum.inr j))
  have hP : P ≤ A.eigenspace a₁ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (hleft i)
  have hQ : Q ≤ A.eigenspace a₂ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (hright j)
  have hspan : Submodule.span ℂ (Set.range σ) = P ⊔ Q := by
    rw [show Set.range σ = Set.range (fun i ↦ σ (Sum.inl i)) ∪
      Set.range (fun j ↦ σ (Sum.inr j)) from by
        ext x
        constructor
        · rintro ⟨i | j, rfl⟩
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨j, rfl⟩
        · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨Sum.inl i, rfl⟩
          · exact ⟨Sum.inr j, rfl⟩,
      Submodule.span_union]
  apply le_antisymm
  · intro x hx
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp (hspan ▸ hx.1)
    have hvA := Module.End.mem_eigenspace_iff.mp (hP hv)
    have hwA := Module.End.mem_eigenspace_iff.mp (hQ hw)
    have hxA := Module.End.mem_eigenspace_iff.mp hx.2
    rw [← hvw, map_add, hvA, hwA, smul_add] at hxA
    have hzero : (a₂ - a₁) • w = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel hxA
    have hwzero : w = 0 := (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne.symm)
    rw [hwzero, add_zero] at hvw
    exact hvw ▸ hv
  · intro x hx
    exact ⟨hspan.symm ▸ (show x ∈ P ⊔ Q from (show P ≤ P ⊔ Q from le_sup_left) hx), hP hx⟩

/-- B5: the selected embedding Hodge rank is the size of its half of the
full independent eigenframe, without a separate rational VHS on that half.
Source: G34 v1.5, Lemma 8.3; Grassmannian frame ranks. -/
theorem boundary_eigenframe_finrank {r s : ℕ}
    (σ : Fin r ⊕ Fin s → H) (hli : LinearIndependent ℂ σ)
    (A : Module.End ℂ H) (a₁ a₂ : ℂ) (hne : a₁ ≠ a₂)
    (hleft : ∀ i, A (σ (Sum.inl i)) = a₁ • σ (Sum.inl i))
    (hright : ∀ j, A (σ (Sum.inr j)) = a₂ • σ (Sum.inr j)) :
    finrank ℂ ↥(Submodule.span ℂ (Set.range σ) ⊓ A.eigenspace a₁) = r := by
  rw [boundary_eigenframe_intersection σ A a₁ a₂ hne hleft hright]
  exact boundary_frame_finrank (hli.comp Sum.inl Sum.inl_injective)

end HodgeLean.Foundations.Program
