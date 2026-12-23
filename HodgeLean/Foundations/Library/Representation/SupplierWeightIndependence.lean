module

public import HodgeLean.Foundations.Library.Representation.SupplierWeightSpaces

/-! Independence of joint weight spaces, beyond pairwise trivial intersection. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- A finite sum of vectors belonging to distinct joint weights vanishes only term by term.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16
(independence of distinct weights, by applying an action operator minus one weight value). -/
theorem supplier_weight_sum_eq_zero (ρ : Representation k G V) (A : Subgroup G)
    (s : Finset (A →* kˣ)) (v : (A →* kˣ) → V)
    (hv : ∀ χ ∈ s, v χ ∈ supplierWeightSpace ρ A χ)
    (hsum : ∑ χ ∈ s, v χ = 0) : ∀ χ ∈ s, v χ = 0 := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    intro χ hχ
    simp at hχ
  | @insert χ₀ s hnot ih =>
    have hs0 : ∀ ψ ∈ s, v ψ = 0 := by
      intro ψ hψ
      have hne : ψ ≠ χ₀ := fun he => hnot (he ▸ hψ)
      obtain ⟨a, ha⟩ : ∃ a : A, ψ a ≠ χ₀ a := by
        by_contra h
        push Not at h
        exact hne (MonoidHom.ext h)
      let w : (A →* kˣ) → V := fun θ => ((θ a : k) - (χ₀ a : k)) • v θ
      let T : Module.End k V := ρ (a : G) - (χ₀ a : k) • LinearMap.id
      have hw : ∀ θ ∈ s, w θ ∈ supplierWeightSpace ρ A θ := by
        intro θ hθ
        exact (supplierWeightSpace ρ A θ).smul_mem _ (hv θ (Finset.mem_insert_of_mem hθ))
      have hT (θ : A →* kˣ) (hθ : θ ∈ insert χ₀ s) : T (v θ) = w θ := by
        change ρ (a : G) (v θ) - (χ₀ a : k) • v θ =
          ((θ a : k) - (χ₀ a : k)) • v θ
        rw [(supplier_mem_weightSpace ρ A θ _).mp (hv θ hθ) a, sub_smul]
      have ht0 : T (v χ₀) = 0 := by
        simpa only [w, sub_self, zero_smul] using hT χ₀ (Finset.mem_insert_self _ _)
      have hres := congrArg T hsum
      rw [map_sum, Finset.sum_insert hnot, ht0, zero_add, map_zero] at hres
      have hsumw : ∑ θ ∈ s, w θ = 0 := by
        calc
          _ = ∑ θ ∈ s, T (v θ) := by
            apply Finset.sum_congr rfl
            intro θ hθ
            exact (hT θ (Finset.mem_insert_of_mem hθ)).symm
          _ = 0 := hres
      have hz := ih w hw hsumw ψ hψ
      have hcoef : (ψ a : k) - (χ₀ a : k) ≠ 0 :=
        sub_ne_zero.mpr (fun h => ha (Units.ext h))
      exact (smul_eq_zero.mp hz).resolve_left hcoef
    have hzero : v χ₀ = 0 := by
      rw [Finset.sum_insert hnot, Finset.sum_eq_zero hs0, add_zero] at hsum
      exact hsum
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | hχ
    · exact hzero
    · exact hs0 χ hχ

/-- Joint weight spaces form an independent family of submodules.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_weightSpaces_independent (ρ : Representation k G V) (A : Subgroup G) :
    iSupIndep (fun χ : A →* kˣ => supplierWeightSpace ρ A χ) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  exact supplier_weight_sum_eq_zero ρ A

end HodgeLean.Foundations.Program.G34Native
