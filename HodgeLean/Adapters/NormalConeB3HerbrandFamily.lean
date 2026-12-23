module

public import HodgeLean.Adapters.IntersectionProductHerbrandDim

@[expose] public section

/-! # Diagonal cone coefficient: Herbrand differences over a one-dimensional prime

Let `Q₀` be a prime of a Noetherian ring above which every prime is maximal, and `N` a finitely
generated module supported on `V(Q₀)`. For `r ∉ Q₀`, the Herbrand difference
`e_r(N) = ℓ(N/rN) - ℓ(0 :_N r)` is `ℓ(N_{Q₀}) · e_r(R/Q₀)`: along a prime filtration of `N` both
sides are additive, the quotients `R/𝔮` with `𝔮` maximal have finite length, and `R/Q₀` gives
`ℓ((R/Q₀)_{Q₀}) = 1`. So two elements with the same Herbrand difference on `R/Q₀` have the same
Herbrand difference on `N`: the conservation of number along a one-parameter family.
-/

open CategoryTheory Pointwise

noncomputable section
namespace HodgeLean.Adapters
universe u

section family
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- A finite module whose support consists of maximal ideals has finite length.
Source: Mathlib, `IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime`. -/
theorem a3b3_length_ne_top_of_support_maximal (N : Type u) [AddCommGroup N] [Module R N]
    [Module.Finite R N] (h : ∀ 𝔭 ∈ Module.support R N, 𝔭.asIdeal.IsMaximal) :
    Module.length R N ≠ ⊤ := by
  revert h
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R ‹Module.Finite R N›
    (motive := fun N _ _ _ => (∀ 𝔭 ∈ Module.support R N, 𝔭.asIdeal.IsMaximal) →
      Module.length R N ≠ ⊤) ?_ ?_ ?_
  · intro N _ _ _ _ _
    rw [Module.length_eq_zero]
    exact ENat.zero_ne_top
  · intro N _ _ _ 𝔮 e h
    have h𝔮 : 𝔮 ∈ Module.support R N := by
      rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    have := h 𝔮 h𝔮
    rw [e.length_eq, Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr
      (Ideal.isMaximal_def.mp this))]
    exact ENat.one_ne_top
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃ h
    rw [Module.length_eq_add_of_exact f g hf hg hfg]
    refine WithTop.add_ne_top.2 ⟨h₁ fun 𝔭 h𝔭 => h 𝔭 ?_, h₃ fun 𝔭 h𝔭 => h 𝔭 ?_⟩
    · exact Module.support_subset_of_injective f hf h𝔭
    · exact Module.support_subset_of_surjective g hg h𝔭

variable (Q₀ : PrimeSpectrum R) (hmax : ∀ 𝔮 : PrimeSpectrum R, Q₀ < 𝔮 → 𝔮.asIdeal.IsMaximal)
  (r : R) (hr : r ∉ Q₀.asIdeal)

include hmax hr in
/-- For a module supported on `V(Q₀)`, the kernel and cokernel of `r ∉ Q₀` have finite length. -/
theorem a3b3_finite_kerQuot (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : ∀ 𝔭 ∈ Module.support R N, Q₀ ≤ 𝔭) :
    Module.length R (QuotSMulTop r N) ≠ ⊤ ∧ Module.length R (a3e_kerSMul r N) ≠ ⊤ := by
  have hsupp : ∀ 𝔭 ∈ Module.support R N, r ∈ 𝔭.asIdeal → 𝔭.asIdeal.IsMaximal := by
    intro 𝔭 h𝔭 hr𝔭
    refine hmax 𝔭 (lt_of_le_of_ne (hN 𝔭 h𝔭) fun h => hr ?_)
    rw [h]
    exact hr𝔭
  have hrq : r ∈ Module.annihilator R (QuotSMulTop r N) := by
    rw [Module.mem_annihilator]
    intro x
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  have hrk : r ∈ Module.annihilator R (a3e_kerSMul r N) := by
    rw [Module.mem_annihilator]
    intro x
    exact Subtype.ext x.2
  refine ⟨a3b3_length_ne_top_of_support_maximal _ fun 𝔭 h𝔭 => ?_,
    a3b3_length_ne_top_of_support_maximal _ fun 𝔭 h𝔭 => ?_⟩
  · refine hsupp 𝔭 (Module.support_subset_of_surjective (r • (⊤ : Submodule R N)).mkQ
      (Submodule.mkQ_surjective _) h𝔭) ?_
    exact (Module.mem_support_iff_of_finite.mp h𝔭) hrq
  · refine hsupp 𝔭 (Module.support_subset_of_injective (a3e_kerSMul r N).subtype
      Subtype.val_injective h𝔭) ?_
    exact (Module.mem_support_iff_of_finite.mp h𝔭) hrk

include hmax hr in
/-- The Herbrand difference of `r ∉ Q₀` on a module supported on `V(Q₀)` is
`ℓ(N_{Q₀}) · e_r(R/Q₀)`.
Source: Fulton, *Intersection Theory*, second edition, Lemma A.2.2 and Example A.2.1; the proof of
`a3e_herbrand_eq_sum`. -/
theorem a3b3_herbrand_eq_locLen (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : ∀ 𝔭 ∈ Module.support R N, Q₀ ≤ 𝔭) :
    a3e_herbrand r N = ((a3e_locLen Q₀ N).toNat : ℤ) * a3e_herbrand r (R ⧸ Q₀.asIdeal) ∧
      a3e_locLen Q₀ N ≠ ⊤ := by
  revert hN
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R ‹Module.Finite R N›
    (motive := fun N _ _ _ => (∀ 𝔭 ∈ Module.support R N, Q₀ ≤ 𝔭) →
      a3e_herbrand r N = ((a3e_locLen Q₀ N).toNat : ℤ) * a3e_herbrand r (R ⧸ Q₀.asIdeal) ∧
        a3e_locLen Q₀ N ≠ ⊤) ?_ ?_ ?_
  · intro N _ _ _ _ _
    have h0 : a3e_locLen Q₀ N = 0 := Module.length_eq_zero
    refine ⟨?_, by rw [h0]; exact ENat.zero_ne_top⟩
    rw [a3e_herbrand_finiteLength r N (by rw [Module.length_eq_zero]; exact ENat.zero_ne_top), h0]
    simp
  · intro N _ _ _ 𝔮 e hN
    have h𝔮 : 𝔮 ∈ Module.support R N := by
      rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    rw [a3e_herbrand_congr r e, a3e_locLen_congr _ e]
    rcases eq_or_lt_of_le (hN 𝔮 h𝔮) with h | h
    · subst h
      rw [a3e_locLen_quotient_self]
      refine ⟨by simp, ENat.one_ne_top⟩
    · have hm := hmax 𝔮 h
      have hfin : Module.length R (R ⧸ 𝔮.asIdeal) ≠ ⊤ := by
        rw [Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr
          (Ideal.isMaximal_def.mp hm))]
        exact ENat.one_ne_top
      obtain ⟨s, hs, hs'⟩ := Set.not_subset.mp (fun hle : 𝔮.asIdeal ≤ Q₀.asIdeal =>
        (lt_irrefl _ (lt_of_lt_of_le h hle)))
      have h0 : a3e_locLen Q₀ (R ⧸ 𝔮.asIdeal) = 0 := by
        refine a3e_locLen_eq_zero Q₀ _ s hs' fun n => ?_
        obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective n
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ hs
      refine ⟨?_, by rw [h0]; exact ENat.zero_ne_top⟩
      rw [a3e_herbrand_finiteLength r _ hfin, h0]
      simp
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃ hN
    have hN₁ : ∀ 𝔭 ∈ Module.support R N₁, Q₀ ≤ 𝔭 := fun 𝔭 h𝔭 =>
      hN 𝔭 (Module.support_subset_of_injective f hf h𝔭)
    have hN₃ : ∀ 𝔭 ∈ Module.support R N₃, Q₀ ≤ 𝔭 := fun 𝔭 h𝔭 =>
      hN 𝔭 (Module.support_subset_of_surjective g hg h𝔭)
    obtain ⟨e₁, f₁⟩ := h₁ hN₁
    obtain ⟨e₃, f₃⟩ := h₃ hN₃
    obtain ⟨c₁, k₁⟩ := a3b3_finite_kerQuot Q₀ hmax r hr N₁ hN₁
    obtain ⟨c₂, k₂⟩ := a3b3_finite_kerQuot Q₀ hmax r hr N₂ hN
    obtain ⟨c₃, k₃⟩ := a3b3_finite_kerQuot Q₀ hmax r hr N₃ hN₃
    rw [a3e_herbrand_ses r f g hf hg hfg k₁ k₂ k₃ c₁ c₂ c₃, e₁, e₃,
      a3e_locLen_ses Q₀ f g hf hg hfg]
    refine ⟨?_, WithTop.add_ne_top.2 ⟨f₁, f₃⟩⟩
    rw [ENat.toNat_add f₁ f₃]
    push_cast
    ring

end family

end HodgeLean.Adapters
