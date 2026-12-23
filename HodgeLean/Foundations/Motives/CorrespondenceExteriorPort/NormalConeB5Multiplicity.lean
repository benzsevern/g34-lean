module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Defs

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

theorem a3b5_multiplicity_of_unique_component
    {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType q]
    [QuasiCompact q] (γ : AlgebraicCycle Z ℚ) (a : ComplexPoint (Over.mk q)) (ξ : Z)
    (ha : a ∈ a3b4_cycleSupport q γ)
    (hunique : ∀ ζ, γ ζ ≠ 0 → Point.underlying a ∈ closure {ζ} → ζ = ξ) :
    a3b4_multiplicity q γ a = γ ξ := by
  classical
  have := a3b4_compactSpace q
  let s := (a3b2_support_finite γ).toFinset
  let U := (⋃ ζ ∈ s.erase ξ,
    (Point.underlying ⁻¹' closure {ζ} : Set (ComplexPoint (Over.mk q))))ᶜ
  have hU : IsOpen U := by
    exact ((s.erase ξ).finite_toSet.isClosed_biUnion fun ζ _ =>
      isClosed_closure.preimage (continuous_underlying_to_zariski (Over.mk q))).isOpen_compl
  have haU : a ∈ U := by
    intro h
    obtain ⟨ζ, hζ, haζ⟩ := Set.mem_iUnion₂.mp h
    have hζs : γ ζ ≠ 0 := (a3b2_support_finite γ).mem_toFinset.mp
      (Finset.mem_of_mem_erase hζ)
    exact (Finset.ne_of_mem_erase hζ) (hunique ζ hζs haζ)
  have hlocal : U ∩ a3b4_cycleSupport q γ ⊆ Point.underlying ⁻¹' closure {ξ} := by
    intro b hb
    obtain ⟨ζ, hζ, hbζ⟩ := Set.mem_iUnion₂.mp hb.2
    by_cases he : ζ = ξ
    · change Point.underlying b ∈ closure {ξ}
      simpa only [he] using hbζ
    · exact (hb.1 (Set.mem_iUnion₂.mpr
        ⟨ζ, Finset.mem_erase.mpr ⟨he, (a3b2_support_finite γ).mem_toFinset.mpr hζ⟩, hbζ⟩)).elim
  unfold a3b4_multiplicity
  rw [Finset.sum_eq_single ξ]
  · rw [ite_eq_left_iff]
    intro hn
    exact (hn ⟨U, hU, haU, hlocal⟩).elim
  · intro ζ hζ hne
    split_ifs with hcond
    · obtain ⟨V, -, haV, hV⟩ := hcond
      exact (hne (hunique ζ ((a3b2_support_finite γ).mem_toFinset.mp hζ)
        (hV ⟨haV, ha⟩))).elim
    · rfl
  · intro hξ
    have hz : γ ξ = 0 := by
      by_contra h
      exact hξ ((a3b2_support_finite γ).mem_toFinset.mpr h)
    simp only [hz, ite_self]

end HodgeLean.Adapters
