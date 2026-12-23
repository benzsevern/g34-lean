module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesProofs

/-! Restriction, independence and properness lemmas for relative holomorphic frames. -/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.HolomorphicRelativeFrames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}}

/-- Relative forms over `U` are relative forms over every `V ⊆ U` (the coefficients restrict).
Source: `relForm`; Mathlib `AnalyticOn.mono`. -/
theorem relForm_mono (A : HolomorphicFamilyAtlas E β π C e) {U V : Set B} (hVU : V ⊆ U) :
    relForm A U ≤ relForm A V := by
  rintro θ ⟨h₁, h₂⟩
  refine ⟨h₁, fun φ hφ ↦ ?_⟩
  obtain ⟨a, ha, h⟩ := h₂ φ hφ
  exact ⟨a, ha.mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.image_mono hVU))),
    fun b hb ↦ h b (hVU hb)⟩

example (A : HolomorphicFamilyAtlas E β π C e) (U : Set B) :
    relForm A U ≤ relForm A ∅ :=
  relForm_mono A (Set.empty_subset U)

/-- **Independence of relative forms is an open condition.** If relative forms
`θ_1, …, θ_n` over an open `U ∋ c` restrict to linearly independent forms on `C c`, they restrict
to linearly independent forms on `C b` for all `b` near `c`: choose points `x_j` of `C c` in
charts `φ_j` where the matrix of coefficients `a_k(φ_j x_j)` is invertible; the points
`φ_j⁻¹(β b, z_j)` of `C b` move continuously with `b`, and so does the determinant.
Source: weil-qsqrt3 v1.5, §8.2, paragraph before Lemma 8.3 (TeX l. 494); Griffiths, *Periods
of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968), §1; Forster, *Lectures on
Riemann Surfaces*, §9 (local form `f(z) dz`); Mathlib `Matrix.det`, continuity of analytic
functions. -/
theorem relForm_linearIndependent_eventually [TopologicalSpace B]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β) {U : Set B}
    (hU : IsOpen U) {c : B} (hc : c ∈ U) {n : ℕ} (θ : Fin n → relForm A U)
    (hθ : LinearIndependent ℂ fun k ↦ relFormAt (θ k) c) :
    ∀ᶠ b in 𝓝 c, LinearIndependent ℂ fun k ↦ relFormAt (θ k) b :=
  relForm_linearIndependent_eventually_aux A hβ hU hc θ hθ

/-- The empty family (`n = 0`) is independent everywhere, as the statement requires. -/
example [TopologicalSpace B] (A : HolomorphicFamilyAtlas E β π C e)
    (hβ : Topology.IsOpenEmbedding β) (c : B) :
    ∀ᶠ b in 𝓝 c, LinearIndependent ℂ fun k : Fin 0 ↦
      relFormAt ((Fin.elim0 : Fin 0 → relForm A Set.univ) k) b :=
  relForm_linearIndependent_eventually A hβ isOpen_univ (Set.mem_univ c) Fin.elim0
    linearIndependent_empty_type

/-- The restriction of a proper map to the preimage of a set is proper.
Source: Mathlib `isProperMap_iff_isClosedMap_and_compact_fibers`,
`IsClosedMap.restrictPreimage`, `Subtype.isCompact_iff`. -/
theorem isProperMap_restrictProjection [TopologicalSpace B] (hπ : IsProperMap π) (U : Set B) :
    IsProperMap (restrictProjection π U) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨(hπ.continuous.comp continuous_subtype_val).subtype_mk _,
    hπ.isClosedMap.restrictPreimage U, fun y ↦ ?_⟩
  have hK : IsCompact (π ⁻¹' {y.val}) := hπ.isCompact_preimage isCompact_singleton
  have hfib : restrictProjection π U ⁻¹' {y} =
      (Subtype.val : {x // π x ∈ U} → X) ⁻¹' (π ⁻¹' {y.val}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, restrictProjection, Subtype.ext_iff]
  rw [hfib, Subtype.isCompact_iff, Set.image_preimage_eq_of_subset]
  · exact hK
  · intro x hx
    have hx' : π x = y.val := hx
    exact ⟨⟨x, show π x ∈ U from hx' ▸ y.property⟩, rfl⟩

example [TopologicalSpace B] (hπ : IsProperMap π) (U : Set B) :
    Continuous (restrictProjection π U) :=
  (isProperMap_restrictProjection hπ U).continuous

/-- **Non-vacuity: the zero family is no frame.** At a fibre with a nonzero holomorphic form, the
zero relative form, repeated any number of times, does not span `Ω¹(C b)`; so the spanning clause
of `exists_local_relForm_frame` is a real constraint wherever the genus is positive.
Source: Mathlib `Submodule.span_eq_bot`. -/
theorem zero_frame_span_ne_top (A : HolomorphicFamilyAtlas E β π C e) (U : Set B) (g : ℕ) (b : B)
    [Nontrivial (b3_HolForm ℂ (C b))] :
    Submodule.span ℂ (Set.range fun _ : Fin g ↦ relFormAt (0 : relForm A U) b) ≠ ⊤ := by
  rw [Submodule.span_eq_bot.2 (by rintro _ ⟨k, rfl⟩; rfl)]
  exact bot_ne_top

example (A : HolomorphicFamilyAtlas E β π C e) (U : Set B) (b : B)
    [Nontrivial (b3_HolForm ℂ (C b))] :
    Submodule.span ℂ (Set.range fun _ : Fin 3 ↦ relFormAt (0 : relForm A U) b) ≠ ⊤ :=
  zero_frame_span_ne_top A U 3 b

end HodgeLean.Foundations.Program.HolomorphicRelativeFrames

#print axioms HodgeLean.Foundations.Program.HolomorphicRelativeFrames.relForm_mono
#print axioms HodgeLean.Foundations.Program.HolomorphicRelativeFrames.relForm_linearIndependent_eventually
#print axioms HodgeLean.Foundations.Program.HolomorphicRelativeFrames.isProperMap_restrictProjection
#print axioms HodgeLean.Foundations.Program.HolomorphicRelativeFrames.zero_frame_span_ne_top
