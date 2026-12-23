/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_AlgebraicGeometry_isClopen_preimage_diagonal_of_formallyUnramified_of_isSeparated.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

namespace P2MW.S_AlgebraicGeometry_isClopen_preimage_diagonal_of_formallyUnramified_of_isSeparated

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

public theorem solution
    {Z S : Scheme.{u}} (p : Z ⟶ S) [FormallyUnramified p] [LocallyOfFiniteType p] [IsSeparated p]
    (σ τ : S ⟶ Z) (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S) :
    IsClopen ((pullback.lift σ τ (hσ.trans hτ.symm) ⁻¹ᵁ (pullback.diagonal p).opensRange : S.Opens) : Set S) ∧
    ∀ {T : Scheme.{u}} (g : T ⟶ S),
      Set.range g ⊆ (pullback.lift σ τ (hσ.trans hτ.symm) ⁻¹ᵁ (pullback.diagonal p).opensRange : Set S) ↔ g ≫ σ = g ≫ τ := by
  haveI : IsOpenImmersion (pullback.diagonal p) := inferInstance
  haveI : IsClosedImmersion (pullback.diagonal p) := inferInstance
  refine ⟨⟨?_, (pullback.lift σ τ (hσ.trans hτ.symm) ⁻¹ᵁ (pullback.diagonal p).opensRange).2⟩, ?_⟩
  ·
    show IsClosed ((pullback.lift σ τ (hσ.trans hτ.symm)) ⁻¹' Set.range (pullback.diagonal p))
    exact ((pullback.diagonal p).isClosedEmbedding.isClosed_range).preimage (pullback.lift σ τ _).continuous
  · intro T g
    constructor
    · intro hg
      have hrange : Set.range (g ≫ pullback.lift σ τ (hσ.trans hτ.symm)) ⊆ Set.range (pullback.diagonal p) := by
        rintro _ ⟨t, rfl⟩
        exact hg ⟨t, rfl⟩
      let h : T ⟶ Z := IsOpenImmersion.lift (pullback.diagonal p) (g ≫ pullback.lift σ τ (hσ.trans hτ.symm)) hrange
      have hh : h ≫ pullback.diagonal p = g ≫ pullback.lift σ τ (hσ.trans hτ.symm) :=
        IsOpenImmersion.lift_fac _ _ hrange
      have h1 : h = g ≫ σ := by
        have := congrArg (· ≫ pullback.fst p p) hh
        simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst] at this
        exact this
      have h2 : h = g ≫ τ := by
        have := congrArg (· ≫ pullback.snd p p) hh
        simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, pullback.lift_snd] at this
        exact this
      rw [← h1, h2]
    · intro hστ
      rintro _ ⟨t, rfl⟩
      show (pullback.lift σ τ (hσ.trans hτ.symm)) (g t) ∈ Set.range (pullback.diagonal p)
      have hfac : g ≫ pullback.lift σ τ (hσ.trans hτ.symm) = (g ≫ σ) ≫ pullback.diagonal p := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id, hστ]
      refine ⟨(g ≫ σ) t, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← hfac, Scheme.Hom.comp_apply]
