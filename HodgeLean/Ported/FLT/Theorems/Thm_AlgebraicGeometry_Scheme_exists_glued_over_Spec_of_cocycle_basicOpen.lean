/-
Ported from anthropics/fermats-last-theorem at commit 6e837e75, modified.
Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_AlgebraicGeometry_Scheme_exists_glued_over_Spec_of_cocycle_basicOpen.lean
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0;
see HodgeLean/Ported/FLT/LICENSE and HodgeLean/Ported/FLT/NOTICE.
Modifications: converted to the Lean module system, module paths relocated under
HodgeLean.Ported.FLT, and adapted to Lean v4.36.0 / Mathlib v4.36.0.
-/

module

public import Mathlib
public import HodgeLean.Ported.FLT.P2M.Util
public import HodgeLean.Ported.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_exists_glued_over_Spec_of_cocycle_basicOpen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.exists_glued_over_Spec_of_cocycle_basicOpen
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (X : Fin k → Scheme.{u}) (p : ∀ i, X i ⟶ Spec (CommRingCat.of S))
    (hp : ∀ (i : Fin k) (x : ↥(X i)), (p i).base x ∈ PrimeSpectrum.basicOpen (r i))
    (t : ∀ i j : Fin k, (((p i) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r j)) : (X i).Opens) : Scheme.{u}) ⟶ X j)
    (ht_over : ∀ i j : Fin k, t i j ≫ p j = ((p i) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r j))).ι ≫ p i)
    (ht_self : ∀ i : Fin k, t i i = ((p i) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r i))).ι)
    (hinv : ∀ (i j : Fin k)
      (l : (((p i) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r j)) : (X i).Opens) : Scheme.{u}) ⟶
        (((p j) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r i)) : (X j).Opens) : Scheme.{u})),
      l ≫ ((p j) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r i))).ι = t i j →
        l ≫ t j i = ((p i) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r j))).ι)
    (hcocycle : ∀ (i j l : Fin k)
      (m : (((p i) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r j) ⊓ PrimeSpectrum.basicOpen (r l)) : (X i).Opens) : Scheme.{u}) ⟶
        (((p j) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r l)) : (X j).Opens) : Scheme.{u})),
      m ≫ ((p j) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r l))).ι =
        (X i).homOfLE ((p i).preimage_mono inf_le_left) ≫ t i j →
      m ≫ t j l = (X i).homOfLE ((p i).preimage_mono inf_le_right) ≫ t i l) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of S)) (ι : ∀ i, X i ⟶ Y),
      (∀ i, IsOpenImmersion (ι i)) ∧ (∀ i, ι i ≫ f = p i) ∧
      (∀ i, Set.range (ι i).base = ((f ⁻¹ᵁ (PrimeSpectrum.basicOpen (r i)) : Y.Opens) : Set ↥Y)) ∧
      (∀ i j, t i j ≫ ι j = ((p i) ⁻¹ᵁ (PrimeSpectrum.basicOpen (r j))).ι ≫ ι i) ∧
      (∀ y : ↥Y, ∃ (i : Fin k) (x : ↥(X i)), (ι i).base x = y) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_exists_glued_over_Spec_of_cocycle_basicOpen.solution
