module

public import HodgeLean.Foundations.Library.Hilbert.CechCoordinateAlgebra

@[expose] public section

/-! # Separation on the redundant coordinate chart -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: vanishing of a homogeneous fraction is annihilation of its
numerator by a supported coordinate monomial.
Source: Hartshorne II.5, homogeneous localization. -/
theorem nativeFraction_zero_iff {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (x : GradedModule.Frac D S) :
    GradedModule.sec.mk D S x = 0 ↔
      ∃ c : Fin (n + 1) → ℕ, (∀ j ∉ S, c j = 0) ∧
        GradedModule.monMul D c x.num = 0 := by
  change GradedModule.sec.mk D S x =
    GradedModule.sec.mk D S ⟨0, fun _ _ => rfl, 0, Submodule.zero_mem _⟩ ↔ _
  rw [GradedModule.sec_mk_eq]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    change GradedModule.monMul D (c + 0) x.num =
      GradedModule.monMul D (c + x.denExp) 0 at h
    simpa only [add_zero, map_zero] using h
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    change GradedModule.monMul D (c + 0) x.num =
      GradedModule.monMul D (c + x.denExp) 0
    simpa only [add_zero, map_zero] using h

/-- Increasing coordinate exponents preserves annihilation of a numerator. -/
theorem nativeMonMul_zero_of_le {n : ℕ} (D : GradedModule ℂ n)
    (a b : Fin (n + 1) → ℕ) (hab : a ≤ b) (x : D.M)
    (hx : GradedModule.monMul D a x = 0) :
    GradedModule.monMul D b x = 0 := by
  have he : b = (b - a) + a := by
    funext j
    exact (Nat.sub_add_cancel (hab j)).symm
  rw [he, GradedModule.monMul_add_apply, hx, map_zero]

/-- Checked: the remaining charts jointly detect sections on every
intersection containing a redundant first coordinate. The proof clears a
finite family of denominators and uses nilpotence in the coordinate algebra.
No torsion-freeness or finite-generation assumption is used.
Source: Hartshorne II.2, Proposition 2.2, and II.5, distinguished-open covers
and homogeneous localization. -/
theorem redundantCoordinate_section_zero {n : ℕ} (D : GradedModule ℂ (n + 1))
    (w : Fin (n + 1) → ℂ) (hrel : D.xMul 0 = ∑ j, w j • D.xMul j.succ)
    (S : Finset (Fin (n + 1 + 1))) (hS : 0 ∈ S)
    (x : GradedModule.sec D S)
    (hx : ∀ j : Fin (n + 1),
      GradedModule.secIncl D (Finset.subset_insert j.succ S) x = 0) : x = 0 := by
  classical
  induction x using Quotient.inductionOn with
  | _ x =>
    have hclear : ∀ j : Fin (n + 1), ∃ c : Fin (n + 1 + 1) → ℕ,
        (∀ k ∉ insert j.succ S, c k = 0) ∧
          GradedModule.monMul D c x.num = 0 := by
      intro j
      exact (nativeFraction_zero_iff D _ _).mp (hx j)
    choose c hc hz using hclear
    let b : Fin (n + 1) → Fin (n + 1 + 1) → ℕ := fun j k => if k ∈ S then c j k else 0
    let B : Fin (n + 1 + 1) → ℕ := ∑ j, b j
    have hB : ∀ k ∉ S, B k = 0 := by
      intro k hk
      simp only [B, Finset.sum_apply, b, ite_eq_right (by exact hk), Finset.sum_const_zero]
    have hbound : ∀ j k, k ∈ S → c j k ≤ B k := by
      intro j k hk
      change c j k ≤ (∑ j, b j) k
      rw [Finset.sum_apply]
      have hj := Finset.single_le_sum (fun l (_ : l ∈ (Finset.univ : Finset (Fin (n + 1)))) =>
        Nat.zero_le (b l k)) (Finset.mem_univ j)
      simpa only [b, ite_eq_left (by exact hk)] using hj
    have hann : ∀ j : Fin (n + 1),
        (D.xMul j.succ ^ c j j.succ) (GradedModule.monMul D B x.num) = 0 := by
      intro j
      rw [← GradedModule.monMul_single, ← GradedModule.monMul_add_apply]
      apply nativeMonMul_zero_of_le D (c j) _ ?_ x.num (hz j)
      intro k
      by_cases hk : k ∈ S
      · exact le_trans (hbound j k hk) (Nat.le_add_left _ _)
      · by_cases hkj : k = j.succ
        · subst k
          simp only [Pi.add_apply, Pi.single_eq_same]
          exact Nat.le_add_right _ _
        · rw [hc j k (by simpa only [Finset.mem_insert, not_or] using And.intro hkj hk)]
          exact Nat.zero_le _
    obtain ⟨N, hN⟩ := redundantCoordinate_nilpotent D w hrel
      (GradedModule.monMul D B x.num) (fun j => ⟨c j j.succ, hann j⟩)
    apply (nativeFraction_zero_iff D S x).mpr
    refine ⟨Pi.single 0 N + B, ?_, ?_⟩
    · intro k hk
      rw [Pi.add_apply, hB k hk, add_zero]
      exact Pi.single_eq_of_ne (M := fun _ : Fin (n + 1 + 1) => ℕ) (fun h : k = 0 => hk (h.symm ▸ hS)) N
    · rw [GradedModule.monMul_add_apply, GradedModule.monMul_single]
      exact hN

/-- Checked: restriction from a redundant coordinate chart to the remaining
charts is jointly injective, with the actual native restriction maps.
Source: Hartshorne II.2 and II.5, separation for homogeneous localization. -/
theorem redundantCoordinate_section_ext {n : ℕ} (D : GradedModule ℂ (n + 1))
    (w : Fin (n + 1) → ℂ) (hrel : D.xMul 0 = ∑ j, w j • D.xMul j.succ)
    (S : Finset (Fin (n + 1 + 1))) (hS : 0 ∈ S)
    (x y : GradedModule.sec D S)
    (hxy : ∀ j : Fin (n + 1),
      GradedModule.secIncl D (Finset.subset_insert j.succ S) x =
        GradedModule.secIncl D (Finset.subset_insert j.succ S) y) : x = y := by
  apply sub_eq_zero.mp
  apply redundantCoordinate_section_zero D w hrel S hS (x - y)
  intro j
  rw [map_sub, hxy j, sub_self]

#print axioms nativeFraction_zero_iff
#print axioms nativeMonMul_zero_of_le
#print axioms redundantCoordinate_section_zero
#print axioms redundantCoordinate_section_ext
end HodgeLean.Foundations.Library.Hilbert
