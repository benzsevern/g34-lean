module

public import HodgeLean.Foundations.Library.Hilbert.CechUniformDifferential

@[expose] public section

/-! # Exact numerator representatives of native Čech cocycles -/
noncomputable section
open ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Multiplying every denominator on a chart by the same supported monomial
retains the original native section. -/
theorem nativeUniform_expand_section {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (N L : ℕ)
    (m : D.grade (∑ k, (nativeUniformExponent S N k : ℤ)))
    (hm : GradedModule.monMul D (nativeUniformExponent S L) m.1 ∈
      D.grade (∑ k, (nativeUniformExponent S (N + L) k : ℤ))) :
    GradedModule.sec.mk D S ⟨nativeUniformExponent S (N + L),
      nativeUniformExponent_supported _ _, GradedModule.monMul D (nativeUniformExponent S L) m.1, hm⟩ =
    GradedModule.sec.mk D S ⟨nativeUniformExponent S N, nativeUniformExponent_supported _ _, m.1, m.2⟩ := by
  apply (GradedModule.sec_mk_eq _ _).mpr
  refine ⟨0, fun _ _ => rfl, ?_⟩
  change GradedModule.monMul D (0 + nativeUniformExponent S N)
      (GradedModule.monMul D (nativeUniformExponent S L) m.1) =
    GradedModule.monMul D (0 + nativeUniformExponent S (N + L)) m.1
  rw [zero_add, zero_add, ← GradedModule.monMul_add_apply, nativeUniformExponent_add]

theorem nativeUniform_expanded_grade {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (N L : ℕ)
    (m : D.grade (∑ k, (nativeUniformExponent S N k : ℤ))) :
    GradedModule.monMul D (nativeUniformExponent S L) m.1 ∈
      D.grade (∑ k, (nativeUniformExponent S (N + L) k : ℤ)) := by
  have h := GradedModule.monMul_mem_grade D (nativeUniformExponent S L) _ m.1 m.2
  convert h using 1
  rw [nativeUniformExponent_add]
  simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]

/-- Uniform expansion of numerator arrays commutes with their weighted
alternating differential. -/
theorem nativeUniform_expanded_numerator {n i : ℕ} (D : GradedModule ℂ n) (N L : ℕ)
    (m : Idx n i → D.M) (s : Idx n (i + 1)) :
    (∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) • (D.xMul (s.1 j) ^ (N + L))
      (GradedModule.monMul D (nativeUniformExponent (Idx.img n (Idx.face n s j)) L)
        (m (Idx.face n s j)))) =
    GradedModule.monMul D (nativeUniformExponent (Idx.img n s) L)
      (∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) •
        (D.xMul (s.1 j) ^ N) (m (Idx.face n s j))) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  congr 1
  rw [← GradedModule.monMul_single, ← GradedModule.monMul_single,
    ← GradedModule.monMul_add_apply, ← GradedModule.monMul_add_apply]
  apply GradedModule.monMul_congr
  have hj : s.1 j ∈ Idx.img n s := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have he := nativeUniformExponent_erase_add (Idx.img n s) (s.1 j) hj L
  rw [← Twist.img_face s j] at he
  have hsingle : (Pi.single (M := fun _ : Fin (n + 1) => ℕ) (s.1 j) (N + L)) =
      Pi.single (s.1 j) N + Pi.single (s.1 j) L := by
    exact Pi.single_add _ _ _
  rw [hsingle, ← he]
  intro k
  simp only [Pi.add_apply]
  omega

/-- Checked: a native cocycle has uniform homogeneous fractions whose
weighted numerator cocycle equation holds in the carrier itself. A second
finite denominator clearing removes the localization torsion in the equation.
Zero components retain zero numerators.
Source: Hartshorne III.4, clearing the finitely many equations in the affine Čech calculation. -/
theorem nativeCocycle_uniform_numerators {n i : ℕ} (D : GradedModule ℂ n)
    (z : GradedModule.cochain D i) (hz : GradedModule.d D i z = 0) :
    ∃ N : ℕ, ∃ m : ∀ s : Idx n i,
      D.grade (∑ k, (nativeUniformExponent (Idx.img n s) N k : ℤ)),
      (∀ s, GradedModule.sec.mk D (Idx.img n s) ⟨nativeUniformExponent (Idx.img n s) N,
        nativeUniformExponent_supported _ _, (m s).1, (m s).2⟩ = z s) ∧
      (∀ s, z s = 0 → (m s).1 = 0) ∧
      ∀ s : Idx n (i + 1), ∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) •
        (D.xMul (s.1 j) ^ N) (m (Idx.face n s j)).1 = 0 := by
  classical
  obtain ⟨N, m, hm, hmzero⟩ := nativeSection_finite_uniform D (Idx.img n) z
  have hclear : ∀ s : Idx n (i + 1), ∃ c : Fin (n + 1) → ℕ,
      (∀ k ∉ Idx.img n s, c k = 0) ∧
      GradedModule.monMul D c (∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) •
        (D.xMul (s.1 j) ^ N) (m (Idx.face n s j)).1) = 0 := by
    intro s
    have he := nativeUniform_differential D N m s
    have hcochain : (fun t => GradedModule.sec.mk D (Idx.img n t)
        ⟨nativeUniformExponent (Idx.img n t) N, nativeUniformExponent_supported _ _, (m t).1, (m t).2⟩) = z :=
      funext hm
    rw [hcochain, hz] at he
    have hzero := he.symm
    change GradedModule.sec.mk D (Idx.img n s) _ = 0 at hzero
    obtain ⟨c, hc, h⟩ := (nativeFraction_zero_iff D _ _).mp hzero
    refine ⟨c, hc, ?_⟩
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
  choose c hc hczero using hclear
  let L : ℕ := ∑ s, ∑ k, c s k
  have hbound : ∀ s k, c s k ≤ L := by
    intro s k
    exact le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (c s j)) (Finset.mem_univ k))
      (Finset.single_le_sum (fun t _ => Nat.zero_le (∑ j, c t j)) (Finset.mem_univ s))
  let m' : ∀ s : Idx n i, D.grade (∑ k, (nativeUniformExponent (Idx.img n s) (N + L) k : ℤ)) :=
    fun s => ⟨GradedModule.monMul D (nativeUniformExponent (Idx.img n s) L) (m s).1,
      nativeUniform_expanded_grade D _ N L (m s)⟩
  refine ⟨N + L, m', ?_, ?_, ?_⟩
  · intro s
    exact (nativeUniform_expand_section D _ N L (m s) (m' s).2).trans (hm s)
  · intro s hs
    change GradedModule.monMul D _ (m s).1 = 0
    rw [hmzero s hs, map_zero]
  · intro s
    change (∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) • (D.xMul (s.1 j) ^ (N + L))
      (GradedModule.monMul D (nativeUniformExponent (Idx.img n (Idx.face n s j)) L)
        (m (Idx.face n s j)).1)) = 0
    rw [nativeUniform_expanded_numerator D N L (fun t => (m t).1) s]
    apply nativeMonMul_zero_of_le D (c s) _ ?_ _ (hczero s)
    intro k
    by_cases hk : k ∈ Idx.img n s
    · simpa only [nativeUniformExponent, ite_eq_left hk] using hbound s k
    · rw [hc s k hk]
      exact Nat.zero_le _

#print axioms nativeUniform_expand_section
#print axioms nativeUniform_expanded_grade
#print axioms nativeUniform_expanded_numerator
#print axioms nativeCocycle_uniform_numerators
end HodgeLean.Foundations.Library.Hilbert
