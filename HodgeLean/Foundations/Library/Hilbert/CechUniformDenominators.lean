module

public import HodgeLean.Foundations.Library.Hilbert.CechDenominatorClearing

@[expose] public section

/-! # Uniform denominators for finite families of native sections -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Use one exponent for all coordinates in an intersection. -/
def nativeUniformExponent {n : ℕ} (S : Finset (Fin (n + 1))) (N : ℕ) :
    Fin (n + 1) → ℕ := fun j => if j ∈ S then N else 0

theorem nativeUniformExponent_supported {n : ℕ} (S : Finset (Fin (n + 1))) (N : ℕ) :
    ∀ j ∉ S, nativeUniformExponent S N j = 0 := by
  intro j hj
  exact ite_eq_right hj

theorem nativeUniformExponent_add {n : ℕ} (S : Finset (Fin (n + 1))) (N L : ℕ) :
    nativeUniformExponent S (N + L) = nativeUniformExponent S N + nativeUniformExponent S L := by
  classical
  funext j
  by_cases hj : j ∈ S <;> simp only [nativeUniformExponent, hj, ite_true, ite_false, Pi.add_apply, add_zero]

theorem nativeUniformExponent_sum {n : ℕ} (S : Finset (Fin (n + 1))) (N : ℕ) :
    (∑ j, (nativeUniformExponent S N j : ℤ)) = S.card * (N : ℤ) := by
  classical
  simp only [nativeUniformExponent, Nat.cast_ite, Nat.cast_zero, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- The same homogeneous fraction, expanded to any larger supported denominator. -/
def nativeExpandFraction {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (x : GradedModule.Frac D S)
    (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ S, a j = 0) (hxa : x.denExp ≤ a) :
    GradedModule.Frac D S where
  denExp := a
  hden := ha
  num := GradedModule.monMul D (a - x.denExp) x.num
  hnum := by
    have hm := GradedModule.monMul_mem_grade D (a - x.denExp) _ x.num x.hnum
    have he : (∑ j, (x.denExp j : ℤ)) + (∑ j, ((a - x.denExp) j : ℤ)) =
        ∑ j, (a j : ℤ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hj := hxa j
      simp only [Pi.sub_apply, Nat.cast_sub hj]
      omega
    rw [he] at hm
    exact hm

theorem nativeExpandFraction_spec {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (x : GradedModule.Frac D S)
    (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ S, a j = 0) (hxa : x.denExp ≤ a) :
    GradedModule.sec.mk D S (nativeExpandFraction D S x a ha hxa) =
      GradedModule.sec.mk D S x := by
  apply (GradedModule.sec_mk_eq _ _).mpr
  refine ⟨0, fun _ _ => rfl, ?_⟩
  change GradedModule.monMul D (0 + x.denExp)
      (GradedModule.monMul D (a - x.denExp) x.num) =
    GradedModule.monMul D (0 + a) x.num
  rw [zero_add, zero_add, ← GradedModule.monMul_add_apply]
  apply GradedModule.monMul_congr
  intro j
  exact Nat.add_sub_of_le (hxa j)

/-- A fraction representative can be chosen with zero numerator for a zero section. -/
theorem nativeSection_representative {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (x : GradedModule.sec D S) :
    ∃ q : GradedModule.Frac D S, GradedModule.sec.mk D S q = x ∧
      (x = 0 → q.num = 0) := by
  classical
  by_cases hx : x = 0
  · subst x
    exact ⟨⟨0, fun _ _ => rfl, 0, Submodule.zero_mem _⟩, rfl, fun _ => rfl⟩
  · induction x using Quotient.inductionOn with
    | _ x => exact ⟨x, rfl, fun h => (hx h).elim⟩

/-- Checked: every finite family of actual homogeneous sections has
representatives with a single denominator exponent on each intersection.
Zero sections have zero numerators; this preserves relative Čech support.
Source: Hartshorne II.5 and III.4, finite simultaneous denominator clearing. -/
theorem nativeSection_finite_uniform {n : ℕ} (D : GradedModule ℂ n)
    {A : Type*} [Fintype A] (S : A → Finset (Fin (n + 1)))
    (x : ∀ s, GradedModule.sec D (S s)) :
    ∃ N : ℕ, ∃ m : ∀ s, D.grade (∑ j, (nativeUniformExponent (S s) N j : ℤ)),
      (∀ s, GradedModule.sec.mk D (S s)
        ⟨nativeUniformExponent (S s) N, nativeUniformExponent_supported (S s) N, (m s).1, (m s).2⟩ = x s) ∧
      (∀ s, x s = 0 → (m s).1 = 0) := by
  classical
  choose q hq hzero using fun s => nativeSection_representative D (S s) (x s)
  let N : ℕ := ∑ s, ∑ j, (q s).denExp j
  have hbound : ∀ s j, (q s).denExp j ≤ N := by
    intro s j
    exact le_trans (Finset.single_le_sum (fun k _ => Nat.zero_le ((q s).denExp k))
      (Finset.mem_univ j))
      (Finset.single_le_sum (fun t _ => Nat.zero_le (∑ k, (q t).denExp k)) (Finset.mem_univ s))
  have hle : ∀ s, (q s).denExp ≤ nativeUniformExponent (S s) N := by
    intro s j
    by_cases hj : j ∈ S s
    · simpa only [nativeUniformExponent, ite_eq_left hj] using hbound s j
    · rw [(q s).hden j hj]
      exact Nat.zero_le _
  let y := fun s => nativeExpandFraction D (S s) (q s) (nativeUniformExponent (S s) N)
    (nativeUniformExponent_supported (S s) N) (hle s)
  refine ⟨N, fun s => ⟨(y s).num, (y s).hnum⟩, ?_, ?_⟩
  · intro s
    exact (nativeExpandFraction_spec D (S s) (q s) _ _ (hle s)).trans (hq s)
  · intro s hs
    change GradedModule.monMul D _ (q s).num = 0
    rw [hzero s hs, map_zero]

#print axioms nativeUniformExponent
#print axioms nativeUniformExponent_supported
#print axioms nativeUniformExponent_add
#print axioms nativeUniformExponent_sum
#print axioms nativeExpandFraction
#print axioms nativeExpandFraction_spec
#print axioms nativeSection_representative
#print axioms nativeSection_finite_uniform
end HodgeLean.Foundations.Library.Hilbert
