module

public import HodgeLean.Foundations.Library.Hilbert.IdealHyperplaneSequence
public import HodgeLean.Foundations.Library.Hilbert.CechVanishing

@[expose] public section

/-! # Descent along a regular hyperplane sequence -/
noncomputable section
open MvPolynomial ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: persistence iterated through any nonnegative number of twists.
Source: Nitsure §2, Lemma 2.1(b). -/
theorem native_regularity_iterate {n : ℕ} (D : GradedModule ℂ n) (m : ℕ)
    (hreg : ∀ i : ℕ, 0 < i →
      Subsingleton (GradedModule.H (D.shift ((m : ℤ) - i)) i)) (k : ℕ) :
    ∀ i : ℕ, 0 < i → Subsingleton
      (GradedModule.H (D.shift (((m + k : ℕ) : ℤ) - i)) i) := by
  induction k with
  | zero => simpa only [Nat.add_zero] using hreg
  | succ k ih =>
    simpa only [Nat.add_succ] using native_regularity_successor_aux D (m + k) ih

/-- A zero restriction group makes multiplication onto the next cohomology group
surjective, by exactness at the middle term. -/
theorem hyperplane_cohomology_surjective {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) (hinj : Function.Injective (linearEquationOperator D v))
    (hstrict : ∀ t a, linearEquationOperator D v a ∈ D.grade (t + 1) → a ∈ D.grade t)
    (t : ℤ) (i : ℕ)
    [Subsingleton (GradedModule.H ((linearHyperplane D v).shift (t + 1)) i)] :
    Function.Surjective (GradedModule.Hom.HMap (linearEquationTwistHom D v t) i) := by
  obtain ⟨δ, hδ⟩ := hyperplane_long_exact_aux D v hinj hstrict t
  intro z
  have hz : z ∈ LinearMap.ker (GradedModule.Hom.HMap
      ((linearHyperplaneMap D v).shift (t + 1)) i) :=
    LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  rw [← (hδ i).1] at hz
  exact hz

/-- A zero preceding restriction group makes multiplication injective. -/
theorem hyperplane_cohomology_injective {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) (hinj : Function.Injective (linearEquationOperator D v))
    (hstrict : ∀ t a, linearEquationOperator D v a ∈ D.grade (t + 1) → a ∈ D.grade t)
    (t : ℤ) (i : ℕ)
    [Subsingleton (GradedModule.H ((linearHyperplane D v).shift (t + 1)) i)] :
    Function.Injective (GradedModule.Hom.HMap
      (linearEquationTwistHom D v t) (i + 1)) := by
  obtain ⟨δ, hδ⟩ := hyperplane_long_exact_aux D v hinj hstrict t
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro z hz
  rw [← (hδ i).2.2] at hz
  obtain ⟨w, rfl⟩ := hz
  rw [Subsingleton.elim w 0, map_zero]
  exact Submodule.zero_mem _

/-- Checked: the higher regularity rows vanish by injection into their eventual
Serre-vanishing twists. No uniform Serre bound is assumed.
Source: Nitsure §2, proof of Theorem 2.3; Mumford, Lecture 14. -/
theorem ideal_higher_vanishing_of_regular_hyperplane (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (b : ℕ)
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0)
    (hregular : ∀ a : MvPolynomial (Fin (n + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ I → a ∈ I)
    (hrest : ∀ i : ℕ, 0 < i → Subsingleton (GradedModule.H
      ((linearHyperplane (idealCechModule n I) v).shift ((b : ℤ) - i)) i)) :
    ∀ k i : ℕ, 2 ≤ i → Subsingleton (GradedModule.H
      ((idealCechModule n I).shift (((b + k : ℕ) : ℤ) - i)) i) := by
  let D := idealCechModule n I
  have hinj := ideal_linearEquation_injective n I v hv
  have hstrict := ideal_linearEquation_strict n I v hv hregular
  intro k i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hstep : ∀ k : ℕ, Subsingleton (GradedModule.H
      (D.shift (((b + (k + 1) : ℕ) : ℤ) - (j + 1 : ℕ))) (j + 1)) →
      Subsingleton (GradedModule.H
        (D.shift (((b + k : ℕ) : ℤ) - (j + 1 : ℕ))) (j + 1)) := by
    intro k hk
    have hr := native_regularity_iterate (linearHyperplane D v) b hrest k j (by omega)
    have he : (((b + k : ℕ) : ℤ) - (j + 1 : ℕ)) + 1 = ((b + k : ℕ) : ℤ) - j := by omega
    haveI : Subsingleton (GradedModule.H
        ((linearHyperplane D v).shift ((((b + k : ℕ) : ℤ) - (j + 1 : ℕ)) + 1)) j) := by
      rw [he]
      exact hr
    haveI : Subsingleton (GradedModule.H
        (D.shift ((((b + k : ℕ) : ℤ) - (j + 1 : ℕ)) + 1)) (j + 1)) := by
      convert hk using 1 <;> congr 2 <;> omega
    apply (hyperplane_cohomology_injective D v hinj hstrict
      (((b + k : ℕ) : ℤ) - (j + 1 : ℕ)) j).subsingleton
  have hback : ∀ l k : ℕ, Subsingleton (GradedModule.H
      (D.shift (((b + (k + l) : ℕ) : ℤ) - (j + 1 : ℕ))) (j + 1)) →
      Subsingleton (GradedModule.H
        (D.shift (((b + k : ℕ) : ℤ) - (j + 1 : ℕ))) (j + 1)) := by
    intro l
    induction l with
    | zero => intro k h; simpa only [Nat.add_zero] using h
    | succ l ih =>
      intro k h
      apply hstep k
      apply ih (k + 1)
      simpa only [Nat.add_assoc, Nat.add_comm l 1] using h
  obtain ⟨N, hN⟩ := ideal_cech_eventual_vanishing n I
  apply hback (N + j + 1) k
  exact hN _ (by omega) (j + 1) (by omega)

/-- Checked: deficiency dimensions are nonincreasing for a regular hyperplane
with regular restriction.
Source: Nitsure §2, proof of Theorem 2.3; Mumford, Lecture 14. -/
theorem ideal_H1_dimension_nonincreasing (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (b : ℕ)
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0)
    (hregular : ∀ a : MvPolynomial (Fin (n + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ I → a ∈ I)
    (hrest : ∀ i : ℕ, 0 < i → Subsingleton (GradedModule.H
      ((linearHyperplane (idealCechModule n I) v).shift ((b : ℤ) - i)) i)) :
    ∀ k : ℕ, Module.finrank ℂ (GradedModule.H
      ((idealCechModule n I).shift (((b + (k + 1) : ℕ) : ℤ) - 1)) 1) ≤
      Module.finrank ℂ (GradedModule.H
        ((idealCechModule n I).shift (((b + k : ℕ) : ℤ) - 1)) 1) := by
  intro k
  let D := idealCechModule n I
  let t : ℤ := ((b + k : ℕ) : ℤ) - 1
  haveI : Subsingleton (GradedModule.H ((linearHyperplane D v).shift (t + 1)) 1) := by
    have hr := native_regularity_iterate (linearHyperplane D v) b hrest (k + 1) 1 (by omega)
    convert hr using 1 <;> congr 2 <;> dsimp [t] <;> omega
  haveI : Module.Finite ℂ (GradedModule.H (D.shift t) 1) :=
    GradedModule.finite_cohomology_of_isFG _
      ⟨shiftGradedPresentation (idealCechPresentation n I) t⟩ 1
  have hs := hyperplane_cohomology_surjective D v
    (ideal_linearEquation_injective n I v hv)
    (ideal_linearEquation_strict n I v hv hregular) t 1
  have h := LinearMap.finrank_le_finrank_of_surjective hs
  have he : t + 1 = ((b + (k + 1) : ℕ) : ℤ) - 1 := by dsimp [t]; omega
  rw [he] at h
  exact h

#print axioms ideal_H1_dimension_nonincreasing

#print axioms native_regularity_iterate
#print axioms hyperplane_cohomology_surjective
#print axioms hyperplane_cohomology_injective
#print axioms ideal_higher_vanishing_of_regular_hyperplane
end HodgeLean.Foundations.Library.Hilbert
