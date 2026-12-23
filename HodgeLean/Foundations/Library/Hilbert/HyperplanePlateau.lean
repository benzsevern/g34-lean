module

public import HodgeLean.Foundations.Library.Hilbert.HyperplaneDescent

@[expose] public section

/-! # Propagation of a deficiency plateau -/
noncomputable section
open ProjSpaceCech MvPolynomial
namespace HodgeLean.Foundations.Library.Hilbert

/-- Restriction on global sections is onto precisely when multiplication on H¹
is injective. This is the first part of the hyperplane long exact sequence. -/
theorem hyperplane_global_surjective_iff {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) (hinj : Function.Injective (linearEquationOperator D v))
    (hstrict : ∀ t a, linearEquationOperator D v a ∈ D.grade (t + 1) → a ∈ D.grade t)
    (t : ℤ) :
    Function.Surjective (GradedModule.Hom.HMap ((linearHyperplaneMap D v).shift (t + 1)) 0) ↔
    Function.Injective (GradedModule.Hom.HMap (linearEquationTwistHom D v t) 1) := by
  obtain ⟨δ, hδ⟩ := hyperplane_long_exact_aux D v hinj hstrict t
  constructor
  · intro hs
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro z hz
    rw [← (hδ 0).2.2] at hz
    obtain ⟨w, rfl⟩ := hz
    obtain ⟨a, rfl⟩ := hs w
    have hzero : δ 0 (GradedModule.Hom.HMap
        ((linearHyperplaneMap D v).shift (t + 1)) 0 a) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [← (hδ 0).2.1]
      exact LinearMap.mem_range_self _ a
    rw [hzero]
    exact Submodule.zero_mem _
  · intro hi z
    have hz : δ 0 z = 0 := by
      apply hi
      rw [map_zero]
      apply LinearMap.mem_ker.mp
      rw [← (hδ 0).2.2]
      exact LinearMap.mem_range_self _ z
    have hz' := LinearMap.mem_ker.mpr hz
    rw [← (hδ 0).2.1] at hz'
    exact hz'

/-- Global coordinate multiplication commutes with a native graded map. -/
theorem globalCoordinate_natural {n : ℕ} {D E : GradedModule ℂ n}
    (φ : GradedModule.Hom D E) (t : ℤ) (j : Fin (n + 1))
    (x : GradedModule.H (D.shift t) 0) :
    GradedModule.Hom.HMap (φ.shift (t + 1)) 0 (globalCoordinate D t j x) =
      globalCoordinate E t j (GradedModule.Hom.HMap (φ.shift t) 0 x) := by
  apply Subtype.ext
  funext s
  obtain ⟨a, ha⟩ := Quotient.exists_rep (x.1 s)
  change GradedModule.Hom.secMap (φ.shift (t + 1)) _
      (GradedModule.Hom.secMap (coordinateTwistHom D t j) _ (x.1 s)) =
    GradedModule.Hom.secMap (coordinateTwistHom E t j) _
      (GradedModule.Hom.secMap (φ.shift t) _ (x.1 s))
  rw [← ha]
  apply (GradedModule.sec_mk_eq _ _).mpr
  refine ⟨0, fun _ _ => rfl, ?_⟩
  change GradedModule.monMul (E.shift (t + 1)) (0 + a.denExp)
      (φ.toLinearMap (D.xMul j a.num)) =
    GradedModule.monMul (E.shift (t + 1)) (0 + a.denExp)
      (E.xMul j (φ.toLinearMap a.num))
  exact congrArg _ (LinearMap.congr_fun (φ.xMul_comm j) a.num)

/-- Once global restriction is onto, coordinate multiplication on the restriction
propagates this surjectivity to the next twist. -/
theorem global_surjective_successor {n : ℕ} {D E : GradedModule ℂ n}
    (φ : GradedModule.Hom D E) (t : ℤ)
    (hs : Function.Surjective (GradedModule.Hom.HMap (φ.shift t) 0))
    (hm : Function.Surjective (globalCoordinateSum E t)) :
    Function.Surjective (GradedModule.Hom.HMap (φ.shift (t + 1)) 0) := by
  intro z
  obtain ⟨a, ha⟩ := hm z
  choose b hb using fun j => hs (a j)
  refine ⟨∑ j, globalCoordinate D t j (b j), ?_⟩
  rw [map_sum]
  simp_rw [globalCoordinate_natural, hb]
  simpa only [globalCoordinateSum, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply] using ha

/-- Checked: equality of two successive deficiency dimensions propagates by
lifting global sections and then multiplying on the regular restriction.
Source: Nitsure §2, Remark 2.2 and proof of Theorem 2.3; Mumford, Lecture 14. -/
theorem ideal_H1_plateau_propagates (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (b : ℕ)
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0)
    (hregular : ∀ a : MvPolynomial (Fin (n + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ I → a ∈ I)
    (hrest : ∀ i : ℕ, 0 < i → Subsingleton (GradedModule.H
      ((linearHyperplane (idealCechModule n I) v).shift ((b : ℤ) - i)) i)) :
    let f := fun k : ℕ => Module.finrank ℂ (GradedModule.H
      ((idealCechModule n I).shift (((b + k : ℕ) : ℤ) - 1)) 1)
    ∀ k, f (k + 1) = f k → f (k + 1 + 1) = f (k + 1) := by
  dsimp only
  intro k heq
  let D := idealCechModule n I
  let E := linearHyperplane D v
  let t : ℤ := ((b + k : ℕ) : ℤ) - 1
  have ht1 : t + 1 = ((b + (k + 1) : ℕ) : ℤ) - 1 := by dsimp [t]; omega
  have ht2 : (t + 1) + 1 = ((b + (k + 1 + 1) : ℕ) : ℤ) - 1 := by dsimp [t]; omega
  have hinj := ideal_linearEquation_injective n I v hv
  have hstrict := ideal_linearEquation_strict n I v hv hregular
  have hfinite : ∀ u : ℤ, Module.Finite ℂ (GradedModule.H (D.shift u) 1) :=
    fun u => GradedModule.finite_cohomology_of_isFG _
      ⟨shiftGradedPresentation (idealCechPresentation n I) u⟩ 1
  haveI := hfinite t
  haveI := hfinite (t + 1)
  haveI := hfinite ((t + 1) + 1)
  have hsurj : ∀ q : ℕ, Function.Surjective (GradedModule.Hom.HMap
      (linearEquationTwistHom D v (((b + q : ℕ) : ℤ) - 1)) 1) := by
    intro q
    haveI : Subsingleton (GradedModule.H
        (E.shift ((((b + q : ℕ) : ℤ) - 1) + 1)) 1) := by
      have hr := native_regularity_iterate E b hrest (q + 1) 1 (by omega)
      convert hr using 1 <;> congr 2 <;> omega
    exact hyperplane_cohomology_surjective D v hinj hstrict _ 1
  have hdim : Module.finrank ℂ (GradedModule.H (D.shift t) 1) =
      Module.finrank ℂ (GradedModule.H (D.shift (t + 1)) 1) := by
    rw [ht1]
    exact heq.symm
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr (hsurj k)
  have hglobal := (hyperplane_global_surjective_iff D v hinj hstrict t).mpr hi
  have hregularE := native_regularity_iterate E b hrest k
  have hm : Function.Surjective (globalCoordinateSum E (t + 1)) := by
    have h := native_regular_degree_multiplication_aux E (b + k) hregularE
    have ht : t + 1 = ((b + k : ℕ) : ℤ) := by dsimp [t]; omega
    rwa [ht]
  have hglobal' := global_surjective_successor (linearHyperplaneMap D v) (t + 1) hglobal hm
  have hi' := (hyperplane_global_surjective_iff D v hinj hstrict (t + 1)).mp hglobal'
  have hs' : Function.Surjective (GradedModule.Hom.HMap
      (linearEquationTwistHom D v (t + 1)) 1) := by
    rw [ht1]
    exact hsurj (k + 1)
  have hdim' := (LinearEquiv.ofBijective
    (GradedModule.Hom.HMap (linearEquationTwistHom D v (t + 1)) 1) ⟨hi', hs'⟩).finrank_eq
  rw [ht2, ht1] at hdim'
  exact hdim'.symm

#print axioms ideal_H1_plateau_propagates

#print axioms hyperplane_global_surjective_iff
#print axioms globalCoordinate_natural
#print axioms global_surjective_successor
end HodgeLean.Foundations.Library.Hilbert
