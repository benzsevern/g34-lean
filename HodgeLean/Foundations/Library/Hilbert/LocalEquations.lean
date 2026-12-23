module

public import HodgeLean.Foundations.Library.Hilbert.SaturatedEquations
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

/-! # Recovering saturated equations from the coordinate charts

The local tests use powers of the actual homogeneous coordinates.
-/

noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: a homogeneous polynomial of degree d belongs to the d-th power of
 the irrelevant ideal.
Source: Hartshorne, Algebraic Geometry, II.5, the standard coordinate cover. -/
theorem homogeneous_mem_irrelevant_pow (n d : ℕ)
    (b : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    b.1 ∈ (Ideal.span (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ))) ^ d := by
  let J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range X)
  have hle : homogeneousSubmodule (Fin (n + 1)) ℂ 1 ≤ J.restrictScalars ℂ := by
    rw [homogeneousSubmodule_one_eq_span_X]
    exact Submodule.span_le.mpr (fun a ha => Ideal.subset_span ha)
  have hh : ∀ d, homogeneousSubmodule (Fin (n + 1)) ℂ d ≤ (J ^ d).restrictScalars ℂ := by
    intro d
    induction d with
    | zero =>
      intro a ha
      rw [pow_zero]
      simpa only [Ideal.one_eq_top, Submodule.restrictScalars_top] using
        (show a ∈ (⊤ : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ)) from trivial)
    | succ d ih =>
      rw [← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) (d + 1),
        pow_succ]
      intro a ha
      refine Submodule.mul_induction_on ha (fun r hr s hs => ?_) (fun r s hr hs => ?_)
      · exact Ideal.mul_mem_mul (ih (by
          rwa [← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) d])) (hle hs)
      · exact (J ^ (d + 1)).add_mem hr hs
  exact hh d b.2

/-- Checked: chartwise coordinate-power membership supplies one degree whose
entire homogeneous space multiplies the polynomial into the ideal.
Source: Hartshorne II.5, saturation by the irrelevant ideal. -/
theorem exists_degree_mul_mem_of_coordinate_powers (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (a : MvPolynomial (Fin (n + 1)) ℂ)
    (ha : ∀ j : Fin (n + 1), ∃ k : ℕ, X j ^ k * a ∈ I) :
    ∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d, b.1 * a ∈ I := by
  let K := I.colon (Ideal.span {a})
  let J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range X)
  have hJK : J ≤ K.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := ha j
    exact ⟨k, Ideal.mem_colon_span_singleton.mpr hk⟩
  obtain ⟨d, hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical hJK
    K.radical.fg_of_isNoetherianRing
  refine ⟨d, fun b => Ideal.mem_colon_span_singleton.mp (hd ?_)⟩
  exact homogeneous_mem_irrelevant_pow n d b

/-- Checked: coordinatewise power tests detect membership in a saturated ideal.
The exponents may depend on the chart; finite generation gives a common irrelevant
power before applying saturation.
Source: Hartshorne, Algebraic Geometry, II.5, homogeneous ideal saturation. -/
theorem saturated_mem_of_coordinate_powers (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I)
    (a : MvPolynomial (Fin (n + 1)) ℂ)
    (ha : ∀ j : Fin (n + 1), ∃ k : ℕ, X j ^ k * a ∈ I) : a ∈ I := by
  exact hsat a (exists_degree_mul_mem_of_coordinate_powers n I a ha)

/-- The native inclusion of equations into the free polynomial module.
Source: Hartshorne, Algebraic Geometry, II.5, the ideal-sheaf inclusion. -/
def idealCechInclusion (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    GradedModule.Hom (idealCechModule n I) (GradedModule.free ℂ n) where
  toLinearMap := LinearMap.id
  mem_grade _ _ ha := ha.1
  xMul_comm _ := rfl

/-- Checked: localization preserves injectivity of the actual equation inclusion.
No saturation is needed for this local assertion.
Source: Hartshorne, Algebraic Geometry, II.5, exactness of localization. -/
theorem idealCechInclusion_sec_injective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (t : ℤ)
    (S : Finset (Fin (n + 1))) :
    Function.Injective (GradedModule.Hom.secMap ((idealCechInclusion n I).shift t) S) := by
  intro x y hxy
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq _ S).mp hxy
      exact (GradedModule.sec_mk_eq _ S).mpr ⟨c, hc, heq⟩

/-- A homogeneous polynomial viewed on one chart, with denominator one.
Source: Hartshorne, Algebraic Geometry, II.5, standard homogeneous localization. -/
def polynomialChartSection (n : ℕ) (t : ℤ) (S : Finset (Fin (n + 1)))
    (a : GradedModule.freeGrade ℂ n t) :
    GradedModule.sec ((GradedModule.free ℂ n).shift t) S :=
  GradedModule.sec.mk _ _ ⟨0, fun _ _ => rfl, a.1, by
    change a.1 ∈ GradedModule.freeGrade ℂ n ((∑ _ : Fin (n + 1), (0 : ℤ)) + t)
    simpa only [Finset.sum_const_zero, zero_add] using a.2⟩

/-- Checked: on a singleton chart a supported coordinate product is a power of
that chart's coordinate.
Source: the standard affine cover of projective space; Hartshorne II.5. -/
theorem free_monMul_singleton (n : ℕ) (j : Fin (n + 1))
    (e : Fin (n + 1) → ℕ) (he : ∀ k ∉ ({j} : Finset _), e k = 0)
    (a : MvPolynomial (Fin (n + 1)) ℂ) :
    GradedModule.monMul (GradedModule.free ℂ n) e a = X j ^ e j * a := by
  rw [GradedModule.free_monMul_apply]
  congr 1
  exact Finset.prod_eq_single j
    (fun k _ hkj => by rw [he k (by simpa only [Finset.mem_singleton] using hkj), pow_zero])
    (fun hj => (hj (Finset.mem_univ j)).elim)

/-- Checked: a polynomial section that is locally an ideal section supplies
an actual coordinate-power membership test in the polynomial ring.
Source: Hartshorne II.5, equality in homogeneous localization. -/
theorem coordinate_power_of_chart_image (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (t : ℤ)
    (a : GradedModule.freeGrade ℂ n t) (j : Fin (n + 1))
    (ha : polynomialChartSection n t {j} a ∈
      LinearMap.range (GradedModule.Hom.secMap ((idealCechInclusion n I).shift t) {j})) :
    ∃ k : ℕ, X j ^ k * a.1 ∈ I := by
  obtain ⟨x, hx⟩ := ha
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq _ {j}).mp hx
    change GradedModule.monMul (GradedModule.free ℂ n) (c + 0) x.num =
      GradedModule.monMul (GradedModule.free ℂ n) (c + x.denExp) a.1 at heq
    have hm : GradedModule.monMul (GradedModule.free ℂ n) (c + x.denExp) a.1 ∈ I := by
      rw [← heq]
      erw [GradedModule.free_monMul_apply]
      exact I.mul_mem_left _ x.hnum.2
    refine ⟨(c + x.denExp) j, ?_⟩
    rw [free_monMul_singleton n j (c + x.denExp)
      (fun k hk => by simp only [Pi.add_apply, hc k hk, x.hden k hk, zero_add])] at hm
    exact hm

/-- Checked: saturated polynomial equations are precisely the homogeneous
polynomials whose restrictions belong to the native ideal sections on every
standard coordinate chart.
Source: Hartshorne II.5, the saturated ideal/global-equation correspondence. -/
theorem saturated_mem_iff_chart_image (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I)
    (t : ℤ) (a : GradedModule.freeGrade ℂ n t) :
    a.1 ∈ I ↔ ∀ j : Fin (n + 1), polynomialChartSection n t {j} a ∈
      LinearMap.range (GradedModule.Hom.secMap ((idealCechInclusion n I).shift t) {j}) := by
  constructor
  · intro ha j
    refine ⟨GradedModule.sec.mk _ _ ⟨0, fun _ _ => rfl, a.1, ?_⟩, rfl⟩
    change a.1 ∈ GradedModule.freeGrade ℂ n ((∑ _ : Fin (n + 1), (0 : ℤ)) + t) ∧ a.1 ∈ I
    exact ⟨by simpa only [Finset.sum_const_zero, zero_add] using a.2, ha⟩
  · intro ha
    exact saturated_mem_of_coordinate_powers n I hsat a.1
      (fun j => coordinate_power_of_chart_image n I t a j (ha j))

#print axioms polynomialChartSection
#print axioms free_monMul_singleton
#print axioms coordinate_power_of_chart_image
#print axioms saturated_mem_iff_chart_image

#print axioms exists_degree_mul_mem_of_coordinate_powers
#print axioms homogeneous_mem_irrelevant_pow
#print axioms saturated_mem_of_coordinate_powers
#print axioms idealCechInclusion
#print axioms idealCechInclusion_sec_injective

end HodgeLean.Foundations.Library.Hilbert
