module

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic6

@[expose] public section

/-! # Polynomial substitution in actual product analytic germs -/
noncomputable section
set_option maxHeartbeats 200000
open Set Filter Topology Polynomial
namespace HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open HodgeLean.Foundations.AnalyticDivisorAlgebraic5
open HodgeLean.Foundations.AnalyticDivisorAlgebraic4
variable {n : ℕ}

def analyticGermPrecomp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X → Y) {x : X} {y : Y} (hφ : Tendsto φ (nhds x) (nhds y)) :
    Filter.Germ (nhds y) ℂ →+* Filter.Germ (nhds x) ℂ where
  toFun g := g.compTendsto φ hφ
  map_one' := rfl
  map_mul' g h := Filter.Germ.inductionOn g fun _ ↦ Filter.Germ.inductionOn h fun _ ↦ rfl
  map_zero' := rfl
  map_add' g h := Filter.Germ.inductionOn g fun _ ↦ Filter.Germ.inductionOn h fun _ ↦ rfl

def analyticBaseToProduct (n : ℕ) : AnalyticGerm n →+* ProductAnalyticGerm n where
  toFun g := ⟨analyticGermPrecomp Prod.fst continuous_fst.continuousAt g.1, by
    obtain ⟨f, hf, hfg⟩ := g.2
    refine ⟨fun p ↦ f p.1, hf.comp_of_eq analyticAt_fst rfl, ?_⟩
    change _ = analyticGermPrecomp _ _ g.1
    rw [← hfg]
    rfl⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def analyticProductVariable (n : ℕ) : ProductAnalyticGerm n :=
  ⟨↑(fun p : (Fin n → ℂ) × ℂ ↦ p.2), _, analyticAt_snd, rfl⟩

def analyticPolynomialSubstitution (n : ℕ) :
    Polynomial (AnalyticGerm n) →+* ProductAnalyticGerm n :=
  Polynomial.eval₂RingHom (analyticBaseToProduct n) (analyticProductVariable n)

theorem analyticPolynomialSubstitution_sum {d : ℕ} (b : Fin d → AnalyticGerm n)
    (f : Fin d → (Fin n → ℂ) → ℂ) (hf : ∀ j, (↑(f j) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = (b j).1) :
    (analyticPolynomialSubstitution n (∑ j, C (b j) * X ^ (j : ℕ))).1 =
      ↑(fun p : (Fin n → ℂ) × ℂ ↦ ∑ j, f j p.1 * p.2 ^ (j : ℕ)) := by
  change (productAnalyticGermSubring n).subtype (analyticPolynomialSubstitution n
    (∑ j, C (b j) * X ^ (j : ℕ))) = _
  simp only [map_sum, map_mul, map_pow, analyticPolynomialSubstitution, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Subring.coe_mul, Subring.coe_pow]
  change (∑ j, (analyticBaseToProduct n (b j)).1 * (analyticProductVariable n).1 ^ (j : ℕ)) = _
  have he : ∀ j, (analyticBaseToProduct n (b j)).1 =
      (↑(fun p : (Fin n → ℂ) × ℂ ↦ f j p.1) :
        Filter.Germ (nhds (0 : (Fin n → ℂ) × ℂ)) ℂ) := by
    intro j
    change analyticGermPrecomp _ _ (b j).1 = _
    rw [← hf j]
    rfl
  simp only [he]
  let c := Filter.Germ.coeRingHom (R := ℂ) (nhds (0 : (Fin n → ℂ) × ℂ))
  change (∑ j, c (fun p ↦ f j p.1 * p.2 ^ (j : ℕ))) =
    c (fun p ↦ ∑ j, f j p.1 * p.2 ^ (j : ℕ))
  rw [← map_sum]
  congr 1
  funext p
  exact Finset.sum_apply p _ _


#print axioms analyticPolynomialSubstitution_sum
/-- Polynomial substitution into product analytic germs is injective. -/
theorem analyticPolynomialSubstitution_injective (n : ℕ) :
    Function.Injective (analyticPolynomialSubstitution n) := by
  apply (injective_iff_map_eq_zero _).2
  intro P hP
  let d := P.natDegree + 1
  choose f hf hfg using fun j : Fin d ↦ (P.coeff j).2
  have hsum : P = ∑ j : Fin d, C (P.coeff j) * X ^ (j : ℕ) := by
    exact P.as_sum_range_C_mul_X_pow.trans (Fin.sum_univ_eq_sum_range
      (fun j ↦ C (P.coeff j) * X ^ j) d).symm
  have heq : ∀ᶠ p : (Fin n → ℂ) × ℂ in nhds 0,
      (0 : ℂ) * monicInLast (fun _ _ ↦ 0 : Fin d → (Fin n → ℂ) → ℂ) p +
        ∑ j, f j p.1 * p.2 ^ (j : ℕ) = 0 := by
    have h := congrArg Subtype.val hP
    rw [hsum, analyticPolynomialSubstitution_sum _ f hfg] at h
    exact (Filter.Germ.coe_eq.mp h).mono fun p hp ↦ by simpa using hp
  have hc := (spec_weierstrass_division_unique (fun _ ↦ continuousAt_const)
    (fun _ ↦ rfl) analyticAt_const heq).2
  apply Polynomial.ext
  intro j
  rw [coeff_zero]
  by_cases hj : j < d
  · have h := Filter.Germ.coe_eq.mpr (hc ⟨j, hj⟩)
    apply Subtype.ext
    exact (hfg ⟨j, hj⟩).symm.trans h
  · exact coeff_eq_zero_of_natDegree_lt (by dsimp [d] at hj; omega)


#print axioms analyticPolynomialSubstitution_injective
/-- A monic polynomial over analytic coefficient germs has an actual monic
function representative with the specified vanishing coefficient values. -/
theorem analyticPolynomial_monic_representative {P : Polynomial (AnalyticGerm n)}
    (hP : P.Monic)
    (hz : ∀ j : Fin P.natDegree, analyticGermValue n (P.coeff j) = 0) :
    ∃ a : Fin P.natDegree → (Fin n → ℂ) → ℂ,
      (∀ j, AnalyticAt ℂ (a j) 0 ∧ a j 0 = 0) ∧
      (analyticPolynomialSubstitution n P).1 = ↑(monicInLast a) := by
  choose a ha hrep using fun j : Fin P.natDegree => (P.coeff j).2
  refine ⟨a, fun j => ⟨ha j, ?_⟩, ?_⟩
  · have h := hz j
    change (P.coeff j).1.value = 0 at h
    rwa [← hrep j, Filter.Germ.value_ofFun] at h
  · have hsum : P = X ^ P.natDegree +
        ∑ j : Fin P.natDegree, C (P.coeff j) * X ^ (j : ℕ) := by
      exact hP.as_sum.trans (congrArg (fun r => X ^ P.natDegree + r)
        (Fin.sum_univ_eq_sum_range (fun j => C (P.coeff j) * X ^ j) P.natDegree).symm)
    refine (congrArg (fun Q => (analyticPolynomialSubstitution n Q).1) hsum).trans ?_
    rw [map_add, map_pow]
    have hX : analyticPolynomialSubstitution n X = analyticProductVariable n := by
      simp [analyticPolynomialSubstitution]
    rw [hX]
    simp only [Subring.coe_add, Subring.coe_pow]
    rw [analyticPolynomialSubstitution_sum _ a hrep]
    rfl

#print axioms analyticPolynomial_monic_representative
/-- An analytic quotient and a bounded polynomial remainder of zero both vanish. -/
theorem analyticPolynomial_division_unique {P R : Polynomial (AnalyticGerm n)}
    (hP : P.Monic)
    (hz : ∀ j : Fin P.natDegree, analyticGermValue n (P.coeff j) = 0) (hR : R.degree < P.natDegree)
    (q : ProductAnalyticGerm n)
    (he : q * analyticPolynomialSubstitution n P + analyticPolynomialSubstitution n R = 0) : q = 0 ∧ R = 0 := by
  obtain ⟨a, ha, hPa⟩ := analyticPolynomial_monic_representative hP hz
  obtain ⟨f, hf, hfq⟩ := q.2
  choose b hb hbR using fun j : Fin P.natDegree ↦ (R.coeff j).2
  have hsum : R = ∑ j : Fin P.natDegree, C (R.coeff j) * X ^ (j : ℕ) := by
    exact R.sum_C_mul_X_pow_eq.symm.trans
      (Polynomial.sum_fin (fun j a => C a * X ^ j) (fun _ => by simp) hR).symm
  have hRa : (analyticPolynomialSubstitution n R).1 =
      ↑(fun p : (Fin n → ℂ) × ℂ ↦ ∑ j : Fin P.natDegree, b j p.1 * p.2 ^ (j : ℕ)) := by
    rw [hsum]
    exact analyticPolynomialSubstitution_sum _ b hbR
  have hh := congrArg Subtype.val he
  change q.1 * (analyticPolynomialSubstitution n P).1 + (analyticPolynomialSubstitution n R).1 = 0 at hh
  rw [← hfq, hPa, hRa] at hh
  have hu := spec_weierstrass_division_unique (fun j ↦ (ha j).1.continuousAt)
    (fun j ↦ (ha j).2) hf (Filter.Germ.coe_eq.mp hh)
  constructor
  · apply Subtype.ext
    exact hfq.symm.trans (Filter.Germ.coe_eq.mpr hu.1)
  · rw [hsum]
    apply Finset.sum_eq_zero
    intro j _
    have hc : R.coeff j = 0 := Subtype.ext
      ((hbR j).symm.trans (Filter.Germ.coe_eq.mpr (hu.2 j)))
    simp only [hc, map_zero, zero_mul]


#print axioms analyticPolynomial_division_unique
/-- A specified analytic factor of a polynomial by a distinguished monic
polynomial is itself polynomial in the last coordinate. -/
theorem analyticPolynomial_factor_from_germ {P Q : Polynomial (AnalyticGerm n)}
    (hP : P.Monic)
    (hz : ∀ j : Fin P.natDegree, analyticGermValue n (P.coeff j) = 0)
    (u : ProductAnalyticGerm n)
    (hu : analyticPolynomialSubstitution n Q = u * analyticPolynomialSubstitution n P) :
    ∃ U : Polynomial (AnalyticGerm n),
      Q = U * P ∧ analyticPolynomialSubstitution n U = u := by
  have hdeg : (Q %ₘ P).degree < P.natDegree := by
    simpa only [P.degree_eq_natDegree hP.ne_zero] using degree_modByMonic_lt Q hP
  have h := congrArg (analyticPolynomialSubstitution n) (modByMonic_add_div Q P)
  simp only [map_add, map_mul] at h
  have he : (analyticPolynomialSubstitution n (Q /ₘ P) - u) *
      analyticPolynomialSubstitution n P + analyticPolynomialSubstitution n (Q %ₘ P) = 0 := by
    rw [hu] at h
    linear_combination h
  obtain ⟨hquot, hrem⟩ := analyticPolynomial_division_unique hP hz hdeg _ he
  refine ⟨Q /ₘ P, ?_, sub_eq_zero.mp hquot⟩
  have hp := modByMonic_add_div Q P
  rw [hrem, zero_add] at hp
  simpa [mul_comm] using hp.symm

#print axioms analyticPolynomial_factor_from_germ
end HodgeLean.Foundations.LefschetzOneOne
