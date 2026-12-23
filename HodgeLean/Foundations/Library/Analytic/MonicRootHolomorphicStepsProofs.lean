module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import HodgeLean.Foundations.Library.Analytic.MonicDiscriminant
public import HodgeLean.Foundations.AnalyticDivisorAlgebraic11Defs
import HodgeLean.Foundations.AnalyticDivisorAlgebraic2
import HodgeLean.Foundations.AnalyticDivisorAlgebraic6
import HodgeLean.Foundations.AnalyticDivisorAlgebraic11
import HodgeLean.Foundations.AnalyticDivisorAlgebraic12
import HodgeLean.Foundations.AnalyticGermRemmertStein
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! # Proofs for the steps of the monic-root holomorphy statement

One proof per step of `MonicRootHolomorphicSteps`.
-/

public section

open Filter Topology Polynomial

namespace HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphicSteps

/-- Statement: a monic polynomial over a characteristic-zero unique factorization domain
divides a power of a monic polynomial with nonzero discriminant.
Source: Lang, *Algebra* (3rd ed., 2002), Ch. IV, §2 (Gauss lemma) and §8 (discriminant and
separability; citation not checked against the text). -/
theorem exists_monic_discr_ne_zero_dvd_pow_aux {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CharZero R] {A : R[X]} (hA : A.Monic) :
    ∃ (B : R[X]) (m : ℕ), B.Monic ∧ B.discr ≠ 0 ∧ A ∣ B ^ m := by
  classical
  let : StrongNormalizationMonoid R[X] := UniqueFactorizationMonoid.strongNormalizationMonoid
  obtain ⟨m, hm⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hA.ne_zero
  obtain ⟨s, hs⟩ :=
    (UniqueFactorizationMonoid.radical_dvd_self : UniqueFactorizationMonoid.radical A ∣ A)
  have hsq : Squarefree (UniqueFactorizationMonoid.radical A) :=
    UniqueFactorizationMonoid.squarefree_radical
  generalize UniqueFactorizationMonoid.radical A = r at hm hs hsq
  have h1 : r.leadingCoeff * s.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hs, hA.leadingCoeff]
  have hC : C r.leadingCoeff * C s.leadingCoeff = 1 := by rw [← C_mul, h1, C_1]
  have hBm : (C s.leadingCoeff * r).Monic := by
    show (C s.leadingCoeff * r).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, mul_comm, h1]
  have hBr : C s.leadingCoeff * r ∣ r := ⟨C r.leadingCoeff, by linear_combination (-r) * hC⟩
  refine ⟨C s.leadingCoeff * r, m, hBm, ?_, hm.trans (pow_dvd_pow_of_dvd (dvd_mul_left r _) m)⟩
  exact MonicDiscriminant.discr_ne_zero_of_monic_of_squarefree hBm
    (Squarefree.squarefree_of_dvd hBr hsq)

/-- A function complex differentiable at a point and vanishing there, times a function
continuous there, is complex differentiable at that point. -/
private theorem differentiableAt_mul_of_eq_zero_of_continuousAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {N h : E → ℂ} {x : E}
    (hN : DifferentiableAt ℂ N x) (hN0 : N x = 0) (hh : ContinuousAt h x) :
    DifferentiableAt ℂ (fun z ↦ N z * h z) x := by
  have hO : (fun z ↦ N z - N x) =O[𝓝 x] fun z ↦ ‖z - x‖ :=
    hN.hasFDerivAt.isBigO_sub.norm_right
  have ho : (fun z ↦ h z - h x) =o[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hh.tendsto)
  have hr : HasFDerivAt (fun z ↦ (N z - N x) * (h z - h x)) (0 : E →L[ℂ] ℂ) x := by
    refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_norm_right.mp ?_)
    refine (hO.mul_isLittleO ho).congr (fun z ↦ ?_) (fun z ↦ mul_one _)
    simp
  have hmain := (hN.hasFDerivAt.const_mul (h x)).add hr
  have hfun : (fun z ↦ N z * h z) = fun z ↦ h x * N z + (N z - N x) * (h z - h x) := by
    funext z
    rw [hN0]
    ring
  rw [hfun]
  exact hmain.differentiableAt

/-- Statement: a continuous root of a monic polynomial with complex-differentiable
coefficients is complex differentiable at a point where it is a simple root.
Source: Gunning–Rossi, *Analytic Functions of Several Complex Variables* (1965), Ch. I, §B,
Theorem 4 (implicit functions; citation not checked against the text). -/
theorem differentiableAt_of_continuousAt_simple_root_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : ℕ} (a : Fin d → E → ℂ) (f : E → ℂ) {x : E}
    (ha : ∀ i, DifferentiableAt ℂ (a i) x) (hf : ContinuousAt f x)
    (hroot : ∀ᶠ z in 𝓝 x, f z ^ d + ∑ i : Fin d, a i z * f z ^ (i : ℕ) = 0)
    (hsimple : (d : ℂ) * f x ^ (d - 1) + ∑ i : Fin d, (i : ℂ) * a i x * f x ^ ((i : ℕ) - 1) ≠ 0) :
    DifferentiableAt ℂ f x := by
  obtain ⟨Q, hQ⟩ : ∃ Q : E → ℂ, ∀ z, Q z =
      (∑ l ∈ Finset.range d, f z ^ l * f x ^ (d - 1 - l)) +
        ∑ i : Fin d, a i z * ∑ l ∈ Finset.range i, f z ^ l * f x ^ ((i : ℕ) - 1 - l) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : E → ℂ, ∀ z, N z = ∑ i : Fin d, (a i z - a i x) * f x ^ (i : ℕ) :=
    ⟨_, fun _ ↦ rfl⟩
  have hx0 : f x ^ d + ∑ i : Fin d, a i x * f x ^ (i : ℕ) = 0 := hroot.self_of_nhds
  have hkey : ∀ z, f z ^ d + ∑ i : Fin d, a i z * f z ^ (i : ℕ) = 0 →
      (f z - f x) * Q z = -N z := by
    intro z hz
    have hterm : ∀ i : Fin d, a i z * (f z ^ (i : ℕ) - f x ^ (i : ℕ)) =
        (f z - f x) * (a i z * ∑ l ∈ Finset.range i, f z ^ l * f x ^ ((i : ℕ) - 1 - l)) := by
      intro i
      rw [← geom_sum₂_mul (f z) (f x) i]
      ring
    have e1 : (f z - f x) * Q z = (f z ^ d - f x ^ d) +
        ∑ i : Fin d, a i z * (f z ^ (i : ℕ) - f x ^ (i : ℕ)) := by
      rw [hQ, ← geom_sum₂_mul (f z) (f x) d,
        Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hterm i, ← Finset.mul_sum]
      ring
    rw [e1, hN]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    linear_combination hz - hx0
  have hQx : Q x = (d : ℂ) * f x ^ (d - 1) +
      ∑ i : Fin d, (i : ℂ) * a i x * f x ^ ((i : ℕ) - 1) := by
    rw [hQ, geom_sum₂_self]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [geom_sum₂_self]
    ring
  have hQx0 : Q x ≠ 0 := by
    rw [hQx]
    exact hsimple
  have hsumc : ∀ {ι : Type} (s : Finset ι) (F : ι → E → ℂ), (∀ i ∈ s, ContinuousAt (F i) x) →
      ContinuousAt (fun z ↦ ∑ i ∈ s, F i z) x := fun s _ h ↦ tendsto_finsetSum s h
  have hGc : ∀ k : ℕ,
      ContinuousAt (fun z ↦ ∑ l ∈ Finset.range k, f z ^ l * f x ^ (k - 1 - l)) x :=
    fun k ↦ hsumc _ (fun l z ↦ f z ^ l * f x ^ (k - 1 - l)) fun l _ ↦
      (hf.pow l).mul continuousAt_const
  have hQc : ContinuousAt Q x := by
    rw [show Q = _ from funext hQ]
    exact (hGc d).add (hsumc _ _ fun i _ ↦ (ha i).continuousAt.mul (hGc i))
  have hNd : DifferentiableAt ℂ N x := by
    rw [show N = _ from funext hN]
    exact DifferentiableAt.fun_sum fun i _ ↦ ((ha i).sub (differentiableAt_const _)).mul_const _
  have hN0 : N x = 0 := by
    rw [hN]
    simp
  have heq : f =ᶠ[𝓝 x] fun z ↦ f x - N z * (Q z)⁻¹ := by
    filter_upwards [hroot, hQc.eventually_ne hQx0] with z hz hQz
    have h1 : f z - f x = -N z * (Q z)⁻¹ := by
      rw [← hkey z hz, mul_assoc, mul_inv_cancel₀ hQz, mul_one]
    linear_combination h1
  exact ((differentiableAt_const _).sub
    (differentiableAt_mul_of_eq_zero_of_continuousAt hNd hN0 (hQc.inv₀ hQx0))).congr_of_eventuallyEq
      heq

/-- Statement: a function continuous on a connected open subset of `ℂ^n` and complex
differentiable off the zeros of an analytic function that is not locally zero is complex
differentiable on the whole set.
Source: Gunning–Rossi, *Analytic Functions of Several Complex Variables* (1965), Ch. III, §C
(Riemann extension theorem across an analytic subset, as cited at
`AnalyticGermRemmertStein.lean:19`; citation not checked against the text). -/
theorem differentiableOn_of_continuousOn_of_differentiableAt_off_zeros_aux {n : ℕ}
    {V : Set (Fin n → ℂ)} (hV : IsOpen V) (hconn : IsPreconnected V)
    (δ : (Fin n → ℂ) → ℂ) (hδ : AnalyticOnNhd ℂ δ V) {q : Fin n → ℂ} (hq : q ∈ V)
    (hne : ¬ (δ =ᶠ[𝓝 q] fun _ ↦ 0)) (f : (Fin n → ℂ) → ℂ) (hf : ContinuousOn f V)
    (hd : ∀ x ∈ V, δ x ≠ 0 → DifferentiableAt ℂ f x) :
    DifferentiableOn ℂ f V := by
  cases n with
  | zero =>
    have hconst : f = fun _ ↦ f q := funext fun x ↦ congrArg f (Subsingleton.elim x q)
    rw [hconst]
    exact differentiableOn_const _
  | succ m =>
    have hnz : ∀ x ∈ V, ¬ (δ =ᶠ[𝓝 x] fun _ ↦ 0) := by
      intro x hx hx0
      exact hne (Filter.eventually_of_mem (hV.mem_nhds hq) fun y hy ↦
        hδ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hx hx0 hy)
    intro x hx
    obtain ⟨r, hr0, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hx)
    have hBV : Metric.ball x r ⊆ V := Metric.ball_subset_closedBall.trans hrV
    obtain ⟨C, hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hf.mono hrV)
    have hWo : IsOpen (Metric.ball x r \ {y | δ y = 0}) :=
      (hδ.continuousOn.mono hBV).isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
    have hfa : AnalyticOnNhd ℂ f (Metric.ball x r \ {y | δ y = 0}) :=
      AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn_fin hWo
        fun y hy ↦ (hd y (hBV hy.1) hy.2).differentiableWithinAt
    obtain ⟨F, hFa, -, -, huniq⟩ := adim8_hypersurface_extension m (Metric.ball x r)
      Metric.isOpen_ball δ f (hδ.mono hBV) (fun y hy ↦ hnz y (hBV hy)) hfa C
      fun y hy ↦ hC y (Metric.ball_subset_closedBall hy.1)
    have hfF : Set.EqOn f F (Metric.ball x r) := huniq f (hf.mono hBV) fun _ _ ↦ rfl
    have hxB : x ∈ Metric.ball x r := Metric.mem_ball_self hr0
    have hev : f =ᶠ[𝓝 x] F := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxB) hfF
    exact ((hFa x hxB).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Statement: for a monic polynomial over the analytic germs at `p` with nonzero
discriminant, representatives near `p` of its coefficients, indexed by `Fin B.natDegree`, and an
analytic function not locally zero at `p`, such that every root of a fibre is simple where that
function is nonzero.
Source: Gunning–Rossi, *Analytic Functions of Several Complex Variables* (1965), Ch. II, §B,
Definition 1 (discriminant; citation not checked against the text). -/
theorem exists_fin_representatives_simple_roots_aux {k : ℕ} (p : Fin k → ℂ)
    (B : Polynomial (AnalyticDivisorAlgebraic11.AnalyticGermAt k p)) (hB : B.Monic)
    (hD : B.discr ≠ 0) :
    ∃ (b : Fin B.natDegree → (Fin k → ℂ) → ℂ) (δ : (Fin k → ℂ) → ℂ) (W : Set (Fin k → ℂ)),
      W ∈ 𝓝 p ∧ (∀ i, AnalyticOnNhd ℂ (b i) W) ∧ AnalyticOnNhd ℂ δ W ∧
      ¬ (δ =ᶠ[𝓝 p] fun _ ↦ 0) ∧
      (∀ i : Fin B.natDegree, @Filter.Germ.ofFun (Fin k → ℂ) ℂ (𝓝 p) (b i) = (B.coeff i).1) ∧
      ∀ z ∈ W, δ z ≠ 0 → ∀ w : ℂ,
        w ^ B.natDegree + ∑ i : Fin B.natDegree, b i z * w ^ (i : ℕ) = 0 →
        (B.natDegree : ℂ) * w ^ (B.natDegree - 1) +
          ∑ i : Fin B.natDegree, (i : ℂ) * b i z * w ^ ((i : ℕ) - 1) ≠ 0 := by
  classical
  obtain ⟨a, D, U, hU, hDa, ha, hag, hDg, hsimple⟩ :=
    AnalyticDivisorAlgebraic12.spec_discriminant_nonzero_fibre_simple_roots_at p B hB
  have hzero : ∀ j, ∀ᶠ z in 𝓝 p, B.coeff j = 0 → a j z = 0 := by
    intro j
    by_cases hj : B.coeff j = 0
    · have h0 : a j =ᶠ[𝓝 p] (0 : (Fin k → ℂ) → ℂ) :=
        Filter.Germ.coe_eq.mp ((hag j).trans (congrArg Subtype.val hj))
      exact h0.mono fun z hz _ ↦ hz
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hj
  have hone : ∀ᶠ z in 𝓝 p, a B.natDegree z = 1 := by
    have h1 : a B.natDegree =ᶠ[𝓝 p] (1 : (Fin k → ℂ) → ℂ) :=
      Filter.Germ.coe_eq.mp ((hag _).trans (congrArg Subtype.val hB.coeff_natDegree))
    exact h1.mono fun z hz ↦ hz
  have hev : ∀ᶠ z in 𝓝 p,
      (∀ j ∈ Finset.range (B.natDegree + 1), B.coeff j = 0 → a j z = 0) ∧
        a B.natDegree z = 1 :=
    ((Filter.eventually_all_finset _).mpr fun j _ ↦ hzero j).and hone
  refine ⟨fun i ↦ a i, D, U ∩ {z | (∀ j ∈ Finset.range (B.natDegree + 1), B.coeff j = 0 →
      a j z = 0) ∧ a B.natDegree z = 1}, Filter.inter_mem hU hev,
    fun i ↦ (ha i).mono Set.inter_subset_left, hDa.mono Set.inter_subset_left, ?_,
    fun i ↦ hag i, ?_⟩
  · intro h
    apply hD
    apply Subtype.ext
    rw [← hDg]
    exact Filter.Germ.coe_eq.mpr h
  · rintro z ⟨hzU, hz0, hz1⟩ hDz w hw
    have hsupp : (B.sum fun j _ ↦ monomial j (a j z)) =
        ∑ j ∈ Finset.range (B.natDegree + 1), monomial j (a j z) := by
      rw [Polynomial.sum_def]
      exact Finset.sum_subset supp_subset_range_natDegree_succ fun j hj hjs ↦ by
        simp only [hz0 j hj (notMem_support_iff.mp hjs), monomial_zero_right]
    have hP : (B.sum fun j _ ↦ monomial j (a j z)) =
        X ^ B.natDegree + ∑ i : Fin B.natDegree, C (a i z) * X ^ (i : ℕ) := by
      rw [hsupp, Finset.sum_range_succ, hz1, monomial_one_right_eq_X_pow,
        add_comm _ ((X : ℂ[X]) ^ B.natDegree), Finset.sum_range fun j ↦ monomial j (a j z)]
      simp only [C_mul_X_pow_eq_monomial]
    have h1 := hsimple z hzU hDz w (by
      rw [hP]
      simpa only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] using hw)
    rw [hP] at h1
    convert h1 using 1
    simp only [derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul_X_pow,
      eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The germ of `g ^ e + ∑ c i * g ^ i` is the same expression in the germs of `g` and `c i`. -/
private theorem germ_monic_eval_fin {X : Type*} {l : Filter X} {e : ℕ} (c : Fin e → X → ℂ)
    (g : X → ℂ) :
    (g : Filter.Germ l ℂ) ^ e +
        ∑ i : Fin e, (c i : Filter.Germ l ℂ) * (g : Filter.Germ l ℂ) ^ (i : ℕ) =
      ((fun z ↦ g z ^ e + ∑ i : Fin e, c i z * g z ^ (i : ℕ) : X → ℂ) : Filter.Germ l ℂ) := by
  have h : (fun z ↦ g z ^ e + ∑ i : Fin e, c i z * g z ^ (i : ℕ)) =
      g ^ e + ∑ i : Fin e, c i * g ^ (i : ℕ) := by
    funext z
    simp only [Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply]
  rw [h]
  change _ = Filter.Germ.coeRingHom l (g ^ e + ∑ i : Fin e, c i * g ^ (i : ℕ))
  simp only [map_add, map_pow, map_sum, map_mul, Filter.Germ.coe_coeRingHom]

/-- Statement: near a point, a pointwise root of a monic polynomial with analytic coefficients is a
pointwise root of a monic polynomial with analytic coefficients whose roots are simple off the zeros
of an analytic function that is not locally zero at the point. Source: Gunning–Rossi, *Analytic
Functions of Several Complex Variables* (1965), Ch. II, §B, Theorems 3–6 (the germ ring is
factorial) and Definition 1 (discriminant; citation not checked against the text). -/
theorem exists_local_simple_root_reduction_aux {k d : ℕ} {U : Set (Fin k → ℂ)} (hU : IsOpen U)
    (a : Fin d → (Fin k → ℂ) → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U) (f : (Fin k → ℂ) → ℂ)
    (hroot : ∀ z ∈ U, f z ^ d + ∑ i : Fin d, a i z * f z ^ (i : ℕ) = 0)
    {p : Fin k → ℂ} (hp : p ∈ U) :
    ∃ (e : ℕ) (b : Fin e → (Fin k → ℂ) → ℂ) (δ : (Fin k → ℂ) → ℂ) (V : Set (Fin k → ℂ)),
      IsOpen V ∧ IsPreconnected V ∧ p ∈ V ∧ V ⊆ U ∧ (∀ i, AnalyticOnNhd ℂ (b i) V) ∧
      AnalyticOnNhd ℂ δ V ∧ ¬ (δ =ᶠ[𝓝 p] fun _ ↦ 0) ∧
      (∀ z ∈ V, f z ^ e + ∑ i : Fin e, b i z * f z ^ (i : ℕ) = 0) ∧
      ∀ z ∈ V, δ z ≠ 0 →
        (e : ℂ) * f z ^ (e - 1) + ∑ i : Fin e, (i : ℂ) * b i z * f z ^ ((i : ℕ) - 1) ≠ 0 := by
  classical
  obtain ⟨eqv, -, -⟩ := AnalyticDivisorAlgebraic11.spec_germ_translation_equiv k p
  let : UniqueFactorizationMonoid (AnalyticDivisorAlgebraic11.AnalyticGermAt k p) :=
    eqv.symm.toMulEquiv.uniqueFactorizationMonoid
      (AnalyticDivisorAlgebraic6.spec_analyticGerm_ufd k)
  let : IsDomain (AnalyticDivisorAlgebraic11.AnalyticGermAt k p) := {}
  let : CharZero (AnalyticDivisorAlgebraic11.AnalyticGermAt k p) :=
    (AnalyticDivisorAlgebraic11.analyticGermAtValue k p).charZero
  let S := AnalyticDivisorAlgebraic11.analyticGermAtSubring k p
  let α : Fin d → AnalyticDivisorAlgebraic11.AnalyticGermAt k p := fun i ↦
    ⟨Filter.Germ.ofFun (a i), a i, ha i p hp, rfl⟩
  have hA : (X ^ d + ∑ i : Fin d, C (α i) * X ^ (i : ℕ) :
      Polynomial (AnalyticDivisorAlgebraic11.AnalyticGermAt k p)).Monic :=
    monic_X_pow_add (degree_sum_fin_lt α)
  obtain ⟨B, m, hBm, hBd, Q, hQ⟩ := exists_monic_discr_ne_zero_dvd_pow_aux hA
  obtain ⟨b, δ, W, hW, hb, hδ, hδne, hbg, hsimple⟩ :=
    exists_fin_representatives_simple_roots_aux p B hBm hBd
  have hφ : ∀ (e : ℕ) (c : Fin e → (Fin k → ℂ) → ℂ)
      (γ : Fin e → AnalyticDivisorAlgebraic11.AnalyticGermAt k p),
      (∀ i, (γ i).1 = (c i : Filter.Germ (𝓝 p) ℂ)) →
      Polynomial.eval₂ S.subtype (f : Filter.Germ (𝓝 p) ℂ)
          (X ^ e + ∑ i : Fin e, C (γ i) * X ^ (i : ℕ)) =
        ((fun z ↦ f z ^ e + ∑ i : Fin e, c i z * f z ^ (i : ℕ) : (Fin k → ℂ) → ℂ) :
          Filter.Germ (𝓝 p) ℂ) := by
    intro e c γ hγ
    simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, Subring.subtype_apply,
      hγ]
    exact germ_monic_eval_fin c f
  have h0 : (fun z ↦ f z ^ d + ∑ i : Fin d, a i z * f z ^ (i : ℕ)) =ᶠ[𝓝 p]
      (0 : (Fin k → ℂ) → ℂ) :=
    Filter.eventually_of_mem (hU.mem_nhds hp) hroot
  have hgA : Polynomial.eval₂ S.subtype (f : Filter.Germ (𝓝 p) ℂ)
      (X ^ d + ∑ i : Fin d, C (α i) * X ^ (i : ℕ)) = 0 :=
    (hφ d a α fun _ ↦ rfl).trans (Filter.Germ.coe_eq.mpr h0)
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin k → ℂ) → ℂ,
      G = fun z ↦ f z ^ B.natDegree + ∑ i : Fin B.natDegree, b i z * f z ^ (i : ℕ) :=
    ⟨_, rfl⟩
  have hgB : Polynomial.eval₂ S.subtype (f : Filter.Germ (𝓝 p) ℂ) B =
      (G : Filter.Germ (𝓝 p) ℂ) := by
    have hBsum : B = X ^ B.natDegree + ∑ i : Fin B.natDegree, C (B.coeff i) * X ^ (i : ℕ) := by
      conv_lhs => rw [hBm.as_sum]
      rw [Finset.sum_range fun i ↦ C (B.coeff i) * X ^ i]
    conv_lhs => rw [hBsum]
    rw [hGdef]
    exact hφ _ b (fun i ↦ B.coeff i) fun i ↦ (hbg i).symm
  have hpow : (G : Filter.Germ (𝓝 p) ℂ) ^ m = 0 := by
    rw [← hgB, ← eval₂_pow, hQ, eval₂_mul, hgA, zero_mul]
  have hG2 : G ^ m =ᶠ[𝓝 p] (0 : (Fin k → ℂ) → ℂ) :=
    Filter.Germ.coe_eq.mp ((Filter.Germ.coe_pow G m).trans hpow)
  have hG : ∀ᶠ z in 𝓝 p, G z = 0 :=
    hG2.mono fun z hz ↦ eq_zero_of_pow_eq_zero (show G z ^ m = 0 from hz)
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hW (hU.mem_nhds hp)) hG)
  have hGz : ∀ z ∈ Metric.ball p r,
      f z ^ B.natDegree + ∑ i : Fin B.natDegree, b i z * f z ^ (i : ℕ) = 0 := by
    intro z hz
    have h : G z = 0 := (hr hz).2
    rw [hGdef] at h
    exact h
  refine ⟨B.natDegree, b, δ, Metric.ball p r, Metric.isOpen_ball,
    (convex_ball p r).isPreconnected, Metric.mem_ball_self hr0, fun z hz ↦ (hr hz).1.2,
    fun i ↦ (hb i).mono fun z hz ↦ (hr hz).1.1, hδ.mono fun z hz ↦ (hr hz).1.1, hδne, hGz,
    fun z hz hδz ↦ hsimple z (hr hz).1.1 hδz (f z) (hGz z hz)⟩

end HodgeLean.Foundations.Library.Analytic.MonicRootHolomorphicSteps
