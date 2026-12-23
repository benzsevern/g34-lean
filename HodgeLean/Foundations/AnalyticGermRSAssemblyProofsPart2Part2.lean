module

public import HodgeLean.Foundations.AnalyticGermRSAssemblyDefs
public import HodgeLean.Foundations.AnalyticGermLyingOver
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.DerivedSet
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.Module.Submodule.Union
public import HodgeLean.Foundations.AnalyticGermRSAssemblyProofsPart1
public import HodgeLean.Foundations.AnalyticGermRSAssemblyProofsPart2Part1

@[expose] public section

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open scoped NNReal ENNReal MeasureTheory
namespace HodgeLean.Foundations

theorem adim9b_poly_rep (d : ℕ) (T : Polynomial (AnalyticGerm d)) :
    ∃ t : Polynomial ((Fin d → ℂ) → ℂ), ∀ i, AnalyticAt ℂ (t.coeff i) 0 ∧
      Germ.ofFun (t.coeff i) = (T.coeff i).val := by
  classical
  choose a ha hrep using fun i ↦ (T.coeff i).property
  let t : Polynomial ((Fin d → ℂ) → ℂ) :=
    T.sum fun i _ ↦ Polynomial.monomial i (a i)
  refine ⟨t, fun i ↦ ?_⟩
  have hcoeff : t.coeff i = if i ∈ T.support then a i else 0 := by
    simp only [t, Polynomial.sum_def, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
  rw [hcoeff]
  by_cases hi : i ∈ T.support
  · rw [ite_eq_left hi]
    exact ⟨ha i, hrep i⟩
  · have hTi : T.coeff i = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hi
    rw [ite_eq_right hi, hTi]
    exact ⟨analyticAt_const, rfl⟩

theorem adim9b_eval_germ (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm n)
    (hv : v.val = Germ.ofFun (fun z ↦ ℓ z))
    (T : Polynomial (AnalyticGerm d)) (t : Polynomial ((Fin d → ℂ) → ℂ))
    (ht : ∀ i, AnalyticAt ℂ (t.coeff i) 0 ∧ Germ.ofFun (t.coeff i) = (T.coeff i).val) :
    ∃ b : AnalyticGerm n, b.val = Germ.ofFun (fun z ↦
        t.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (π z)) (ℓ z)) ∧
      T.eval₂ θ (Ideal.Quotient.mk P v) = Ideal.Quotient.mk P b := by
  classical
  set N := max T.natDegree t.natDegree + 1 with hN
  let bi : ℕ → AnalyticGerm n := fun i ↦
    ⟨Germ.ofFun (fun z ↦ t.coeff i (π z)), _,
      (ht i).1.comp_of_eq (π.analyticAt 0) (map_zero π), rfl⟩
  refine ⟨∑ i ∈ Finset.range N, bi i * v ^ i, ?_, ?_⟩
  · change (analyticGermSubring n).subtype (∑ i ∈ Finset.range N, bi i * v ^ i) = _
    rw [map_sum]
    simp only [map_mul, map_pow, Subring.subtype_apply, hv]
    change (∑ i ∈ Finset.range N, Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))
      (fun z ↦ t.coeff i (π z)) * (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (fun z ↦ ℓ z)) ^ i) =
        Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) _
    simp only [← map_mul, ← map_pow, ← map_sum]
    congr 1
    funext z
    rw [Polynomial.eval₂_eq_sum_range' _ (by omega : t.natDegree < N)]
    simp [Finset.sum_apply]
  · rw [Polynomial.eval₂_eq_sum_range' _ (by omega : T.natDegree < N), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow,
      hcomp (T.coeff i) (t.coeff i) (ht i).1 (ht i).2 (bi i) rfl]

theorem adim9b_polynomial_representatives_eq (d : ℕ)
    (p q : Polynomial ((Fin d → ℂ) → ℂ))
    (h : p.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      q.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ)))) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      p.map (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) =
        q.map (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) := by
  classical
  have hc (i : ℕ) : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), p.coeff i w = q.coeff i w := by
    apply Germ.coe_eq.mp
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom] using congrArg (fun a ↦ a.coeff i) h
  have hs : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      ∀ i ∈ p.support ∪ q.support, p.coeff i w = q.coeff i w := by
    rw [Finset.eventually_all]
    exact fun i _ ↦ hc i
  filter_upwards [hs] with w hw
  ext i
  simp only [Polynomial.coeff_map, Pi.evalRingHom_apply]
  by_cases hi : i ∈ p.support ∪ q.support
  · exact hw i hi
  · have hp : p.coeff i = 0 := Polynomial.notMem_support_iff.mp
      (fun hip ↦ hi (Finset.mem_union_left _ hip))
    have hq : q.coeff i = 0 := Polynomial.notMem_support_iff.mp
      (fun hiq ↦ hi (Finset.mem_union_right _ hiq))
    rw [hp, hq]

theorem adim9b_poly_coeff_analytic_eventually (d : ℕ) (t : Polynomial ((Fin d → ℂ) → ℂ))
    (ht : ∀ i, AnalyticAt ℂ (t.coeff i) 0) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ i, AnalyticAt ℂ (t.coeff i) w := by
  classical
  have hs : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ i ∈ t.support, AnalyticAt ℂ (t.coeff i) w := by
    rw [Finset.eventually_all]
    exact fun i _ ↦ (ht i).eventually_analyticAt
  filter_upwards [hs] with w hw i
  by_cases hi : i ∈ t.support
  · exact hw i hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    exact analyticAt_const

theorem adim9b_poly_eval_analyticAt (d : ℕ) (t : Polynomial ((Fin d → ℂ) → ℂ))
    (p₀ : (Fin d → ℂ) × ℂ) (h : ∀ i, AnalyticAt ℂ (t.coeff i) p₀.1) :
    AnalyticAt ℂ (fun p : (Fin d → ℂ) × ℂ ↦
      t.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) p.1) p.2) p₀ := by
  simp only [Polynomial.eval₂_eq_sum_range, Pi.evalRingHom_apply]
  have := Finset.analyticAt_sum (f := fun i (p : (Fin d → ℂ) × ℂ) ↦ t.coeff i p.1 * p.2 ^ i)
    (c := p₀) (Finset.range (t.natDegree + 1))
    (fun i _ ↦ ((h i).comp analyticAt_fst).mul (analyticAt_snd.pow i))
  convert this using 1
  funext p
  simp [Finset.sum_apply]

theorem adim9b_poly_deriv (d : ℕ) (t : Polynomial ((Fin d → ℂ) → ℂ)) (w : Fin d → ℂ) (s : ℂ) :
    deriv (fun s : ℂ ↦ t.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) s) s =
      t.derivative.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) s := by
  simp only [← Polynomial.eval_map, Polynomial.deriv, Polynomial.derivative_map]

theorem adim9b_off_discriminant_dimH (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P.IsPrime) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (G : Finset (AnalyticGerm n)) (hG : Ideal.span (G : Set (AnalyticGerm n)) = P)
    (rep : AnalyticGerm n → (Fin n → ℂ) → ℂ) (hrep : ∀ g, Germ.ofFun (rep g) = g.val) :
    ∃ (δ : AnalyticGerm d) (Δ : (Fin d → ℂ) → ℂ), δ ≠ 0 ∧ AnalyticAt ℂ Δ 0 ∧
      Germ.ofFun Δ = δ.val ∧ ∃ W ∈ 𝓝 (0 : Fin n → ℂ),
        dimH {z | z ∈ W ∧ (∀ g ∈ G, rep g z = 0) ∧ Δ (π z) ≠ 0} ≤
          ((2 * d : ℕ) : ℝ≥0∞) := by
  classical
  let ev : (Fin d → ℂ) → ((Fin d → ℂ) → ℂ) →+* ℂ := fun w ↦
    Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w
  let c : Fin n → AnalyticGerm n := fun i ↦
    ⟨Germ.ofFun (fun z : Fin n → ℂ ↦ z i), fun z ↦ z i,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0, rfl⟩
  have hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i) := fun _ ↦ rfl
  obtain ⟨ℓ, v, Q, δ, R, B, Cb, hv, -, -, hδ, hbez, hmin, hcoord⟩ :=
    adim7_primitive_form n d P hP π θ hfinite hinj hcomp c hc
  obtain ⟨q, hq⟩ := adim9b_poly_rep d Q
  obtain ⟨b, hb⟩ := adim9b_poly_rep d B
  obtain ⟨cb, hcb⟩ := adim9b_poly_rep d Cb
  choose r hr using fun i ↦ adim9b_poly_rep d (R i)
  obtain ⟨Δ, hΔ, hΔrep⟩ := δ.property
  refine ⟨δ, Δ, hδ, hΔ, hΔrep, ?_⟩
  -- the primitive relation vanishes on the component
  have hQzero : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (∀ g ∈ G, rep g z = 0) →
      q.eval₂ (ev (π z)) (ℓ z) = 0 := by
    obtain ⟨bq, hbq, hQe⟩ := adim9b_eval_germ n d P π θ hcomp ℓ v hv Q q hq
    have hmem : bq ∈ Ideal.span (G : Set (AnalyticGerm n)) := by
      rw [hG, ← Ideal.Quotient.eq_zero_iff_mem, ← hQe]
      exact (hmin Q).mpr dvd_rfl
    exact adim9b_vanish_of_mem_span n G rep hrep bq hmem _ hbq.symm
  -- the coordinates are reconstructed on the component
  let bΔ : AnalyticGerm n := ⟨Germ.ofFun (fun z ↦ Δ (π z)), _,
    hΔ.comp_of_eq (π.analyticAt 0) (map_zero π), rfl⟩
  have hθδ : θ δ = Ideal.Quotient.mk P bΔ := hcomp δ Δ hΔ hΔrep bΔ rfl
  have hcoordzero : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ i, (∀ g ∈ G, rep g z = 0) →
      Δ (π z) * z i - (r i).eval₂ (ev (π z)) (ℓ z) = 0 := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨br, hbr, hRe⟩ := adim9b_eval_germ n d P π θ hcomp ℓ v hv (R i) (r i) (hr i)
    have hmem : bΔ * c i - br ∈ Ideal.span (G : Set (AnalyticGerm n)) := by
      rw [hG, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← hθδ, hcoord i, hRe,
        sub_self]
    apply adim9b_vanish_of_mem_span n G rep hrep _ hmem
    rw [show (bΔ * c i - br).val = bΔ.val * (c i).val - br.val from rfl, hbr]
    rfl
  -- the Bezout identity holds near the origin
  have hbezout : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ s : ℂ,
      b.eval₂ (ev w) s * q.eval₂ (ev w) s + cb.eval₂ (ev w) s * q.derivative.eval₂ (ev w) s =
        Δ w := by
    have hmap (F : Polynomial ((Fin d → ℂ) → ℂ)) (T : Polynomial (AnalyticGerm d))
        (hFT : ∀ i, AnalyticAt ℂ (F.coeff i) 0 ∧ Germ.ofFun (F.coeff i) = (T.coeff i).val) :
        F.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
          T.map (analyticGermSubring d).subtype := by
      ext i
      simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using
        (hFT i).2
    have heq : (b * q + cb * q.derivative).map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
        (Polynomial.C Δ).map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        ← Polynomial.derivative_map, hmap b B hb, hmap q Q hq, hmap cb Cb hcb,
        Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
        ← Polynomial.map_add, hbez, Polynomial.map_C, Polynomial.map_C]
      congr 1
      exact hΔrep.symm
    filter_upwards [adim9b_polynomial_representatives_eq d _ _ heq] with w hw s
    have := congrArg (fun a : Polynomial ℂ ↦ a.eval s) hw
    simp only [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C] at this
    exact this
  -- an open parameter neighbourhood with analytic data
  have hnear : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      (∀ s : ℂ, b.eval₂ (ev w) s * q.eval₂ (ev w) s +
        cb.eval₂ (ev w) s * q.derivative.eval₂ (ev w) s = Δ w) ∧
      AnalyticAt ℂ Δ w ∧ (∀ i, AnalyticAt ℂ (q.coeff i) w) ∧
      ∀ j i, AnalyticAt ℂ ((r j).coeff i) w := by
    have hrall : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ j i, AnalyticAt ℂ ((r j).coeff i) w := by
      rw [Filter.eventually_all]
      exact fun j ↦ adim9b_poly_coeff_analytic_eventually d (r j) (fun i ↦ (hr j i).1)
    filter_upwards [hbezout, hΔ.eventually_analyticAt,
      adim9b_poly_coeff_analytic_eventually d q (fun i ↦ (hq i).1), hrall] with w h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨V, hVsub, hVopen, hV0⟩ := mem_nhds_iff.mp hnear
  let H : Set ((Fin d → ℂ) × ℂ) :=
    {p | p.1 ∈ V ∧ Δ p.1 ≠ 0 ∧ q.eval₂ (ev p.1) p.2 = 0}
  have hHdim : dimH H ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    apply adim9b_dimH_regular_zero_set d (fun p ↦ q.eval₂ (ev p.1) p.2) H
    rintro ⟨w, s⟩ ⟨hwV, hΔw, hqs⟩
    obtain ⟨hB, -, hqa, -⟩ := hVsub hwV
    refine ⟨hqs, (adim9b_poly_eval_analyticAt d q (w, s) hqa).hasStrictFDerivAt, ?_⟩
    change deriv (fun s : ℂ ↦ q.eval₂ (ev w) s) s ≠ 0
    rw [adim9b_poly_deriv]
    intro h0
    apply hΔw
    rw [← hB s, hqs, h0, mul_zero, mul_zero, add_zero]
  let Gm : (Fin d → ℂ) × ℂ → (Fin n → ℂ) := fun p i ↦ (r i).eval₂ (ev p.1) p.2 / Δ p.1
  have hGm : DifferentiableOn ℂ Gm H := by
    rintro ⟨w, s⟩ ⟨hwV, hΔw, -⟩
    obtain ⟨-, hΔa, -, hra⟩ := hVsub hwV
    apply DifferentiableAt.differentiableWithinAt
    rw [differentiableAt_pi]
    intro i
    show DifferentiableAt ℂ (fun p : (Fin d → ℂ) × ℂ ↦ (r i).eval₂ (ev p.1) p.2 / Δ p.1) (w, s)
    exact ((adim9b_poly_eval_analyticAt d (r i) (w, s) (hra i)).div
      (hΔa.comp_of_eq analyticAt_fst rfl) hΔw).differentiableAt
  have hW : π ⁻¹' V ∈ 𝓝 (0 : Fin n → ℂ) :=
    π.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hVopen.mem_nhds hV0)
  refine ⟨_, inter_mem (hQzero.and hcoordzero) hW, ?_⟩
  calc
    dimH _ ≤ dimH (Gm '' H) := by
      apply dimH_mono
      rintro z ⟨⟨⟨hzq, hzc⟩, hzV⟩, hzG, hzΔ⟩
      refine ⟨(π z, ℓ z), ⟨hzV, hzΔ, hzq hzG⟩, ?_⟩
      funext i
      have := hzc i hzG
      change (r i).eval₂ (ev (π z)) (ℓ z) / Δ (π z) = z i
      rw [div_eq_iff hzΔ]
      linear_combination -this
    _ ≤ dimH H := hGm.dimH_image_le
    _ ≤ _ := hHdim

theorem adim9b_point_germ (n : ℕ) (A : Set (Fin n → ℂ))
    (P : Ideal (AnalyticGerm n)) (hP : P ∈ (adim2_ideal n (adim2_germ n A 0)).minimalPrimes)
    (hdim : ringKrullDim (AnalyticGerm n ⧸ P) < 1) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ A → z = 0 := by
  classical
  let I := adim2_ideal n (adim2_germ n A 0)
  let : IsLocalRing (AnalyticGerm n) := by
    apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
    intro a b hab
    rw [analyticGerm_isUnit_iff] at hab
    simp only [map_add] at hab
    by_cases ha : analyticGermValue n a = 0
    · right
      rw [analyticGerm_isUnit_iff]
      simpa [ha] using hab
    · left
      rwa [analyticGerm_isUnit_iff]
  let : P.IsPrime := hP.isPrime
  have hPm : P.IsMaximal := by
    apply (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr
    let : Ring.KrullDimLE 0 (AnalyticGerm n ⧸ P) := Ring.krullDimLE_iff.mpr <|
      le_of_not_gt (fun hpos ↦
        not_lt_of_ge ((WithBot.one_le_iff_pos _).mpr hpos) hdim)
    exact Ring.KrullDimLE.isField_of_isDomain
  have hPeq : P = IsLocalRing.maximalIdeal (AnalyticGerm n) :=
    IsLocalRing.eq_maximalIdeal hPm
  have hIP : I = P := by
    have hunique : ∀ Q ∈ I.minimalPrimes, Q = P := by
      intro Q hQ
      have hQP : Q ≤ P := hPeq.symm ▸ IsLocalRing.le_maximalIdeal hQ.isPrime.ne_top
      exact hQP.antisymm (hP.2 hQ.1 hQP)
    have hrad : I.radical = I := adim2_radical n _
    rw [← hrad, ← Ideal.sInf_minimalPrimes]
    apply le_antisymm (sInf_le hP)
    exact le_sInf fun Q hQ ↦ (hunique Q hQ).ge
  have hmax : (analyticGermMaximalIdeal n).IsMaximal := by
    apply RingHom.ker_isMaximal_of_surjective
    intro c
    exact ⟨⟨Germ.ofFun (fun _ ↦ c), fun _ ↦ c, analyticAt_const, rfl⟩, rfl⟩
  have hPval : P = analyticGermMaximalIdeal n :=
    hPeq.trans (IsLocalRing.eq_maximalIdeal hmax).symm
  have hcoord : ∀ i : Fin n, ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ A → z i = 0 := by
    intro i
    let c : AnalyticGerm n := ⟨Germ.ofFun (fun z : Fin n → ℂ ↦ z i), fun z ↦ z i,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0, rfl⟩
    have hc : c ∈ I := by
      rw [hIP, hPval]
      exact rfl
    change ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), 0 + z ∈ A → z i = 0 at hc
    simpa using hc
  filter_upwards [Filter.eventually_all.mpr hcoord] with z hz hzA
  funext i
  exact hz i hzA

theorem adim9b_zeroSet_eq (n : ℕ) (rep : AnalyticGerm n → (Fin n → ℂ) → ℂ)
    (hrep : ∀ g, Germ.ofFun (rep g) = g.val) (P : Ideal (AnalyticGerm n)) :
    adim2_zeroSet n P = Germ.ofFun (fun z ↦ ∀ g ∈ adim2_generators n P, rep g z = 0) := by
  classical
  unfold adim2_zeroSet
  induction adim2_generators n P using Finset.induction_on with
  | empty => simp; rfl
  | insert g s hg ih =>
    rw [Finset.inf_insert, ih]
    have hz : adim2_zero n g = Germ.ofFun (fun z ↦ rep g z = 0) := by
      unfold adim2_zero
      rw [← hrep g]
      rfl
    rw [hz]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z ↦ by simp

theorem adim9b_sup_zeroSet_eq (n : ℕ) (rep : AnalyticGerm n → (Fin n → ℂ) → ℂ)
    (hrep : ∀ g, Germ.ofFun (rep g) = g.val) (F : Finset (Ideal (AnalyticGerm n))) :
    F.sup (adim2_zeroSet n) = Germ.ofFun (fun z ↦
      ∃ P ∈ F, ∀ g ∈ adim2_generators n P, rep g z = 0) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp; rfl
  | insert P s hP ih =>
    rw [Finset.sup_insert, ih, adim9b_zeroSet_eq n rep hrep P]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z ↦ by simp

theorem adim9b_span_generators (n : ℕ) (P : Ideal (AnalyticGerm n)) :
    Ideal.span (adim2_generators n P : Set (AnalyticGerm n)) = P :=
  ((isNoetherianRing_iff_ideal_fg _).mp (adim_noetherian n) P).choose_spec

theorem adim9b_mem_ideal_of_vanish (n : ℕ) (A : Set (Fin n → ℂ)) (g : AnalyticGerm n)
    (G : (Fin n → ℂ) → ℂ) (hG : Germ.ofFun G = g.val) (h : ∀ z ∈ A, G z = 0) :
    g ∈ adim2_ideal n (adim2_germ n A 0) := by
  change adim2_germ n A 0 ≤ g.val.map (· = 0)
  rw [← hG]
  apply Germ.coe_le.mpr
  exact Eventually.of_forall fun z hz ↦ h z (by simpa using hz)

theorem adim9b_local_dimH (n e : ℕ) : ∀ (A : Set (Fin (n + 1) → ℂ)),
    (∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ (0 : Fin (n + 1) → ℂ) ∈ U ∧
      ∃ s : Finset ((Fin (n + 1) → ℂ) → ℂ), (∀ f ∈ s, AnalyticOnNhd ℂ f U) ∧
        ∀ z ∈ U, (z ∈ A ↔ ∀ f ∈ s, f z = 0)) →
    (∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A 0)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) ≤ (e : WithBot ℕ∞)) →
    ∃ W ∈ 𝓝 (0 : Fin (n + 1) → ℂ), dimH (A ∩ W) ≤ ((2 * e : ℕ) : ℝ≥0∞) := by
  classical
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro A ⟨U, hU, hU0, s, hs, hAs⟩ hdim
  choose rep hrepa hrep using fun g : AnalyticGerm (n + 1) ↦ g.property
  -- away from the set
  by_cases hA0 : (0 : Fin (n + 1) → ℂ) ∉ A
  · obtain ⟨f, hf, hf0⟩ : ∃ f ∈ s, f 0 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hA0 ((hAs 0 hU0).mpr hcon)
    have hev : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), f z ≠ 0 :=
      ((hs f hf 0 hU0).continuousAt).eventually_ne hf0
    refine ⟨_, inter_mem hev (hU.mem_nhds hU0), ?_⟩
    have hempty : A ∩ ({z | f z ≠ 0} ∩ U) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hzA hfz hzU
      exact hfz ((hAs z hzU).mp hzA f hf)
    rw [hempty, dimH_empty]
    exact bot_le
  push Not at hA0
  -- a zero-dimensional component makes the germ a point
  by_cases hpt : ∃ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A 0)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) < 1
  · obtain ⟨P, hP, hlt⟩ := hpt
    refine ⟨_, adim9b_point_germ (n + 1) A P hP hlt, ?_⟩
    calc
      dimH (A ∩ {z | z ∈ A → z = 0}) ≤ dimH ({0} : Set (Fin (n + 1) → ℂ)) :=
        dimH_mono fun z hz ↦ hz.2 hz.1
      _ = 0 := dimH_singleton _
      _ ≤ _ := bot_le
  push Not at hpt
  -- component comparison
  let m := s.card
  let f : Fin m → (Fin (n + 1) → ℂ) → ℂ := fun j ↦ (s.equivFin.symm j).val
  have hf : ∀ j, AnalyticOnNhd ℂ (f j) U := fun j ↦ hs _ (s.equivFin.symm j).property
  have hAf : ∀ z ∈ U, (z ∈ A ↔ ∀ j, f j z = 0) := by
    intro z hz
    rw [hAs z hz]
    constructor
    · intro h j
      exact h _ (s.equivFin.symm j).property
    · intro h g hg
      have := h (s.equivFin ⟨g, hg⟩)
      simpa [f] using this
  obtain ⟨F, hF, hcover, hcomp⟩ :=
    adim7_component_comparison n A 0 hA0 U hU hU0 m f hf hAf hpt
  rw [adim9b_sup_zeroSet_eq (n + 1) rep hrep F] at hcover
  have hcov : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), z ∈ A →
      ∃ P ∈ F, ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0 := by
    have h := Germ.coe_eq.mp hcover
    filter_upwards [h] with z hz hzA
    have : (0 : Fin (n + 1) → ℂ) + z ∈ A := by simpa using hzA
    exact (show _ = _ from hz) ▸ this
  -- each component has small dimension near the origin
  have hpiece : ∀ P ∈ F, ∃ W ∈ 𝓝 (0 : Fin (n + 1) → ℂ),
      dimH ({z | ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0} ∩ W) ≤
        ((2 * e : ℕ) : ℝ≥0∞) := by
    intro P hPF
    have hPmin : P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A 0)).minimalPrimes := by
      rw [← hF]
      exact hPF
    have hPprime : P.IsPrime := hPmin.isPrime
    obtain ⟨-, d, π, θ, hd1, -, hfin, hinj, hcompat, hdimP⟩ := hcomp P hPF
    have hde : d ≤ e := by
      have h := hdim P hPmin
      rw [hdimP] at h
      exact_mod_cast h
    set Gs := adim2_generators (n + 1) P with hGs
    obtain ⟨δ, Δ, hδ, hΔ, hΔrep, W₁, hW₁, hW₁dim⟩ :=
      adim9b_off_discriminant_dimH (n + 1) d P hPprime π θ hfin hinj hcompat Gs
        (adim9b_span_generators (n + 1) P) rep hrep
    -- an open neighbourhood where the equations are analytic
    have hΔπ : AnalyticAt ℂ (fun z ↦ Δ (π z)) (0 : Fin (n + 1) → ℂ) :=
      hΔ.comp_of_eq (π.analyticAt 0) (map_zero π)
    have hnear : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ),
        AnalyticAt ℂ (fun z ↦ Δ (π z)) z ∧ ∀ g ∈ Gs, AnalyticAt ℂ (rep g) z := by
      refine hΔπ.eventually_analyticAt.and ?_
      rw [Finset.eventually_all]
      exact fun g _ ↦ (hrepa g).eventually_analyticAt
    obtain ⟨U₀, hU₀sub, hU₀, hU₀0⟩ := mem_nhds_iff.mp hnear
    let D : Set (Fin (n + 1) → ℂ) :=
      {z | z ∈ U₀ ∧ (∀ g ∈ Gs, rep g z = 0) ∧ Δ (π z) = 0}
    let bΔ : AnalyticGerm (n + 1) := ⟨Germ.ofFun (fun z ↦ Δ (π z)), _, hΔπ, rfl⟩
    have hθδ : θ δ = Ideal.Quotient.mk P bΔ := hcompat δ Δ hΔ hΔrep bΔ rfl
    have hbΔP : bΔ ∉ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hθδ]
      intro h0
      exact hδ (hinj (h0.trans (map_zero θ).symm))
    have hPD : P ≤ adim2_ideal (n + 1) (adim2_germ (n + 1) D 0) := by
      rw [← adim9b_span_generators (n + 1) P, Ideal.span_le]
      intro g hg
      exact adim9b_mem_ideal_of_vanish (n + 1) D g (rep g) (hrep g)
        (fun z hz ↦ hz.2.1 g hg)
    have hbΔD : bΔ ∈ adim2_ideal (n + 1) (adim2_germ (n + 1) D 0) :=
      adim9b_mem_ideal_of_vanish (n + 1) D bΔ _ rfl (fun z hz ↦ hz.2.2)
    have hDdim : ∀ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) D 0)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
      intro Q hQ
      apply adim9b_le_pred_of_succ_le
      rw [Nat.sub_add_cancel hd1, ← hdimP]
      exact adim9b_krullDim_drop P Q (hPD.trans hQ.1.2) bΔ hbΔP (hQ.1.2 hbΔD)
    have hDloc : ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ (0 : Fin (n + 1) → ℂ) ∈ U ∧
        ∃ s : Finset ((Fin (n + 1) → ℂ) → ℂ), (∀ f ∈ s, AnalyticOnNhd ℂ f U) ∧
          ∀ z ∈ U, (z ∈ D ↔ ∀ f ∈ s, f z = 0) := by
      refine ⟨U₀, hU₀, hU₀0, insert (fun z ↦ Δ (π z)) (Gs.image rep), ?_, ?_⟩
      · intro φ hφ z hz
        rcases Finset.mem_insert.mp hφ with rfl | hφ
        · exact (hU₀sub hz).1
        · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hφ
          exact (hU₀sub hz).2 g hg
      · intro z hz
        simp only [D, Finset.forall_mem_insert, Finset.forall_mem_image, mem_ofPred_eq]
        tauto
    obtain ⟨W₂, hW₂, hW₂dim⟩ := ih (d - 1) (by omega) D hDloc hDdim
    refine ⟨W₁ ∩ W₂ ∩ U₀, inter_mem (inter_mem hW₁ hW₂) (hU₀.mem_nhds hU₀0), ?_⟩
    calc
      dimH ({z | ∀ g ∈ Gs, rep g z = 0} ∩ (W₁ ∩ W₂ ∩ U₀)) ≤
          dimH ({z | z ∈ W₁ ∧ (∀ g ∈ Gs, rep g z = 0) ∧ Δ (π z) ≠ 0} ∪ D ∩ W₂) := by
        apply dimH_mono
        rintro z ⟨hzG, ⟨hz₁, hz₂⟩, hz₀⟩
        by_cases hzΔ : Δ (π z) = 0
        · exact Or.inr ⟨⟨hz₀, hzG, hzΔ⟩, hz₂⟩
        · exact Or.inl ⟨hz₁, hzG, hzΔ⟩
      _ = max (dimH {z | z ∈ W₁ ∧ (∀ g ∈ Gs, rep g z = 0) ∧ Δ (π z) ≠ 0})
          (dimH (D ∩ W₂)) := dimH_union _ _
      _ ≤ ((2 * e : ℕ) : ℝ≥0∞) := by
        apply max_le
        · exact hW₁dim.trans (by exact_mod_cast (by omega : 2 * d ≤ 2 * e))
        · exact hW₂dim.trans (by exact_mod_cast (by omega : 2 * (d - 1) ≤ 2 * e))
  choose! W hW hWdim using hpiece
  refine ⟨(⋂ P ∈ F, W P) ∩ {z | z ∈ A → ∃ P ∈ F, ∀ g ∈ adim2_generators (n + 1) P,
      rep g z = 0}, inter_mem ((Filter.biInter_finset_mem F).mpr hW) hcov, ?_⟩
  calc
    dimH (A ∩ ((⋂ P ∈ F, W P) ∩ {z | z ∈ A → ∃ P ∈ F,
        ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0})) ≤
        dimH (⋃ P ∈ (F : Set (Ideal (AnalyticGerm (n + 1)))),
          {z | ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0} ∩ W P) := by
      apply dimH_mono
      rintro z ⟨hzA, hzW, hzc⟩
      obtain ⟨P, hPF, hzP⟩ := hzc hzA
      exact mem_biUnion (Finset.mem_coe.mpr hPF) ⟨hzP, mem_iInter₂.mp hzW P hPF⟩
    _ = ⨆ P ∈ (F : Set (Ideal (AnalyticGerm (n + 1)))),
        dimH ({z | ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0} ∩ W P) :=
      dimH_bUnion F.countable_toSet _
    _ ≤ _ := iSup₂_le fun P hP ↦ hWdim P hP

/-- Pullback of analytic function germs along an analytic map fixing the origin. -/
def adim9b_germPullback {n d : ℕ} (g : (Fin d → ℂ) → (Fin n → ℂ))
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) : AnalyticGerm n →+* AnalyticGerm d where
  toFun a := ⟨a.val.compTendsto g (hg0 ▸ hg.continuousAt), by
    obtain ⟨f, hf, hfa⟩ := a.property
    refine ⟨f ∘ g, hf.comp_of_eq hg hg0, ?_⟩
    rw [← hfa]
    rfl⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_mul' a b := by
    apply Subtype.ext
    change (a.val * b.val).compTendsto g (hg0 ▸ hg.continuousAt) =
      a.val.compTendsto g (hg0 ▸ hg.continuousAt) * b.val.compTendsto g (hg0 ▸ hg.continuousAt)
    exact Germ.inductionOn a.val fun _ ↦ Germ.inductionOn b.val fun _ ↦ rfl
  map_add' a b := by
    apply Subtype.ext
    change (a.val + b.val).compTendsto g (hg0 ▸ hg.continuousAt) =
      a.val.compTendsto g (hg0 ▸ hg.continuousAt) + b.val.compTendsto g (hg0 ▸ hg.continuousAt)
    exact Germ.inductionOn a.val fun _ ↦ Germ.inductionOn b.val fun _ ↦ rfl

theorem adim9b_germPullback_rep {n d : ℕ} (g : (Fin d → ℂ) → (Fin n → ℂ))
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (a : AnalyticGerm n)
    (f : (Fin n → ℂ) → ℂ) (hf : Germ.ofFun f = a.val) :
    (adim9b_germPullback g hg hg0 a).val = Germ.ofFun (f ∘ g) := by
  change a.val.compTendsto g (hg0 ▸ hg.continuousAt) = _
  rw [← hf]
  rfl

theorem adim9b_germPullback_surjective {n d : ℕ}
    (g : (Fin d → ℂ) → (Fin n → ℂ)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (π : (Fin n → ℂ) → (Fin d → ℂ)) (hπ : AnalyticAt ℂ π 0) (hπ0 : π 0 = 0)
    (hsection : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), π (g w) = w) :
    Function.Surjective (adim9b_germPullback g hg hg0) := by
  intro a
  refine ⟨adim9b_germPullback π hπ hπ0 a, ?_⟩
  obtain ⟨f, hf, hfa⟩ := a.property
  apply Subtype.ext
  rw [adim9b_germPullback_rep g hg hg0 _ (f ∘ π)
    (adim9b_germPullback_rep π hπ hπ0 a f hfa).symm, ← hfa]
  apply Germ.coe_eq.mpr
  filter_upwards [hsection] with w hw
  exact congrArg f hw

theorem adim9b_germPullback_ker {n d : ℕ}
    (g : (Fin d → ℂ) → (Fin n → ℂ)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (π : (Fin n → ℂ) → (Fin d → ℂ)) (hπ : ContinuousAt π 0) (hπ0 : π 0 = 0)
    (V : Set (Fin n → ℂ))
    (himage : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), g w ∈ V)
    (hretract : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ V → g (π z) = z) :
    RingHom.ker (adim9b_germPullback g hg hg0) = adim2_ideal n (adim2_germ n V 0) := by
  ext a
  obtain ⟨f, hf, hfa⟩ := a.property
  have hker : a ∈ RingHom.ker (adim9b_germPullback g hg hg0) ↔
      ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), f (g w) = 0 := by
    rw [RingHom.mem_ker, Subtype.ext_iff, adim9b_germPullback_rep g hg hg0 a f hfa]
    exact Germ.coe_eq
  have hideal : a ∈ adim2_ideal n (adim2_germ n V 0) ↔
      ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ V → f z = 0 := by
    change (adim2_germ n V 0 ≤ a.val.map (· = 0)) ↔ _
    rw [← hfa]
    change (∀ᶠ z in 𝓝 (0 : Fin n → ℂ), 0 + z ∈ V → f z = 0) ↔ _
    simp only [zero_add]
  rw [hker, hideal]
  constructor
  · intro h
    filter_upwards [(show Tendsto π (𝓝 0) (𝓝 0) from hπ0 ▸ hπ).eventually h, hretract] with z hz hr hzV
    simpa only [hr hzV] using hz
  · intro h
    filter_upwards [(show Tendsto g (𝓝 0) (𝓝 0) from hg0 ▸ hg.continuousAt).eventually h, himage] with w hw hV
    exact hw hV

/-- The local coordinate ring of an analytic retract is its parameter germ ring. -/
def adim9b_retractGermEquiv {n d : ℕ}
    (g : (Fin d → ℂ) → (Fin n → ℂ)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (π : (Fin n → ℂ) → (Fin d → ℂ)) (hπ : AnalyticAt ℂ π 0) (hπ0 : π 0 = 0)
    (V : Set (Fin n → ℂ))
    (hsection : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), π (g w) = w)
    (himage : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), g w ∈ V)
    (hretract : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ V → g (π z) = z) :
    (AnalyticGerm n ⧸ adim2_ideal n (adim2_germ n V 0)) ≃+* AnalyticGerm d :=
  (Ideal.quotEquivOfEq (adim9b_germPullback_ker g hg hg0 π hπ.continuousAt hπ0 V
    himage hretract).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (adim9b_germPullback_surjective g hg hg0 π hπ hπ0 hsection))

theorem adim9b_retractGerm_dimension {n d : ℕ}
    (g : (Fin d → ℂ) → (Fin n → ℂ)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (π : (Fin n → ℂ) → (Fin d → ℂ)) (hπ : AnalyticAt ℂ π 0) (hπ0 : π 0 = 0)
    (V : Set (Fin n → ℂ))
    (hsection : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), π (g w) = w)
    (himage : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), g w ∈ V)
    (hretract : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ V → g (π z) = z) :
    ringKrullDim (AnalyticGerm n ⧸ adim2_ideal n (adim2_germ n V 0)) =
      (d : WithBot ℕ∞) := by
  rw [ringKrullDim_eq_of_ringEquiv
    (adim9b_retractGermEquiv g hg hg0 π hπ hπ0 V hsection himage hretract)]
  exact adim6_parameter_dimension d

theorem adim9b_retractGerm_prime {n d : ℕ}
    (g : (Fin d → ℂ) → (Fin n → ℂ)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (π : (Fin n → ℂ) → (Fin d → ℂ)) (hπ : ContinuousAt π 0) (hπ0 : π 0 = 0)
    (V : Set (Fin n → ℂ))
    (himage : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), g w ∈ V)
    (hretract : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ V → g (π z) = z) :
    (adim2_ideal n (adim2_germ n V 0)).IsPrime := by
  letI := spec_analyticGerm_ufd d
  letI : IsDomain (AnalyticGerm d) := {}
  rw [← adim9b_germPullback_ker g hg hg0 π hπ hπ0 V himage hretract]
  exact RingHom.ker_isPrime _

theorem adim9b_parameter_dimension_le_of_dimH {n d e : ℕ}
    (A : Set (Fin n → ℂ)) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (hdim : dimH A ≤ ((2 * e : ℕ) : ℝ≥0∞))
    (hinterior : (interior (π '' A)).Nonempty) : d ≤ e := by
  have h : ((2 * d : ℕ) : ℝ≥0∞) ≤ ((2 * e : ℕ) : ℝ≥0∞) := by
    calc
      ((2 * d : ℕ) : ℝ≥0∞) = dimH (π '' A) := by
        rw [Real.dimH_of_nonempty_interior hinterior, adim9b_finrank_real_pi]
      _ ≤ dimH A := π.lipschitzWith.dimH_image_le A
      _ ≤ _ := hdim
  have hnat : 2 * d ≤ 2 * e := by exact_mod_cast h
  omega

theorem adim9b_germ_ideal_ne_top (n : ℕ) (A : Set (Fin n → ℂ))
    (x : Fin n → ℂ) (hx : x ∈ A) : adim2_ideal n (adim2_germ n A x) ≠ ⊤ := by
  intro htop
  have h : (1 : AnalyticGerm n) ∈ adim2_ideal n (adim2_germ n A x) := by
    rw [htop]
    trivial
  change ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), x + z ∈ A → (1 : ℂ) = 0 at h
  exact one_ne_zero (h.self_of_nhds (by simpa only [add_zero] using hx))

theorem adim9b_componentDimensionParts_cover (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0)) :
    C = ⋃ d ∈ Set.Icc 1 (n + 1), adim9_componentDimensionPart n C d := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨P, hP⟩⟩ := Ideal.nonempty_minimalPrimes (adim9b_germ_ideal_ne_top (n + 1) C x hx)
    obtain ⟨d, hd1, hdn, hdim⟩ :=
      adim9_component_dimension_exists_aux n C hzero hclosed hscale hloc x hx P hP
    exact mem_iUnion₂.mpr ⟨d, ⟨hd1, hdn⟩, hx, P, hP, hdim⟩
  · intro hx
    obtain ⟨d, -, hd⟩ := mem_iUnion₂.mp hx
    exact hd.1

theorem adim9b_germPullback_leftInverse {n d : ℕ}
    (g : (Fin d → ℂ) → (Fin n → ℂ)) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (π : (Fin n → ℂ) → (Fin d → ℂ)) (hπ : AnalyticAt ℂ π 0) (hπ0 : π 0 = 0)
    (h : ∀ z, g (π z) = z) :
    Function.LeftInverse (adim9b_germPullback π hπ hπ0) (adim9b_germPullback g hg hg0) := by
  intro a
  obtain ⟨f, hf, hfa⟩ := a.property
  apply Subtype.ext
  rw [adim9b_germPullback_rep π hπ hπ0 _ (f ∘ g)
    (adim9b_germPullback_rep g hg hg0 a f hfa).symm, ← hfa]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z ↦ congrArg f (h z)

/-- Linear changes of coordinates act contravariantly on analytic germs. -/
def adim9b_germLinearEquiv {n : ℕ} (L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) :
    AnalyticGerm n ≃+* AnalyticGerm n :=
  RingEquiv.ofBijective (adim9b_germPullback L (L.analyticAt 0) (map_zero L))
    ⟨(adim9b_germPullback_leftInverse L (L.analyticAt 0) (map_zero L)
      L.symm (L.symm.analyticAt 0) (map_zero L.symm) L.apply_symm_apply).injective,
      adim9b_germPullback_surjective L (L.analyticAt 0) (map_zero L)
        L.symm (L.symm.analyticAt 0) (map_zero L.symm)
        (Eventually.of_forall L.symm_apply_apply)⟩

theorem adim9b_minimalPrime_comap_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I P : Ideal S) (hP : P ∈ I.minimalPrimes) :
    P.comap e ∈ (I.comap e).minimalPrimes := by
  letI : P.IsPrime := hP.isPrime
  refine ⟨⟨inferInstance, Ideal.comap_mono hP.le⟩, ?_⟩
  intro Q hQ hQP
  letI : Q.IsPrime := hQ.1
  have hIQ : I ≤ Q.map e := by
    apply e.idealComapOrderIso.le_iff_le.mp
    simpa only [RingEquiv.idealComapOrderIso_apply,
      Ideal.comap_map_of_bijective _ e.bijective] using hQ.2
  have hPQ : P ≤ Q.map e :=
    hP.2 ⟨inferInstance, hIQ⟩ (Ideal.map_le_iff_le_comap.mpr hQP)
  simpa only [Ideal.comap_map_of_bijective _ e.bijective] using
    (Ideal.comap_mono (f := e) hPQ)

theorem adim9b_quotient_dimension_comap_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (P : Ideal S) :
    ringKrullDim (R ⧸ P.comap e) = ringKrullDim (S ⧸ P) := by
  symm
  exact ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquiv P (P.comap e) e.symm (Ideal.map_comap_of_equiv e.symm).symm)

theorem adim9b_ideal_linear_change {n : ℕ}
    (L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ))
    (A B : Set (Fin n → ℂ)) (hAB : ∀ z, L z ∈ B ↔ z ∈ A) (x : Fin n → ℂ) :
    adim2_ideal n (adim2_germ n B (L x)) =
      (adim2_ideal n (adim2_germ n A x)).comap (adim9b_germLinearEquiv L) := by
  ext a
  obtain ⟨f, hf, hfa⟩ := a.property
  have hrep : (adim9b_germLinearEquiv L a).val = Germ.ofFun (f ∘ L) :=
    adim9b_germPullback_rep L (L.analyticAt 0) (map_zero L) a f hfa
  change (adim2_germ n B (L x) ≤ a.val.map (· = 0)) ↔
    (adim2_germ n A x ≤ (adim9b_germLinearEquiv L a).val.map (· = 0))
  rw [← hfa, hrep]
  change (∀ᶠ z in 𝓝 (0 : Fin n → ℂ), L x + z ∈ B → f z = 0) ↔
    (∀ᶠ z in 𝓝 (0 : Fin n → ℂ), x + z ∈ A → f (L z) = 0)
  constructor
  · intro h
    have ht : Tendsto L (𝓝 0) (𝓝 0) := by
      have ht := L.continuous.continuousAt (x := (0 : Fin n → ℂ))
      change Tendsto L (𝓝 0) (𝓝 (L 0)) at ht
      rw [map_zero] at ht
      exact ht
    filter_upwards [ht.eventually h] with z hz hzA
    exact hz (by rw [← map_add, hAB]; exact hzA)
  · intro h
    have ht : Tendsto L.symm (𝓝 0) (𝓝 0) := by
      have ht := L.symm.continuous.continuousAt (x := (0 : Fin n → ℂ))
      change Tendsto L.symm (𝓝 0) (𝓝 (L.symm 0)) at ht
      rw [map_zero] at ht
      exact ht
    filter_upwards [ht.eventually h] with z hz hzB
    have hzA : x + L.symm z ∈ A := by
      rw [← hAB, map_add, L.apply_symm_apply]
      exact hzB
    simpa only [L.apply_symm_apply] using hz hzA

theorem adim9b_componentDimensionPart_linear_change (n d : ℕ)
    (L : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ))
    (A B : Set (Fin (n + 1) → ℂ)) (hAB : ∀ z, L z ∈ B ↔ z ∈ A)
    (x : Fin (n + 1) → ℂ) (hx : x ∈ adim9_componentDimensionPart n A d) :
    L x ∈ adim9_componentDimensionPart n B d := by
  obtain ⟨hxA, P, hP, hdim⟩ := hx
  refine ⟨(hAB x).mpr hxA, P.comap (adim9b_germLinearEquiv L), ?_, ?_⟩
  · rw [adim9b_ideal_linear_change L A B hAB x]
    exact adim9b_minimalPrime_comap_equiv (adim9b_germLinearEquiv L) _ P hP
  · rw [adim9b_quotient_dimension_comap_equiv]
    exact hdim

theorem adim9b_componentDimensionPart_scale (n d : ℕ)
    (C : Set (Fin (n + 1) → ℂ))
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (t : ℂ) (ht : t ≠ 0) (x : Fin (n + 1) → ℂ)
    (hx : x ∈ adim9_componentDimensionPart n C d) :
    t • x ∈ adim9_componentDimensionPart n C d := by
  let L := (LinearEquiv.smulOfNeZero ℂ (Fin (n + 1) → ℂ) t ht).toContinuousLinearEquiv
  have hL : ∀ z, L z ∈ C ↔ z ∈ C := by
    intro z
    change t • z ∈ C ↔ z ∈ C
    constructor
    · intro hz
      simpa only [inv_smul_smul₀ ht] using hscale t⁻¹ (inv_ne_zero ht) (t • z) hz
    · exact hscale t ht z
  exact adim9b_componentDimensionPart_linear_change n d L C C hL x hx

/-- A locally analytic set with an open projected piece in every neighbourhood
has at least the parameter dimension in every bounding quotient. -/
theorem adim9b_dimension_lower_of_open_projection (n d e : ℕ)
    (A : Set (Fin (n + 1) → ℂ)) (P : Ideal (AnalyticGerm (n + 1)))
    (hP : P ≤ adim2_ideal (n + 1) (adim2_germ (n + 1) A 0))
    (hdim : ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (e : WithBot ℕ∞))
    (hloc : ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ (0 : Fin (n + 1) → ℂ) ∈ U ∧
      ∃ s : Finset ((Fin (n + 1) → ℂ) → ℂ), (∀ f ∈ s, AnalyticOnNhd ℂ f U) ∧
        ∀ z ∈ U, (z ∈ A ↔ ∀ f ∈ s, f z = 0))
    (π : (Fin (n + 1) → ℂ) →L[ℂ] (Fin d → ℂ))
    (hopen : ∀ W ∈ 𝓝 (0 : Fin (n + 1) → ℂ), (interior (π '' (A ∩ W))).Nonempty) :
    d ≤ e := by
  have hbound : ∀ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A 0)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) ≤ (e : WithBot ℕ∞) := by
    intro Q hQ
    rw [← hdim]
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor (hP.trans hQ.le))
      (Ideal.Quotient.factor_surjective (hP.trans hQ.le))
  obtain ⟨W, hW, hWdim⟩ := adim9b_local_dimH n e A hloc hbound
  exact adim9b_parameter_dimension_le_of_dimH (A ∩ W) π hWdim (hopen W hW)

/-- A finite parameter algebra has dimension bounded by its parameter germ ring. -/
theorem adim9b_dimension_le_of_finite_parameters (n d : ℕ)
    (P : Ideal (AnalyticGerm n))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P)) (hfinite : θ.Finite) :
    ringKrullDim (AnalyticGerm n ⧸ P) ≤ (d : WithBot ℕ∞) := by
  letI : Algebra (AnalyticGerm d) (AnalyticGerm n ⧸ P) := θ.toAlgebra
  letI : Algebra.IsIntegral (AnalyticGerm d) (AnalyticGerm n ⧸ P) :=
    ⟨hfinite.to_isIntegral⟩
  rw [← adim6_parameter_dimension d]
  exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap θ) fun I J hIJ ↦ by
    change Ideal.under (AnalyticGerm d) I.asIdeal < Ideal.under (AnalyticGerm d) J.asIdeal
    exact Ideal.IsIntegral.under_lt_under hIJ


/-- Coefficient and reconstruction facts for the primitive-root model. -/
theorem adim9b_polynomial_roots_of_germ_dvd (d : ℕ)
    (p q : Polynomial ((Fin d → ℂ) → ℂ))
    (h : q.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) ∣
      p.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ)))) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ,
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
        p.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 := by
  obtain ⟨S, hS⟩ := h
  have hsurj : Function.Surjective (Germ.coeRingHom (R := ℂ) (𝓝 (0 : Fin d → ℂ))) :=
    Quot.mk_surjective
  obtain ⟨s, hs⟩ := Polynomial.map_surjective _ hsurj S
  have heq : p.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      (q * s).map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) := by
    rw [Polynomial.map_mul, hs, hS]
  filter_upwards [adim9b_polynomial_representatives_eq d p (q * s) heq] with w hw
  intro t ht
  have := congrArg (fun a : Polynomial ℂ ↦ a.eval t) hw
  simpa only [Polynomial.eval_map, Polynomial.eval₂_mul, ht, zero_mul] using this

theorem adim9b_polynomial_roots_of_relation (d : ℕ)
    {B : Type*} [CommRing B] (θ : AnalyticGerm d →+* B) (v : B)
    (Q T : Polynomial (AnalyticGerm d))
    (hmin : ∀ S : Polynomial (AnalyticGerm d), S.eval₂ θ v = 0 ↔ Q ∣ S)
    (hT : T.eval₂ θ v = 0)
    (q p : Polynomial ((Fin d → ℂ) → ℂ))
    (hq : ∀ i, Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hp : ∀ i, Germ.ofFun (p.coeff i) = (T.coeff i).val) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ,
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
        p.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 := by
  apply adim9b_polynomial_roots_of_germ_dvd d p q
  have hqmap : q.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      Q.map (analyticGermSubring d).subtype := by
    ext i
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using hq i
  have hpmap : p.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      T.map (analyticGermSubring d).subtype := by
    ext i
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using hp i
  rw [hqmap, hpmap]
  obtain ⟨S, hS⟩ := (hmin T).mp hT
  exact ⟨S.map (analyticGermSubring d).subtype, by rw [hS, Polynomial.map_mul]⟩

theorem adim9b_linear_relation {A B : Type*} [CommRing A] [CommRing B]
    (n : ℕ) (θ : A →+* B) (v : B) (δ : A) (c : Fin n → B)
    (R : Fin n → Polynomial A) (hcoord : ∀ i, θ δ * c i = (R i).eval₂ θ v)
    (a : Fin n → A) (S : Polynomial A)
    (hlinear : ∑ i, θ (a i) * c i = S.eval₂ θ v) :
    (∑ i, C (a i) * R i - C δ * S).eval₂ θ v = 0 := by
  rw [Polynomial.eval₂_sub, sub_eq_zero]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  rw [← hlinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hcoord i]
  ring

theorem adim9b_clear_monomial {A : Type*} [CommRing A]
    (n N : ℕ) (a δ : A) (x : Fin n → A) (e : Fin n → ℕ)
    (hN : ∑ i, e i ≤ N) :
    a * δ ^ (N - ∑ i, e i) * ∏ i, (δ * x i) ^ e i =
      δ ^ N * (a * ∏ i, x i ^ e i) := by
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc
    a * δ ^ (N - ∑ i, e i) * (δ ^ (∑ i, e i) * ∏ i, x i ^ e i) =
        a * (δ ^ (N - ∑ i, e i) * δ ^ (∑ i, e i)) * ∏ i, x i ^ e i := by ring
    _ = δ ^ N * (a * ∏ i, x i ^ e i) := by
      rw [← pow_add, Nat.sub_add_cancel hN]
      ring

theorem adim9b_polynomial_equations_at_roots (n d k N : ℕ)
    {B : Type*} [CommRing B] (θ : AnalyticGerm d →+* B) (v : B)
    (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
    (c : Fin n → B) (R : Fin n → Polynomial (AnalyticGerm d))
    (hmin : ∀ T : Polynomial (AnalyticGerm d), T.eval₂ θ v = 0 ↔ Q ∣ T)
    (hcoord : ∀ i, θ δ * c i = (R i).eval₂ θ v)
    (a : Fin k → AnalyticGerm d) (e : Fin k → Fin n → ℕ)
    (hN : ∀ j, ∑ i, e j i ≤ N)
    (hF : ∑ j, θ (a j) * ∏ i, c i ^ e j i = 0)
    (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (a₀ : Fin k → (Fin d → ℂ) → ℂ)
    (hq : ∀ i, Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔ : Germ.ofFun Δ = δ.val)
    (hr : ∀ j i, Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val)
    (ha : ∀ j, Germ.ofFun (a₀ j) = (a j).val) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      ∑ j, a₀ j w * ∏ i,
        ((r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w) ^ e j i = 0 := by
  classical
  let T := ∑ j, C (a j * δ ^ (N - ∑ i, e j i)) * ∏ i, R i ^ e j i
  let p := ∑ j, C (a₀ j * Δ ^ (N - ∑ i, e j i)) * ∏ i, r i ^ e j i
  have hT : T.eval₂ θ v = 0 := by
    simp only [T, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, map_mul, map_pow]
    simp_rw [← hcoord, adim9b_clear_monomial n N _ _ _ _ (hN _)]
    rw [← Finset.mul_sum, hF, mul_zero]
  have hrmap (j : Fin n) : (r j).map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      (R j).map (analyticGermSubring d).subtype := by
    ext i
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using hr j i
  have ha' (j : Fin k) : Germ.coeRingHom (𝓝 (0 : Fin d → ℂ)) (a₀ j) =
      (analyticGermSubring d).subtype (a j) := ha j
  have hΔ' : Germ.coeRingHom (𝓝 (0 : Fin d → ℂ)) Δ =
      (analyticGermSubring d).subtype δ := hΔ
  have hpmap : p.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      T.map (analyticGermSubring d).subtype := by
    simp only [p, T, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_prod, Polynomial.map_pow, map_mul, map_pow, ha', hΔ', hrmap]
  have hp : ∀ i, Germ.ofFun (p.coeff i) = (T.coeff i).val := by
    intro i
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using
      congrArg (fun F ↦ F.coeff i) hpmap
  filter_upwards [adim9b_polynomial_roots_of_relation d θ v Q T hmin hT q p hq hp]
    with w hw
  intro t hΔw ht
  have hz := hw t ht
  simp only [p, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, Pi.evalRingHom_apply,
    Pi.mul_apply, Pi.pow_apply] at hz
  have hcoordw (i : Fin n) : Δ w *
      ((r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w) =
        (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t :=
    mul_div_cancel₀ _ hΔw
  have hclear (j : Fin k) : a₀ j w * Δ w ^ (N - ∑ i, e j i) *
      ∏ i, (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t ^ e j i =
      Δ w ^ N * (a₀ j w * ∏ i,
        ((r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w) ^ e j i) := by
    simpa only [hcoordw] using adim9b_clear_monomial n N (a₀ j w) (Δ w)
      (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w)
      (e j) (hN j)
  simp_rw [hclear] at hz
  rw [← Finset.mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hΔw)

theorem adim9b_linear_reconstruction (n d : ℕ)
    {B : Type*} [CommRing B] (θ : AnalyticGerm d →+* B) (v : B)
    (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
    (c : Fin n → B) (R : Fin n → Polynomial (AnalyticGerm d))
    (hmin : ∀ T : Polynomial (AnalyticGerm d), T.eval₂ θ v = 0 ↔ Q ∣ T)
    (hcoord : ∀ i, θ δ * c i = (R i).eval₂ θ v)
    (a : Fin n → AnalyticGerm d) (S : Polynomial (AnalyticGerm d))
    (hlinear : ∑ i, θ (a i) * c i = S.eval₂ θ v)
    (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (a₀ : Fin n → (Fin d → ℂ) → ℂ) (s : Polynomial ((Fin d → ℂ) → ℂ))
    (hq : ∀ i, Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔ : Germ.ofFun Δ = δ.val)
    (hr : ∀ j i, Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val)
    (ha : ∀ i, Germ.ofFun (a₀ i) = (a i).val)
    (hs : ∀ i, Germ.ofFun (s.coeff i) = (S.coeff i).val) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      ∑ i, a₀ i w *
        ((r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w) =
          s.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t := by
  classical
  let T := ∑ i, C (a i) * R i - C δ * S
  let p := ∑ i, C (a₀ i) * r i - C Δ * s
  have hmap (F : Polynomial ((Fin d → ℂ) → ℂ)) (G : Polynomial (AnalyticGerm d))
      (hFG : ∀ i, Germ.ofFun (F.coeff i) = (G.coeff i).val) :
      F.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
        G.map (analyticGermSubring d).subtype := by
    ext i
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using hFG i
  have hpmap : p.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      T.map (analyticGermSubring d).subtype := by
    simp only [p, T, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Germ.coe_coeRingHom, Subring.subtype_apply, hΔ, ha,
      hmap s S hs, hmap _ _ (hr _)]
  have hp : ∀ i, Germ.ofFun (p.coeff i) = (T.coeff i).val := by
    intro i
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using
      congrArg (fun F ↦ F.coeff i) hpmap
  have hT := adim9b_linear_relation n θ v δ c R hcoord a S hlinear
  filter_upwards [adim9b_polynomial_roots_of_relation d θ v Q T hmin hT q p hq hp]
    with w hw
  intro t hΔw ht
  have heq := hw t ht
  simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Pi.evalRingHom_apply, sub_eq_zero] at heq
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, heq, mul_div_cancel_left₀ _ hΔw]

theorem adim9b_linear_germ_identity (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i))
    (L : (Fin n → ℂ) →L[ℂ] ℂ) (b : AnalyticGerm n)
    (hb : b.val = Germ.ofFun (fun z ↦ L z))
    (a : Fin n → AnalyticGerm d)
    (ha : ∀ i, Germ.ofFun (fun _ : Fin d → ℂ ↦ L (Pi.single i 1)) = (a i).val) :
    ∑ i, θ (a i) * Ideal.Quotient.mk P (c i) = Ideal.Quotient.mk P b := by
  classical
  let a' : Fin n → AnalyticGerm n := fun i ↦
    ⟨Germ.ofFun (fun _ ↦ L (Pi.single i 1)), _, analyticAt_const, rfl⟩
  have hθ (i : Fin n) : θ (a i) = Ideal.Quotient.mk P (a' i) :=
    hcomp (a i) (fun _ ↦ L (Pi.single i 1)) analyticAt_const (ha i) (a' i) rfl
  simp_rw [hθ, ← map_mul, ← map_sum]
  congr 1
  apply Subtype.ext
  change (analyticGermSubring n).subtype (∑ i, a' i * c i) = b.val
  rw [map_sum, hb]
  simp only [map_mul, Subring.subtype_apply, hc]
  change (∑ i, Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (fun _ ↦ L (Pi.single i 1)) *
    Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (fun z ↦ z i)) =
      Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (fun z ↦ L z)
  simp only [← map_mul, ← map_sum]
  congr 1
  funext z
  simp only [Finset.sum_apply, Pi.mul_apply]
  conv_rhs => rw [pi_eq_sum_univ' z]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

theorem adim9b_linear_form_reconstruction (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i))
    (v : AnalyticGerm n) (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
    (R : Fin n → Polynomial (AnalyticGerm d))
    (hmin : ∀ T : Polynomial (AnalyticGerm d),
      T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T)
    (hcoord : ∀ i, θ δ * Ideal.Quotient.mk P (c i) =
      (R i).eval₂ θ (Ideal.Quotient.mk P v))
    (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (hq : ∀ i, Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔ : Germ.ofFun Δ = δ.val)
    (hr : ∀ j i, Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val)
    (L : (Fin n → ℂ) →L[ℂ] ℂ) (b : AnalyticGerm n)
    (hb : b.val = Germ.ofFun (fun z ↦ L z))
    (S : Polynomial (AnalyticGerm d)) (s : Polynomial ((Fin d → ℂ) → ℂ))
    (hS : S.eval₂ θ (Ideal.Quotient.mk P v) = Ideal.Quotient.mk P b)
    (hs : ∀ i, Germ.ofFun (s.coeff i) = (S.coeff i).val) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      L (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w) =
        s.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t := by
  classical
  let a : Fin n → AnalyticGerm d := fun i ↦
    ⟨Germ.ofFun (fun _ ↦ L (Pi.single i 1)), _, analyticAt_const, rfl⟩
  have hlinear : ∑ i, θ (a i) * Ideal.Quotient.mk P (c i) =
      S.eval₂ θ (Ideal.Quotient.mk P v) := by
    rw [hS]
    exact adim9b_linear_germ_identity n d P π θ hcomp c hc L b hb a (fun _ ↦ rfl)
  filter_upwards [adim9b_linear_reconstruction n d θ (Ideal.Quotient.mk P v) Q δ
    (fun i ↦ Ideal.Quotient.mk P (c i)) R hmin hcoord a S hlinear q Δ r
    (fun i _ ↦ L (Pi.single i 1)) s hq hΔ hr (fun _ ↦ rfl) hs] with w hw
  intro t hΔw ht
  rw [← hw t hΔw ht]
  conv_lhs => rw [pi_eq_sum_univ'
    (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w)]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

theorem adim9b_reconstructed_projection_and_primitive (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i))
    (v : AnalyticGerm n) (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
    (R : Fin n → Polynomial (AnalyticGerm d))
    (hmin : ∀ T : Polynomial (AnalyticGerm d),
      T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T)
    (hcoord : ∀ i, θ δ * Ideal.Quotient.mk P (c i) =
      (R i).eval₂ θ (Ideal.Quotient.mk P v))
    (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (hq : ∀ i, Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔ : Germ.ofFun Δ = δ.val)
    (hr : ∀ j i, Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val)
    (ℓ : (Fin n → ℂ) →L[ℂ] ℂ)
    (hv : v.val = Germ.ofFun (fun z ↦ ℓ z)) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      let z : Fin n → ℂ := fun i ↦
        (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w
      π z = w ∧ ℓ z = t := by
  classical
  have hX : ∀ i : ℕ,
      Germ.ofFun ((X : Polynomial ((Fin d → ℂ) → ℂ)).coeff i) =
        ((X : Polynomial (AnalyticGerm d)).coeff i).val := by
    intro i
    simp only [Polynomial.coeff_X]
    split_ifs <;> rfl
  have hℓ := adim9b_linear_form_reconstruction n d P π θ hcomp c hc v Q δ R
    hmin hcoord q Δ r hq hΔ hr ℓ v hv X X (by simp only [Polynomial.eval₂_X]) hX
  have hπ (k : Fin d) : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      (π (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t /
        Δ w)) k = w k := by
    let L := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) k).comp π
    let b : AnalyticGerm n := ⟨Germ.ofFun (fun z ↦ L z), _, L.analyticAt 0, rfl⟩
    let a : AnalyticGerm d := ⟨Germ.ofFun (fun w ↦ w k), _,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) k).analyticAt 0, rfl⟩
    have hS : (C a).eval₂ θ (Ideal.Quotient.mk P v) = Ideal.Quotient.mk P b := by
      rw [Polynomial.eval₂_C]
      exact hcomp a (fun w ↦ w k)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) k).analyticAt 0)
          (by rfl) b rfl
    have hs : ∀ i, Germ.ofFun ((C (fun w : Fin d → ℂ ↦ w k)).coeff i) =
        ((C a).coeff i).val := by
      intro i
      simp only [Polynomial.coeff_C]
      split_ifs <;> rfl
    simpa only [Polynomial.eval₂_C, Pi.evalRingHom_apply, L,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using
      adim9b_linear_form_reconstruction n d P π θ hcomp c hc v Q δ R hmin hcoord
        q Δ r hq hΔ hr L b rfl (C a) (C (fun w ↦ w k)) hS hs
  have hπall : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ k : Fin d, ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      (π (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t /
        Δ w)) k = w k := by
    rw [Filter.eventually_all]
    exact hπ
  filter_upwards [hℓ, hπall] with w hwℓ hwπ
  intro t hΔw ht
  refine ⟨funext (fun k ↦ hwπ k t hΔw ht), ?_⟩
  simpa only [Polynomial.eval₂_X] using hwℓ t hΔw ht

theorem adim9b_monic_representative (d : ℕ) (Q : Polynomial (AnalyticGerm d))
    (hQ : Q.Monic) :
    ∃ q : Polynomial ((Fin d → ℂ) → ℂ), q.Monic ∧
      ∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧ Germ.ofFun (q.coeff i) = (Q.coeff i).val := by
  classical
  let k := Q.natDegree
  choose a ha hrep using fun i : Fin k ↦ (Q.coeff i).property
  let q : Polynomial ((Fin d → ℂ) → ℂ) := X ^ k + ∑ i : Fin k, C (a i) * X ^ (i : ℕ)
  have hmonic : q.Monic :=
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt a)
  have hform : Q = X ^ k + ∑ i : Fin k, C (Q.coeff i) * X ^ (i : ℕ) := by
    simpa only [← Fin.sum_univ_eq_sum_range] using hQ.as_sum
  have hcoeff (i : ℕ) : q.coeff i =
      (if i = k then 1 else 0) + ∑ j : Fin k, if (j : ℕ) = i then a j else 0 := by
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, eq_comm]
  have hmap : q.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      Q.map (analyticGermSubring d).subtype := by
    conv_rhs => rw [hform]
    simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Germ.coe_coeRingHom, Subring.subtype_apply, hrep]
  refine ⟨q, hmonic, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [hcoeff]
    apply AnalyticAt.add
    · split_ifs <;> exact analyticAt_const
    · apply Finset.analyticAt_sum
      intro j _
      split_ifs <;> first | exact ha j | exact analyticAt_const
  · simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using
      congrArg (fun F ↦ F.coeff i) hmap

theorem adim9b_coordinate_relation (d : ℕ) {B : Type*} [CommRing B]
    (θ : AnalyticGerm d →+* B) (v x : B)
    (Q W R : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
    (hmin : ∀ T : Polynomial (AnalyticGerm d), T.eval₂ θ v = 0 ↔ Q ∣ T)
    (hcoord : θ δ * x = R.eval₂ θ v) (hW : W.Monic) (hWx : W.eval₂ θ x = 0)
    (q u r : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (hq : ∀ i, Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hu : ∀ i, Germ.ofFun (u.coeff i) = (W.coeff i).val) (humonic : u.Monic)
    (hr : ∀ i, Germ.ofFun (r.coeff i) = (R.coeff i).val)
    (hΔ : Germ.ofFun Δ = δ.val) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      u.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w)
        (r.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w) = 0 := by
  let T := (W.scaleRoots δ).comp R
  let p := (u.scaleRoots Δ).comp r
  have hT : T.eval₂ θ v = 0 := by
    rw [Polynomial.eval₂_comp, ← hcoord]
    exact Polynomial.scaleRoots_eval₂_eq_zero θ hWx
  have hmap (F : Polynomial ((Fin d → ℂ) → ℂ)) (G : Polynomial (AnalyticGerm d))
      (hFG : ∀ i, Germ.ofFun (F.coeff i) = (G.coeff i).val) :
      F.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
        G.map (analyticGermSubring d).subtype := by
    ext i
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using hFG i
  have hpmap : p.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
      T.map (analyticGermSubring d).subtype := by
    rw [Polynomial.map_comp, Polynomial.map_comp,
      Polynomial.map_scaleRoots u Δ _ (by rw [humonic.leadingCoeff, map_one]; exact one_ne_zero),
      Polynomial.map_scaleRoots W δ _ (by rw [hW.leadingCoeff, map_one]; exact one_ne_zero),
      hmap u W hu, hmap r R hr]
    congr 2
  have hp : ∀ i, Germ.ofFun (p.coeff i) = (T.coeff i).val := by
    intro i
    simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using
      congrArg (fun F ↦ F.coeff i) hpmap
  filter_upwards [adim9b_polynomial_roots_of_relation d θ v Q T hmin hT q p hq hp]
    with w hw
  intro t hΔw ht
  have hz := hw t ht
  rw [Polynomial.eval₂_comp] at hz
  have heq := Polynomial.scaleRoots_eval₂_mul (p := u)
    (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w)
    (r.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w) Δ
  simp only [Pi.evalRingHom_apply, mul_div_cancel₀ _ hΔw] at heq
  rw [hz] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero _ hΔw)

theorem adim9b_coordinate_weierstrass (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P ≠ ⊤) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P)) (hfinite : θ.Finite)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i)) :
    ∀ i, ∃ W : Polynomial (AnalyticGerm d), IsWeierstrassPolynomial W ∧
      W.eval₂ θ (Ideal.Quotient.mk P (c i)) = 0 := by
  have hlocal : ∀ (a : AnalyticGerm d) (b : AnalyticGerm n),
      θ a = Ideal.Quotient.mk P b → analyticGermValue d a = analyticGermValue n b := by
    intro a b hab
    obtain ⟨fa, hfa, hfarep⟩ := a.property
    let b' : AnalyticGerm n := ⟨Germ.ofFun (fun z ↦ fa (π z)), _,
      hfa.comp_of_eq (π.analyticAt 0) (map_zero π), rfl⟩
    have hab' : θ a = Ideal.Quotient.mk P b' := hcomp a fa hfa hfarep b' rfl
    have hdiff : b - b' ∈ P :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem b b').mp (hab.symm.trans hab')
    have hzero : analyticGermValue n (b - b') = 0 := by
      by_contra hne
      exact hP (P.eq_top_of_isUnit_mem hdiff ((analyticGerm_isUnit_iff _).mpr hne))
    have hval : analyticGermValue n b = analyticGermValue n b' := by
      simpa only [map_sub, sub_eq_zero] using hzero
    rw [hval]
    change a.val.value = b'.val.value
    rw [← hfarep]
    change (Germ.ofFun fa).value = (Germ.ofFun (fun z ↦ fa (π z))).value
    simp only [Germ.value_ofFun, map_zero]
  intro i
  apply adim5_distinguished_relation n d P hP θ hfinite hlocal (c i)
  change (c i).val.value = 0
  rw [hc i]
  rfl

theorem adim9b_weierstrass_representative (d : ℕ)
    (Q : Polynomial (AnalyticGerm d)) (q : Polynomial ((Fin d → ℂ) → ℂ))
    (hQ : IsWeierstrassPolynomial Q)
    (hq : ∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧
      Germ.ofFun (q.coeff i) = (Q.coeff i).val) :
    ∃ (k : ℕ) (a : Fin k → (Fin d → ℂ) → ℂ),
      0 < k ∧ (∀ i, AnalyticAt ℂ (a i) 0) ∧ (∀ i, a i 0 = 0) ∧
      ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t,
        q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t =
          AnalyticDivisorAlgebraic4.monicInLast a (w, t) := by
  classical
  let k := Q.natDegree
  let a : Fin k → (Fin d → ℂ) → ℂ := fun i ↦ q.coeff i
  have hk : 0 < k := hQ.2.1
  have ha : ∀ i, AnalyticAt ℂ (a i) 0 := fun i ↦ (hq i).1
  have ha0 : ∀ i, a i 0 = 0 := by
    intro i
    have hi := hQ.2.2 i i.isLt
    change (Q.coeff i).val.value = 0 at hi
    rw [← (hq i).2] at hi
    simpa [a] using hi
  have hlead : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), q.coeff k w = 1 := by
    apply Filter.Germ.coe_eq.mp
    rw [(hq k).2]
    have hcoeff : Q.coeff k = 1 := hQ.1.coeff_natDegree
    rw [hcoeff]
    rfl
  have hkq : k ≤ q.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    intro hz
    have hw := hlead.self_of_nhds
    rw [hz] at hw
    norm_num at hw
  have hhigh : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      ∀ j ∈ Finset.Ioc k q.natDegree, q.coeff j w = 0 := by
    rw [Finset.eventually_all]
    intro j hj
    apply Filter.Germ.coe_eq.mp
    rw [(hq j).2, Polynomial.coeff_eq_zero_of_natDegree_lt (Finset.mem_Ioc.mp hj).1]
    rfl
  refine ⟨k, a, hk, ha, ha0, ?_⟩
  filter_upwards [hlead, hhigh] with w hwlead hwhigh
  intro t
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [Pi.evalRingHom_apply]
  rw [show ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i w * t ^ i =
      t ^ k + ∑ i : Fin k, q.coeff i w * t ^ (i : ℕ) by
    calc
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i w * t ^ i =
          ∑ i ∈ Finset.range (k + 1), q.coeff i w * t ^ i := by
            symm
            apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkq))
            intro j hjbig hjsmall
            rw [hwhigh j]
            · simp
            · simp only [Finset.mem_Ioc]
              simp only [Finset.mem_range, not_lt] at hjsmall
              simp only [Finset.mem_range, Nat.lt_succ_iff] at hjbig
              omega
      _ = (∑ i ∈ Finset.range k, q.coeff i w * t ^ i) +
          q.coeff k w * t ^ k := by rw [Finset.sum_range_succ]
      _ = t ^ k + ∑ i : Fin k, q.coeff i w * t ^ (i : ℕ) := by
          rw [hwlead, one_mul, add_comm, ← Fin.sum_univ_eq_sum_range]]
  rfl

theorem adim9b_reconstructed_coordinates_small (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P ≠ ⊤) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i))
    (v : AnalyticGerm n) (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
    (R : Fin n → Polynomial (AnalyticGerm d))
    (hmin : ∀ T : Polynomial (AnalyticGerm d),
      T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T)
    (hcoord : ∀ i, θ δ * Ideal.Quotient.mk P (c i) =
      (R i).eval₂ θ (Ideal.Quotient.mk P v))
    (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (hq : ∀ i, Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔ : Germ.ofFun Δ = δ.val)
    (hr : ∀ j i, Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      ∀ i, ‖(r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w‖ < ε := by
  classical
  have hsmall (i : Fin n) : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      ‖(r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w‖ < ε := by
    obtain ⟨W, hW, hWx⟩ := adim9b_coordinate_weierstrass n d P hP π θ hfinite hcomp c hc i
    obtain ⟨u, humonic, hu⟩ := adim9b_monic_representative d W hW.1
    obtain ⟨k, a, _, ha, ha0, hform⟩ := adim9b_weierstrass_representative d W u hW hu
    have hbound := AnalyticDivisorAlgebraic4.spec_monicInLast_roots_small
      (fun j ↦ (ha j).continuousAt) ha0 hε
    have hrelation := adim9b_coordinate_relation d θ (Ideal.Quotient.mk P v)
      (Ideal.Quotient.mk P (c i)) Q W (R i) δ hmin (hcoord i) hW.1 hWx
      q u (r i) Δ hq (fun j ↦ (hu j).2) humonic (hr i) hΔ
    filter_upwards [hform, hbound, hrelation] with w hwform hwbound hwrelation
    intro t hΔw ht
    apply hwbound
    rw [← hwform]
    exact hwrelation t hΔw ht
  have hall := Filter.eventually_all.mpr hsmall
  filter_upwards [hall] with w hw
  exact fun t hΔw ht i ↦ hw i t hΔw ht

theorem adim9b_division_with_parameters
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : E × ℂ → ℂ} {k : ℕ} {a : Fin k → E → ℂ}
    (hg : AnalyticAt ℂ g 0) (ha : ∀ j, AnalyticAt ℂ (a j) 0)
    (ha0 : ∀ j, a j 0 = 0) :
    ∃ q : E × ℂ → ℂ, AnalyticAt ℂ q 0 ∧
      ∃ b : Fin k → E → ℂ, (∀ j, AnalyticAt ℂ (b j) 0) ∧
        g =ᶠ[𝓝 0] fun p ↦ q p * (p.2 ^ k + ∑ j, a j p.1 * p.2 ^ (j : ℕ)) +
          ∑ j, b j p.1 * p.2 ^ (j : ℕ) := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let e' := e.prodCongr (ContinuousLinearEquiv.refl ℂ ℂ)
  obtain ⟨q, hq, b, hb, heq⟩ := AnalyticDivisorAlgebraic4.spec_weierstrass_division
    (hg.comp_of_eq (e'.symm.analyticAt 0) (map_zero _))
    (fun j ↦ (ha j).comp_of_eq (e.symm.analyticAt 0) (map_zero _))
    (fun j ↦ by simpa using ha0 j)
  refine ⟨fun p ↦ q (e' p), hq.comp_of_eq (e'.analyticAt 0) (map_zero _),
    fun j x ↦ b j (e x),
    fun j ↦ (hb j).comp_of_eq (e.analyticAt 0) (map_zero _), ?_⟩
  have ht : Tendsto e' (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, map_zero] using e'.continuous.continuousAt (x := 0)
  filter_upwards [ht.eventually heq] with p hp
  simpa [e', AnalyticDivisorAlgebraic4.monicInLast] using hp

def adim9b_split_fibre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (n : ℕ) :
    (E × (Fin (n + 1) → ℂ)) ≃L[ℂ] ((E × (Fin n → ℂ)) × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ ((p.1, Fin.tail p.2), p.2 0)
      invFun := fun p ↦ (p.1.1, Fin.cons p.2 p.1.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

end HodgeLean.Foundations
end
