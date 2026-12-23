module

public import HodgeLean.Foundations.Program.ThetaFrameRankUpperDefs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Uniqueness of torus Fourier coefficients for periodic entire functions

A `ℤ^ι`-periodic entire function `g` on `ι → ℂ` descends along `ℝ^ι → (ℝ/ℤ)^ι` to a continuous
function on the unit torus, whose multivariable Fourier coefficients (Mathlib's `mFourierCoeff`)
are the coefficients `torusFourierCoeff g`. If they all vanish, the function on the torus is zero
(the characters form a Hilbert basis of `L²`), so `g` vanishes on `ℝ^ι`; the identity theorem in
one variable at a time then gives `g = 0`. -/

@[expose] public noncomputable section

namespace HodgeLean.Foundations.Program

namespace ThetaFrameFourierUniqueness

/-- A set of integer vectors stable under `± s` is stable under every integer multiple of `s`.
Source: elementary. -/
theorem stable_zsmul {ι : Type*} (A : Set (ι → ℤ)) (s : ι → ℤ) (hp : ∀ n ∈ A, n + s ∈ A)
    (hm : ∀ n ∈ A, n - s ∈ A) (m : ℤ) : ∀ n ∈ A, n + m • s ∈ A := by
  induction m using Int.induction_on with
  | zero => intro n hn; simpa using hn
  | succ m ih =>
    intro n hn
    have := hp _ (ih n hn)
    rwa [add_smul, one_smul, ← add_assoc]
  | pred m ih =>
    intro n hn
    have := hm _ (ih n hn)
    rw [sub_smul, one_smul, add_sub_assoc']
    exact this

/-- A set stable under `± s j` for all `j` is stable under all their integer combinations.
Source: elementary. -/
theorem stable_sum {ι : Type*} [Fintype ι] (A : Set (ι → ℤ)) (s : ι → ι → ℤ)
    (hp : ∀ j, ∀ n ∈ A, n + s j ∈ A) (hm : ∀ j, ∀ n ∈ A, n - s j ∈ A) (m : ι → ℤ) :
    ∀ n ∈ A, n + ∑ j, m j • s j ∈ A := by
  classical
  intro n hn
  have key : ∀ t : Finset ι, n + ∑ j ∈ t, m j • s j ∈ A := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hn
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, add_comm (m a • s a), ← add_assoc]
      exact stable_zsmul A (s a) (hp a) (hm a) (m a) _ ih
  exact key Finset.univ

/-- Periodicity in each coordinate gives periodicity under all of `ℤ^ι`.
Source: elementary. -/
theorem periodic_int {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → ℂ) → ℂ)
    (hper : ∀ j w, g (w + Pi.single j 1) = g w) (m : ι → ℤ) (w : ι → ℂ) :
    g (w + fun i ↦ (m i : ℂ)) = g w := by
  let A : Set (ι → ℤ) := {v | ∀ w, g (w + fun i ↦ (v i : ℂ)) = g w}
  have hcast : ∀ (v : ι → ℤ) (j : ι) (e : ℤ),
      (fun i ↦ (((v + Pi.single j e : ι → ℤ) i : ℤ) : ℂ)) =
        (fun i ↦ (v i : ℂ)) + Pi.single j (e : ℂ) := by
    intro v j e
    funext i
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
  have hp : ∀ j, ∀ v ∈ A, v + Pi.single j 1 ∈ A := by
    intro j v hv w
    rw [hcast, Int.cast_one, ← add_assoc, hper, hv]
  have hm : ∀ j, ∀ v ∈ A, v - Pi.single j 1 ∈ A := by
    intro j v hv w
    refine (hper j _).symm.trans (Eq.trans ?_ (hv w))
    congr 1
    rw [add_assoc]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Int.cast_sub, Int.cast_one,
        sub_add_cancel]
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij, Int.cast_sub,
        Int.cast_zero, sub_zero, add_zero]
  have h0 : (0 : ι → ℤ) ∈ A := by
    intro w
    congr 1
    funext i
    simp only [Pi.zero_apply, Int.cast_zero, Pi.add_apply, add_zero]
  have hmem := stable_sum A (fun j ↦ Pi.single j 1) hp hm m 0 h0
  have hm_eq : (0 : ι → ℤ) + ∑ j, m j • (Pi.single j 1 : ι → ℤ) = m := by
    funext i
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hji
      rw [Pi.single_eq_of_ne' hji, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hm_eq] at hmem
  exact hmem w

/-- The quotient map `ℝ^ι → (ℝ/ℤ)^ι`.
Source: Mathlib `UnitAddTorus`. -/
def torusMk (ι : Type*) : (ι → ℝ) → UnitAddTorus ι :=
  Pi.map fun _ ↦ (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))

example (ι : Type*) (x : ι → ℝ) : torusMk ι x = fun i ↦ (x i : AddCircle (1 : ℝ)) := rfl

/-- The quotient map onto the torus is a quotient map.
Source: Mathlib `IsOpenQuotientMap.piMap`, `QuotientAddGroup.isOpenQuotientMap_mk`. -/
theorem torusMk_isQuotientMap (ι : Type*) : Topology.IsQuotientMap (torusMk ι) :=
  (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

/-- The quotient map onto the torus as a continuous map.
Source: Mathlib `UnitAddTorus`. -/
def torusMkC (ι : Type*) : C(ι → ℝ, UnitAddTorus ι) :=
  ⟨torusMk ι, (torusMk_isQuotientMap ι).continuous⟩

/-- The continuous quotient map onto the torus is a quotient map.
Source: Mathlib `IsOpenQuotientMap.piMap`. -/
theorem torusMkC_isQuotientMap (ι : Type*) : Topology.IsQuotientMap (torusMkC ι) :=
  torusMk_isQuotientMap ι

/-- The restriction to `ℝ^ι` of a function on `ι → ℂ`, as a continuous map.
Source: elementary. -/
def realRestrict {ι : Type*} (g : (ι → ℂ) → ℂ) (hg : Continuous g) : C(ι → ℝ, ℂ) :=
  ⟨fun x ↦ g (fun i ↦ (x i : ℂ)),
    hg.comp (continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i))⟩

/-- A periodic continuous function is constant on the fibres of the torus quotient.
Source: elementary. -/
theorem realRestrict_factorsThrough {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℂ) → ℂ) (hg : Continuous g) (hper : ∀ j w, g (w + Pi.single j 1) = g w) :
    Function.FactorsThrough (realRestrict g hg) (torusMkC ι) := by
  intro x y hxy
  have hi : ∀ i, ∃ m : ℤ, y i = x i + m := by
    intro i
    have h := congrFun hxy i
    change ((x i : ℝ) : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ)) at h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hm
    linarith
  choose m hm using hi
  change g (fun i ↦ (x i : ℂ)) = g (fun i ↦ (y i : ℂ))
  have hy : (fun i ↦ (y i : ℂ)) = (fun i ↦ (x i : ℂ)) + fun i ↦ (m i : ℂ) := by
    funext i
    rw [hm i, Pi.add_apply]
    push_cast
    ring
  rw [hy, periodic_int g hper m]

/-- The function on the torus induced by a periodic continuous function.
Source: Mathlib `Topology.IsQuotientMap.lift`. -/
def torusLift {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → ℂ) → ℂ) (hg : Continuous g)
    (hper : ∀ j w, g (w + Pi.single j 1) = g w) : C(UnitAddTorus ι, ℂ) :=
  (torusMkC_isQuotientMap ι).lift (realRestrict g hg) (realRestrict_factorsThrough g hg hper)

/-- The induced function on the torus agrees with `g` on `ℝ^ι`.
Source: Mathlib `Topology.IsQuotientMap.lift_comp`. -/
theorem torusLift_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → ℂ) → ℂ)
    (hg : Continuous g) (hper : ∀ j w, g (w + Pi.single j 1) = g w) (x : ι → ℝ) :
    torusLift g hg hper (fun i ↦ (x i : AddCircle (1 : ℝ))) = g (fun i ↦ (x i : ℂ)) :=
  DFunLike.congr_fun ((torusMkC_isQuotientMap ι).lift_comp (realRestrict g hg)
    (realRestrict_factorsThrough g hg hper)) x

/-- The torus characters on `ℝ^ι`.
Source: Mathlib `fourier_coe_apply`. -/
theorem mFourier_neg_apply {ι : Type*} [Fintype ι] (n : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier (-n) (fun i ↦ (x i : AddCircle (1 : ℝ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (x i : ℂ))) := by
  change ∏ i, fourier ((-n) i) ((x i : ℝ) : AddCircle (1 : ℝ)) = _
  simp only [fourier_coe_apply, Pi.neg_apply, Int.cast_neg, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The torus Fourier coefficients of the induced function are the coefficients
`torusFourierCoeff g`.
Source: Mathlib `UnitAddTorus.mFourierCoeff_eq_integral`; `Measure.univ_pi_Ioc_ae_eq_Icc`. -/
theorem mFourierCoeff_torusLift {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → ℂ) → ℂ)
    (hg : Continuous g) (hper : ∀ j w, g (w + Pi.single j 1) = g w) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (torusLift g hg hper) n = torusFourierCoeff g n := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n 0]
  have hset : {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =
      Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, zero_add, Set.mem_pi, Set.mem_univ, true_imp_iff]
  rw [hset]
  unfold torusFourierCoeff
  have hae : (Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1 : Set (ι → ℝ)) =ᵐ[MeasureTheory.volume]
      Set.Icc (0 : ι → ℝ) 1 :=
    MeasureTheory.Measure.univ_pi_Ioc_ae_eq_Icc (f := (0 : ι → ℝ)) (g := 1)
  rw [MeasureTheory.setIntegral_congr_set hae]
  congr 1
  funext x
  rw [mFourier_neg_apply, torusLift_apply, smul_eq_mul, mul_comm]

/-- A continuous function on the torus with vanishing Fourier coefficients is zero.
Source: Mathlib `UnitAddTorus.hasSum_mFourier_series_of_summable` (a continuous function with
summable Fourier coefficients is the uniform sum of its Fourier series). -/
theorem continuous_eq_zero_of_mFourierCoeff {ι : Type*} [Fintype ι] (F : C(UnitAddTorus ι, ℂ))
    (h0 : ∀ n, UnitAddTorus.mFourierCoeff F n = 0) : F = 0 := by
  have hfun : UnitAddTorus.mFourierCoeff F = 0 := funext h0
  have hs := UnitAddTorus.hasSum_mFourier_series_of_summable (f := F)
    (by rw [hfun]; exact summable_zero)
  simp only [hfun, Pi.zero_apply, zero_smul] at hs
  exact hs.unique hasSum_zero

/-- An entire function on `ι → ℂ` vanishing on `ℝ^ι` is zero.
Source: identity theorem in one variable (Mathlib
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`), applied in each coordinate. -/
theorem eq_zero_of_real_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → ℂ) → ℂ)
    (hg : Differentiable ℂ g) (hreal : ∀ x : ι → ℝ, g (fun i ↦ (x i : ℂ)) = 0) : g = 0 := by
  have key : ∀ s : Finset ι, ∀ w : ι → ℂ, (∀ i ∉ s, (w i).im = 0) → g w = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w hw
      have hw' : w = fun i ↦ ((w i).re : ℂ) := by
        funext i
        exact Complex.ext (by simp) (by simp [hw i (Finset.notMem_empty i)])
      rw [hw']
      exact hreal _
    | insert a s ha ih =>
      intro w hw
      let h : ℂ → ℂ := fun z ↦ g (Function.update w a z)
      have hupd : Differentiable ℂ (fun z : ℂ ↦ Function.update w a z) := by
        rw [differentiable_pi]
        intro i
        by_cases hi : i = a
        · subst hi
          simp only [Function.update_self]
          exact differentiable_id
        · simp only [Function.update_of_ne hi]
          exact differentiable_const _
      have hh : Differentiable ℂ h := hg.comp hupd
      have hzero : ∀ r : ℝ, h r = 0 := by
        intro r
        apply ih
        intro i hi
        by_cases hia : i = a
        · subst hia
          simp only [Function.update_self, Complex.ofReal_im]
        · rw [Function.update_of_ne hia]
          exact hw i (by simp [hia, hi])
      have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, h z = 0 := by
        have ht : Filter.Tendsto (fun r : ℝ ↦ (r : ℂ)) (nhdsWithin (0 : ℝ) {0}ᶜ)
            (nhdsWithin (0 : ℂ) {0}ᶜ) := by
          have := (Complex.continuous_ofReal.continuousWithinAt (s := ({0}ᶜ : Set ℝ))
            (x := 0)).tendsto_nhdsWithin (t := ({0}ᶜ : Set ℂ))
            (fun r hr ↦ by simpa using hr)
          simpa using this
        exact ht.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall hzero))
      have han : AnalyticOnNhd ℂ h Set.univ := hh.differentiableOn.analyticOnNhd isOpen_univ
      have heq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ 0) hfreq (Set.mem_univ (w a))
      simpa [h, Function.update_eq_self] using heq
  funext w
  exact key Finset.univ w (fun i hi ↦ absurd (Finset.mem_univ i) hi)

end ThetaFrameFourierUniqueness

/-- **Uniqueness of torus Fourier coefficients** (filled form of `torusFourierCoeff_eq_zero`). A
`ℤ^ι`-periodic entire function on `ι → ℂ` whose Fourier coefficients over the real unit cube all
vanish is zero. Source: Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed. (2004), §I.2
(uniqueness of Fourier coefficients), citation not checked against the text; Mathlib
`UnitAddTorus.mFourierBasis`. -/
theorem torusFourierCoeff_eq_zero_of_periodic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℂ) → ℂ) (hg : Differentiable ℂ g) (hper : ∀ j w, g (w + Pi.single j 1) = g w)
    (h0 : ∀ n, torusFourierCoeff g n = 0) : g = 0 := by
  have hF := ThetaFrameFourierUniqueness.continuous_eq_zero_of_mFourierCoeff
    (ThetaFrameFourierUniqueness.torusLift g hg.continuous hper) (fun n ↦ by
      rw [ThetaFrameFourierUniqueness.mFourierCoeff_torusLift, h0 n])
  refine ThetaFrameFourierUniqueness.eq_zero_of_real_eq_zero g hg fun x ↦ ?_
  rw [← ThetaFrameFourierUniqueness.torusLift_apply g hg.continuous hper x, hF]
  rfl

end HodgeLean.Foundations.Program

#print axioms HodgeLean.Foundations.Program.ThetaFrameFourierUniqueness.eq_zero_of_real_eq_zero
#print axioms HodgeLean.Foundations.Program.torusFourierCoeff_eq_zero_of_periodic
