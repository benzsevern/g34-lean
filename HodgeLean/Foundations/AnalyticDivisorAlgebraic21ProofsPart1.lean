module

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic21Defs
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.AnalyticDivisorAlgebraic21

open Filter Set Topology
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open HodgeLean.Foundations.AnalyticDivisorAlgebraic7
open HodgeLean.Foundations.AnalyticDivisorAlgebraic8
open HodgeLean.Foundations.AnalyticDivisorAlgebraic14
open HodgeLean.Foundations.AnalyticDivisorAlgebraic17

/-- Product coordinates in positive complex dimension.
Source: `ContinuousLinearEquiv.ofFinrankEq`. -/
def gaga21_br_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (h : Module.finrank ℂ E = n + 1) :
    E ≃L[ℂ] (Fin n → ℂ) × ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simpa using h)

/-- Vector coordinates in arbitrary finite complex dimension.
Source: `ContinuousLinearEquiv.ofFinrankEq`. -/
def gaga21_br_coord_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (h : Module.finrank ℂ E = n) :
    E ≃L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simpa using h)

example {n : ℕ} : ((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin n → ℂ) × ℂ :=
  gaga21_br_coord (by simp)
example {n : ℕ} : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
  gaga21_br_coord_fin (by simp)

section Transport
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem gaga21_br_analyticAt (e : E ≃L[ℂ] F) (f : F → ℂ) (p : E) :
    AnalyticAt ℂ (fun x ↦ f (e x)) p ↔ AnalyticAt ℂ f (e p) := by
  constructor
  · intro h
    simpa only [Filter.EventuallyEq, Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
      using (h.comp_of_eq (e.symm.toContinuousLinearMap.analyticAt (e p)) (e.symm_apply_apply p))
  · intro h
    exact h.comp (e.toContinuousLinearMap.analyticAt p)

theorem gaga21_br_eventually (e : E ≃L[ℂ] F) (P : F → Prop) (p : E) :
    (∀ᶠ x in 𝓝 p, P (e x)) ↔ ∀ᶠ y in 𝓝 (e p), P y := by
  constructor
  · intro h
    simpa only [Filter.EventuallyEq, Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
      (show Tendsto e.symm (𝓝 (e p)) (𝓝 p) by simpa using e.symm.continuous.tendsto (e p)).eventually h
  · exact fun h ↦ (e.continuous.tendsto p).eventually h

theorem gaga21_br_irreducible (e : E ≃L[ℂ] F) (f : F → ℂ) (p : E) :
    IsIrreducibleAt (fun x ↦ f (e x)) p ↔ IsIrreducibleAt f (e p) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro g k hg hk he
    exact h.2 (fun x ↦ g (e x)) (fun x ↦ k (e x))
      (hg.comp (e.toContinuousLinearMap.analyticAt _))
      (hk.comp (e.toContinuousLinearMap.analyticAt _))
      ((e.continuous.tendsto p).eventually he)
  · intro h
    refine ⟨h.1, ?_⟩
    intro g k hg hk he
    have he' := (show Tendsto e.symm (𝓝 (e p)) (𝓝 p) by
      simpa using e.symm.continuous.tendsto (e p)).eventually he
    simp only [ContinuousLinearEquiv.apply_symm_apply] at he'
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      h.2 (fun y ↦ g (e.symm y)) (fun y ↦ k (e.symm y))
        ((gaga21_br_analyticAt e.symm g (e p)).2 (by simpa using hg))
        ((gaga21_br_analyticAt e.symm k (e p)).2 (by simpa using hk)) he'

theorem gaga21_br_associated (e : E ≃L[ℂ] F) (f g : F → ℂ) (p : E) :
    AreAssociatedAt (fun x ↦ f (e x)) (fun x ↦ g (e x)) p ↔
      AreAssociatedAt f g (e p) := by
  constructor
  · rintro ⟨u, hu, hn, he⟩
    refine ⟨fun y ↦ u (e.symm y), ((gaga21_br_analyticAt e.symm u (e p)).2 (by simpa using hu)),
      by simpa using hn, ?_⟩
    simpa only [Filter.EventuallyEq, Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
      (show Tendsto e.symm (𝓝 (e p)) (𝓝 p) by simpa using e.symm.continuous.tendsto (e p)).eventually he
  · rintro ⟨u, hu, hn, he⟩
    exact ⟨fun x ↦ u (e x), hu.comp (e.toContinuousLinearMap.analyticAt _), hn,
      (e.continuous.tendsto p).eventually he⟩

theorem gaga21_br_coprime (e : E ≃L[ℂ] F) (f g : F → ℂ) (p : E) :
    IsCoprimeAt (fun x ↦ f (e x)) (fun x ↦ g (e x)) p ↔
      IsCoprimeAt f g (e p) := by
  constructor
  · intro h ⟨q, r, s, hq, hr, hs, hz, hf, hg⟩
    exact h ⟨fun x ↦ q (e x), fun x ↦ r (e x), fun x ↦ s (e x),
      hq.comp (e.toContinuousLinearMap.analyticAt _),
      hr.comp (e.toContinuousLinearMap.analyticAt _),
      hs.comp (e.toContinuousLinearMap.analyticAt _), hz,
      (e.continuous.tendsto p).eventually hf, (e.continuous.tendsto p).eventually hg⟩
  · intro h ⟨q, r, s, hq, hr, hs, hz, hf, hg⟩
    refine h ⟨fun y ↦ q (e.symm y), fun y ↦ r (e.symm y), fun y ↦ s (e.symm y),
      ((gaga21_br_analyticAt e.symm q (e p)).2 (by simpa using hq)),
      ((gaga21_br_analyticAt e.symm r (e p)).2 (by simpa using hr)),
      ((gaga21_br_analyticAt e.symm s (e p)).2 (by simpa using hs)), by simpa using hz, ?_, ?_⟩
    · simpa only [Filter.EventuallyEq, Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
        (show Tendsto e.symm (𝓝 (e p)) (𝓝 p) by simpa using e.symm.continuous.tendsto (e p)).eventually hf
    · simpa only [Filter.EventuallyEq, Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
        (show Tendsto e.symm (𝓝 (e p)) (𝓝 p) by simpa using e.symm.continuous.tendsto (e p)).eventually hg

theorem gaga21_br_fderiv_ne_zero (e : E ≃L[ℂ] F) (f : F → ℂ) (p : E) :
    fderiv ℂ (fun x ↦ f (e x)) p ≠ 0 ↔ fderiv ℂ f (e p) ≠ 0 := by
  rw [show (fun x ↦ f (e x)) = f ∘ e from rfl, e.comp_right_fderiv]
  constructor
  · intro h hz
    exact h (by rw [hz, ContinuousLinearMap.zero_comp])
  · intro h hz
    apply h
    ext y
    have he := congrArg (fun L : E →L[ℂ] ℂ ↦ L (e.symm y)) hz
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, zero_apply] using he

theorem gaga21_br_localDivisorData {ι : Type*} (e : E ≃L[ℂ] F)
    {U : Set F} {V : ι → Set F} {f : ι → F → ℂ}
    (h : IsLocalDivisorData U V f) :
    IsLocalDivisorData (e ⁻¹' U) (fun i ↦ e ⁻¹' V i) (fun i x ↦ f i (e x)) := by
  refine ⟨fun i ↦ (h.1 i).preimage e.continuous, ?_, ?_, ?_, ?_⟩
  · rw [← preimage_iUnion, h.2.1]
  · intro i x hx
    exact (gaga21_br_analyticAt e (f i) x).2 (h.2.2.1 i (e x) hx)
  · intro i x hx hz
    exact h.2.2.2.1 i (e x) hx ((gaga21_br_eventually e (fun y ↦ f i y = 0) x).1 hz)
  · intro i j x hx
    exact (gaga21_br_associated e (f i) (f j) x).2 (h.2.2.2.2 i j (e x) hx)

end Transport

theorem gaga21_br_no_occurrence_dim_zero {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (h : Module.finrank ℂ E = 0)
    {V : ι → Set E} {f : ι → E → ℂ} (a : gaga21_LocalFactorOccurrence V f) : False := by
  let e := gaga21_br_coord_fin h
  have hi := (gaga21_br_irreducible e.symm a.factor (e a.point)).2
    (by simpa [gaga21_LocalFactorOccurrence.factor] using (a.factor_data a.selected).2.1)
  exact AnalyticDivisorAlgebraic18.gaga18_no_irreducible_zero (e a.point)
    (fun y ↦ a.factor (e.symm y)) hi

section GeneralDimension
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]

theorem gaga21_br_decomposition {f : E → ℂ} {p : E}
    (hf : AnalyticAt ℂ f p) (hf0 : f p = 0) (hnz : ¬ ∀ᶠ y in 𝓝 p, f y = 0) :
    ∃ k : ℕ, ∃ u : E → ℂ, ∃ P : Fin k → E → ℂ, ∃ m : Fin k → ℕ,
      AnalyticAt ℂ u p ∧ u p ≠ 0 ∧
      (∀ j, AnalyticAt ℂ (P j) p ∧ IsIrreducibleAt (P j) p ∧ 0 < m j) ∧
      Pairwise (fun j l ↦ IsCoprimeAt (P j) (P l) p) ∧
      f =ᶠ[𝓝 p] fun y ↦ u y * ∏ j, P j y ^ m j := by
  have hdim : Module.finrank ℂ E ≠ 0 := by
    intro h
    let e := gaga21_br_coord_fin h
    apply hnz
    exact Eventually.of_forall fun y ↦ by
      have hy : y = p := e.injective (Subsingleton.elim _ _)
      rw [hy, hf0]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim
  let e := gaga21_br_coord (E := E) hn
  have ha : AnalyticAt ℂ (fun y ↦ f (e.symm y)) (e p) :=
    (gaga21_br_analyticAt e.symm f (e p)).2 (by simpa using hf)
  obtain ⟨k, u, P, m, hu, hu0, hP, hc, he⟩ :=
    spec_exists_irreducible_decomposition_at ha (by simpa using hf0)
      (by intro hz; apply hnz; simpa only [ContinuousLinearEquiv.symm_apply_apply] using
          (e.continuous.tendsto p).eventually hz)
  refine ⟨k, fun x ↦ u (e x), fun j x ↦ P j (e x), m,
    (gaga21_br_analyticAt e u p).2 hu, hu0, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(gaga21_br_analyticAt e (P j) p).2 (hP j).1,
      (gaga21_br_irreducible e (P j) p).2 (hP j).2.1, (hP j).2.2⟩
  · intro j l hjl
    exact (gaga21_br_coprime e (P j) (P l) p).2 (hc hjl)
  · simpa only [Filter.EventuallyEq, ContinuousLinearEquiv.symm_apply_apply] using
      (e.continuous.tendsto p).eventually he

theorem gaga21_br_nullstellensatz (p : E) (g h : E → ℂ)
    (hg : AnalyticAt ℂ g p) (hh : AnalyticAt ℂ h p)
    (hgi : IsIrreducibleAt g p) (hz : ∀ᶠ z in 𝓝 p, g z = 0 → h z = 0) :
    ∃ c : E → ℂ, AnalyticAt ℂ c p ∧ h =ᶠ[𝓝 p] fun z ↦ g z * c z := by
  let e := gaga21_br_coord_fin (E := E) rfl
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa using e.symm.continuous.tendsto (e p)
  obtain ⟨c, hc, he⟩ := AnalyticDivisorAlgebraic18.spec_hypersurface_nullstellensatz
    (Module.finrank ℂ E) (e p) (fun y ↦ g (e.symm y)) (fun y ↦ h (e.symm y))
    ((gaga21_br_analyticAt e.symm g (e p)).2 (by simpa using hg))
    ((gaga21_br_analyticAt e.symm h (e p)).2 (by simpa using hh))
    ((gaga21_br_irreducible e.symm g (e p)).2 (by simpa using hgi)) (ht.eventually hz)
  refine ⟨fun x ↦ c (e x), (gaga21_br_analyticAt e c p).2 hc, ?_⟩
  simpa only [Filter.EventuallyEq, ContinuousLinearEquiv.symm_apply_apply] using
    (e.continuous.tendsto p).eventually he

theorem gaga21_br_eventually_pairwise_coprime (r : ℕ) (p : E)
    (P : Fin r → E → ℂ) (hP : ∀ a, AnalyticAt ℂ (P a) p)
    (hiP : ∀ a, IsIrreducibleAt (P a) p)
    (hcP : Pairwise (fun a b ↦ IsCoprimeAt (P a) (P b) p)) :
    ∃ N, IsOpen N ∧ p ∈ N ∧ ∀ q ∈ N, ∀ a b, a ≠ b →
      ¬ ∃ A s t : E → ℂ, AnalyticAt ℂ A q ∧ IsIrreducibleAt A q ∧
        AnalyticAt ℂ s q ∧ (P a =ᶠ[𝓝 q] fun z ↦ A z * s z) ∧
        AnalyticAt ℂ t q ∧ (P b =ᶠ[𝓝 q] fun z ↦ A z * t z) := by
  let e := gaga21_br_coord_fin (E := E) rfl
  obtain ⟨N, hNo, hpN, hN⟩ := AnalyticDivisorAlgebraic18.spec_eventually_pairwise_coprime
    (Module.finrank ℂ E) r (e p) (fun a y ↦ P a (e.symm y))
    (fun a ↦ (gaga21_br_analyticAt e.symm (P a) (e p)).2 (by simpa using hP a))
    (fun a ↦ (gaga21_br_irreducible e.symm (P a) (e p)).2 (by simpa using hiP a))
    (fun a b hab ↦ (gaga21_br_coprime e.symm (P a) (P b) (e p)).2
      (by simpa using hcP hab))
  refine ⟨e ⁻¹' N, hNo.preimage e.continuous, hpN, ?_⟩
  intro q hq a b hab ⟨A, s, t, hA, hiA, hs, hes, ht, het⟩
  have hT : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
    simpa using e.symm.continuous.tendsto (e q)
  exact hN (e q) hq a b hab ⟨fun y ↦ A (e.symm y), fun y ↦ s (e.symm y),
    fun y ↦ t (e.symm y),
    (gaga21_br_analyticAt e.symm A (e q)).2 (by simpa using hA),
    (gaga21_br_irreducible e.symm A (e q)).2 (by simpa using hiA),
    (gaga21_br_analyticAt e.symm s (e q)).2 (by simpa using hs), hT.eventually hes,
    (gaga21_br_analyticAt e.symm t (e q)).2 (by simpa using ht), hT.eventually het⟩

theorem gaga21_br_regular_locus (p : E) (f : E → ℂ)
    (hf : AnalyticAt ℂ f p) (hf0 : f p = 0) (hi : IsIrreducibleAt f p) :
    ∃ W ∈ 𝓝 p, IsOpen W ∧ p ∈ W ∧
      closure (AnalyticDivisorAlgebraic20.gaga20_regularZero f ∩ W) =
        {x | f x = 0} ∩ closure W ∧
      IsConnected (AnalyticDivisorAlgebraic20.gaga20_regularZero f ∩ W) := by
  let e := gaga21_br_coord_fin (E := E) rfl
  obtain ⟨W, _, hWo, hpW, hcl, hc⟩ := AnalyticDivisorAlgebraic20.gaga20_regular_locus
    (e p) (fun y ↦ f (e.symm y))
    ((gaga21_br_analyticAt e.symm f (e p)).2 (by simpa using hf))
    (by simpa using hf0)
    ((gaga21_br_irreducible e.symm f (e p)).2 (by simpa using hi))
  have hreg : e ⁻¹' AnalyticDivisorAlgebraic20.gaga20_regularZero (fun y ↦ f (e.symm y)) =
      AnalyticDivisorAlgebraic20.gaga20_regularZero f := by
    ext x
    simp only [mem_preimage, AnalyticDivisorAlgebraic20.gaga20_regularZero, mem_ofPred_eq,
      gaga21_br_fderiv_ne_zero, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨e ⁻¹' W, (hWo.preimage e.continuous).mem_nhds hpW,
    hWo.preimage e.continuous, hpW, ?_, ?_⟩
  · have hpre (S : Set (Fin (Module.finrank ℂ E) → ℂ)) :
        e ⁻¹' closure S = closure (e ⁻¹' S) := e.toHomeomorph.preimage_closure S
    have he := congrArg (fun S ↦ e ⁻¹' S) hcl
    simpa only [hpre, preimage_inter, hreg,
      preimage_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply] using he
  · have he := e.toHomeomorph.isConnected_preimage.mpr hc
    change IsConnected (e ⁻¹' (_ ∩ W)) at he
    simpa only [preimage_inter, hreg] using he

theorem gaga21_br_nearby_factor_matching {r : ℕ} {ι : Type*}
    {U : Set (E)} {V : ι → Set (E)}
    {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (i : ι) {p q : E} {N : Set (E)}
    (hNo : IsOpen N) (hNp : N ∈ 𝓝 p) (hNV : N ⊆ V i) (hqN : q ∈ N)
    {v : E → ℂ} {P : Fin r → E → ℂ}
    {b : Fin r → ℕ} (hv : AnalyticOnNhd ℂ v N) (hv0 : v p ≠ 0)
    (hP : ∀ a, AnalyticOnNhd ℂ (P a) N)
    (hirr : ∀ a, IsIrreducibleAt (P a) p) (hb : ∀ a, 0 < b a)
    (hcop : Pairwise (fun a c ↦ IsCoprimeAt (P a) (P c) p))
    (hfacN : ∀ y ∈ N, f i y = v y * ∏ a, P a y ^ b a)
    (a : Fin r) (hzero : P a q = 0)
    {k : ℕ} {u : E → ℂ}
    {Q : Fin k → E → ℂ} {d : Fin k → ℕ}
    (hu : AnalyticAt ℂ u q) (hu0 : u q ≠ 0)
    (hQ : ∀ j, AnalyticAt ℂ (Q j) q ∧ IsIrreducibleAt (Q j) q ∧ 0 < d j)
    (hcQ : Pairwise (fun j l ↦ IsCoprimeAt (Q j) (Q l) q))
    (hfacQ : P a =ᶠ[𝓝 q] fun y ↦ u y * ∏ j, Q j y ^ d j)
    {t : ℕ} {w : E → ℂ}
    {R : Fin t → E → ℂ} {e : Fin t → ℕ}
    (hw : AnalyticAt ℂ w q) (hw0 : w q ≠ 0)
    (hR : ∀ l, AnalyticAt ℂ (R l) q ∧ IsIrreducibleAt (R l) q ∧ 0 < e l)
    (hcR : Pairwise (fun l s ↦ IsCoprimeAt (R l) (R s) q))
    (hfacR : f i =ᶠ[𝓝 q] fun y ↦ w y * ∏ l, R l y ^ e l) :
    ∀ j, ∃ l, AreAssociatedAt (Q j) (R l) q := by
  have hdim : Module.finrank ℂ E ≠ 0 := by
    intro hz
    let c := gaga21_br_coord_fin (E := E) hz
    exact AnalyticDivisorAlgebraic18.gaga18_no_irreducible_zero (c p)
      (fun y ↦ P a (c.symm y))
      ((gaga21_br_irreducible c.symm (P a) (c p)).2 (by simpa using hirr a))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim
  let c := gaga21_br_coord (E := E) hn
  have tp : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    simpa using c.symm.continuous.tendsto (c p)
  have tq : Tendsto c.symm (𝓝 (c q)) (𝓝 q) := by
    simpa using c.symm.continuous.tendsto (c q)
  have an (g : E → ℂ) (x : E) (h : AnalyticAt ℂ g x) :
      AnalyticAt ℂ (fun y ↦ g (c.symm y)) (c x) :=
    (gaga21_br_analyticAt c.symm g (c x)).2 (by simpa using h)
  have ir (g : E → ℂ) (x : E) (h : IsIrreducibleAt g x) :
      IsIrreducibleAt (fun y ↦ g (c.symm y)) (c x) :=
    (gaga21_br_irreducible c.symm g (c x)).2 (by simpa using h)
  have cp (g h : E → ℂ) (x : E) (hc : IsCoprimeAt g h x) :
      IsCoprimeAt (fun y ↦ g (c.symm y)) (fun y ↦ h (c.symm y)) (c x) :=
    (gaga21_br_coprime c.symm g h (c x)).2 (by simpa using hc)
  have hm := spec_nearby_factor_matching (gaga21_br_localDivisorData c.symm hD) i
    (hNo.preimage c.symm.continuous) (tp.eventually hNp)
    (fun y hy ↦ hNV hy) (show c q ∈ c.symm ⁻¹' N by simpa using hqN)
    (fun y hy ↦ (hv (c.symm y) hy).comp (c.symm.toContinuousLinearMap.analyticAt y))
    (show v (c.symm (c p)) ≠ 0 by simpa using hv0)
    (fun a y hy ↦ (hP a (c.symm y) hy).comp (c.symm.toContinuousLinearMap.analyticAt y))
    (fun a ↦ ir (P a) p (hirr a)) hb (fun a b hab ↦ cp (P a) (P b) p (hcop hab))
    (fun y hy ↦ hfacN (c.symm y) hy) a (show P a (c.symm (c q)) = 0 by simpa using hzero)
    (an u q hu) (show u (c.symm (c q)) ≠ 0 by simpa using hu0)
    (fun j ↦ ⟨an (Q j) q (hQ j).1, ir (Q j) q (hQ j).2.1, (hQ j).2.2⟩)
    (fun j l hjl ↦ cp (Q j) (Q l) q (hcQ hjl)) (tq.eventually hfacQ)
    (an w q hw) (show w (c.symm (c q)) ≠ 0 by simpa using hw0)
    (fun l ↦ ⟨an (R l) q (hR l).1, ir (R l) q (hR l).2.1, (hR l).2.2⟩)
    (fun l s hls ↦ cp (R l) (R s) q (hcR hls)) (tq.eventually hfacR)
  intro j
  obtain ⟨l, hl⟩ := hm j
  exact ⟨l, by simpa using (gaga21_br_associated c.symm (Q j) (R l) (c q)).1 hl⟩

theorem gaga21_br_pair_propagation (p : E)
    (F G : E → ℂ)
    (hF : AnalyticAt ℂ F p) (hG : AnalyticAt ℂ G p)
    (hiF : IsIrreducibleAt F p) (hiG : IsIrreducibleAt G p)
    (hc : IsCoprimeAt F G p) :
    ∀ᶠ q in nhds p, IsCoprimeAt F G q ∧
      ∀ (k l : ℕ) (u v : E → ℂ)
        (Q : Fin k → E → ℂ)
        (R : Fin l → E → ℂ)
        (d : Fin k → ℕ) (e : Fin l → ℕ),
        AnalyticAt ℂ u q → u q ≠ 0 → AnalyticAt ℂ v q → v q ≠ 0 →
        (∀ j, AnalyticAt ℂ (Q j) q ∧ IsIrreducibleAt (Q j) q ∧ 0 < d j) →
        (∀ j, AnalyticAt ℂ (R j) q ∧ IsIrreducibleAt (R j) q ∧ 0 < e j) →
        Pairwise (fun j j' ↦ IsCoprimeAt (Q j) (Q j') q) →
        Pairwise (fun j j' ↦ IsCoprimeAt (R j) (R j') q) →
        (F =ᶠ[nhds q] fun z ↦ u z * ∏ j, Q j z ^ d j) →
        (G =ᶠ[nhds q] fun z ↦ v z * ∏ j, R j z ^ e j) →
        ∀ j j', ¬ AreAssociatedAt (Q j) (R j') q := by
  let L := gaga21_br_coord_fin (E := E) rfl
  have hL (x : E) : Tendsto L (nhds x) (nhds (L x)) :=
    L.continuous.continuousAt
  have hLi (x : Fin (Module.finrank ℂ E) → ℂ) :
      Tendsto L.symm (nhds x) (nhds (L.symm x)) := L.symm.continuous.continuousAt
  have hLiL (x : E) : Tendsto L.symm (nhds (L x)) (nhds x) := by
    simpa using hLi (L x)
  have hirr_iff (f : E → ℂ) (x : E) :
      IsIrreducibleAt (fun z ↦ f (L.symm z)) (L x) ↔ IsIrreducibleAt f x := by
    simpa using gaga21_br_irreducible L.symm f (L x)
  have hcop_iff (f g : E → ℂ) (x : E) :
      IsCoprimeAt (fun z ↦ f (L.symm z)) (fun z ↦ g (L.symm z)) (L x) ↔
        IsCoprimeAt f g x := by
    simpa using gaga21_br_coprime L.symm f g (L x)
  have hassoc_iff (f g : E → ℂ) (x : E) :
      AreAssociatedAt (fun z ↦ f (L.symm z)) (fun z ↦ g (L.symm z)) (L x) ↔
        AreAssociatedAt f g x := by
    simpa using gaga21_br_associated L.symm f g (L x)
  let F' : (Fin (Module.finrank ℂ E) → ℂ) → ℂ := fun z ↦ F (L.symm z)
  let G' : (Fin (Module.finrank ℂ E) → ℂ) → ℂ := fun z ↦ G (L.symm z)
  have hnear := AnalyticDivisorAlgebraic18.gaga18_pair_propagation (Module.finrank ℂ E) (L p) F' G'
    (hF.comp_of_eq (L.symm.analyticAt (L p)) (by simp))
    (hG.comp_of_eq (L.symm.analyticAt (L p)) (by simp))
    ((hirr_iff F p).2 hiF) ((hirr_iff G p).2 hiG) ((hcop_iff F G p).2 hc)
  filter_upwards [(hL p).eventually hnear] with q hq
  refine ⟨(hcop_iff F G q).1 hq.1, ?_⟩
  intro k l u v Q R d e hu hu0 hv hv0 hQ hR hcQ hcR hfacF hfacG j j'
  let u' : (Fin (Module.finrank ℂ E) → ℂ) → ℂ := fun z ↦ u (L.symm z)
  let v' : (Fin (Module.finrank ℂ E) → ℂ) → ℂ := fun z ↦ v (L.symm z)
  let Q' (i : Fin k) : (Fin (Module.finrank ℂ E) → ℂ) → ℂ := fun z ↦ Q i (L.symm z)
  let R' (i : Fin l) : (Fin (Module.finrank ℂ E) → ℂ) → ℂ := fun z ↦ R i (L.symm z)
  have hfacF' : F' =ᶠ[nhds (L q)] fun z ↦ u' z * ∏ i, Q' i z ^ d i :=
    (hLiL q).eventually hfacF |>.mono fun z hz ↦ by simpa [F', u', Q'] using hz
  have hfacG' : G' =ᶠ[nhds (L q)] fun z ↦ v' z * ∏ i, R' i z ^ e i :=
    (hLiL q).eventually hfacG |>.mono fun z hz ↦ by simpa [G', v', R'] using hz
  have hnot := hq.2 k l u' v' Q' R' d e
    (hu.comp_of_eq (L.symm.analyticAt (L q)) (by simp)) (by simpa [u'] using hu0)
    (hv.comp_of_eq (L.symm.analyticAt (L q)) (by simp)) (by simpa [v'] using hv0)
    (fun i ↦ ⟨(hQ i).1.comp_of_eq (L.symm.analyticAt (L q)) (by simp),
      (hirr_iff (Q i) q).2 (hQ i).2.1, (hQ i).2.2⟩)
    (fun i ↦ ⟨(hR i).1.comp_of_eq (L.symm.analyticAt (L q)) (by simp),
      (hirr_iff (R i) q).2 (hR i).2.1, (hR i).2.2⟩)
    (fun i j hij ↦ (hcop_iff (Q i) (Q j) q).2 (hcQ hij))
    (fun i j hij ↦ (hcop_iff (R i) (R j) q).2 (hcR hij)) hfacF' hfacG' j j'
  change ¬ AreAssociatedAt (fun z ↦ Q j (L.symm z))
    (fun z ↦ R j' (L.symm z)) (L q) at hnot
  exact (hassoc_iff (Q j) (R j') q).not.mp hnot

theorem gaga21_br_nearby_distinct_group_matching {r : ℕ} {ι : Type*}
    {U : Set (E)} {V : ι → Set (E)}
    {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (i : ι) {p : E}
    {v : E → ℂ} {P : Fin r → E → ℂ}
    {b : Fin r → ℕ} (hvP : AnalyticAt ℂ v p) (hv0P : v p ≠ 0)
    (hPp : ∀ a, AnalyticAt ℂ (P a) p) (hirr : ∀ a, IsIrreducibleAt (P a) p)
    (hb : ∀ a, 0 < b a) (hcop : Pairwise (fun a c ↦ IsCoprimeAt (P a) (P c) p)) :
    ∀ᶠ q in nhds p, ∀ (N : Set (E)), IsOpen N → N ∈ nhds p →
      N ⊆ V i → q ∈ N → AnalyticOnNhd ℂ v N →
      (∀ a, AnalyticOnNhd ℂ (P a) N) →
      (∀ y ∈ N, f i y = v y * ∏ a, P a y ^ b a) →
      ∀ (a c : Fin r), a ≠ c → P a q = 0 → P c q = 0 →
      ∀ (ka kc t : ℕ) (ua uc w : E → ℂ)
        (Qa : Fin ka → E → ℂ)
        (Qc : Fin kc → E → ℂ)
        (R : Fin t → E → ℂ)
        (da : Fin ka → ℕ) (dc : Fin kc → ℕ) (e : Fin t → ℕ),
        AnalyticAt ℂ ua q → ua q ≠ 0 →
        (∀ j, AnalyticAt ℂ (Qa j) q ∧ IsIrreducibleAt (Qa j) q ∧ 0 < da j) →
        Pairwise (fun j l ↦ IsCoprimeAt (Qa j) (Qa l) q) →
        (P a =ᶠ[nhds q] fun y ↦ ua y * ∏ j, Qa j y ^ da j) →
        AnalyticAt ℂ uc q → uc q ≠ 0 →
        (∀ j, AnalyticAt ℂ (Qc j) q ∧ IsIrreducibleAt (Qc j) q ∧ 0 < dc j) →
        Pairwise (fun j l ↦ IsCoprimeAt (Qc j) (Qc l) q) →
        (P c =ᶠ[nhds q] fun y ↦ uc y * ∏ j, Qc j y ^ dc j) →
        AnalyticAt ℂ w q → w q ≠ 0 →
        (∀ l, AnalyticAt ℂ (R l) q ∧ IsIrreducibleAt (R l) q ∧ 0 < e l) →
        Pairwise (fun l s ↦ IsCoprimeAt (R l) (R s) q) →
        (f i =ᶠ[nhds q] fun y ↦ w y * ∏ l, R l y ^ e l) →
        ∀ ja jc, ∃ la lc, AreAssociatedAt (Qa ja) (R la) q ∧
          AreAssociatedAt (Qc jc) (R lc) q ∧ la ≠ lc := by
  have hall : ∀ᶠ q in nhds p, ∀ a c, a ≠ c →
      IsCoprimeAt (P a) (P c) q ∧
        ∀ (ka kc : ℕ) (ua uc : E → ℂ)
          (Qa : Fin ka → E → ℂ)
          (Qc : Fin kc → E → ℂ)
          (da : Fin ka → ℕ) (dc : Fin kc → ℕ),
          AnalyticAt ℂ ua q → ua q ≠ 0 → AnalyticAt ℂ uc q → uc q ≠ 0 →
          (∀ j, AnalyticAt ℂ (Qa j) q ∧ IsIrreducibleAt (Qa j) q ∧ 0 < da j) →
          (∀ j, AnalyticAt ℂ (Qc j) q ∧ IsIrreducibleAt (Qc j) q ∧ 0 < dc j) →
          Pairwise (fun j j' ↦ IsCoprimeAt (Qa j) (Qa j') q) →
          Pairwise (fun j j' ↦ IsCoprimeAt (Qc j) (Qc j') q) →
          (P a =ᶠ[nhds q] fun z ↦ ua z * ∏ j, Qa j z ^ da j) →
          (P c =ᶠ[nhds q] fun z ↦ uc z * ∏ j, Qc j z ^ dc j) →
          ∀ j j', ¬ AreAssociatedAt (Qa j) (Qc j') q := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro c
    by_cases hac : a = c
    · exact Eventually.of_forall fun _ hne ↦ False.elim (hne hac)
    · exact (gaga21_br_pair_propagation p (P a) (P c)
        (hPp a) (hPp c) (hirr a) (hirr c) (hcop hac)).mono fun _ h _ ↦ h
  filter_upwards [hall] with q hq
  intro N hNo hNp hNV hqN hv hP hfac a c hac hza hzc ka kc t ua uc w Qa Qc R da dc e
    hua hua0 hQa hcQa hfa huc huc0 hQc hcQc hfc hw hw0 hR hcR hfR ja jc
  have hdis := (hq a c hac).2 ka kc ua uc Qa Qc da dc hua hua0 huc huc0
    hQa hQc hcQa hcQc hfa hfc
  obtain ⟨la, hla⟩ := gaga21_br_nearby_factor_matching hD i hNo hNp hNV hqN hv hv0P hP hirr hb
    hcop hfac a hza hua hua0 hQa hcQa hfa hw hw0 hR hcR hfR ja
  obtain ⟨lc, hlc⟩ := gaga21_br_nearby_factor_matching hD i hNo hNp hNV hqN hv hv0P hP hirr hb
    hcop hfac c hzc huc huc0 hQc hcQc hfc hw hw0 hR hcR hfR jc
  refine ⟨la, lc, hla, hlc, ?_⟩
  intro heq
  apply hdis ja jc
  exact AnalyticDivisorAlgebraic19.gaga19_associated_of_common_right_aux hla (heq ▸ hlc)

theorem gaga21_br_regularSupport_of_clean {ι : Type} {U : Set E}
    {V : ι → Set E} {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) :
    ∀ᶠ y in 𝓝 a.point, a.factor y = 0 → fderiv ℂ a.factor y ≠ 0 →
      (∀ j, j ≠ a.selected → a.factors j y ≠ 0) →
      y ∈ gaga21_regularSupport V f ∧
        ∀ᶠ z in 𝓝 y, z ∈ localDivisorSupport V f ↔ a.factor z = 0 := by
  classical
  have han : ∀ᶠ y in 𝓝 a.point, ∀ j, AnalyticAt ℂ (a.factors j) y :=
    eventually_all.mpr fun j ↦ (a.factor_data j).1.eventually_analyticAt
  filter_upwards [(hD.1 a.chart).mem_nhds a.mem_chart, han,
    a.unit_analytic.continuousAt.eventually_ne a.unit_ne, a.unit_analytic.eventually_analyticAt,
    a.factorization.eventually_nhds]
    with y hyV hyan hyu hyua hyfac
  intro hy0 hyd hyother
  have hothers : ∀ᶠ z in 𝓝 y, ∀ j, j ≠ a.selected → a.factors j z ≠ 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = a.selected
    · exact Eventually.of_forall fun _ hne ↦ (hne hj).elim
    · exact ((hyan j).continuousAt.eventually_ne (hyother j hj)).mono fun _ hz _ ↦ hz
  have hunit : ∀ᶠ z in 𝓝 y, a.unit z ≠ 0 := hyua.continuousAt.eventually_ne hyu
  have he : ∀ᶠ z in 𝓝 y, z ∈ localDivisorSupport V f ↔ a.factor z = 0 := by
    filter_upwards [(hD.1 a.chart).mem_nhds hyV, hothers, hunit, hyfac]
      with z hzV hzother hzu hzfac
    rw [spec_mem_localDivisorSupport_iff hD a.chart z hzV, hzfac,
      mul_eq_zero, or_iff_right hzu, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨j, _, hj⟩
      have hj0 : a.factors j z = 0 := (pow_eq_zero_iff (Nat.ne_of_gt (a.factor_data j).2.2)).mp hj
      have heq : j = a.selected := by
        by_contra hne
        exact hzother j hne hj0
      simpa only [heq, gaga21_LocalFactorOccurrence.factor] using hj0
    · intro hz
      exact ⟨a.selected, Finset.mem_univ _,
        pow_eq_zero_iff (Nat.ne_of_gt (a.factor_data a.selected).2.2) |>.mpr hz⟩
  refine ⟨⟨he.self_of_nhds.mpr hy0, a.factor, hyan a.selected, hy0, hyd, he⟩, he⟩


/-- Removing countably many points from a nonempty open convex plane domain preserves
path connectedness. -/
theorem gaga21_br_convex_diff_countable {U S : Set ℂ}
    (hU : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty) (hS : S.Countable) :
    IsPathConnected (U \ S) := by
  obtain ⟨a, haU, haS⟩ := (hS.dense_compl ℝ).inter_open_nonempty U hU hne
  refine ⟨a, ⟨haU, haS⟩, ?_⟩
  rintro b ⟨hbU, hbS⟩
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl ⟨haU, haS⟩
  let c : ℂ := (2 : ℝ)⁻¹ • (a + b)
  let x : ℂ := (2 : ℝ)⁻¹ • (b - a)
  have hca : c - x = a := by simp only [c, x]; module
  have hcb : c + x = b := by simp only [c, x]; module
  have hx : x ≠ 0 := by simpa [x] using sub_ne_zero.mpr hab.symm
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  obtain ⟨v, hv⟩ := exists_linearIndependent_pair_of_one_lt_rank hrank hx
  have hbad (z : ℂ) (hz : z ∉ S) (hlin : LinearIndependent ℝ ![z - c, v]) :
      Set.Countable {t : ℝ | (segment ℝ z (c + t • v) ∩ S).Nonempty} := by
    apply countable_ofPred_nonempty_of_disjoint _ (fun _ ↦ inter_subset_right) hS
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.mpr
    rw [inter_assoc, inter_comm S, inter_assoc, inter_self, ← inter_assoc]
    have he : segment ℝ z (c + t • v) ∩ segment ℝ z (c + t' • v) = {z} := by
      simpa only [add_sub_cancel] using
        segment_inter_eq_endpoint_of_linearIndependent_of_ne hlin htt'.symm (c := c)
    rw [he, singleton_inter_eq_empty]
    exact hz
  have hb : Set.Countable {t : ℝ | (segment ℝ b (c + t • v) ∩ S).Nonempty} := by
    apply hbad b hbS
    have he : b - c = x := by rw [← hcb]; abel
    rwa [he]
  have ha : Set.Countable {t : ℝ | (segment ℝ a (c + t • v) ∩ S).Nonempty} := by
    apply hbad a haS
    have he : a - c = -x := by rw [← hca]; abel
    rw [he]
    convert hv.units_smul ![-1, 1] using 1 <;> simp [← List.ofFn_inj]
  have hcU : c ∈ U := by simpa only [midpoint_eq_smul_add, invOf_eq_inv, c] using hc.midpoint_mem haU hbU
  have hopen : IsOpen {t : ℝ | c + t • v ∈ U} :=
    hU.preimage (by fun_prop)
  have hnonempty : {t : ℝ | c + t • v ∈ U}.Nonempty := ⟨0, by simpa using hcU⟩
  obtain ⟨t, htU, ht⟩ := ((ha.union hb).dense_compl ℝ).inter_open_nonempty _ hopen hnonempty
  have hsegA : segment ℝ a (c + t • v) ⊆ U \ S := by
    intro z hz
    refine ⟨hc.segment_subset haU htU hz, ?_⟩
    intro hzS
    exact ht (Or.inl ⟨z, hz, hzS⟩)
  have hsegB : segment ℝ b (c + t • v) ⊆ U \ S := by
    intro z hz
    refine ⟨hc.segment_subset hbU htU hz, ?_⟩
    intro hzS
    exact ht (Or.inr ⟨z, hz, hzS⟩)
  exact (JoinedIn.of_segment_subset hsegA).trans (JoinedIn.of_segment_subset hsegB).symm

/-- The complement of a proper analytic zero set in a convex open domain is path connected. -/
theorem gaga21_br_convex_analytic_complement {U : Set E} {g : E → ℂ}
    (hU : IsOpen U) (hc : Convex ℝ U) (hg : AnalyticOnNhd ℂ g U)
    (hne : {x ∈ U | g x ≠ 0}.Nonempty) :
    IsPathConnected {x ∈ U | g x ≠ 0} := by
  obtain ⟨a, haU, hag⟩ := hne
  refine ⟨a, ⟨haU, hag⟩, ?_⟩
  rintro b ⟨hbU, hbg⟩
  let L : ℂ → E := fun t ↦ a + t • (b - a)
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hLa : ∀ t, AnalyticAt ℂ L t := by intro t; dsimp [L]; fun_prop
  have hL0 : L 0 = a := by simp [L]
  have hL1 : L 1 = b := by simp [L]
  let D := L ⁻¹' U
  have hDo : IsOpen D := hU.preimage hL
  have hDc : Convex ℝ D := by
    exact (hc.translate_preimage_right a).linear_preimage
      ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (b - a) |>.restrictScalars ℝ)
  have h0 : (0 : ℂ) ∈ D := by simpa [D, hL0] using haU
  have h1 : (1 : ℂ) ∈ D := by simpa [D, hL1] using hbU
  have hga : AnalyticOnNhd ℂ (fun t ↦ g (L t)) D := fun t ht ↦ (hg _ ht).comp (hLa t)
  have hdisc : {t | g (L t) ≠ 0} ∈ codiscreteWithin D := by
    rcases hga.eqOn_zero_or_eventually_ne_zero_of_preconnected hDc.isPreconnected with hz | hn
    · exact (hag (by simpa only [hL0, Pi.zero_apply] using hz h0)).elim
    · exact hn
  have hcount : ({t | g (L t) = 0} ∩ D).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    exact isDiscrete_of_codiscreteWithin hdisc
  have hp := gaga21_br_convex_diff_countable hDo hDc ⟨0, h0⟩ hcount
  have hj := hp.joinedIn 0 ⟨h0, fun hz ↦ hag (by simpa only [Set.mem_setOf_eq, hL0] using hz.1)⟩
    1 ⟨h1, fun hz ↦ hbg (by simpa only [Set.mem_setOf_eq, hL1] using hz.1)⟩
  have hm := hj.map hL.continuousOn
  rw [hL0, hL1] at hm
  apply hm.mono
  rintro x ⟨t, ht, rfl⟩
  exact ⟨ht.1, fun hz ↦ ht.2 ⟨hz, ht.1⟩⟩

theorem gaga21_br_regular_graph_chart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {P : E → ℂ}
    (hU : IsOpen U) (hP : AnalyticOnNhd ℂ P U) {x : E}
    (hx : x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U) :
    ∃ (g : LinearMap.ker (fderiv ℂ P x : E →ₗ[ℂ] ℂ) → E)
      (k : E → LinearMap.ker (fderiv ℂ P x : E →ₗ[ℂ] ℂ)) (r : ℝ),
      0 < r ∧ g 0 = x ∧ Continuous k ∧ k x = 0 ∧
      AnalyticOnNhd ℂ g (Metric.ball 0 r) ∧
      MapsTo g (Metric.ball 0 r) (AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U) ∧
      ∀ᶠ y in nhds x, k y ∈ Metric.ball 0 r ∧
        (y ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U → g (k y) = y) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℂ P x v ≠ 0 := by
    by_contra hn
    apply hx.1.2
    ext v
    simpa only [zero_apply] using not_exists_not.mp hn v
  obtain ⟨e, he⟩ := AnalyticDivisorAlgebraic3.spec_exists_prodKerEquiv (fderiv ℂ P x) hv
  obtain ⟨ψ, hψ, hψ0, hgraph⟩ :=
    AnalyticDivisorAlgebraic3.spec_exists_analytic_graph (hP x hx.2) hx.1.1 hv
  let K := LinearMap.ker (fderiv ℂ P x : E →ₗ[ℂ] ℂ)
  let g : K → E := fun t ↦ x + (t : E) + ψ t • v
  let k : E → K := fun y ↦ (e.symm (y - x)).1
  have hg0 : g 0 = x := by simp [g, hψ0]
  have hk : Continuous k := continuous_fst.comp (e.symm.continuous.comp (continuous_id.sub continuous_const))
  have hk0 : k x = 0 := by simp [k]
  have hga : AnalyticAt ℂ g 0 :=
    (analyticAt_const.add (K.subtypeL.analyticAt 0)).add (hψ.smul analyticAt_const)
  have hpair : Tendsto (fun t : K ↦ (t, ψ t)) (nhds 0) (nhds 0) := by
    simpa only [ContinuousAt, id_eq, hψ0, Prod.mk_zero_zero] using continuousAt_id.prodMk hψ.continuousAt
  have hgt : Tendsto g (nhds 0) (nhds x) := by
    simpa only [ContinuousAt, hg0] using hga.continuousAt
  have hreg : ∀ᶠ y in nhds x, fderiv ℂ P y ≠ 0 :=
    (hP x hx.2).fderiv.continuousAt.eventually_ne hx.1.2
  have hgood : ∀ᶠ t in nhds (0 : K),
      AnalyticAt ℂ g t ∧ g t ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U := by
    filter_upwards [hga.eventually_analyticAt, hpair.eventually hgraph,
      hgt.eventually hreg,
      hgt.eventually (hU.mem_nhds hx.2)] with t ha hz hr hu
    exact ⟨ha, ⟨(hz.mpr rfl), hr⟩, hu⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨g, k, r, hr, hg0, hk, hk0, fun t ht ↦ (hball ht).1,
    fun t ht ↦ (hball ht).2, ?_⟩
  have hevent : Tendsto (fun y ↦ e.symm (y - x)) (nhds x) (nhds 0) := by
    have ht : ContinuousAt (fun y ↦ e.symm (y - x)) x :=
      (e.symm.continuous.comp (continuous_id.sub continuous_const)).continuousAt
    simpa only [ContinuousAt, sub_self, map_zero] using ht
  filter_upwards [(hk.tendsto' _ _ hk0).eventually (Metric.ball_mem_nhds 0 hr),
    hevent.eventually hgraph] with y hy hz
  refine ⟨hy, fun hyR ↦ ?_⟩
  have hrep : x + ((e.symm (y - x)).1 : E) + (e.symm (y - x)).2 • v = y := by
    rw [add_assoc, ← he, e.apply_symm_apply, add_sub_cancel]
  have hψy := hz.mp (hrep.symm ▸ hyR.1.1)
  change x + ((e.symm (y - x)).1 : E) + ψ ((e.symm (y - x)).1) • v = y
  rw [hψy, hrep]

/-- A proper analytic zero set has dense complement in an open convex domain. -/
theorem gaga21_br_convex_analytic_complement_dense {U : Set E} {g : E → ℂ}
    (hU : IsOpen U) (hc : Convex ℝ U) (hg : AnalyticOnNhd ℂ g U)
    (hne : {x ∈ U | g x ≠ 0}.Nonempty) :
    U ⊆ closure {x ∈ U | g x ≠ 0} := by
  intro x hx
  rw [mem_closure_iff_frequently]
  by_contra hn
  have hz : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [Filter.not_frequently.mp hn, hU.mem_nhds hx] with y hy hyU
    simpa only [Pi.zero_apply] using not_not.mp (fun h ↦ hy ⟨hyU, h⟩)
  have hall := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc.isPreconnected hx hz
  obtain ⟨y, hyU, hy⟩ := hne
  exact hy (hall hyU)

/-- Local preconnected pieces with dense intersection propagate connectedness of a subset. -/
theorem gaga21_br_connected_dense_of_local {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {S : Set X} (hne : S.Nonempty)
    (hloc : ∀ x : X, ∃ T ∈ 𝓝 x, IsPreconnected (T ∩ S) ∧
      ((T ∩ S).Nonempty → T ⊆ closure (T ∩ S))) : IsConnected S ∧ Dense S := by
  obtain ⟨a, ha⟩ := hne
  let C := connectedComponentIn S a
  have haC : a ∈ C := mem_connectedComponentIn ha
  have hCS : C ⊆ S := connectedComponentIn_subset S a
  have hclosed : IsClosed (closure C) := isClosed_closure
  have hopen : IsOpen (closure C) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨T, hT, hc, hd⟩ := hloc x
    obtain ⟨z, hzC, hzT⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hT).exists
    have hzTS : z ∈ T ∩ S := ⟨hzT, hCS hzC⟩
    have hsub : T ∩ S ⊆ C := by
      have hh := hc.subset_connectedComponentIn hzTS inter_subset_right
      rwa [← connectedComponentIn_eq hzC] at hh
    exact Filter.mem_of_superset hT ((hd ⟨z, hzTS⟩).trans (closure_mono hsub))
  have heq : closure C = univ := (show IsClopen (closure C) from ⟨hclosed, hopen⟩).eq_univ
    ⟨a, subset_closure haC⟩
  have hp : IsPreconnected (closure C ∩ S) :=
    isPreconnected_connectedComponentIn.subset_closure
      (fun x hx ↦ ⟨subset_closure hx, hCS hx⟩) inter_subset_left
  refine ⟨⟨⟨a, ha⟩, by simpa only [heq, univ_inter] using hp⟩, ?_⟩
  intro x
  exact closure_mono hCS (heq.symm ▸ mem_univ x)

/-- Removing an analytic zero set from a connected regular hypersurface preserves
connectedness whenever the complement is nonempty. -/
theorem gaga21_br_regular_complement_connected_dense {U : Set E} {P Q : E → ℂ}
    (hU : IsOpen U) (hP : AnalyticOnNhd ℂ P U) (hQ : AnalyticOnNhd ℂ Q U)
    (hc : IsConnected (AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U))
    (hne : {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U | Q x ≠ 0}.Nonempty) :
    IsConnected {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U | Q x ≠ 0} ∧
      AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U ⊆
        closure {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U | Q x ≠ 0} := by
  let R := AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U
  let S : Set R := {x | Q x ≠ 0}
  haveI : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp hc.2
  have hS : IsConnected S ∧ Dense S := by
    apply gaga21_br_connected_dense_of_local
    · obtain ⟨x, hx, hn⟩ := hne
      exact ⟨⟨x, hx⟩, hn⟩
    intro x
    obtain ⟨g, k, r, hr, hg0, hk, hk0, hga, hgR, hrecover⟩ :=
      gaga21_br_regular_graph_chart hU hP x.property
    let B := Metric.ball (0 : LinearMap.ker (fderiv ℂ P x : E →ₗ[ℂ] ℂ)) r
    let A := {t ∈ B | Q (g t) ≠ 0}
    let T : Set R := ((↑) : R → E) ⁻¹' (g '' B)
    have hT : T ∈ 𝓝 x := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hrecover] with y hy
      exact ⟨k y, hy.1, hy.2 y.property⟩
    have hqa : AnalyticOnNhd ℂ (fun t ↦ Q (g t)) B :=
      fun t ht ↦ (hQ _ (hgR ht).2).comp (hga _ ht)
    have himage : ((↑) : R → E) '' (T ∩ S) = g '' A := by
      ext y
      constructor
      · rintro ⟨z, ⟨⟨t, ht, htz⟩, hz⟩, rfl⟩
        exact ⟨t, ⟨ht, by simpa only [S, Set.mem_setOf_eq, htz] using hz⟩, htz⟩
      · rintro ⟨t, ⟨ht, hqt⟩, rfl⟩
        exact ⟨⟨g t, hgR ht⟩, ⟨⟨t, ht, rfl⟩, hqt⟩, rfl⟩
    refine ⟨T, hT, ?_, ?_⟩
    · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [himage]
      by_cases hA : A.Nonempty
      · exact (gaga21_br_convex_analytic_complement Metric.isOpen_ball
          (convex_ball _ _) hqa hA).isConnected.2.image g
          (hga.continuousOn.mono (fun _ ht ↦ ht.1))
      · rw [Set.not_nonempty_iff_eq_empty.mp hA, image_empty]
        exact isPreconnected_empty
    · intro hTS y hy
      have hA : A.Nonempty := by
        have hn := hTS.image ((↑) : R → E)
        rw [himage] at hn
        exact hn.of_image
      obtain ⟨t, ht, hty⟩ := hy
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, himage]
      change (y : E) ∈ closure (g '' A)
      rw [← hty]
      exact mem_closure_image (hga t ht).continuousAt
        (gaga21_br_convex_analytic_complement_dense Metric.isOpen_ball
          (convex_ball _ _) hqa hA ht)
  have himage : ((↑) : R → E) '' S = {x ∈ R | Q x ≠ 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, hn, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa only [himage] using hS.1.image ((↑) : R → E) continuous_subtype_val.continuousOn
  · intro x hx
    have hd := hS.2 (⟨x, hx⟩ : R)
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, himage] at hd
    exact hd

/-- The connected regular-locus neighborhood may be chosen inside any prescribed open
neighborhood of the anchor; density is stated relative to that neighborhood. -/
theorem gaga21_br_regular_locus_within (p : E) (f : E → ℂ)
    (hf : AnalyticAt ℂ f p) (hi : IsIrreducibleAt f p)
    {O : Set E} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧
      IsConnected (AnalyticDivisorAlgebraic20.gaga20_regularZero f ∩ W) ∧
      {x ∈ W | f x = 0} ⊆
        closure (AnalyticDivisorAlgebraic20.gaga20_regularZero f ∩ W) := by
  classical
  let F : E → ℂ := fun x ↦ if x ∈ O then f x else 1
  have he (x : E) (hx : x ∈ O) : F =ᶠ[𝓝 x] f := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact if_pos hy
  have hFp : F p = 0 := (he p hpO).self_of_nhds.trans hi.1
  have hFi : IsIrreducibleAt F p :=
    ⟨hFp, fun g h hg hh hfac ↦ hi.2 g h hg hh ((he p hpO).symm.trans hfac)⟩
  obtain ⟨W, _, hWo, hpW, hd, hc⟩ :=
    gaga21_br_regular_locus p F (hf.congr (he p hpO).symm) hFp hFi
  have hreg : AnalyticDivisorAlgebraic20.gaga20_regularZero F ∩ W =
      AnalyticDivisorAlgebraic20.gaga20_regularZero f ∩ (W ∩ O) := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hxd⟩, hxW⟩
      have hxO : x ∈ O := by
        by_contra hn
        have hh : F x = 1 := if_neg hn
        exact one_ne_zero (hh.symm.trans hx0)
      exact ⟨⟨(he x hxO).self_of_nhds.symm.trans hx0,
        (he x hxO).fderiv_eq (𝕜 := ℂ) ▸ hxd⟩, hxW, hxO⟩
    · rintro ⟨⟨hx0, hxd⟩, hxW, hxO⟩
      exact ⟨⟨(he x hxO).self_of_nhds.trans hx0,
        ((he x hxO).fderiv_eq (𝕜 := ℂ)).symm ▸ hxd⟩, hxW⟩
  refine ⟨W ∩ O, hWo.inter hO, ⟨hpW, hpO⟩, inter_subset_right, hreg ▸ hc, ?_⟩
  intro x hx
  rw [← hreg, hd]
  exact ⟨(he x hx.1.2).self_of_nhds.trans hx.2, subset_closure hx.1.1⟩

/-- Near an irreducible germ, its regular part off a coprime analytic germ is connected
and dense in its zero set. -/
theorem gaga21_br_regular_locus_off (p : E) (a g : E → ℂ)
    (ha : AnalyticAt ℂ a p) (hi : IsIrreducibleAt a p)
    (hg : AnalyticAt ℂ g p) (hcop : IsCoprimeAt a g p) :
    ∃ W, IsOpen W ∧ p ∈ W ∧
      IsConnected {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a ∩ W | g x ≠ 0} ∧
      {x ∈ W | a x = 0} ⊆
        closure {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a ∩ W | g x ≠ 0} := by
  obtain ⟨O, hO, hOo, hpO⟩ :=
    eventually_nhds_iff.mp (ha.eventually_analyticAt.and hg.eventually_analyticAt)
  obtain ⟨W, hWo, hpW, hWO, hc, hd⟩ := gaga21_br_regular_locus_within p a ha hi hOo hpO
  have hga : AnalyticOnNhd ℂ g W := fun x hx ↦ (hO x (hWO hx)).2
  have hne : {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a ∩ W | g x ≠ 0}.Nonempty := by
    by_contra hn
    have hzero : ∀ x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a ∩ W, g x = 0 := by
      intro x hx
      by_contra hxg
      exact hn ⟨x, hx, hxg⟩
    have he : ∀ᶠ x in 𝓝 p, a x = 0 → g x = 0 := by
      filter_upwards [hWo.mem_nhds hpW] with x hx hxa
      exact tendsto_nhds_unique_of_frequently_eq (hga x hx).continuousAt tendsto_const_nhds
        ((mem_closure_iff_frequently.mp (hd ⟨hx, hxa⟩)).mono fun y hy ↦ hzero y hy)
    obtain ⟨c, hc, hdiv⟩ := gaga21_br_nullstellensatz p a g ha hg hi he
    exact hcop ⟨a, (fun _ ↦ 1), c, ha, analyticAt_const, hc, hi.1,
      Eventually.of_forall (fun x ↦ (mul_one (a x)).symm), hdiv⟩
  obtain ⟨hconn, hdense⟩ := gaga21_br_regular_complement_connected_dense hWo
    (fun x hx ↦ (hO x (hWO hx)).1) hga hc hne
  exact ⟨W, hWo, hpW, hconn, hd.trans (closure_minimal hdense isClosed_closure)⟩

open AnalyticDivisorAlgebraic5 in
theorem gaga21_br_squarefree_of_irreducible {f : E → ℂ} {p : E}
    (hi : IsIrreducibleAt f p) : IsSquareFreeAt f p := by
  intro r s hr hs hr0 hfac
  have he : f =ᶠ[𝓝 p] fun y ↦ r y * (r y * s y) := by
    filter_upwards [hfac] with y hy
    simpa only [pow_two, mul_assoc] using hy
  rcases hi.2 r (fun y ↦ r y * s y) hr (hr.mul hs) he with hn | hn
  · exact hn hr0
  · exact hn (by rw [hr0, zero_mul])

open AnalyticDivisorAlgebraic5 in
theorem gaga21_br_eventually_squarefree {p : E} {f : E → ℂ}
    (hf : AnalyticAt ℂ f p) (hi : IsIrreducibleAt f p) :
    ∀ᶠ q in 𝓝 p, IsSquareFreeAt f q := by
  have hn : Module.finrank ℂ E ≠ 0 := by
    intro hn
    let e := gaga21_br_coord_fin hn
    have hi' := (gaga21_br_irreducible e.symm f (e p)).2 (by simpa using hi)
    exact AnalyticDivisorAlgebraic18.gaga18_no_irreducible_zero (e p)
      (fun y ↦ f (e.symm y)) hi'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let L := gaga21_br_coord hm
  let T : ((Fin m → ℂ) × ℂ) → E := fun y ↦ p + L.symm y
  have hT (y) : AnalyticAt ℂ T y := analyticAt_const.add (L.symm.analyticAt y)
  have hfT : AnalyticAt ℂ (fun y ↦ f (T y)) 0 :=
    hf.comp_of_eq (hT 0) (by simp [T])
  have hsf := gaga21_br_squarefree_of_irreducible hi
  have hsfT : IsSquareFreeAt (fun y ↦ f (T y)) 0 := by
    intro a b ha hb ha0 hab
    let A : E → ℂ := fun z ↦ a (L (z - p))
    let B : E → ℂ := fun z ↦ b (L (z - p))
    have hS : AnalyticAt ℂ (fun z ↦ L (z - p)) p :=
      (L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    apply hsf A B (ha.comp_of_eq hS (by simp)) (hb.comp_of_eq hS (by simp))
      (by simp [A, ha0])
    have ht : Tendsto (fun z ↦ L (z - p)) (𝓝 p) (𝓝 0) := by
      simpa only [ContinuousAt, sub_self, map_zero] using hS.continuousAt
    filter_upwards [ht.eventually hab] with z hz
    simpa [T, A, B] using hz
  have hnear := spec_eventually_isSquareFreeAt hfT hsfT
  have hS : Tendsto (fun q : E ↦ L (q - p)) (𝓝 p) (𝓝 0) := by
    have ha : AnalyticAt ℂ (fun q ↦ L (q - p)) p :=
      (L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    simpa only [ContinuousAt, sub_self, map_zero] using ha.continuousAt
  filter_upwards [hS.eventually hnear] with q hq
  intro A B hA hB hA0 hab
  let a : ((Fin m → ℂ) × ℂ) → ℂ := fun y ↦ A (T y)
  let b : ((Fin m → ℂ) × ℂ) → ℂ := fun y ↦ B (T y)
  have hqT : T (L (q - p)) = q := by simp [T]
  apply hq a b (hA.comp_of_eq (hT _) hqT) (hB.comp_of_eq (hT _) hqT)
    (by change A (T (L (q - p))) = 0; rw [hqT, hA0])
  have ht : Tendsto T (𝓝 (L (q - p))) (𝓝 q) := by
    simpa only [ContinuousAt, hqT] using (hT (L (q - p))).continuousAt
  filter_upwards [ht.eventually hab] with y hy
  simpa [a, b] using hy

open AnalyticDivisorAlgebraic5 in
theorem gaga21_br_squarefree_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) (f : F → ℂ) (p : E) (hs : IsSquareFreeAt f (e p)) :
    IsSquareFreeAt (fun x ↦ f (e x)) p := by
  intro a b ha hb ha0 hab
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using e.symm.continuous.tendsto (e p)
  apply hs (fun y ↦ a (e.symm y)) (fun y ↦ b (e.symm y))
    (ha.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply p))
    (hb.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply p))
    (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using ha0)
  simpa only [Filter.EventuallyEq, ContinuousLinearEquiv.apply_symm_apply] using ht.eventually hab

open AnalyticDivisorAlgebraic5 AnalyticDivisorAlgebraic11 in
theorem gaga21_br_squarefree_germ {n : ℕ} {p : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f p) (hs : IsSquareFreeAt f p) :
    Squarefree (⟨Filter.Germ.ofFun f, f, hf, rfl⟩ : AnalyticGermAt n p) := by
  intro q ⟨r, hr⟩
  by_contra hqu
  obtain ⟨g, hg, hgq⟩ := q.2
  obtain ⟨h, hh, hhr⟩ := r.2
  have hg0 : g p = 0 := by
    by_contra hn
    apply hqu
    let v : AnalyticGermAt n p :=
      ⟨Filter.Germ.ofFun (fun z ↦ (g z)⁻¹), fun z ↦ (g z)⁻¹, hg.inv hn, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨v, Subtype.ext ?_⟩
    change q.1 * v.1 = 1
    rw [← hgq]
    exact Filter.Germ.coe_eq.mpr ((hg.continuousAt.eventually_ne hn).mono
      fun z hz ↦ mul_inv_cancel₀ hz)
  apply hs g h hg hh hg0
  apply Filter.Germ.coe_eq.mp
  have he := congrArg Subtype.val hr
  change Filter.Germ.ofFun f = q.1 * q.1 * r.1 at he
  rw [← hgq, ← hhr] at he
  simp only [pow_two]
  convert he using 1 <;> rfl

open AnalyticDivisorAlgebraic5 in
theorem gaga21_br_reduced_associated (p : E) (f g : E → ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hsf : IsSquareFreeAt f p) (hsg : IsSquareFreeAt g p)
    (hz : ∀ᶠ z in 𝓝 p, f z = 0 ↔ g z = 0) : AreAssociatedAt f g p := by
  let e := gaga21_br_coord_fin (E := E) rfl
  have hf' : AnalyticAt ℂ (fun y ↦ f (e.symm y)) (e p) :=
    hf.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply p)
  have hg' : AnalyticAt ℂ (fun y ↦ g (e.symm y)) (e p) :=
    hg.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply p)
  have hsf' := gaga21_br_squarefree_comp e.symm f (e p) (by simpa only
    [ContinuousLinearEquiv.symm_apply_apply] using hsf)
  have hsg' := gaga21_br_squarefree_comp e.symm g (e p) (by simpa only
    [ContinuousLinearEquiv.symm_apply_apply] using hsg)
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using e.symm.continuous.tendsto (e p)
  have hh := AnalyticDivisorAlgebraic18.spec_reduced_zero_germs_associated
    (Module.finrank ℂ E) (e p) _ _ hf' hg'
    (gaga21_br_squarefree_germ hf' hsf') (gaga21_br_squarefree_germ hg' hsg')
    (ht.eventually hz)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    (gaga21_br_associated e.symm f g (e p)).mp hh

theorem gaga21_br_irreducible_of_regular {f : E → ℂ} {p : E}
    (hf : AnalyticAt ℂ f p) (hf0 : f p = 0) (hd : fderiv ℂ f p ≠ 0) :
    IsIrreducibleAt f p := by
  refine ⟨hf0, ?_⟩
  intro g h hg hh hfac
  by_contra hn
  push Not at hn
  have he := hfac.fderiv_eq (𝕜 := ℂ)
  have he0 : fderiv ℂ (fun x ↦ g x * h x) p = 0 := by
    change fderiv ℂ (g * h) p = 0
    rw [fderiv_mul hg.differentiableAt hh.differentiableAt, hn.1, hn.2]
    ext z
    simp
  exact hd (he.trans he0)

open AnalyticDivisorAlgebraic5 in
theorem gaga21_br_reduced_of_regular_containment {a h : E → ℂ} {p : E}
    (ha : AnalyticAt ℂ a p) (ha0 : a p = 0) (hs : IsSquareFreeAt a p)
    (hh : AnalyticAt ℂ h p) (hh0 : h p = 0) (hhd : fderiv ℂ h p ≠ 0)
    (hz : ∀ᶠ z in 𝓝 p, a z = 0 → h z = 0) : AreAssociatedAt a h p := by
  classical
  have hnz : ¬ ∀ᶠ z in 𝓝 p, a z = 0 := by
    intro he
    exact hs (fun _ ↦ 0) (fun _ ↦ 1) analyticAt_const analyticAt_const rfl
      (by simpa only [Filter.EventuallyEq, zero_pow (by decide : 2 ≠ 0), zero_mul] using he)
  obtain ⟨k, u, P, m, hu, hu0, hP, _, hfac⟩ := gaga21_br_decomposition ha ha0 hnz
  have hp : ∏ j, P j p ^ m j = 0 :=
    (mul_eq_zero.mp (hfac.self_of_nhds.symm.trans ha0)).resolve_left hu0
  obtain ⟨j, _, _⟩ := Finset.prod_eq_zero_iff.mp hp
  have hPa : ∀ᶠ z in 𝓝 p, P j z = 0 → a z = 0 := by
    filter_upwards [hfac] with z hz hPz
    rw [hz]
    have hpz : ∏ i, P i z ^ m i = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [hPz, zero_pow (Nat.ne_of_gt (hP j).2.2)])
    rw [hpz, mul_zero]
  have hPh : ∀ᶠ z in 𝓝 p, P j z = 0 → h z = 0 := by
    filter_upwards [hPa, hz] with z hza hzh
    exact fun hx ↦ hzh (hza hx)
  obtain ⟨c, hc, hdiv⟩ := gaga21_br_nullstellensatz p (P j) h (hP j).1 hh (hP j).2.1 hPh
  have hi := gaga21_br_irreducible_of_regular hh hh0 hhd
  have hc0 : c p ≠ 0 := (hi.2 (P j) c (hP j).1 hc hdiv).resolve_left
    (not_not.mpr (hP j).2.1.1)
  have he : ∀ᶠ z in 𝓝 p, a z = 0 ↔ h z = 0 := by
    filter_upwards [hz, hPa, hdiv, hc.continuousAt.eventually_ne hc0] with z haz hza hzdiv hcz
    refine ⟨haz, fun hhz ↦ hza ?_⟩
    exact (mul_eq_zero.mp (hzdiv.symm.trans hhz)).resolve_right hcz
  exact gaga21_br_reduced_associated p a h ha hh hs
    (gaga21_br_squarefree_of_irreducible hi) he

theorem gaga21_br_regular_of_associated {a h : E → ℂ} {p : E}
    (hh : AnalyticAt ℂ h p) (hh0 : h p = 0) (hhd : fderiv ℂ h p ≠ 0)
    (has : AreAssociatedAt a h p) : fderiv ℂ a p ≠ 0 := by
  obtain ⟨u, hu, hu0, he⟩ := has
  rw [he.fderiv_eq (𝕜 := ℂ)]
  change fderiv ℂ (u * h) p ≠ 0
  rw [fderiv_mul hu.differentiableAt hh.differentiableAt, hh0, zero_smul, add_zero]
  exact smul_ne_zero hu0 hhd

/-- Every selected-factor zero at a regular-support point is regular, after shrinking.
The conclusion also supplies its association with any reduced regular support equation. -/
theorem gaga21_br_regular_of_regularSupport {ι : Type} {U : Set E}
    {V : ι → Set E} {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) :
    ∀ᶠ y in 𝓝 a.point, a.factor y = 0 → y ∈ gaga21_regularSupport V f →
      y ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor := by
  classical
  have ha : AnalyticAt ℂ a.factor a.point := (a.factor_data a.selected).1
  have hi : IsIrreducibleAt a.factor a.point := (a.factor_data a.selected).2.1
  filter_upwards [ha.eventually_analyticAt, gaga21_br_eventually_squarefree ha hi,
    (hD.1 a.chart).mem_nhds a.mem_chart, a.factorization.eventually_nhds]
    with y hya hys hyV hyfac
  intro hy0 ⟨_, h, hh, hh0, hhd, hzero⟩
  have hz : ∀ᶠ z in 𝓝 y, a.factor z = 0 → h z = 0 := by
    filter_upwards [hzero, hyfac, (hD.1 a.chart).mem_nhds hyV] with z hz hzfac hzV hza
    apply hz.mp
    apply (spec_mem_localDivisorSupport_iff hD a.chart z hzV).mpr
    rw [hzfac]
    have hp : ∏ j, a.factors j z ^ a.exponents j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a.selected)
        (pow_eq_zero_iff (Nat.ne_of_gt (a.factor_data a.selected).2.2) |>.mpr hza)
    rw [hp, mul_zero]
  exact ⟨hy0, gaga21_br_regular_of_associated hh hh0 hhd
    (gaga21_br_reduced_of_regular_containment hya hy0 hys hh hh0 hhd hz)⟩

/-- Finitely many proper analytic zero sets can be removed from a connected regular locus. -/
theorem gaga21_br_regular_complement_finite {k : ℕ} {U : Set E} {P : E → ℂ}
    (Q : Fin k → E → ℂ) (hU : IsOpen U) (hP : AnalyticOnNhd ℂ P U)
    (hQ : ∀ j, AnalyticOnNhd ℂ (Q j) U)
    (hc : IsConnected (AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U))
    (hne : ∀ j, {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U | Q j x ≠ 0}.Nonempty) :
    IsConnected {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U | ∀ j, Q j x ≠ 0} ∧
      AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U ⊆
        closure {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U | ∀ j, Q j x ≠ 0} := by
  classical
  let R := AnalyticDivisorAlgebraic20.gaga20_regularZero P ∩ U
  have hDense (j : Fin k) : Dense {x : R | Q j x ≠ 0} := by
    have hd := (gaga21_br_regular_complement_connected_dense hU hP (hQ j) hc (hne j)).2
    apply Topology.IsInducing.subtypeVal.dense_iff.mpr
    intro x
    have he : ((↑) : R → E) '' {x : R | Q j x ≠ 0} = {x ∈ R | Q j x ≠ 0} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.property, hz⟩
      · rintro ⟨hy, hz⟩; exact ⟨⟨y, hy⟩, hz, rfl⟩
    rw [he]
    exact hd x.property
  have hOpen (j : Fin k) : IsOpen {x : R | Q j x ≠ 0} := by
    apply isOpen_ne.preimage
    exact continuous_iff_continuousAt.mpr fun x ↦
      (hQ j x x.property.2).continuousAt.comp continuous_subtype_val.continuousAt
  have hfin (s : Finset (Fin k)) : Dense {x : R | ∀ j ∈ s, Q j x ≠ 0} := by
    induction s using Finset.induction_on with
    | empty => simpa using (dense_univ : Dense (Set.univ : Set R))
    | @insert j s hjs ih =>
      simpa only [Finset.mem_insert, forall_eq_or_imp, setOf_and] using
        (hDense j).inter_of_isOpen_left ih (hOpen j)
  haveI : Nonempty R := hc.1.to_subtype
  obtain ⟨x, hx⟩ := (hfin Finset.univ).nonempty
  have hprod : {x ∈ R | (∏ j, Q j x) ≠ 0}.Nonempty :=
    ⟨x, x.property, Finset.prod_ne_zero_iff.mpr fun j hj ↦ hx j hj⟩
  have hh := gaga21_br_regular_complement_connected_dense hU hP
    (fun x hx ↦ Finset.analyticAt_fun_prod _ fun j _ ↦ hQ j x hx) hc hprod
  simpa only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] using hh

theorem gaga21_br_regularSupport_clean {ι : Type} {U : Set E}
    {V : ι → Set E} {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) :
    ∀ᶠ y in 𝓝 a.point, a.factor y = 0 → y ∈ gaga21_regularSupport V f →
      ∀ j, j ≠ a.selected → a.factors j y ≠ 0 := by
  classical
  have han : ∀ᶠ y in 𝓝 a.point, ∀ j, AnalyticAt ℂ (a.factors j) y :=
    eventually_all.mpr fun j ↦ (a.factor_data j).1.eventually_analyticAt
  have hsq : ∀ᶠ y in 𝓝 a.point, ∀ j, AnalyticDivisorAlgebraic5.IsSquareFreeAt (a.factors j) y :=
    eventually_all.mpr fun j ↦ gaga21_br_eventually_squarefree
      (a.factor_data j).1 (a.factor_data j).2.1
  have hcop : ∀ᶠ y in 𝓝 a.point, ∀ j, j ≠ a.selected → IsCoprimeAt a.factor (a.factors j) y := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = a.selected
    · exact Eventually.of_forall fun _ hn ↦ (hn hj).elim
    · exact (gaga21_br_pair_propagation a.point a.factor (a.factors j)
        (a.factor_data a.selected).1 (a.factor_data j).1
        (a.factor_data a.selected).2.1 (a.factor_data j).2.1
        (a.coprime (Ne.symm hj))).mono fun _ hy _ ↦ hy.1
  filter_upwards [han, hsq, hcop, (hD.1 a.chart).mem_nhds a.mem_chart,
    a.factorization.eventually_nhds] with y hya hys hyc hyV hyfac
  intro hy0 ⟨_, h, hh, hh0, hhd, hz⟩ j hj hj0
  have hcontain (i : Fin a.count) : ∀ᶠ z in 𝓝 y, a.factors i z = 0 → h z = 0 := by
    filter_upwards [hz, hyfac, (hD.1 a.chart).mem_nhds hyV] with z hzh hzf hzV hzi
    apply hzh.mp
    apply (spec_mem_localDivisorSupport_iff hD a.chart z hzV).mpr
    rw [hzf]
    have hp : ∏ l, a.factors l z ^ a.exponents l = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (pow_eq_zero_iff (Nat.ne_of_gt (a.factor_data i).2.2) |>.mpr hzi)
    rw [hp, mul_zero]
  obtain ⟨u, hu, _, heu⟩ := gaga21_br_reduced_of_regular_containment
    (hya a.selected) hy0 (hys a.selected) hh hh0 hhd (hcontain a.selected)
  obtain ⟨v, hv, _, hev⟩ := gaga21_br_reduced_of_regular_containment
    (hya j) hj0 (hys j) hh hh0 hhd (hcontain j)
  apply hyc j hj
  refine ⟨h, u, v, hh, hu, hv, hh0, ?_, ?_⟩
  · exact heu.mono fun z hz ↦ hz.trans (mul_comm _ _)
  · exact hev.mono fun z hz ↦ hz.trans (mul_comm _ _)

/-- A connected regular piece capturing the selected branch germ, inside any prescribed
open neighborhood. -/
theorem gaga21_br_branch_piece {ι : Type} {U : Set E}
    {V : ι → Set E} {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) {O : Set E} (hOo : IsOpen O) (hpO : a.point ∈ O) :
    ∃ W R : Set E, IsOpen W ∧ a.point ∈ W ∧ W ⊆ O ∧ IsConnected R ∧
      R ⊆ gaga21_regularSupport V f ∧ R ⊆ W ∧
      {x ∈ W | a.factor x = 0} ⊆ closure R ∧
      ∀ y ∈ W, a.factor y = 0 → y ∈ gaga21_regularSupport V f → y ∈ R := by
  classical
  have han : ∀ᶠ y in 𝓝 a.point, ∀ j, AnalyticAt ℂ (a.factors j) y :=
    eventually_all.mpr fun j ↦ (a.factor_data j).1.eventually_analyticAt
  have hdata : ∀ᶠ y in 𝓝 a.point, y ∈ O ∧ (∀ j, AnalyticAt ℂ (a.factors j) y) ∧
      (a.factor y = 0 → fderiv ℂ a.factor y ≠ 0 →
        (∀ j, j ≠ a.selected → a.factors j y ≠ 0) → y ∈ gaga21_regularSupport V f) ∧
      (a.factor y = 0 → y ∈ gaga21_regularSupport V f →
        y ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor) ∧
      (a.factor y = 0 → y ∈ gaga21_regularSupport V f →
        ∀ j, j ≠ a.selected → a.factors j y ≠ 0) := by
    filter_upwards [hOo.mem_nhds hpO, han, gaga21_br_regularSupport_of_clean hD a,
      gaga21_br_regular_of_regularSupport hD a, gaga21_br_regularSupport_clean hD a]
      with y hyO hya hyf hyr hyc
    exact ⟨hyO, hya, fun hz hd ho ↦ (hyf hz hd ho).1, hyr, hyc⟩
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.mp hdata
  obtain ⟨W, hWo, hpW, hWN, hc, hd⟩ := gaga21_br_regular_locus_within a.point a.factor
    (a.factor_data a.selected).1 (a.factor_data a.selected).2.1 hNo hpN
  let Q (j : Fin a.count) (x : E) : ℂ := if j = a.selected then 1 else a.factors j x
  have hQa : ∀ j, AnalyticOnNhd ℂ (Q j) W := by
    intro j x hx
    by_cases hj : j = a.selected
    · simpa only [Q, if_pos hj] using (analyticAt_const : AnalyticAt ℂ (fun _ : E ↦ (1 : ℂ)) x)
    · simpa only [Q, if_neg hj] using (hN x (hWN hx)).2.1 j
  have hne (j : Fin a.count) :
      {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W | Q j x ≠ 0}.Nonempty := by
    by_cases hj : j = a.selected
    · obtain ⟨x, hx⟩ := hc.1
      exact ⟨x, hx, by simp only [Q, if_pos hj, ne_eq, one_ne_zero, not_false_eq_true]⟩
    · by_contra hn
      have hzero : ∀ x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W,
          a.factors j x = 0 := by
        intro x hx
        by_contra hz
        exact hn ⟨x, hx, by simpa only [Q, if_neg hj] using hz⟩
      have he : ∀ᶠ x in 𝓝 a.point, a.factor x = 0 → a.factors j x = 0 := by
        filter_upwards [hWo.mem_nhds hpW] with x hx hxa
        exact tendsto_nhds_unique_of_frequently_eq ((hN x (hWN hx)).2.1 j).continuousAt
          tendsto_const_nhds ((mem_closure_iff_frequently.mp (hd ⟨hx, hxa⟩)).mono
            fun y hy ↦ hzero y hy)
      obtain ⟨c, hca, hdiv⟩ := gaga21_br_nullstellensatz a.point a.factor (a.factors j)
        (a.factor_data a.selected).1 (a.factor_data j).1
        (a.factor_data a.selected).2.1 he
      exact a.coprime (Ne.symm hj) ⟨a.factor, (fun _ ↦ 1), c,
        (a.factor_data a.selected).1, analyticAt_const, hca, a.selected_zero,
        Eventually.of_forall (fun x ↦ (mul_one (a.factor x)).symm), hdiv⟩
  obtain ⟨hcR, hdR⟩ := gaga21_br_regular_complement_finite Q hWo
    (fun x hx ↦ (hN x (hWN hx)).2.1 a.selected) hQa hc hne
  let R := {x ∈ AnalyticDivisorAlgebraic20.gaga20_regularZero a.factor ∩ W | ∀ j, Q j x ≠ 0}
  refine ⟨W, R, hWo, hpW, fun x hx ↦ (hN x (hWN hx)).1, hcR, ?_,
    (fun x hx ↦ hx.1.2), hd.trans (closure_minimal hdR isClosed_closure), ?_⟩
  · intro x hx
    apply (hN x (hWN hx.1.2)).2.2.1 hx.1.1.1 hx.1.1.2
    intro j hj
    simpa only [Q, if_neg hj] using hx.2 j
  · intro y hy hy0 hyR
    have hdy := hN y (hWN hy)
    refine ⟨⟨hdy.2.2.2.1 hy0 hyR, hy⟩, ?_⟩
    intro j
    by_cases hj : j = a.selected
    · simp only [Q, if_pos hj, ne_eq, one_ne_zero, not_false_eq_true]
    · simpa only [Q, if_neg hj] using hdy.2.2.2.2 hy0 hyR j hj

theorem gaga21_br_associated_symm {f g : E → ℂ} {p : E}
    (h : AreAssociatedAt f g p) : AreAssociatedAt g f p := by
  obtain ⟨u, hu, hu0, he⟩ := h
  refine ⟨fun x ↦ (u x)⁻¹, hu.inv hu0, inv_ne_zero hu0, ?_⟩
  filter_upwards [he, hu.continuousAt.eventually_ne hu0] with x hx hxu
  rw [hx, ← mul_assoc, inv_mul_cancel₀ hxu, one_mul]

open AnalyticDivisorAlgebraic5 in
theorem gaga21_br_squarefree_not_zero {a : E → ℂ} {p : E} (hs : IsSquareFreeAt a p) :
    ¬ ∀ᶠ z in 𝓝 p, a z = 0 := by
  intro he
  exact hs (fun _ ↦ 0) (fun _ ↦ 1) analyticAt_const analyticAt_const rfl
    (by simpa only [Filter.EventuallyEq, zero_pow (by decide : 2 ≠ 0), zero_mul] using he)

/-- A nearby zero of a certified factor has a certified occurrence in the same quotient
class and chart, associated to an irreducible analytic divisor of that factor's germ. -/
theorem gaga21_br_reanchor {ι : Type} {U : Set E}
    {V : ι → Set E} {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) :
    ∀ᶠ y in 𝓝 a.point, a.factor y = 0 →
      ∃ b : gaga21_LocalFactorOccurrence V f,
        b.point = y ∧ b.chart = a.chart ∧
        Quotient.mk (gaga21_componentSetoid V f) b = Quotient.mk (gaga21_componentSetoid V f) a ∧
        ∃ Q c : E → ℂ, AnalyticAt ℂ Q y ∧ IsIrreducibleAt Q y ∧
          AreAssociatedAt b.factor Q y ∧ AnalyticAt ℂ c y ∧
          a.factor =ᶠ[𝓝 y] fun z ↦ Q z * c z := by
  classical
  have han : ∀ᶠ y in 𝓝 a.point, ∀ j, AnalyticAt ℂ (a.factors j) y :=
    eventually_all.mpr fun j ↦ (a.factor_data j).1.eventually_analyticAt
  have hV : ∀ᶠ y in 𝓝 a.point, y ∈ V a.chart := (hD.1 a.chart).mem_nhds a.mem_chart
  have hdata := hV.and
    (a.unit_analytic.eventually_analyticAt.and (han.and
      (a.factorization.and (gaga21_br_eventually_squarefree
        (a.factor_data a.selected).1 (a.factor_data a.selected).2.1))))
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.mp hdata
  obtain ⟨W, R, hWo, hpW, hWN, hcR, hRreg, _, _, hcapture⟩ :=
    gaga21_br_branch_piece hD a hNo hpN
  filter_upwards [hWo.mem_nhds hpW] with y hyW hy0
  have hyN := hWN hyW
  have hdy := hN y hyN
  have hya : AnalyticAt ℂ a.factor y := hdy.2.2.1 a.selected
  obtain ⟨k, u, Q, d, hu, hu0, hQ, hcQ, hfacQ⟩ :=
    gaga21_br_decomposition hya hy0 (gaga21_br_squarefree_not_zero hdy.2.2.2.2)
  have hp : ∏ j, Q j y ^ d j = 0 :=
    (mul_eq_zero.mp (hfacQ.self_of_nhds.symm.trans hy0)).resolve_left hu0
  obtain ⟨j, _, _⟩ := Finset.prod_eq_zero_iff.mp hp
  have hfy : f a.chart y = 0 := by
    rw [hdy.2.2.2.1]
    change a.unit y * (∏ i, a.factors i y ^ a.exponents i) = 0
    have hz : ∏ i, a.factors i y ^ a.exponents i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a.selected)
        (pow_eq_zero_iff (Nat.ne_of_gt (a.factor_data a.selected).2.2) |>.mpr hy0)
    rw [hz, mul_zero]
  obtain ⟨t, w, P, e, hw, hw0, hP, hcP, hfacP⟩ :=
    gaga21_br_decomposition (hD.2.2.1 a.chart y hdy.1) hfy (hD.2.2.2.1 a.chart y hdy.1)
  obtain ⟨l, hl⟩ := gaga21_br_nearby_factor_matching hD a.chart hNo (hNo.mem_nhds hpN)
    (fun z hz ↦ (hN z hz).1) hyN (fun z hz ↦ (hN z hz).2.1) a.unit_ne
    (fun i z hz ↦ (hN z hz).2.2.1 i) (fun i ↦ (a.factor_data i).2.1)
    (fun i ↦ (a.factor_data i).2.2) a.coprime (fun z hz ↦ (hN z hz).2.2.2.1)
    a.selected hy0 hu hu0 hQ hcQ hfacQ hw hw0 hP hcP hfacP j
  let b : gaga21_LocalFactorOccurrence V f :=
    { chart := a.chart, point := y, mem_chart := hdy.1, count := t, unit := w,
      factors := P, exponents := e, selected := l, unit_analytic := hw, unit_ne := hw0,
      factor_data := hP, coprime := hcP, factorization := hfacP, selected_zero := (hP l).2.1.1 }
  have hQa : ∀ᶠ z in 𝓝 y, Q j z = 0 → a.factor z = 0 := by
    filter_upwards [hfacQ] with z hz hqz
    rw [hz]
    have hpz : ∏ i, Q i z ^ d i = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
      (pow_eq_zero_iff (Nat.ne_of_gt (hQ j).2.2) |>.mpr hqz)
    rw [hpz, mul_zero]
  have hba : ∀ᶠ z in 𝓝 y, b.factor z = 0 → a.factor z = 0 := by
    obtain ⟨v, _, _, hev⟩ := hl
    filter_upwards [hQa, hev] with z hza hz hzb
    apply hza
    change P l z = 0 at hzb
    rw [hz, hzb, mul_zero]
  have hcont : gaga21_continuation a b := by
    refine ⟨R, hcR, hRreg, ?_, ?_⟩
    · filter_upwards [hWo.mem_nhds hpW] with z hz hza hzr
      exact hcapture z hz hza hzr
    · change ∀ᶠ z in 𝓝 y, b.factor z = 0 → z ∈ gaga21_regularSupport V f → z ∈ R
      filter_upwards [hWo.mem_nhds hyW, hba] with z hz hza hzb hzr
      exact hcapture z hz (hza hzb) hzr
  obtain ⟨c, hca, hdiv⟩ := gaga21_br_nullstellensatz y (Q j) a.factor
    (hQ j).1 hya (hQ j).2.1 hQa
  exact ⟨b, rfl, rfl, (Quotient.sound (Relation.EqvGen.rel a b hcont)).symm,
    Q j, c, (hQ j).1, (hQ j).2.1, gaga21_br_associated_symm hl, hca, hdiv⟩

/-- The zero germ of each certified factor lies in its constructed quotient carrier. -/
theorem gaga21_br_germ_in_carrier {ι : Type} {U : Set E}
    {V : ι → Set E} {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) :
    ∀ᶠ y in 𝓝 a.point, a.factor y = 0 →
      y ∈ gaga21_componentCarrier (Quotient.mk (gaga21_componentSetoid V f) a) := by
  filter_upwards [gaga21_br_reanchor hD a] with y hy hya
  obtain ⟨b, hb, _, hclass, _⟩ := hy hya
  exact ⟨b, hclass, hb⟩

theorem gaga21_br_product_order {k : ℕ} {Q : Fin k → ℂ → ℂ}
    (m : Fin k → ℕ) (i : Fin k) (hQ : ∀ j, AnalyticAt ℂ (Q j) 0)
    (hi : analyticOrderAt (Q i) 0 = 1) (hne : ∀ j, j ≠ i → Q j 0 ≠ 0) :
    analyticOrderAt (fun t ↦ ∏ j, (Q j t) ^ (m j)) 0 = m i := by
  have hfun : (fun t ↦ ∏ j, (Q j t) ^ (m j)) =
      (Q i) ^ (m i) * fun t ↦ ∏ j ∈ Finset.univ.erase i, (Q j t) ^ (m j) := by
    funext t
    simp only [Pi.mul_apply, Pi.pow_apply]
    exact (Finset.mul_prod_erase _ (fun j ↦ (Q j t) ^ (m j)) (Finset.mem_univ i)).symm
  have hrest : AnalyticAt ℂ (fun t ↦ ∏ j ∈ Finset.univ.erase i, (Q j t) ^ (m j)) 0 :=
    Finset.analyticAt_fun_prod _ fun j _ ↦ (hQ j).pow _
  have hrest0 :
      analyticOrderAt (fun t ↦ ∏ j ∈ Finset.univ.erase i, (Q j t) ^ (m j)) 0 = 0 := by
    apply analyticOrderAt_eq_zero.2
    right
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact pow_ne_zero _ (hne j (Finset.ne_of_mem_erase hj))
  rw [hfun, analyticOrderAt_mul ((hQ i).pow _) hrest,
    analyticOrderAt_pow (hQ i), hi, hrest0]
  simp

/-- Clean transverse multiplicity at an arbitrary anchor in a finite-dimensional complex
space, with nearby pairwise coprimality. -/
theorem gaga21_br_clean_multiplicity {k : ℕ} {p : E} {f u : E → ℂ}
    {P : Fin k → E → ℂ} {b : Fin k → ℕ}
    (hu : AnalyticAt ℂ u p) (hu0 : u p ≠ 0)
    (hP : ∀ a, AnalyticAt ℂ (P a) p) (hiP : ∀ a, IsIrreducibleAt (P a) p)
    (hb : ∀ a, 0 < b a) (hcop : Pairwise (fun a c ↦ IsCoprimeAt (P a) (P c) p))
    (hfac : f =ᶠ[𝓝 p] fun y ↦ u y * ∏ a, P a y ^ b a) :
    ∃ N, IsOpen N ∧ p ∈ N ∧
      (∀ q ∈ N, Pairwise (fun a c ↦ IsCoprimeAt (P a) (P c) q)) ∧
      ∀ q ∈ N, ∀ a, P a q = 0 → (∀ c, c ≠ a → P c q ≠ 0) →
        ∀ v : E, fderiv ℂ (P a) q v ≠ 0 →
          analyticOrderAt (fun t : ℂ ↦ f (q + t • v)) 0 = b a := by
  have hc : ∀ᶠ q in 𝓝 p, Pairwise (fun a c ↦ IsCoprimeAt (P a) (P c) q) := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro c
    by_cases hac : a = c
    · exact Eventually.of_forall fun _ hne ↦ (hne hac).elim
    · exact (gaga21_br_pair_propagation p (P a) (P c)
        (hP a) (hP c) (hiP a) (hiP c) (hcop hac)).mono fun _ h _ ↦ h.1
  have hPa : ∀ᶠ y in 𝓝 p, ∀ i, AnalyticAt ℂ (P i) y :=
    eventually_all.mpr fun i ↦ (hP i).eventually_analyticAt
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.mp
    (hc.and (hu.eventually_analyticAt.and ((hu.continuousAt.eventually_ne hu0).and
      (hPa.and hfac.eventually_nhds))))
  refine ⟨N, hNo, hpN, fun q hq ↦ (hN q hq).1, ?_⟩
  intro y hy i hPiy hother v hder
  have huy := (hN y hy).2.1
  have huy0 := (hN y hy).2.2.1
  have hPay := (hN y hy).2.2.2.1
  have hyfac := (hN y hy).2.2.2.2
  let L : ℂ → E := fun t ↦ y + t • v
  have hLa : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hL0 : L 0 = y := by simp [L]
  have hLt : Tendsto L (𝓝 0) (𝓝 y) := by simpa only [ContinuousAt, hL0] using hLa.continuousAt
  let Q : Fin k → ℂ → ℂ := fun j t ↦ P j (L t)
  have hQa : ∀ j, AnalyticAt ℂ (Q j) 0 := fun j ↦ (hPay j).comp_of_eq hLa hL0
  have hline : HasDerivAt L v 0 := by
    simpa only [L, Pi.add_apply, id_eq, zero_add, one_smul] using
      ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have hFD : HasFDerivAt (P i) (fderiv ℂ (P i) y) (L 0) :=
    by simpa only [hL0] using (hPay i).differentiableAt.hasFDerivAt
  have hQD : HasDerivAt (Q i) (fderiv ℂ (P i) y v) 0 := hFD.comp_hasDerivAt 0 hline
  have hQi : analyticOrderAt (Q i) 0 = 1 :=
    (hQa i).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simpa only [Q, hL0] using hPiy) (hQD.deriv.symm ▸ hder)
  have hQne : ∀ j, j ≠ i → Q j 0 ≠ 0 := by
    intro j hji
    simpa only [Q, hL0] using hother j hji
  have hua : AnalyticAt ℂ (fun t ↦ u (L t)) 0 := huy.comp_of_eq hLa hL0
  have huord : analyticOrderAt (fun t ↦ u (L t)) 0 = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (by simpa only [hL0] using huy0))
  have hslice : (fun t ↦ f (L t)) =ᶠ[𝓝 0] fun t ↦ u (L t) * ∏ j, Q j t ^ b j :=
    hLt.eventually hyfac
  change analyticOrderAt (fun t ↦ f (L t)) 0 = b i
  rw [analyticOrderAt_congr hslice]
  change analyticOrderAt ((fun t ↦ u (L t)) * (fun t ↦ ∏ j, Q j t ^ b j)) 0 = b i
  have hproda : AnalyticAt ℂ (fun t ↦ ∏ j, Q j t ^ b j) 0 :=
    Finset.analyticAt_fun_prod _ fun j _ ↦ (hQa j).pow _
  rw [analyticOrderAt_mul hua hproda, huord, zero_add,
    gaga21_br_product_order b i hQa hQi hQne]

end GeneralDimension

end HodgeLean.Foundations.AnalyticDivisorAlgebraic21
