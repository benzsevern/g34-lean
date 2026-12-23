module

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic21Defs
public import Mathlib.Analysis.Normed.Module.Connected

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic21ProofsPart2
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.AnalyticDivisorAlgebraic21

open Filter Set Topology
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open HodgeLean.Foundations.AnalyticDivisorAlgebraic7
open HodgeLean.Foundations.AnalyticDivisorAlgebraic8
open HodgeLean.Foundations.AnalyticDivisorAlgebraic14
open HodgeLean.Foundations.AnalyticDivisorAlgebraic17

theorem gaga21_multiplicity_invariance_aux {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E} {f : ι → E → ℂ}
    (hD : IsLocalDivisorData U V f)
    (a b : gaga21_LocalFactorOccurrence V f)
    (hab : Quotient.mk (gaga21_componentSetoid V f) a = Quotient.mk (gaga21_componentSetoid _ _) b) :
    a.exponents a.selected = b.exponents b.selected := by
  obtain ⟨m, hm⟩ := gaga21_e2_multiplicity_function hD
  have hedge (a b : gaga21_LocalFactorOccurrence V f) (hab : gaga21_continuation a b) :
      a.exponents a.selected = b.exponents b.selected := by
    obtain ⟨R, hconn, hR, ha, hb⟩ := hab
    have hconst := AnalyticDivisorAlgebraic20.gaga20_multiplicity_constancy
      (fun _ : Unit ↦ m) (fun _ ↦ R) (fun _ ↦ hconn) (by
        intro _ x hx
        obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.mp
          (gaga21_e2_locally_constant hD m hm (hR hx))
        exact ⟨W, hWo.mem_nhds hxW, fun y hy ↦ hW y hy.1 (hR hy.2)⟩)
    have hend (c : gaga21_LocalFactorOccurrence V f)
        (hc : ∀ᶠ y in 𝓝 c.point,
          c.factor y = 0 → y ∈ gaga21_regularSupport V f → y ∈ R) :
        ∃ y ∈ R, m y = c.exponents c.selected := by
      obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.mp ((hm c).and hc)
      obtain ⟨y, hyO, hy0, hyr⟩ := gaga21_e2_regular_zero_in hD c hOo hpO
      exact ⟨y, (hO y hyO).2 hy0 hyr, (hO y hyO).1 hy0 hyr⟩
    obtain ⟨x, hx, hmx⟩ := hend a ha
    obtain ⟨y, hy, hmy⟩ := hend b hb
    exact hmx.symm.trans ((hconst () x hx y hy).symm.trans hmy)
  have he : Relation.EqvGen gaga21_continuation a b := Quotient.exact hab
  clear hab
  induction he with
  | rel a b h => exact hedge a b h
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ hab hbc => exact hab.trans hbc

/-- At a regular support point, every certified branch defines the support germ. -/
theorem gaga21_f2_regular_germ {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E}
    {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f)
    (hr : a.point ∈ gaga21_regularSupport V f) :
    ∀ᶠ z in 𝓝 a.point, a.factor z = 0 ↔ z ∈ localDivisorSupport V f := by
  obtain ⟨_, h, hh, hh0, hhd, hz⟩ := hr
  have haz : ∀ᶠ z in 𝓝 a.point, a.factor z = 0 → h z = 0 := by
    filter_upwards [hz, a.factorization, (hD.1 a.chart).mem_nhds a.mem_chart]
      with z hz hf hzV ha
    apply hz.mp
    apply (spec_mem_localDivisorSupport_iff hD a.chart z hzV).mpr
    rw [hf]
    have hp : ∏ j, a.factors j z ^ a.exponents j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a.selected)
        (by rw [show a.factors a.selected z = 0 from ha,
          zero_pow (Nat.ne_of_gt (a.factor_data a.selected).2.2)])
    rw [hp, mul_zero]
  obtain ⟨u, hu, hu0, he⟩ := gaga21_br_reduced_of_regular_containment
    (a.factor_data a.selected).1 a.selected_zero
    (gaga21_br_squarefree_of_irreducible (a.factor_data a.selected).2.1)
    hh hh0 hhd haz
  filter_upwards [he, hu.continuousAt.eventually_ne hu0, hz] with z he hu hz
  change a.factors a.selected z = 0 ↔ z ∈ localDivisorSupport V f
  rw [he, mul_eq_zero, or_iff_right hu]
  exact hz.symm

/-- Two certified branches at the same regular support point have the same class. -/
theorem gaga21_f2_regular_class {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E}
    {f : ι → E → ℂ} (hD : IsLocalDivisorData U V f)
    (a b : gaga21_LocalFactorOccurrence V f) (hp : b.point = a.point)
    (hr : a.point ∈ gaga21_regularSupport V f) :
    Quotient.mk (gaga21_componentSetoid V f) a =
      Quotient.mk (gaga21_componentSetoid V f) b := by
  have hb := gaga21_f2_regular_germ hD b (hp.symm ▸ hr)
  rw [hp] at hb
  have ha := gaga21_f2_regular_germ hD a hr
  obtain ⟨W, R, hWo, hpW, _, hc, hR, _, _, hcap⟩ :=
    gaga21_br_branch_piece hD a isOpen_univ (mem_univ _)
  apply Quotient.sound
  apply Relation.EqvGen.rel
  refine ⟨R, hc, hR, ?_, ?_⟩
  · filter_upwards [hWo.mem_nhds hpW] with z hz hza hzr
    exact hcap z hz hza hzr
  · rw [hp]
    filter_upwards [hWo.mem_nhds hpW, ha, hb] with z hz ha hb hzb hzr
    exact hcap z hz (ha.mpr (hb.mp hzb)) hzr
private theorem gaga21_quotient_eq_of_continuation {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {V : ι → Set E} {f : ι → E → ℂ}
    {a b : gaga21_LocalFactorOccurrence V f} (h : gaga21_continuation a b) :
    Quotient.mk (gaga21_componentSetoid V f) a =
      Quotient.mk (gaga21_componentSetoid V f) b := by
  exact Quotient.sound (Relation.EqvGen.rel a b h)

theorem gaga21_finite_incidence_aux {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} {V : ι → Set E} {f : ι → E → ℂ}
    (hD : IsLocalDivisorData U V f)
    (q : E) (hq : q ∈ U) : ∃ W ∈ 𝓝 q,
      {C : gaga21_GlobalComponent V f | (gaga21_componentCarrier C ∩ W).Nonempty}.Finite := by
  classical
  obtain ⟨i, hqi⟩ := mem_iUnion.mp (hD.2.1.symm ▸ hq)
  have hcover : ∃ S : Set (gaga21_GlobalComponent V f), S.Finite ∧
      ∀ᶠ z in 𝓝 q, z ∈ localDivisorSupport V f →
        ∃ C ∈ S, z ∈ gaga21_componentCarrier C := by
    by_cases hf0 : f i q = 0
    · obtain ⟨k, u, P, m, hu, hu0, hP, hc, he⟩ :=
        gaga21_br_decomposition (hD.2.2.1 i q hqi) hf0 (hD.2.2.2.1 i q hqi)
      let a (j : Fin k) : gaga21_LocalFactorOccurrence V f :=
        { chart := i, point := q, mem_chart := hqi, count := k, unit := u,
          factors := P, exponents := m, selected := j, unit_analytic := hu,
          unit_ne := hu0, factor_data := hP, coprime := hc,
          factorization := he, selected_zero := (hP j).2.1.1 }
      let c (j : Fin k) : gaga21_GlobalComponent V f :=
        Quotient.mk (gaga21_componentSetoid V f) (a j)
      refine ⟨Set.range c, Set.finite_range c, ?_⟩
      have hg : ∀ᶠ z in 𝓝 q, ∀ j, P j z = 0 →
          z ∈ gaga21_componentCarrier (c j) :=
        eventually_all.mpr fun j ↦ gaga21_br_germ_in_carrier hD (a j)
      filter_upwards [hg, he, hu.continuousAt.eventually_ne hu0,
        (hD.1 i).mem_nhds hqi] with z hg he hu hzV hzs
      have hfz := (spec_mem_localDivisorSupport_iff hD i z hzV).mp hzs
      have hp : ∏ j, P j z ^ m j = 0 :=
        (mul_eq_zero.mp (he.symm.trans hfz)).resolve_left hu
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hp
      have hj0 : P j z = 0 := (pow_eq_zero_iff (Nat.ne_of_gt (hP j).2.2)).mp hj
      exact ⟨c j, ⟨j, rfl⟩, hg j hj0⟩
    · refine ⟨∅, Set.finite_empty, ?_⟩
      filter_upwards [(hD.2.2.1 i q hqi).continuousAt.eventually_ne hf0,
        (hD.1 i).mem_nhds hqi] with z hz hzV hzs
      exact (hz ((spec_mem_localDivisorSupport_iff hD i z hzV).mp hzs)).elim
  obtain ⟨S, hS, hcover⟩ := hcover
  obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.mp hcover
  refine ⟨W, hWo.mem_nhds hqW, hS.subset ?_⟩
  rintro C ⟨y, hyC, hyW⟩
  have hycl : y ∈ closure (gaga21_regularSupport V f ∩ gaga21_componentCarrier C) := by
    have hy : y ∈ closure (gaga21_regularSupport V f ∩ gaga21_componentCarrier C) ∩ U := by
      rw [gaga21_carrier_density_aux hD C]
      exact hyC
    exact hy.1
  obtain ⟨z, hzW, hzr, hzC⟩ := mem_closure_iff.mp hycl W hWo hyW
  obtain ⟨D, hDS, hzD⟩ := hW z hzW hzr.1
  obtain ⟨a, haC, haz⟩ := hzC
  obtain ⟨b, hbD, hbz⟩ := hzD
  have hCD : C = D := by
    rw [← haC, ← hbD]
    exact gaga21_f2_regular_class hD a b (hbz.trans haz.symm) (haz.symm ▸ hzr)
  exact hCD.symm ▸ hDS

private theorem gaga21_g2_irreducible_in_finite_union {n k : ℕ}
    {q : (Fin n → ℂ) × ℂ} {h : (Fin n → ℂ) × ℂ → ℂ}
    {P : Fin k → (Fin n → ℂ) × ℂ → ℂ}
    (hh : AnalyticAt ℂ h q) (hi : IsIrreducibleAt h q)
    (hP : ∀ j, AnalyticAt ℂ (P j) q ∧ IsIrreducibleAt (P j) q)
    (hz : ∀ᶠ y in nhds q, h y = 0 → ∃ j, P j y = 0) :
    ∃ j, AreAssociatedAt h (P j) q := by
  let R : (Fin n → ℂ) × ℂ → ℂ := fun y ↦ ∏ j, P j y
  have hR : AnalyticAt ℂ R q := Finset.analyticAt_fun_prod _ fun j _ ↦ (hP j).1
  have hzR : ∀ᶠ y in nhds q, h y = 0 → R y = 0 := hz.mono fun y hy hy0 ↦ by
    obtain ⟨j, hj⟩ := hy hy0
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  obtain ⟨c, hc, hdiv⟩ := gaga21_br_nullstellensatz q h R hh hR hi hzR
  obtain ⟨j, d, hd, hj⟩ := gaga17_prime_divides_factor
    (e := fun _ ↦ 1) hh hi hc hdiv analyticAt_const one_ne_zero (fun j ↦ (hP j).1)
    (Eventually.of_forall fun y ↦ by simp [R])
  exact ⟨j, gaga17_associated_of_irreducible_divides hh hi (hP j).1 (hP j).2 hd hj⟩

private theorem gaga21_g2_carrier_germ {n : ℕ} {ι : Type}
    {U : Set ((Fin n → ℂ) × ℂ)} {V : ι → Set ((Fin n → ℂ) × ℂ)}
    {f : ι → (Fin n → ℂ) × ℂ → ℂ} (hD : IsLocalDivisorData U V f)
    (i : ι) (q : (Fin n → ℂ) × ℂ) (hq : q ∈ V i)
    (h : (Fin n → ℂ) × ℂ → ℂ) (hh : AnalyticAt ℂ h q)
    (hi : IsIrreducibleAt h q) (C : gaga21_GlobalComponent V f) :
    (∀ᶠ y in 𝓝 q, h y = 0 → y ∈ gaga21_componentCarrier C) ↔
      ∃ a : gaga21_LocalFactorOccurrence V f, a.point = q ∧ a.chart = i ∧
        Quotient.mk (gaga21_componentSetoid V f) a = C ∧ AreAssociatedAt h a.factor q := by
  constructor
  · intro hz
    obtain ⟨k, a, _, ha, he, _⟩ :=
      (gaga21_carrier_finite_local_branches_aux hD C).2 q (hz.self_of_nhds hi.1) i hq
    obtain ⟨j, hj⟩ := gaga21_g2_irreducible_in_finite_union hh hi
      (fun j ↦ by simpa only [← (ha j).1] using
        ⟨((a j).factor_data (a j).selected).1, ((a j).factor_data (a j).selected).2.1⟩)
      (hz.and he |>.mono fun y hy hy0 ↦ (hy.2).mp (hy.1 hy0))
    exact ⟨a j, (ha j).1, (ha j).2.1, (ha j).2.2, hj⟩
  · rintro ⟨a, ha, _, hc, u, hu, hu0, he⟩
    have hz := gaga21_br_germ_in_carrier hD a
    rw [ha, hc] at hz
    filter_upwards [hz, he, hu.continuousAt.eventually_ne hu0] with y hy hey huy hy0
    exact hy ((mul_eq_zero.mp (hey.symm.trans hy0)).resolve_left huy)

private theorem gaga21_g2_carrier_unique {n : ℕ} {ι : Type}
    {U : Set ((Fin n → ℂ) × ℂ)} {V : ι → Set ((Fin n → ℂ) × ℂ)}
    {f : ι → (Fin n → ℂ) × ℂ → ℂ} (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) (C : gaga21_GlobalComponent V f)
    (hz : ∀ᶠ y in 𝓝 a.point, a.factor y = 0 → y ∈ gaga21_componentCarrier C) :
    Quotient.mk (gaga21_componentSetoid V f) a = C := by
  obtain ⟨k, b, _, hb, he, hmatch⟩ :=
    (gaga21_carrier_finite_local_branches_aux hD C).2 a.point
      (hz.self_of_nhds a.selected_zero) a.chart a.mem_chart
  apply (hmatch a rfl rfl).mpr
  exact gaga21_g2_irreducible_in_finite_union (a.factor_data a.selected).1
    (a.factor_data a.selected).2.1
    (fun j ↦ by simpa only [← (hb j).1] using
      ⟨((b j).factor_data (b j).selected).1, ((b j).factor_data (b j).selected).2.1⟩)
    (hz.and he |>.mono fun y hy hy0 ↦ hy.2.mp (hy.1 hy0))

private theorem gaga21_g2_translate_analytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {q : E} (hf : AnalyticAt ℂ f q) :
    AnalyticAt ℂ (fun y ↦ f (q + y)) 0 :=
  hf.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero q)

private theorem gaga21_g2_translate_irreducible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {q : E} (hi : IsIrreducibleAt f q) :
    IsIrreducibleAt (fun y ↦ f (q + y)) 0 := by
  refine ⟨by simpa only [add_zero] using hi.1, ?_⟩
  intro g h hg hh he
  have ht := (continuous_id.sub continuous_const).tendsto' q 0 (sub_self q)
  have ha : AnalyticAt ℂ (fun y : E ↦ y - q) q := analyticAt_id.sub analyticAt_const
  have he' : f =ᶠ[𝓝 q] fun y ↦ g (y - q) * h (y - q) := by
    simpa [Filter.EventuallyEq, Function.comp_def, add_comm] using ht.eventually he
  simpa only [Function.comp_apply, sub_self] using hi.2 _ _ (hg.comp_of_eq ha (sub_self q))
    (hh.comp_of_eq ha (sub_self q)) he'

private theorem gaga21_g2_translate_coprime {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : E → ℂ} {q : E} (hc : IsCoprimeAt f g q) :
    IsCoprimeAt (fun y ↦ f (q + y)) (fun y ↦ g (q + y)) 0 := by
  rintro ⟨a, b, c, ha, hb, hd, hz, he, hf⟩
  have ht := (continuous_id.sub continuous_const).tendsto' q 0 (sub_self q)
  have han : AnalyticAt ℂ (fun y : E ↦ y - q) q := analyticAt_id.sub analyticAt_const
  apply hc
  refine ⟨fun y ↦ a (y - q), fun y ↦ b (y - q), fun y ↦ c (y - q),
    ha.comp_of_eq han (sub_self q), hb.comp_of_eq han (sub_self q),
    hd.comp_of_eq han (sub_self q), by simpa only [sub_self] using hz, ?_, ?_⟩
  · simpa [Filter.EventuallyEq, Function.comp_def, add_comm] using ht.eventually he
  · simpa [Filter.EventuallyEq, Function.comp_def, add_comm] using ht.eventually hf

private theorem gaga21_g2_associated_of_germ {n : ℕ}
    {f g : (Fin n → ℂ) × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : Associated (productAnalyticGermOf f hf) (productAnalyticGermOf g hg)) :
    AreAssociatedAt f g 0 := by
  obtain ⟨w, hw⟩ := h.symm
  obtain ⟨u, hu, huw⟩ := (w : ProductAnalyticGerm n).2
  refine ⟨u, hu, ?_, ?_⟩
  · have hwu : IsUnit (w : ProductAnalyticGerm n) := w.isUnit
    have hv := (hwu.map ((Filter.Germ.valueRingHom
      (X := (Fin n → ℂ) × ℂ) (E := ℂ)).comp
        (productAnalyticGermSubring n).subtype)).ne_zero
    change (w : ProductAnalyticGerm n).1.value ≠ 0 at hv
    rw [← huw, Filter.Germ.value_ofFun] at hv
    exact hv
  · apply Filter.Germ.coe_eq.mp
    calc
      ↑f = (productAnalyticGermOf f hf).1 := rfl
      _ = (productAnalyticGermOf g hg * (w : ProductAnalyticGerm n)).1 :=
        (congrArg Subtype.val hw).symm
      _ = (productAnalyticGermOf g hg).1 * (w : ProductAnalyticGerm n).1 := rfl
      _ = ↑g * ↑u := congrArg₂ (· * ·) rfl huw.symm
      _ = ↑(fun x ↦ u x * g x) := by rw [mul_comm]; rfl

private theorem gaga21_g2_germ_class_iff {n : ℕ}
    {f g : (Fin n → ℂ) × ℂ → ℂ} {q : (Fin n → ℂ) × ℂ}
    (hf : AnalyticAt ℂ (fun y ↦ f (q + y)) 0)
    (hg : AnalyticAt ℂ (fun y ↦ g (q + y)) 0) :
    Associates.mk (productAnalyticGermOf (fun y ↦ f (q + y)) hf) =
      Associates.mk (productAnalyticGermOf (fun y ↦ g (q + y)) hg) ↔
      AreAssociatedAt f g q := by
  rw [Associates.mk_eq_mk_iff_associated]
  constructor
  · intro he
    obtain ⟨u, hu, hu0, he⟩ := gaga21_g2_associated_of_germ hf hg he
    refine ⟨fun y ↦ u (y - q), hu.comp_of_eq
      (analyticAt_id.sub analyticAt_const) (sub_self q),
      by simpa only [sub_self] using hu0, ?_⟩
    simpa [Filter.EventuallyEq, Function.comp_def, add_comm] using
      ((continuous_id.sub continuous_const).tendsto' q 0 (sub_self q)).eventually he
  · rintro ⟨u, hu, hu0, he⟩
    have hut := gaga21_g2_translate_analytic hu
    let ug := productAnalyticGermOf (fun y ↦ u (q + y)) hut
    have hunit : IsUnit ug := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨productAnalyticGermOf (fun y ↦ (u (q + y))⁻¹)
        (hut.inv (by simpa only [add_zero] using hu0)), Subtype.ext ?_⟩
      apply Filter.Germ.coe_eq.mpr
      filter_upwards [hut.continuousAt.eventually_ne (by simpa only [add_zero] using hu0)]
        with y hy
      exact mul_inv_cancel₀ hy
    have heq : productAnalyticGermOf (fun y ↦ f (q + y)) hf =
        ug * productAnalyticGermOf (fun y ↦ g (q + y)) hg := by
      apply Subtype.ext
      apply Filter.Germ.coe_eq.mpr
      exact ((continuous_const.add continuous_id).tendsto' 0 q (add_zero q)).eventually he
    rw [heq]
    exact associated_unit_mul_left _ _ hunit

private theorem gaga21_g2_class_ne_of_coprime {n : ℕ}
    {f g : (Fin n → ℂ) × ℂ → ℂ} {q : (Fin n → ℂ) × ℂ}
    (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q)
    (hi : IsIrreducibleAt f q) (hc : IsCoprimeAt f g q) :
    Associates.mk (productAnalyticGermOf (fun y ↦ f (q + y))
      (gaga21_g2_translate_analytic hf)) ≠
      Associates.mk (productAnalyticGermOf (fun y ↦ g (q + y))
        (gaga21_g2_translate_analytic hg)) := by
  intro he
  obtain ⟨u, hu, _, he⟩ := gaga21_br_associated_symm
    ((gaga21_g2_germ_class_iff _ _).mp he)
  exact hc ⟨f, fun _ ↦ 1, u, hf, analyticAt_const, hu, hi.1,
    Eventually.of_forall (fun y ↦ (mul_one (f y)).symm),
    he.mono fun y hy ↦ hy.trans (mul_comm _ _)⟩

private theorem gaga21_g2_carrier_support {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {V : ι → Set E} {f : ι → E → ℂ}
    (C : gaga21_GlobalComponent V f) :
    gaga21_componentCarrier C ⊆ localDivisorSupport V f := by
  rintro q ⟨a, _, rfl⟩
  refine ⟨a.chart, a.mem_chart, ?_⟩
  rw [a.factorization.self_of_nhds]
  have hz : ∏ j, a.factors j a.point ^ a.exponents j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a.selected)
      (pow_eq_zero_iff (Nat.ne_of_gt (a.factor_data a.selected).2.2) |>.mpr a.selected_zero)
  change a.unit a.point * (∏ j, a.factors j a.point ^ a.exponents j) = 0
  rw [hz, mul_zero]

private theorem gaga21_g2_restrict_of_associated {n : ℕ} {ι : Type}
    {U : Set ((Fin n → ℂ) × ℂ)} {V : ι → Set ((Fin n → ℂ) × ℂ)}
    {f : ι → (Fin n → ℂ) × ℂ → ℂ} (hD : IsLocalDivisorData U V f)
    (a : gaga21_LocalFactorOccurrence V f) (h : (Fin n → ℂ) × ℂ → ℂ)
    (ha : AreAssociatedAt h a.factor a.point) :
    gaga21_restrictMultiplicity (gaga21_gluedDivisor V f) a.point h =
      a.exponents a.selected := by
  classical
  have he : ∀ᶠ y in 𝓝 a.point, h y = 0 ↔ a.factor y = 0 := by
    obtain ⟨u, hu, hu0, he⟩ := ha
    filter_upwards [he, hu.continuousAt.eventually_ne hu0] with y hy huy
    rw [hy, mul_eq_zero]
    exact or_iff_right (huy)
  have hz : ∀ᶠ y in 𝓝 a.point, h y = 0 →
      y ∈ gaga21_componentCarrier (Quotient.mk (gaga21_componentSetoid V f) a) := by
    filter_upwards [he, gaga21_br_germ_in_carrier hD a] with y hey hy hh
    exact hy (hey.mp hh)
  change (∑ᶠ C : gaga21_GlobalComponent V f,
    if (∀ᶠ y in 𝓝 a.point, h y = 0 → y ∈ gaga21_componentCarrier C)
    then (Quotient.out C).exponents (Quotient.out C).selected else 0) = _
  rw [finsum_eq_single _ (Quotient.mk (gaga21_componentSetoid V f) a)]
  · rw [if_pos hz]
    exact gaga21_multiplicity_invariance_aux hD _ a (Quotient.out_eq _)
  · intro C hC
    apply if_neg
    intro hc
    apply hC
    apply Eq.symm
    apply gaga21_g2_carrier_unique hD a C
    filter_upwards [he, hc] with y hey hy hh
    exact hy (hey.mpr hh)

private theorem gaga21_g2_divisor_decomposition {n k : ℕ}
    {q : (Fin n → ℂ) × ℂ} {f u : (Fin n → ℂ) × ℂ → ℂ}
    {P : Fin k → (Fin n → ℂ) × ℂ → ℂ} {m : Fin k → ℕ}
    (hf : AnalyticAt ℂ f q) (hu : AnalyticAt ℂ u q) (hu0 : u q ≠ 0)
    (hP : ∀ j, AnalyticAt ℂ (P j) q ∧ IsIrreducibleAt (P j) q ∧ 0 < m j)
    (hc : Pairwise (fun j l ↦ IsCoprimeAt (P j) (P l) q))
    (he : f =ᶠ[𝓝 q] fun y ↦ u y * ∏ j, P j y ^ m j) :
    localDivisorAt n f q = ∑ j, m j • Finsupp.single
      (Associates.mk (productAnalyticGermOf (fun y ↦ P j (q + y))
        (gaga21_g2_translate_analytic (hP j).1))) 1 := by
  have hft := gaga21_g2_translate_analytic hf
  simp only [localDivisorAt, hft, ↓reduceDIte]
  apply spec_localDivisor_decomposition hft (gaga21_g2_translate_analytic hu)
    (by simpa only [add_zero] using hu0)
    (fun j ↦ ⟨gaga21_g2_translate_analytic (hP j).1,
      gaga21_g2_translate_irreducible (hP j).2.1, (hP j).2.2⟩)
    (fun j l hjl ↦ gaga21_g2_translate_coprime (hc hjl))
  exact ((continuous_const.add continuous_id).tendsto' 0 q (add_zero q)).eventually he

theorem gaga21_restriction_multiplicity_aux {n : ℕ} {ι : Type} {U : Set ((Fin n → ℂ) × ℂ)}
    {V : ι → Set ((Fin n → ℂ) × ℂ)} {f : ι → (Fin n → ℂ) × ℂ → ℂ}
    (hD : IsLocalDivisorData U V f) (i : ι) (q : (Fin n → ℂ) × ℂ) (hq : q ∈ V i)
    (h : (Fin n → ℂ) × ℂ → ℂ)
    (hh : AnalyticAt ℂ (fun y ↦ h (q + y)) 0) (hi : IsIrreducibleAt h q) :
    gaga21_restrictMultiplicity (gaga21_gluedDivisor V f) q h =
      localDivisorAt n (f i) q (Associates.mk (productAnalyticGermOf (fun y ↦ h (q + y)) hh)) := by
  classical
  have hf := hD.2.2.1 i q hq
  have hhq : AnalyticAt ℂ h q := by
    convert hh.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self q) using 1
    ext y
    simp [Function.comp_def, add_comm]
  by_cases hf0 : f i q = 0
  · obtain ⟨k, u, P, m, hu, hu0, hP, hc, he⟩ :=
      spec_exists_irreducible_decomposition_at hf hf0 (hD.2.2.2.1 i q hq)
    let K := fun j ↦ Associates.mk (productAnalyticGermOf (fun y ↦ P j (q + y))
      (gaga21_g2_translate_analytic (hP j).1))
    let H := Associates.mk (productAnalyticGermOf (fun y ↦ h (q + y)) hh)
    have hdiv := gaga21_g2_divisor_decomposition hf hu hu0 hP hc he
    change localDivisorAt n (f i) q = ∑ j, m j • Finsupp.single (K j) 1 at hdiv
    change gaga21_restrictMultiplicity (gaga21_gluedDivisor V f) q h =
      localDivisorAt n (f i) q H
    by_cases hm : ∃ j, K j = H
    · obtain ⟨j, hj⟩ := hm
      let a : gaga21_LocalFactorOccurrence V f :=
        { chart := i, point := q, mem_chart := hq, count := k, unit := u,
          factors := P, exponents := m, selected := j, unit_analytic := hu,
          unit_ne := hu0, factor_data := hP, coprime := hc, factorization := he,
          selected_zero := (hP j).2.1.1 }
      have ha : AreAssociatedAt h a.factor q :=
        (gaga21_g2_germ_class_iff hh (gaga21_g2_translate_analytic (hP j).1)).mp hj.symm
      have hleft := gaga21_g2_restrict_of_associated hD a h ha
      change gaga21_restrictMultiplicity (gaga21_gluedDivisor V f) q h = m j at hleft
      rw [hleft, hdiv]
      simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      rw [← hj, Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one]
      · intro l _ hlj
        have hne : K l ≠ K j :=
          gaga21_g2_class_ne_of_coprime (hP l).1 (hP j).1 (hP l).2.1 (hc hlj)
        simp only [hne, ↓reduceIte, mul_zero]
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    · have hright : localDivisorAt n (f i) q H = 0 := by
        rw [hdiv]
        simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        apply Finset.sum_eq_zero
        intro j _
        have hj : K j ≠ H := fun hj ↦ hm ⟨j, hj⟩
        simp only [hj, ↓reduceIte, mul_zero]
      rw [hright]
      change (∑ᶠ C : gaga21_GlobalComponent V f,
        if (∀ᶠ y in 𝓝 q, h y = 0 → y ∈ gaga21_componentCarrier C)
        then (Quotient.out C).exponents (Quotient.out C).selected else 0) = 0
      apply finsum_eq_zero_of_forall_eq_zero
      intro C
      apply if_neg
      intro hC
      have hz : ∀ᶠ y in 𝓝 q, h y = 0 → ∃ j, P j y = 0 := by
        filter_upwards [hC, (hD.1 i).mem_nhds hq, he,
          hu.continuousAt.eventually_ne hu0] with y hy hVy hey huy hhy
        have hfy := (spec_mem_localDivisorSupport_iff hD i y hVy).mp
          (gaga21_g2_carrier_support C (hy hhy))
        have hp : ∏ j, P j y ^ m j = 0 :=
          (mul_eq_zero.mp (hey.symm.trans hfy)).resolve_left huy
        obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hp
        exact ⟨j, (pow_eq_zero_iff (Nat.ne_of_gt (hP j).2.2)).mp hj⟩
      obtain ⟨j, hj⟩ := gaga21_g2_irreducible_in_finite_union hhq hi
        (fun j ↦ ⟨(hP j).1, (hP j).2.1⟩) hz
      exact hm ⟨j, ((gaga21_g2_germ_class_iff hh
        (gaga21_g2_translate_analytic (hP j).1)).mpr hj).symm⟩
  · rw [spec_localDivisorAt_eq_zero_of_ne_zero hf hf0, Finsupp.zero_apply]
    change (∑ᶠ C : gaga21_GlobalComponent V f,
      if (∀ᶠ y in 𝓝 q, h y = 0 → y ∈ gaga21_componentCarrier C)
      then (Quotient.out C).exponents (Quotient.out C).selected else 0) = 0
    apply finsum_eq_zero_of_forall_eq_zero
    intro C
    apply if_neg
    intro hC
    exact hf0 ((spec_mem_localDivisorSupport_iff hD i q hq).mp
      (gaga21_g2_carrier_support C (hC.self_of_nhds hi.1)))

private theorem gaga21_crossing_origin_not_regular :
    (0 : (Fin 1 → ℂ) × ℂ) ∉ gaga21_regularSupport
      (fun _ : Fin 2 ↦ (univ : Set ((Fin 1 → ℂ) × ℂ)))
      (fun _ y ↦ y.1 0 * y.2) := by
  rintro ⟨-, h, hh, hh0, hd, hzero⟩
  have hz := hzero
  simp only [localDivisorSupport, mem_iUnion, mem_setOf_eq, mem_univ, true_and,
    exists_const, mul_eq_zero] at hz
  let v₁ : (Fin 1 → ℂ) × ℂ := (fun _ ↦ 1, 0)
  let v₂ : (Fin 1 → ℂ) × ℂ := (0, 1)
  let e₁ : ℂ → (Fin 1 → ℂ) × ℂ := fun t ↦ t • v₁
  let e₂ : ℂ → (Fin 1 → ℂ) × ℂ := fun t ↦ t • v₂
  have he₁ : HasFDerivAt e₁ ((1 : ℂ →L[ℂ] ℂ).smulRight v₁) 0 := by fun_prop
  have he₂ : HasFDerivAt e₂ ((1 : ℂ →L[ℂ] ℂ).smulRight v₂) 0 := by fun_prop
  have hz₁ : (fun t ↦ h (e₁ t)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [he₁.continuousAt.eventually (by simpa [e₁] using hz)] with t ht
    exact ht.mp (Or.inr (by simp [e₁, v₁]))
  have hz₂ : (fun t ↦ h (e₂ t)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [he₂.continuousAt.eventually (by simpa [e₂] using hz)] with t ht
    exact ht.mp (Or.inl (by simp [e₂, v₂]))
  have hd₁ : (fderiv ℂ h 0).comp ((1 : ℂ →L[ℂ] ℂ).smulRight v₁) = 0 := by
    have hh' : HasFDerivAt h (fderiv ℂ h 0) (e₁ 0) := by
      simpa [e₁] using hh.differentiableAt.hasFDerivAt
    have hc := hh'.comp 0 he₁
    have hc' : HasFDerivAt (fun t ↦ h (e₁ t))
        ((fderiv ℂ h 0).comp ((1 : ℂ →L[ℂ] ℂ).smulRight v₁)) 0 := by
      change HasFDerivAt (h ∘ e₁) _ 0
      exact hc
    exact (hc'.congr_of_eventuallyEq hz₁.symm).unique
      (hasFDerivAt_const (x := 0) (c := (0 : ℂ)))
  have hd₂ : (fderiv ℂ h 0).comp ((1 : ℂ →L[ℂ] ℂ).smulRight v₂) = 0 := by
    have hh' : HasFDerivAt h (fderiv ℂ h 0) (e₂ 0) := by
      simpa [e₂] using hh.differentiableAt.hasFDerivAt
    have hc := hh'.comp 0 he₂
    have hc' : HasFDerivAt (fun t ↦ h (e₂ t))
        ((fderiv ℂ h 0).comp ((1 : ℂ →L[ℂ] ℂ).smulRight v₂)) 0 := by
      change HasFDerivAt (h ∘ e₂) _ 0
      exact hc
    exact (hc'.congr_of_eventuallyEq hz₂.symm).unique
      (hasFDerivAt_const (x := 0) (c := (0 : ℂ)))
  apply hd
  apply ContinuousLinearMap.ext
  rintro ⟨z, w⟩
  have h1 := DFunLike.congr_fun hd₁ (z 0)
  have h2 := DFunLike.congr_fun hd₂ w
  have hzfun : z = fun _ ↦ z 0 := by
    funext i
    fin_cases i
    rfl
  rw [hzfun] at h1
  rw [hzfun]
  have h1' : (fderiv ℂ h 0) ((fun _ ↦ z 0), 0) = 0 := by
    rw [← show (z 0 • v₁) = ((fun _ ↦ z 0), 0) by ext <;> simp [v₁]]
    simpa using h1
  have h2' : (fderiv ℂ h 0) (0, w) = 0 := by
    simpa [v₂] using h2
  rw [show ((fun _ ↦ z 0), w) = ((fun _ ↦ z 0), 0) + (0, w) by ext <;> simp,
    map_add, h1', h2', add_zero]
  rfl

private theorem gaga21_crossing_occurrence_associated
    (a : gaga21_LocalFactorOccurrence
      (fun _ : Fin 2 ↦ (univ : Set ((Fin 1 → ℂ) × ℂ)))
      (fun _ y ↦ y.1 0 * y.2)) :
    ∃ l : Fin 2, AreAssociatedAt a.factor (gaga17_crossingFactors l) a.point := by
  let s : (Fin 1 → ℂ) × ℂ → ℂ := fun y ↦
    a.unit y * (a.factors a.selected y ^ (a.exponents a.selected - 1)) *
      ∏ j ∈ Finset.univ.erase a.selected, a.factors j y ^ a.exponents j
  have hs : AnalyticAt ℂ s a.point := by
    have hp : AnalyticAt ℂ (fun y ↦
        ∏ j ∈ Finset.univ.erase a.selected, a.factors j y ^ a.exponents j) a.point :=
      by
        convert Finset.analyticAt_prod (Finset.univ.erase a.selected)
          (fun j _ ↦ (a.factor_data j).1.pow (a.exponents j)) using 1
        ext y
        simp
    exact (a.unit_analytic.mul
      ((a.factor_data a.selected).1.pow (a.exponents a.selected - 1))).mul hp
  have hdiv : (fun y ↦ y.1 0 * y.2) =ᶠ[nhds a.point] fun y ↦ a.factor y * s y := by
    filter_upwards [a.factorization] with y hy
    rw [hy]
    simp only [gaga21_LocalFactorOccurrence.factor, s]
    rw [Finset.prod_eq_mul_prod_diff_singleton a.selected _ (by simp)]
    rw [← mul_pow_sub_one (a.factor_data a.selected).2.2.ne']
    simp only [Finset.sdiff_singleton_eq_erase]
    ring
  have hcross : (fun y : (Fin 1 → ℂ) × ℂ ↦ y.1 0 * y.2) =ᶠ[nhds a.point]
      fun y ↦ (1 : ℂ) * ∏ l : Fin 2, gaga17_crossingFactors l y ^ (1 : ℕ) :=
    Eventually.of_forall fun y ↦ by simp [gaga17_crossingFactors, Fin.prod_univ_two]
  obtain ⟨l, c, hc, hl⟩ := gaga17_prime_divides_factor
    (a.factor_data a.selected).1 (a.factor_data a.selected).2.1 hs hdiv
    analyticAt_const one_ne_zero
    (fun l ↦ gaga17_crossing_data.2.1 l a.point (mem_univ _))
    hcross
  exact ⟨l, gaga17_associated_of_irreducible_divides
    (a.factor_data a.selected).1 (a.factor_data a.selected).2.1
    (gaga17_crossing_data.2.1 l a.point (mem_univ _))
    (by
      fin_cases l
      · have hp : a.point.1 = 0 := by
          funext i
          fin_cases i
          have hz := hl.self_of_nhds
          change a.point.1 0 = a.factor a.point * c a.point at hz
          have ha0 : a.factor a.point = 0 := a.selected_zero
          change a.point.1 0 = 0
          rw [ha0, zero_mul] at hz
          exact hz
        rw [show a.point = (0, a.point.2) by ext i <;> simp [hp]]
        exact gaga17_crossing_data.2.2.2.2 a.point.2
      · simpa [gaga17_crossingFactors] using
          (gaga17_axis_power_data 1 1 (by decide)).2 a.point
            (by
              have hz := hl.self_of_nhds
              simpa [gaga17_crossingFactors, a.selected_zero] using hz))
    hc hl⟩

private theorem gaga21_crossing_axis_regular (l : Fin 2) :
    let R : Set ((Fin 1 → ℂ) × ℂ) :=
      if l = 0 then {q | q.1 0 = 0 ∧ q ≠ 0} else {q | q.2 = 0 ∧ q ≠ 0}
    IsConnected R ∧ R ⊆ gaga21_regularSupport
      (fun _ : Fin 2 ↦ (univ : Set ((Fin 1 → ℂ) × ℂ)))
      (fun _ y ↦ y.1 0 * y.2) := by
  fin_cases l
  · dsimp
    let e : ℂ → (Fin 1 → ℂ) × ℂ := fun t ↦ (0, t)
    have he : Continuous e := continuous_const.prodMk continuous_id
    have hconn : IsConnected (e '' ({0}ᶜ : Set ℂ)) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).image e he.continuousOn
    have hR : {q : (Fin 1 → ℂ) × ℂ | q.1 0 = 0 ∧ q ≠ 0} =
        e '' ({0}ᶜ : Set ℂ) := by
      ext q
      constructor
      · rintro ⟨hq, hq0⟩
        refine ⟨q.2, ?_, ?_⟩
        · intro hq2
          have hq2' : q.2 = 0 := by simpa using hq2
          apply hq0
          apply Prod.ext
          · funext i
            fin_cases i
            exact hq
          · exact hq2'
        · apply Prod.ext
          · funext i
            fin_cases i
            exact hq.symm
          · rfl
      · rintro ⟨t, ht, rfl⟩
        refine ⟨by simp [e], ?_⟩
        intro hzero
        have : t = 0 := by simpa [e] using congrArg Prod.snd hzero
        exact ht (by simpa [this])
    rw [hR]
    refine ⟨hconn, ?_⟩
    rintro q ⟨t, ht, rfl⟩
    have ht0 : t ≠ 0 := by simpa using ht
    refine ⟨⟨0, mem_univ _, by simp [e]⟩, (fun y ↦ y.1 0), ?_, by simp [e], ?_, ?_⟩
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ)
        (i := (0 : Fin 1))).analyticAt _).comp analyticAt_fst
    · have hd : HasFDerivAt (fun y : (Fin 1 → ℂ) × ℂ ↦ y.1 0)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ)
            (i := (0 : Fin 1))).comp
            (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)) (e t) := by fun_prop
      rw [hd.fderiv]
      intro hz
      have := congrArg (fun L : ((Fin 1 → ℂ) × ℂ) →L[ℂ] ℂ ↦ L (fun _ ↦ 1, 0)) hz
      simpa using this
    · filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds ht0] with y hy
      simp only [localDivisorSupport, mem_iUnion, mem_setOf_eq, mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩
        exact (mul_eq_zero.mp h).resolve_right hy
      · intro h
        exact ⟨0, by simp [h]⟩
  · dsimp
    let e : ℂ → (Fin 1 → ℂ) × ℂ := fun t ↦ (fun _ ↦ t, 0)
    have he : Continuous e := (continuous_pi fun _ ↦ continuous_id).prodMk continuous_const
    have hconn : IsConnected (e '' ({0}ᶜ : Set ℂ)) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).image e he.continuousOn
    have hR : {q : (Fin 1 → ℂ) × ℂ | q.2 = 0 ∧ q ≠ 0} =
        e '' ({0}ᶜ : Set ℂ) := by
      ext q
      constructor
      · rintro ⟨hq, hq0⟩
        refine ⟨q.1 0, ?_, ?_⟩
        · intro hq1
          apply hq0
          apply Prod.ext
          · funext i
            fin_cases i
            exact hq1
          · exact hq
        · apply Prod.ext
          · funext i
            fin_cases i
            rfl
          · exact hq.symm
      · rintro ⟨t, ht, rfl⟩
        refine ⟨by simp [e], ?_⟩
        intro hzero
        have : t = 0 := by
          have := congrArg (fun q : (Fin 1 → ℂ) × ℂ ↦ q.1 0) hzero
          simpa [e] using this
        exact ht (by simpa [this])
    rw [hR]
    refine ⟨hconn, ?_⟩
    rintro q ⟨t, ht, rfl⟩
    have ht0 : t ≠ 0 := by simpa using ht
    refine ⟨⟨0, mem_univ _, by simp [e]⟩, (fun y ↦ y.2), analyticAt_snd, by simp [e], ?_, ?_⟩
    · have hd : HasFDerivAt (fun y : (Fin 1 → ℂ) × ℂ ↦ y.2)
          (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ) (e t) := by fun_prop
      rw [hd.fderiv]
      intro hz
      have := congrArg (fun L : ((Fin 1 → ℂ) × ℂ) →L[ℂ] ℂ ↦ L (0, 1)) hz
      simpa using this
    · have hfst : Continuous (fun y : (Fin 1 → ℂ) × ℂ ↦ y.1 0) := by fun_prop
      filter_upwards [(isOpen_ne.preimage hfst).mem_nhds ht0] with y hy
      simp only [localDivisorSupport, mem_iUnion, mem_setOf_eq, mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩
        exact (mul_eq_zero.mp h).resolve_left hy
      · intro h
        exact ⟨0, by simp [h]⟩

private theorem gaga21_crossing_continuation_of_associated
    (a : gaga21_LocalFactorOccurrence
      (fun _ : Fin 2 ↦ (univ : Set ((Fin 1 → ℂ) × ℂ)))
      (fun _ y ↦ y.1 0 * y.2)) (l : Fin 2)
    (ha : AreAssociatedAt a.factor (gaga17_crossingFactors l) a.point) :
    gaga21_continuation a (gaga21_crossingOccurrence l l) := by
  let R : Set ((Fin 1 → ℂ) × ℂ) :=
    if l = 0 then {q | q.1 0 = 0 ∧ q ≠ 0} else {q | q.2 = 0 ∧ q ≠ 0}
  refine ⟨R, (gaga21_crossing_axis_regular l).1,
    (gaga21_crossing_axis_regular l).2, ?_, ?_⟩
  · obtain ⟨u, hu, hu0, hau⟩ := ha
    filter_upwards [hau, hu.continuousAt.eventually_ne hu0] with y hy huy hzero hreg
    have hcoord : gaga17_crossingFactors l y = 0 := by
      rw [hy] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left huy
    have hy0 : y ≠ 0 := by
      intro hyzero
      subst y
      exact gaga21_crossing_origin_not_regular hreg
    fin_cases l
    · exact ⟨by simpa [R, gaga17_crossingFactors] using hcoord, hy0⟩
    · exact ⟨by simpa [R, gaga17_crossingFactors] using hcoord, hy0⟩
  · exact Eventually.of_forall fun y hzero hreg ↦ by
      have hy0 : y ≠ 0 := by
        intro hyzero
        subst y
        exact gaga21_crossing_origin_not_regular hreg
      fin_cases l
      · exact ⟨by simpa [R, gaga21_LocalFactorOccurrence.factor,
            gaga21_crossingOccurrence, gaga17_crossingFactors] using hzero, hy0⟩
      · exact ⟨by simpa [R, gaga21_LocalFactorOccurrence.factor,
            gaga21_crossingOccurrence, gaga17_crossingFactors] using hzero, hy0⟩

theorem gaga21_crossing_classes_aux :
    Quotient.mk (gaga21_componentSetoid _ _) (gaga21_crossingOccurrence 0 0) ≠
      Quotient.mk (gaga21_componentSetoid _ _) (gaga21_crossingOccurrence 1 1) ∧
    ∀ C : gaga21_GlobalComponent
      (fun _ : Fin 2 ↦ (univ : Set ((Fin 1 → ℂ) × ℂ)))
      (fun _ y ↦ y.1 0 * y.2),
      C = Quotient.mk (gaga21_componentSetoid _ _) (gaga21_crossingOccurrence 0 0) ∨
      C = Quotient.mk (gaga21_componentSetoid _ _) (gaga21_crossingOccurrence 1 1) := by
  let V := fun _ : Fin 2 ↦ (univ : Set ((Fin 1 → ℂ) × ℂ))
  let f := fun _ : Fin 2 ↦ fun y : (Fin 1 → ℂ) × ℂ ↦ y.1 0 * y.2
  have hD : IsLocalDivisorData (univ : Set ((Fin 1 → ℂ) × ℂ)) V f := by
    refine ⟨fun _ ↦ isOpen_univ, iUnion_const _,
      fun _ ↦ gaga17_crossing_data.1.2.2.1 (),
      fun _ ↦ gaga17_crossing_data.1.2.2.2.1 (), ?_⟩
    intro i j q _
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
      Eventually.of_forall fun _ ↦ by simp [f]⟩
  let b0 : gaga21_LocalFactorOccurrence V f := {
    chart := 0
    point := (0, 1)
    mem_chart := mem_univ _
    count := 1
    unit := fun y ↦ y.2
    factors := fun _ y ↦ y.1 0
    exponents := fun _ ↦ 1
    selected := 0
    unit_analytic := analyticAt_snd
    unit_ne := one_ne_zero
    factor_data := fun _ ↦ ⟨
      gaga17_crossing_data.2.1 0 _ (mem_univ _),
      gaga17_crossing_data.2.2.2.2 1, Nat.zero_lt_one⟩
    coprime := fun i j h ↦ (h (Subsingleton.elim i j)).elim
    factorization := Eventually.of_forall fun y ↦ by simp [V, f, mul_comm]
    selected_zero := rfl }
  let b1 : gaga21_LocalFactorOccurrence V f := {
    chart := 0
    point := (fun _ ↦ 1, 0)
    mem_chart := mem_univ _
    count := 1
    unit := fun y ↦ y.1 0
    factors := fun _ y ↦ y.2
    exponents := fun _ ↦ 1
    selected := 0
    unit_analytic := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ)
      (i := (0 : Fin 1))).analyticAt _).comp analyticAt_fst
    unit_ne := one_ne_zero
    factor_data := fun _ ↦ ⟨analyticAt_snd,
      (gaga17_axis_power_data 1 1 (by decide)).2 _ rfl, Nat.zero_lt_one⟩
    coprime := fun i j h ↦ (h (Subsingleton.elim i j)).elim
    factorization := Eventually.of_forall fun y ↦ by simp [V, f]
    selected_zero := rfl }
  constructor
  · intro heq
    have hb0 : Quotient.mk (gaga21_componentSetoid V f) b0 =
        Quotient.mk (gaga21_componentSetoid V f) (gaga21_crossingOccurrence 0 0) := by
      apply gaga21_quotient_eq_of_continuation
      apply gaga21_crossing_continuation_of_associated b0 0
      exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
        Eventually.of_forall fun _ ↦ by
          simp [b0, gaga21_LocalFactorOccurrence.factor, gaga17_crossingFactors]⟩
    have hb1 : Quotient.mk (gaga21_componentSetoid V f) b1 =
        Quotient.mk (gaga21_componentSetoid V f) (gaga21_crossingOccurrence 1 1) := by
      apply gaga21_quotient_eq_of_continuation
      apply gaga21_crossing_continuation_of_associated b1 1
      exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
        Eventually.of_forall fun _ ↦ by
          simp [b1, gaga21_LocalFactorOccurrence.factor, gaga17_crossingFactors]⟩
    let C : gaga21_GlobalComponent V f :=
      Quotient.mk (gaga21_componentSetoid V f) (gaga21_crossingOccurrence 0 0)
    let S := gaga21_regularSupport V f ∩ gaga21_componentCarrier C
    have hconn : IsConnected S := (gaga21_carrier_regular_connected_aux hD C).1
    let A : Set ((Fin 1 → ℂ) × ℂ) := {q | q.1 0 = 0}
    let B : Set ((Fin 1 → ℂ) × ℂ) := {q | q.2 = 0}
    have hSA : ((0, 1) : (Fin 1 → ℂ) × ℂ) ∈ S ∩ A := by
      refine ⟨⟨(gaga21_crossing_axis_regular 0).2 ⟨rfl, by simp⟩, ?_⟩, rfl⟩
      exact ⟨b0, hb0, rfl⟩
    have hSB : (((fun _ ↦ 1), 0) : (Fin 1 → ℂ) × ℂ) ∈ S ∩ B := by
      refine ⟨⟨(gaga21_crossing_axis_regular 1).2 ⟨rfl, ?_⟩, ?_⟩, rfl⟩
      · intro h
        have := congrFun (congrArg Prod.fst h) 0
        simp at this
      exact ⟨b1, hb1.trans heq.symm, rfl⟩
    have hsub : S ⊆ A ∪ B := by
      rintro q ⟨hreg, -⟩
      rcases hreg.1 with ⟨i, -, hi⟩
      exact (mul_eq_zero.mp hi).imp (fun h ↦ h) (fun h ↦ h)
    have hinter : S ∩ (A ∩ B) = ∅ := by
      ext q
      constructor
      · rintro ⟨⟨hreg, -⟩, ha, hb⟩
        have hq : q = 0 := by
          apply Prod.ext
          · funext i
            fin_cases i
            exact ha
          · exact hb
        subst q
        exact (gaga21_crossing_origin_not_regular hreg).elim
      · simp
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected)
        A B (isClosed_eq (by fun_prop) continuous_const)
        (isClosed_eq continuous_snd continuous_const) hsub hinter with h | h
    · have hz := h hSB.1
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [A] using hz)
    · have hw := h hSA.1
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [B] using hw)
  · intro C
    refine Quotient.inductionOn C fun a ↦ ?_
    obtain ⟨l, hl⟩ := gaga21_crossing_occurrence_associated a
    have hq := gaga21_quotient_eq_of_continuation
      (gaga21_crossing_continuation_of_associated a l hl)
    fin_cases l
    · exact Or.inl hq
    · exact Or.inr hq

theorem gaga21_axis_classes_aux (n : ℕ) :
    ∀ C : gaga21_GlobalComponent
      (fun _ : Unit ↦ (univ : Set ((Fin n → ℂ) × ℂ))) (fun _ y ↦ y.2),
      C = Quotient.mk (gaga21_componentSetoid _ _) (gaga21_axisOccurrence n 0 rfl) := by
  intro C
  refine Quotient.inductionOn C fun a ↦ Quotient.sound ?_
  apply Relation.EqvGen.rel
  let R : Set ((Fin n → ℂ) × ℂ) := {q | q.2 = 0}
  have hRconn : IsConnected R := by
    have hconn : IsConnected (range (fun x : Fin n → ℂ ↦ (x, (0 : ℂ)))) :=
      isConnected_range (continuous_id.prodMk continuous_const)
    rw [show R = range (fun x : Fin n → ℂ ↦ (x, 0)) by
      ext q
      constructor
      · intro hq
        change q.2 = 0 at hq
        exact ⟨q.1, Prod.ext rfl hq.symm⟩
      · rintro ⟨x, rfl⟩
        rfl]
    exact hconn
  have hRreg : R ⊆ gaga21_regularSupport
      (fun _ : Unit ↦ (univ : Set ((Fin n → ℂ) × ℂ))) (fun _ y ↦ y.2) := by
    intro q hq
    refine ⟨⟨(), mem_univ _, hq⟩, (fun y ↦ y.2), analyticAt_snd, hq, ?_, ?_⟩
    · have hd : HasFDerivAt (fun y : (Fin n → ℂ) × ℂ ↦ y.2)
          (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ) q := by fun_prop
      rw [hd.fderiv]
      intro hz
      have := congrArg (fun L : ((Fin n → ℂ) × ℂ) →L[ℂ] ℂ ↦ L (0, 1)) hz
      simpa using this
    · exact Eventually.of_forall fun y ↦ by
        simp only [localDivisorSupport, mem_iUnion, mem_setOf_eq, mem_univ, true_and]
        constructor
        · rintro ⟨_, hy⟩
          exact hy
        · intro hy
          exact ⟨(), hy⟩
  refine ⟨R, hRconn, hRreg, ?_, ?_⟩
  · filter_upwards [a.factorization] with y hy hzero _
    change y.2 = 0
    rw [hy]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ a.selected)
    change a.factors a.selected y = 0 at hzero
    rw [hzero]
    exact zero_pow (a.factor_data a.selected).2.2.ne'
  · exact Eventually.of_forall fun y hy _ ↦ hy

theorem gaga21_node_data_aux  :
    IsLocalDivisorData (univ : Set ((Fin 1 → ℂ) × ℂ))
      (fun _ : Unit ↦ univ) (fun _ ↦ gaga21_node) := by
  have hx : ∀ q : (Fin 1 → ℂ) × ℂ, AnalyticAt ℂ (fun y ↦ y.1 0) q := fun q ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 0).analyticAt q.1).comp
      analyticAt_fst
  have han : AnalyticOnNhd ℂ gaga21_node univ := fun q _ ↦
    (analyticAt_snd.pow 2).sub (((hx q).pow 2).mul ((hx q).add analyticAt_const))
  refine ⟨fun _ ↦ isOpen_univ, iUnion_const _, fun _ ↦ han, ?_, ?_⟩
  · intro _ q _ hzero
    have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ q) hzero
    have hone := hall (mem_univ (0, 1))
    norm_num [gaga21_node] at hone
  · intro _ _ q _
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
      Eventually.of_forall fun _ ↦ by simp⟩

private theorem gaga21_node_parameter_domain_connected :
    IsConnected ({1, -1} : Set ℂ)ᶜ := by
  apply Set.Countable.isConnected_compl_of_one_lt_rank
  · rw [Complex.rank_real_complex]
    norm_num
  · exact Set.toFinite _ |>.countable

def gaga21_nodeNormalization (t : ℂ) : (Fin 1 → ℂ) × ℂ :=
  (fun _ ↦ t ^ 2 - 1, t * (t ^ 2 - 1))

private theorem gaga21_node_support_iff (p : (Fin 1 → ℂ) × ℂ) :
    p ∈ localDivisorSupport (fun _ : Unit ↦ univ) (fun _ ↦ gaga21_node) ↔
      gaga21_node p = 0 := by
  exact spec_mem_localDivisorSupport_iff gaga21_node_data_aux () p (mem_univ _)

private theorem gaga21_nodeNormalization_zero (t : ℂ) :
    gaga21_node (gaga21_nodeNormalization t) = 0 := by
  simp only [gaga21_nodeNormalization, gaga21_node]
  ring

private theorem gaga21_node_zero_parametrized (p : (Fin 1 → ℂ) × ℂ)
    (hp : gaga21_node p = 0) (hp0 : p ≠ 0) :
    ∃ t ∈ ({1, -1} : Set ℂ)ᶜ, gaga21_nodeNormalization t = p := by
  have hx : p.1 0 ≠ 0 := by
    intro hx
    have hy : p.2 = 0 := by
      have : p.2 ^ 2 = 0 := by simpa [gaga21_node, hx] using hp
      simpa [pow_two] using (mul_self_eq_zero.mp (by simpa [pow_two] using this))
    apply hp0
    apply Prod.ext
    · funext i
      simp [hx, Fin.eq_zero i]
    · exact hy
  let t : ℂ := p.2 / p.1 0
  have ht_sq : t ^ 2 = p.1 0 + 1 := by
    dsimp [t]
    simp only [gaga21_node] at hp
    field_simp [hx]
    linear_combination hp
  have heq : gaga21_nodeNormalization t = p := by
    ext i
    · simp only [gaga21_nodeNormalization]
      rw [ht_sq]
      simp [Fin.eq_zero i]
    · simp only [gaga21_nodeNormalization]
      rw [ht_sq]
      dsimp [t]
      field_simp [hx]
      ring
  refine ⟨t, ?_, heq⟩
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · intro ht
    apply hp0
    rw [← heq, ht]
    apply Prod.ext
    · funext i
      simp [gaga21_nodeNormalization]
    · simp [gaga21_nodeNormalization]
  · intro ht
    apply hp0
    rw [← heq, ht]
    apply Prod.ext
    · funext i
      simp [gaga21_nodeNormalization]
    · simp [gaga21_nodeNormalization]

def gaga21_nodeCoordinates :
    ((Fin 1 → ℂ) × ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := (Equiv.prodComm _ _).trans
        (Fin.snocEquiv (fun _ : Fin 2 ↦ ℂ))
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> rfl
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> rfl }

private theorem gaga21_irreducible_comp_coordinates_iff
    (f : (Fin 2 → ℂ) → ℂ) :
    IsIrreducibleAt (fun z ↦ f (gaga21_nodeCoordinates z)) 0 ↔
      IsIrreducibleAt f 0 := by
  let L := gaga21_nodeCoordinates
  constructor
  · intro hf
    refine ⟨by simpa using hf.1, ?_⟩
    intro a b ha hb hab
    have ha' := ha.comp_of_eq (L.analyticAt 0) (by simp)
    have hb' := hb.comp_of_eq (L.analyticAt 0) (by simp)
    have hL : Tendsto L (𝓝 (0 : (Fin 1 → ℂ) × ℂ)) (𝓝 (0 : Fin 2 → ℂ)) := by
      rw [← map_zero L]
      exact L.continuous.continuousAt
    have hab' : (fun z ↦ f (L z)) =ᶠ[𝓝 0] fun z ↦ a (L z) * b (L z) :=
      hL.eventually hab |>.mono fun z hz ↦ by simpa using hz
    simpa [L] using hf.2 (fun z ↦ a (L z)) (fun z ↦ b (L z)) ha' hb' hab'
  · intro hf
    refine ⟨by simpa using hf.1, ?_⟩
    intro a b ha hb hab
    have ha' := ha.comp_of_eq (L.symm.analyticAt 0) (by simp)
    have hb' := hb.comp_of_eq (L.symm.analyticAt 0) (by simp)
    have hLi : Tendsto L.symm (𝓝 (0 : Fin 2 → ℂ))
        (𝓝 (0 : (Fin 1 → ℂ) × ℂ)) := by
      change ContinuousAt L.symm 0
      exact L.symm.continuous.continuousAt
    have hab' : f =ᶠ[𝓝 0] fun z ↦ a (L.symm z) * b (L.symm z) :=
      hLi.eventually hab |>.mono fun z hz ↦ by simpa [L] using hz
    exact hf.2 (fun z ↦ a (L.symm z)) (fun z ↦ b (L.symm z)) ha' hb' hab'

private theorem gaga21_node_two_factors :
    ∃ P : Fin 2 → ((Fin 1 → ℂ) × ℂ) → ℂ,
      (∀ j, AnalyticAt ℂ (P j) 0 ∧ IsIrreducibleAt (P j) 0 ∧ P j 0 = 0) ∧
      Pairwise (fun j k ↦ IsCoprimeAt (P j) (P k) 0) ∧
      gaga21_node =ᶠ[𝓝 0] fun z ↦ ∏ j, P j z := by
  let L := gaga21_nodeCoordinates
  obtain ⟨s, hs, hs0, -, hfac, hm, hp, -⟩ :=
    AnalyticDivisorAlgebraic18.gaga18_node_factorization
  let P : Fin 2 → ((Fin 1 → ℂ) × ℂ) → ℂ := fun j z ↦
    if j = 0 then (L z) 1 - (L z) 0 * s (L z)
    else (L z) 1 + (L z) 0 * s (L z)
  have hL0 : L (0 : (Fin 1 → ℂ) × ℂ) = 0 := map_zero L
  have hPa (j) : AnalyticAt ℂ (P j) 0 := by
    have h0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt 0
    have h1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt 0
    fin_cases j
    · change AnalyticAt ℂ ((fun z ↦ z 1 - z 0 * s z) ∘ L) 0
      exact (h1.sub (h0.mul hs)).comp_of_eq (L.analyticAt 0) hL0
    · change AnalyticAt ℂ ((fun z ↦ z 1 + z 0 * s z) ∘ L) 0
      exact (h1.add (h0.mul hs)).comp_of_eq (L.analyticAt 0) hL0
  have hPi (j) : IsIrreducibleAt (P j) 0 := by
    fin_cases j
    · simpa [P, hL0] using
        (gaga21_irreducible_comp_coordinates_iff
          (fun z ↦ z 1 - z 0 * s z)).2 hm
    · simpa [P, hL0] using
        (gaga21_irreducible_comp_coordinates_iff
          (fun z ↦ z 1 + z 0 * s z)).2 hp
  refine ⟨P, fun j ↦ ⟨hPa j, hPi j, ?_⟩, ?_, ?_⟩
  · fin_cases j <;> simp [P, hL0, hs0]
  · intro j k hjk
    let Dx : ((Fin 1 → ℂ) × ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).comp
        (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)
    let Dy : ((Fin 1 → ℂ) × ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ
    have hmD : HasFDerivAt (P 0) (Dy - Dx) 0 := by
      have h : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z 1 - z 0 * s z)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) -
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)) 0 := by
        have h0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt (x := 0)
        have h1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt (x := 0)
        have hsD := hs.differentiableAt.hasFDerivAt
        convert h1.sub (h0.mul hsD) using 1 <;> ext z <;> simp [hs0]
      have h' : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z 1 - z 0 * s z)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) -
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0))
          (L 0) := by simpa only [hL0] using h
      have hc := h'.comp 0 L.hasFDerivAt
      convert hc using 1 <;> first | rfl | (ext z; simp [P, Dx, Dy, L,
        gaga21_nodeCoordinates, Fin.snoc_apply_zero])
    have hpD : HasFDerivAt (P 1) (Dy + Dx) 0 := by
      have h : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z 1 + z 0 * s z)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) +
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0)) 0 := by
        have h0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).hasFDerivAt (x := 0)
        have h1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt (x := 0)
        have hsD := hs.differentiableAt.hasFDerivAt
        convert h1.add (h0.mul hsD) using 1 <;> ext z <;> simp [hs0]
      have h' : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z 1 + z 0 * s z)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) +
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0))
          (L 0) := by simpa only [hL0] using h
      have hc := h'.comp 0 L.hasFDerivAt
      convert hc using 1 <;> first | rfl | (ext z; simp [P, Dx, Dy, L,
        gaga21_nodeCoordinates, Fin.snoc_apply_zero])
    have hnot01 : ¬ AreAssociatedAt (P 0) (P 1) 0 := by
      rintro ⟨u, hu, hu0, hassoc⟩
      have hprod := hu.differentiableAt.hasFDerivAt.mul hpD
      have hd := hassoc.fderiv_eq (𝕜 := ℂ)
      rw [hmD.fderiv] at hd
      change HasFDerivAt (fun x ↦ u x * P 1 x) _ 0 at hprod
      rw [hprod.fderiv] at hd
      have he := congrArg (fun D : ((Fin 1 → ℂ) × ℂ) →L[ℂ] ℂ ↦ D (0, 1)) hd
      have he' := congrArg (fun D : ((Fin 1 → ℂ) × ℂ) →L[ℂ] ℂ ↦
        D (fun _ ↦ 1, 0)) hd
      have hpzero : P 1 0 = 0 := by simp [P, hL0, hs0]
      simp only [hpzero, zero_smul, add_zero, Dx, Dy, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.zero_apply,
        smul_eq_mul, mul_one, mul_zero, sub_zero, zero_add, zero_sub] at he he'
      rw [← he] at he'
      norm_num at he'
    have hnot : ¬ AreAssociatedAt (P j) (P k) 0 := by
      fin_cases j <;> fin_cases k <;> try contradiction
      · exact hnot01
      · rintro ⟨u, hu, hu0, h⟩
        apply hnot01
        refine ⟨fun z ↦ (u z)⁻¹, hu.inv hu0, inv_ne_zero hu0, ?_⟩
        filter_upwards [h, hu.continuousAt.eventually_ne hu0] with z hz huz
        calc
          P 0 z = (u z)⁻¹ * (u z * P 0 z) := by
            rw [← mul_assoc, inv_mul_cancel₀ huz, one_mul]
          _ = (u z)⁻¹ * P 1 z := congrArg (fun w ↦ (u z)⁻¹ * w) hz.symm
    rintro ⟨q, r, t, hq, hr, ht, hq0, hj, hk⟩
    have hr0 : r 0 ≠ 0 := (hPi j).2 q r hq hr hj |>.resolve_left (fun h ↦ h hq0)
    have ht0 : t 0 ≠ 0 := (hPi k).2 q t hq ht hk |>.resolve_left (fun h ↦ h hq0)
    apply hnot
    refine ⟨fun z ↦ r z / t z, hr.div ht ht0, div_ne_zero hr0 ht0, ?_⟩
    filter_upwards [hj, hk, ht.continuousAt.eventually_ne ht0] with z hjz hkz htz
    rw [hjz, hkz]
    field_simp
  · have hT : Tendsto L (𝓝 (0 : (Fin 1 → ℂ) × ℂ)) (𝓝 (0 : Fin 2 → ℂ)) := by
      rw [← map_zero L]
      exact L.continuous.continuousAt
    filter_upwards [hT.eventually hfac] with z hz
    have h0 : (L z) 0 = z.1 0 := by rfl
    have h1 : (L z) 1 = z.2 := by rfl
    simpa [gaga21_node, AnalyticDivisorAlgebraic18.gaga18_node, P,
      Fin.prod_univ_two, h0, h1, add_comm] using hz

private theorem gaga21_node_nonzero_regular (p : (Fin 1 → ℂ) × ℂ)
    (hp : gaga21_node p = 0) (hp0 : p ≠ 0) :
    p ∈ gaga21_regularSupport (fun _ : Unit ↦ univ) (fun _ ↦ gaga21_node) := by
  have hx : AnalyticAt ℂ (fun y : (Fin 1 → ℂ) × ℂ ↦ y.1 0) p :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 0).analyticAt p.1).comp
      analyticAt_fst
  have han : AnalyticAt ℂ gaga21_node p :=
    (analyticAt_snd.pow 2).sub ((hx.pow 2).mul (hx.add analyticAt_const))
  refine ⟨(gaga21_node_support_iff p).2 hp, gaga21_node, han, hp, ?_, ?_⟩
  · intro hd
    have hxFD : HasFDerivAt (fun y : (Fin 1 → ℂ) × ℂ ↦ y.1 0)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).comp
          (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)) p :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).hasFDerivAt).comp
        p (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ).hasFDerivAt
    have hyFD : HasFDerivAt (fun y : (Fin 1 → ℂ) × ℂ ↦ y.2)
        (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ) p :=
      (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ).hasFDerivAt
    have hFD := (hyFD.pow 2).sub
      ((hxFD.pow 2).mul (hxFD.add_const (1 : ℂ)))
    have hfun : ((fun x : (Fin 1 → ℂ) × ℂ ↦ x.2 ^ 2) -
        (fun x ↦ x.1 0 ^ 2) * fun x ↦ x.1 0 + 1) = gaga21_node := by
      funext z
      rfl
    rw [hfun] at hFD
    rw [hFD.fderiv] at hd
    have hdy := congrArg (fun D : ((Fin 1 → ℂ) × ℂ) →L[ℂ] ℂ ↦ D (0, 1)) hd
    have hdx := congrArg (fun D : ((Fin 1 → ℂ) × ℂ) →L[ℂ] ℂ ↦
      D (fun _ ↦ 1, 0)) hd
    simp only [sub_apply, add_apply, smul_apply, zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.zero_apply, smul_eq_mul, mul_zero,
      mul_one, sub_zero, add_zero, Nat.reduceSub, pow_one, two_nsmul] at hdy hdx
    have hy : p.2 = 0 := by linear_combination (1 / 2 : ℂ) * hdy
    have hx0 : p.1 0 = 0 ∨ p.1 0 = -1 := by
      have hp' : p.1 0 ^ 2 * (p.1 0 + 1) = 0 := by
        simp only [gaga21_node] at hp
        rw [hy] at hp
        norm_num at hp ⊢
        exact hp
      rcases mul_eq_zero.mp hp' with h | h
      · left
        simpa using h
      · right
        linear_combination h
    rcases hx0 with hx0 | hx1
    · apply hp0
      apply Prod.ext
      · funext i
        simpa [Fin.eq_zero i] using hx0
      · exact hy
    · rw [hx1] at hdx
      norm_num at hdx
  · exact Eventually.of_forall fun y ↦ gaga21_node_support_iff y

private theorem gaga21_node_origin_not_regular :
    (0 : (Fin 1 → ℂ) × ℂ) ∉
      gaga21_regularSupport (fun _ : Unit ↦ univ) (fun _ ↦ gaga21_node) := by
  rintro ⟨-, h, hh, hh0, hder, hzero⟩
  have hν1 : gaga21_nodeNormalization (1 : ℂ) = 0 := by
    apply Prod.ext
    · funext i
      simp [gaga21_nodeNormalization]
    · simp [gaga21_nodeNormalization]
  have hνm1 : gaga21_nodeNormalization (-1 : ℂ) = 0 := by
    apply Prod.ext
    · funext i
      simp [gaga21_nodeNormalization]
    · simp [gaga21_nodeNormalization]
  have hνFD (t : ℂ) : HasFDerivAt gaga21_nodeNormalization
      ((ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (2 * t) • ContinuousLinearMap.id ℂ ℂ).prod
        ((3 * t ^ 2 - 1) • ContinuousLinearMap.id ℂ ℂ)) t := by
    unfold gaga21_nodeNormalization
    apply HasFDerivAt.prodMk
    · rw [hasFDerivAt_pi]
      intro i
      simpa using ((hasFDerivAt_id t).pow 2).sub_const 1
    · convert (hasFDerivAt_id t).mul (((hasFDerivAt_id t).pow 2).sub_const 1) using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro z
        simp
        ring
  have hcomp (t : ℂ) (ht : gaga21_nodeNormalization t = 0) :
      (fun s ↦ h (gaga21_nodeNormalization s)) =ᶠ[𝓝 t] 0 := by
    have hT : Tendsto gaga21_nodeNormalization (𝓝 t) (𝓝 0) := by
      simpa only [ContinuousAt, ht] using (hνFD t).continuousAt
    filter_upwards [hT.eventually hzero] with s hs
    exact hs.mp (gaga21_node_support_iff _ |>.2 (gaga21_nodeNormalization_zero s))
  have hkill (t : ℂ) (ht : gaga21_nodeNormalization t = 0) :
      (fderiv ℂ h 0) (fun _ ↦ 2 * t, 3 * t ^ 2 - 1) = 0 := by
    have hh' : AnalyticAt ℂ h (gaga21_nodeNormalization t) := by simpa [ht] using hh
    have hc := hh'.differentiableAt.hasFDerivAt.comp t (hνFD t)
    have hz := (hcomp t ht).fderiv_eq (𝕜 := ℂ)
    change fderiv ℂ (h ∘ gaga21_nodeNormalization) t = _ at hz
    rw [hc.fderiv] at hz
    have hz' := congrArg (fun D : ℂ →L[ℂ] ℂ ↦ D 1) hz
    simpa [ht] using hz'
  have hp := hkill 1 hν1
  have hm := hkill (-1) hνm1
  have hx : (fderiv ℂ h 0) (fun _ ↦ 1, 0) = 0 := by
    have hs := congrArg (fun z : (Fin 1 → ℂ) × ℂ ↦ (fderiv ℂ h 0) z)
      (show (fun _ : Fin 1 ↦ 4, 0) =
          (fun _ ↦ 2 * (1 : ℂ), 3 * (1 : ℂ) ^ 2 - 1) -
            (fun _ ↦ 2 * (-1 : ℂ), 3 * (-1 : ℂ) ^ 2 - 1) by ext <;> norm_num)
    rw [map_sub, hp, hm, sub_zero] at hs
    have he : (fun _ : Fin 1 ↦ (4 : ℂ), 0) =
        (4 : ℂ) • (fun _ : Fin 1 ↦ (1 : ℂ), (0 : ℂ)) := by ext <;> norm_num
    rw [he, map_smul] at hs
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  have hy : (fderiv ℂ h 0) (0, 1) = 0 := by
    have hs := congrArg (fun z : (Fin 1 → ℂ) × ℂ ↦ (fderiv ℂ h 0) z)
      (show (0, (4 : ℂ)) =
          (fun _ ↦ 2 * (1 : ℂ), 3 * (1 : ℂ) ^ 2 - 1) +
            (fun _ ↦ 2 * (-1 : ℂ), 3 * (-1 : ℂ) ^ 2 - 1) by ext <;> norm_num)
    rw [map_add, hp, hm, add_zero] at hs
    have he : ((0 : Fin 1 → ℂ), (4 : ℂ)) =
        (4 : ℂ) • ((0 : Fin 1 → ℂ), (1 : ℂ)) := by ext <;> norm_num
    rw [he, map_smul] at hs
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  apply hder
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z.1 0 • (fun _ ↦ 1, 0) + z.2 • (0, 1) := by
    apply Prod.ext
    · funext i
      simp [Fin.eq_zero i]
    · simp
  rw [hz, map_add, map_smul, map_smul, hx, hy]
  simp

theorem gaga21_node_branches_aux  :
    ∃ a b : gaga21_LocalFactorOccurrence
      (fun _ : Unit ↦ (univ : Set ((Fin 1 → ℂ) × ℂ))) (fun _ ↦ gaga21_node),
      a.point = 0 ∧ b.point = 0 ∧ ¬ AreAssociatedAt a.factor b.factor 0 ∧
      (∀ c : gaga21_LocalFactorOccurrence
        (fun _ : Unit ↦ (univ : Set ((Fin 1 → ℂ) × ℂ))) (fun _ ↦ gaga21_node),
        c.point = 0 → AreAssociatedAt c.factor a.factor 0 ∨
          AreAssociatedAt c.factor b.factor 0) ∧
      ∀ C : gaga21_GlobalComponent
        (fun _ : Unit ↦ (univ : Set ((Fin 1 → ℂ) × ℂ))) (fun _ ↦ gaga21_node),
        C = Quotient.mk (gaga21_componentSetoid _ _) a := by
  classical
  obtain ⟨P, hP, hcop, hfac⟩ := gaga21_node_two_factors
  let occ : Fin 2 → gaga21_LocalFactorOccurrence
      (fun _ : Unit ↦ (univ : Set ((Fin 1 → ℂ) × ℂ))) (fun _ ↦ gaga21_node) := fun j ↦
    { chart := ()
      point := 0
      mem_chart := mem_univ _
      count := 2
      unit := fun _ ↦ 1
      factors := P
      exponents := fun _ ↦ 1
      selected := j
      unit_analytic := analyticAt_const
      unit_ne := one_ne_zero
      factor_data := fun l ↦ ⟨(hP l).1, (hP l).2.1, zero_lt_one⟩
      coprime := hcop
      factorization := hfac.mono fun z hz ↦ by simpa using hz
      selected_zero := (hP j).2.2 }
  have hclass (c : gaga21_LocalFactorOccurrence
      (fun _ : Unit ↦ (univ : Set ((Fin 1 → ℂ) × ℂ))) (fun _ ↦ gaga21_node))
      (hc : c.point = 0) :
      AreAssociatedAt c.factor (occ 0).factor 0 ∨
        AreAssociatedAt c.factor (occ 1).factor 0 := by
    obtain ⟨e, he⟩ := spec_irreducible_decomposition_unique
      (u := fun _ ↦ 1) (v := c.unit) (P := P) (Q := c.factors)
      (m := fun _ ↦ 1) (r := c.exponents)
      analyticAt_const one_ne_zero (by simpa [hc] using c.unit_analytic)
      (by simpa [hc] using c.unit_ne)
      (fun j ↦ ⟨(hP j).1, (hP j).2.1, zero_lt_one⟩)
      (by simpa [hc] using c.factor_data) hcop (by simpa [hc] using c.coprime)
      (hfac.mono fun z hz ↦ by simpa using hz) (by simpa [hc] using c.factorization)
    let j : Fin 2 := e.symm c.selected
    have hj : e j = c.selected := e.apply_symm_apply c.selected
    have hassoc : AreAssociatedAt (occ j).factor c.factor 0 := by
      simpa [occ, gaga21_LocalFactorOccurrence.factor, hj] using (he j).1
    have hassoc' : AreAssociatedAt c.factor (occ j).factor 0 :=
      by
        obtain ⟨u, hu, hu0, heq⟩ := hassoc
        refine ⟨fun z ↦ (u z)⁻¹, hu.inv hu0, inv_ne_zero hu0, ?_⟩
        filter_upwards [heq, hu.continuousAt.eventually_ne hu0] with z hz huz
        rw [hz, ← mul_assoc, inv_mul_cancel₀ huz, one_mul]
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with hj0 | hj1
    · rw [hj0] at hassoc'
      exact Or.inl hassoc'
    · rw [hj1] at hassoc'
      exact Or.inr hassoc'
  have hnormalization_continuous : Continuous gaga21_nodeNormalization := by
    unfold gaga21_nodeNormalization
    fun_prop
  let T : Set ℂ := ({1, -1} : Set ℂ)ᶜ
  let R : Set ((Fin 1 → ℂ) × ℂ) := gaga21_nodeNormalization '' T
  have hR_connected : IsConnected R := by
    exact gaga21_node_parameter_domain_connected.image gaga21_nodeNormalization
      hnormalization_continuous.continuousOn
  have hnormalization_ne_zero {t : ℂ} (ht : t ∈ T) :
      gaga21_nodeNormalization t ≠ 0 := by
    intro h0
    have hx := congrArg (fun z : (Fin 1 → ℂ) × ℂ ↦ z.1 0) h0
    simp only [gaga21_nodeNormalization, Prod.fst_zero, Pi.zero_apply] at hx
    have hprod : (t - 1) * (t + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hprod with h | h
    · apply ht
      simp only [T, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
      exact Or.inl (sub_eq_zero.mp h)
    · apply ht
      simp only [T, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
      exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hcontinuation (c d : gaga21_LocalFactorOccurrence
      (fun _ : Unit ↦ (univ : Set ((Fin 1 → ℂ) × ℂ))) (fun _ ↦ gaga21_node)) :
      gaga21_continuation c d := by
    refine ⟨R, hR_connected, ?_, ?_, ?_⟩
    · rintro p ⟨t, ht, rfl⟩
      exact gaga21_node_nonzero_regular _ (gaga21_nodeNormalization_zero t)
        (hnormalization_ne_zero ht)
    · exact Eventually.of_forall fun p _ hreg ↦ by
        have hp0 : p ≠ 0 := fun hp ↦ by
          subst p
          exact gaga21_node_origin_not_regular hreg
        obtain ⟨t, ht, rfl⟩ := gaga21_node_zero_parametrized p
          ((gaga21_node_support_iff p).mp hreg.1) hp0
        exact ⟨t, ht, rfl⟩
    · exact Eventually.of_forall fun p _ hreg ↦ by
        have hp0 : p ≠ 0 := fun hp ↦ by
          subst p
          exact gaga21_node_origin_not_regular hreg
        obtain ⟨t, ht, rfl⟩ := gaga21_node_zero_parametrized p
          ((gaga21_node_support_iff p).mp hreg.1) hp0
        exact ⟨t, ht, rfl⟩
  refine ⟨occ 0, occ 1, rfl, rfl, ?_, hclass, ?_⟩
  · intro hassoc
    obtain ⟨u, hu, hu0, huEq⟩ := hassoc
    apply (hcop (show (0 : Fin 2) ≠ 1 by decide))
    refine ⟨P 1, u, fun _ ↦ 1, (hP 1).1, hu, analyticAt_const,
      (hP 1).2.2, ?_, ?_⟩
    · simpa [occ, gaga21_LocalFactorOccurrence.factor, mul_comm] using huEq
    · exact Eventually.of_forall fun z ↦ by simp
  · intro C
    induction C using Quotient.inductionOn with
    | _ c =>
      apply Quotient.sound
      exact Relation.EqvGen.rel _ _ (hcontinuation c (occ 0))

end HodgeLean.Foundations.AnalyticDivisorAlgebraic21
