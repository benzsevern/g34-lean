module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannStableGapCancellationDefs

@[expose] public section

noncomputable section
open MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert.GotzmannStableGapCancellation

/-- A slice with divisible leading monomials can be reduced below any strict leading bound.
Source: Caviglia and Sbarra, Zero-generic initial ideals, proof of Theorem 2.7 (Buchberger criterion). -/
theorem bounded_slice_mem_lift_span_aux (n q : ℕ)
    (m : MonomialOrder (Fin (n + 1)))
    (S : Set (Fin (n + 1) →₀ ℕ))
    (g : S → MvPolynomial (Fin (n + 1)) ℂ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hgI : ∀ a : S, g a ∈ I)
    (hghom : ∀ a : S, (g a).IsHomogeneous a.1.degree)
    (hlead : ∀ a : S, m.degree (g a) = a.1)
    (hcoeff : ∀ a : S, (g a).coeff a.1 = 1)
    (hdiv : ∀ p ∈ I, p.IsHomogeneous q → p ≠ 0 → ∃ a : S, a.1 ≤ m.degree p)
    (p : MvPolynomial (Fin (n + 1)) ℂ) (hp : p ∈ I) (hpq : p.IsHomogeneous q)
    (c : Fin (n + 1) →₀ ℕ) (hpc : m.toSyn (m.degree p) < m.toSyn c) :
    p ∈ liftProductsBelow n m S g c := by
  classical
  suffices reduce : ∀ a : m.syn, ∀ f : MvPolynomial (Fin (n + 1)) ℂ,
      m.toSyn (m.degree f) = a → f ∈ I → f.IsHomogeneous q → a < m.toSyn c →
      f ∈ liftProductsBelow n m S g c from
    reduce _ p rfl hp hpq hpc
  intro a
  induction a using m.wellFoundedLT_syn.induction with
  | ind a ih =>
    intro f hfa hf hfq hac
    by_cases hf0 : f = 0
    · rw [hf0]
      exact (liftProductsBelow n m S g c).zero_mem
    obtain ⟨b, hb⟩ := hdiv f hf hfq hf0
    let e := m.degree f - b.1
    have heb : e + b.1 = m.degree f := tsub_add_cancel_of_le hb
    have hg0 : g b ≠ 0 := by
      intro hz
      exact one_ne_zero ((hcoeff b).symm.trans (by simp [hz]))
    have hm0 : monomial e (1 : ℂ) ≠ 0 := (monomial_eq_zero (s := e)).not.mpr one_ne_zero
    let u := monomial e (1 : ℂ) * g b
    have hu : u ∈ liftProductsBelow n m S g c :=
      Submodule.subset_span ⟨b, e, by rw [heb, hfa]; exact hac, rfl⟩
    have hud : m.degree u = m.degree f := by
      dsimp only [u]
      rw [m.degree_mul hm0 hg0, m.degree_monomial, if_neg one_ne_zero, hlead, heb]
    have huc : u.coeff (m.degree f) = 1 := by
      change (monomial e (1 : ℂ) * g b).coeff (m.degree f) = 1
      rw [← heb, coeff_monomial_mul]
      simp [hcoeff]
    have hq : (m.degree f).degree = q := by
      rw [Finsupp.degree_eq_weight_one]
      exact hfq (m.coeff_degree_ne_zero_iff.mpr hf0)
    have huq : u.IsHomogeneous q := by
      have hh := (isHomogeneous_monomial (1 : ℂ) (rfl : e.degree = e.degree)).mul (hghom b)
      rwa [← map_add, heb, hq] at hh
    let v := f.coeff (m.degree f) • u
    have hv : v ∈ liftProductsBelow n m S g c :=
      (liftProductsBelow n m S g c).smul_mem _ hu
    have hvI : v ∈ I :=
      (I.restrictScalars ℂ).smul_mem _ (I.mul_mem_left _ (hgI b))
    have hvq : v.IsHomogeneous q := (homogeneousSubmodule _ _ q).smul_mem _ huq
    have hvc : v.coeff (m.degree f) = f.coeff (m.degree f) := by
      simp [v, coeff_smul, huc]
    have hr : f - v ∈ liftProductsBelow n m S g c := by
      by_cases hz : f - v = 0
      · rw [hz]
        exact (liftProductsBelow n m S g c).zero_mem
      have hlt : m.toSyn (m.degree (f - v)) < a := by
        apply lt_of_le_of_ne
        · exact m.degree_sub_le.trans (sup_le hfa.le
            (m.degree_smul_le.trans_eq (by rw [hud, hfa])))
        · intro he
          have hg := m.toSyn.injective (he.trans hfa.symm)
          have hn := m.coeff_degree_ne_zero_iff.mpr hz
          exact hn (by rw [hg, coeff_sub, hvc, sub_self])
      exact ih _ hlt _ rfl (I.sub_mem hf hvI) (hfq.sub hvq) (hlt.trans hac)
    simpa only [sub_add_cancel] using (liftProductsBelow n m S g c).add_mem hr hv

/-- Cancellation along bounded least common multiples gives cancellation at any common multiple.
Source: Caviglia and Sbarra, Zero-generic initial ideals, proof of Theorem 2.7 (Buchberger criterion). -/
theorem exchange_cancellation_mem_lift_span_aux (n d : ℕ)
    (m : MonomialOrder (Fin (n + 1)))
    (S : Set (Fin (n + 1) →₀ ℕ))
    (g : S → MvPolynomial (Fin (n + 1)) ℂ)
    (hedge : ∀ a b : S, (a.1 ⊔ b.1).degree ≤ d + 1 →
      monomial ((a.1 ⊔ b.1) - a.1) (1 : ℂ) * g a -
        monomial ((a.1 ⊔ b.1) - b.1) (1 : ℂ) * g b ∈
          liftProductsBelow n m S g (a.1 ⊔ b.1))
    (c : Fin (n + 1) →₀ ℕ) (a b : S)
    (hpath : Relation.EqvGen
      (fun u v : Fin (n + 1) →₀ ℕ =>
        u ∈ S ∧ v ∈ S ∧ u ≤ c ∧ v ≤ c ∧ Finsupp.degree (u ⊔ v) ≤ d + 1)
      a.1 b.1) :
    monomial (c - a.1) (1 : ℂ) * g a - monomial (c - b.1) (1 : ℂ) * g b ∈
      liftProductsBelow n m S g c := by
  classical
  let T := liftProductsBelow n m S g c
  have translate (l : Fin (n + 1) →₀ ℕ) (hl : l ≤ c)
      (f : MvPolynomial (Fin (n + 1)) ℂ) (hf : f ∈ liftProductsBelow n m S g l) :
      monomial (c - l) (1 : ℂ) * f ∈ T := by
    let L := LinearMap.mulLeft ℂ (monomial (c - l) (1 : ℂ))
    have hle : liftProductsBelow n m S g l ≤ T.comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, e, he, rfl⟩
      change monomial (c - l) (1 : ℂ) * (monomial e (1 : ℂ) * g b) ∈ T
      rw [← mul_assoc, monomial_mul_monomial, one_mul]
      refine Submodule.subset_span ⟨b, c - l + e, ?_, rfl⟩
      rw [add_assoc, map_add]
      calc
        m.toSyn (c - l) + m.toSyn (e + b.1) < m.toSyn (c - l) + m.toSyn l :=
          add_lt_add_right he _
        _ = m.toSyn c := by rw [← map_add, tsub_add_cancel_of_le hl]
    exact hle hf
  let product (u : Fin (n + 1) →₀ ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
    if h : u ∈ S then monomial (c - u) (1 : ℂ) * g ⟨u, h⟩ else 0
  change monomial (c - a.1) (1 : ℂ) * g a -
    monomial (c - b.1) (1 : ℂ) * g b ∈ T
  have pathMem (x y : Fin (n + 1) →₀ ℕ)
      (path : Relation.EqvGen
        (fun u v : Fin (n + 1) →₀ ℕ =>
          u ∈ S ∧ v ∈ S ∧ u ≤ c ∧ v ≤ c ∧ Finsupp.degree (u ⊔ v) ≤ d + 1) x y) :
      product x - product y ∈ T := by
    induction path with
    | rel u v edge =>
      obtain ⟨hu, hv, huc, hvc, hd⟩ := edge
      have hl := sup_le huc hvc
      have ht := translate (u ⊔ v) hl _ (hedge ⟨u, hu⟩ ⟨v, hv⟩ hd)
      rw [mul_sub] at ht
      have factor (w : Fin (n + 1) →₀ ℕ) (hw : w ≤ u ⊔ v) (hwS : w ∈ S) :
          monomial (c - (u ⊔ v)) (1 : ℂ) *
            (monomial ((u ⊔ v) - w) (1 : ℂ) * g ⟨w, hwS⟩) = product w := by
        rw [← mul_assoc, monomial_mul_monomial, one_mul, tsub_add_tsub_cancel hl hw]
        simp [product, hwS]
      change monomial (c - (u ⊔ v)) (1 : ℂ) *
          (monomial ((u ⊔ v) - u) (1 : ℂ) * g ⟨u, hu⟩) -
        monomial (c - (u ⊔ v)) (1 : ℂ) *
          (monomial ((u ⊔ v) - v) (1 : ℂ) * g ⟨v, hv⟩) ∈ T at ht
      rwa [factor u le_sup_left hu, factor v le_sup_right hv] at ht
    | refl u =>
      rw [sub_self]
      exact T.zero_mem
    | symm u v _ ih =>
      simpa only [neg_sub] using T.neg_mem ih
    | trans u v w _ _ huv hvw =>
      simpa only [sub_add_sub_cancel] using T.add_mem huv hvw
  simpa only [product, dif_pos a.2, dif_pos b.2, Subtype.coe_eta] using pathMem a.1 b.1 hpath

/-- Strictly lower representations of pairwise cancellations give a leading divisor in the generated ideal.
Source: Caviglia and Sbarra, Zero-generic initial ideals, proof of Theorem 2.7 (Buchberger criterion). -/
theorem leading_divisor_of_lift_cancellation_aux (n : ℕ)
    (m : MonomialOrder (Fin (n + 1)))
    (S : Set (Fin (n + 1) →₀ ℕ))
    (g : S → MvPolynomial (Fin (n + 1)) ℂ)
    (hlead : ∀ a : S, m.degree (g a) = a.1)
    (hcoeff : ∀ a : S, (g a).coeff a.1 = 1)
    (hcancel : ∀ (c : Fin (n + 1) →₀ ℕ) (a b : S), a.1 ≤ c → b.1 ≤ c →
      monomial (c - a.1) (1 : ℂ) * g a - monomial (c - b.1) (1 : ℂ) * g b ∈
        liftProductsBelow n m S g c)
    (p : MvPolynomial (Fin (n + 1)) ℂ) (hp : p ∈ Ideal.span (Set.range g)) (hp0 : p ≠ 0) :
    ∃ a : S, a.1 ≤ m.degree p := by
  classical
  let product (a : S) (e : Fin (n + 1) →₀ ℕ) := monomial e (1 : ℂ) * g a
  let W (c : m.syn) : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
    Submodule.span ℂ {f | ∃ a e, m.toSyn (e + a.1) ≤ c ∧ f = product a e}
  let T : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
    Submodule.span ℂ {f | ∃ a e, f = product a e}
  have productDegree (a : S) (e : Fin (n + 1) →₀ ℕ) :
      m.degree (product a e) = e + a.1 := by
    have hg0 : g a ≠ 0 := by
      intro hz
      exact one_ne_zero ((hcoeff a).symm.trans (by simp [hz]))
    dsimp only [product]
    rw [m.degree_mul ((monomial_eq_zero (s := e)).not.mpr one_ne_zero) hg0,
      m.degree_monomial, ite_eq_right one_ne_zero, hlead]
  have productCoeff (a : S) (e : Fin (n + 1) →₀ ℕ) :
      (product a e).coeff (e + a.1) = 1 := by
    change (monomial e (1 : ℂ) * g a).coeff (e + a.1) = 1
    rw [coeff_monomial_mul, one_mul, hcoeff]
  have monomialMem (u : Fin (n + 1) →₀ ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
      (hf : f ∈ T) : monomial u (1 : ℂ) * f ∈ T := by
    let L := LinearMap.mulLeft ℂ (monomial u (1 : ℂ))
    have hle : T ≤ T.comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, e, rfl⟩
      change monomial u (1 : ℂ) * (monomial e (1 : ℂ) * g a) ∈ T
      rw [← mul_assoc, monomial_mul_monomial, one_mul]
      exact Submodule.subset_span ⟨a, u + e, rfl⟩
    exact hle hf
  let J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    { carrier := T
      zero_mem' := T.zero_mem
      add_mem' := T.add_mem
      smul_mem' := by
        intro r f hf
        change f ∈ T at hf
        change r * f ∈ T
        rw [r.as_sum]
        rw [Finset.sum_mul]
        apply Submodule.sum_mem T
        intro e _
        have hscalar : r.coeff e • (1 : ℂ) = r.coeff e := mul_one _
        rw [← hscalar, ← smul_monomial, smul_mul_assoc]
        exact T.smul_mem _ (monomialMem e f hf) }
  have hpT : p ∈ T := by
    have hJ : Ideal.span (Set.range g) ≤ J := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change g a ∈ T
      exact Submodule.subset_span ⟨a, 0, by simp [product]⟩
    exact hJ hp
  have monoW {c c' : m.syn} (h : c ≤ c') : W c ≤ W c' := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, e, he, rfl⟩
    exact Submodule.subset_span ⟨a, e, he.trans h, rfl⟩
  have allBounded (f : MvPolynomial (Fin (n + 1)) ℂ) (hf : f ∈ T) :
      ∃ c, f ∈ W c := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, e, rfl⟩ := hf
      exact ⟨_, Submodule.subset_span ⟨a, e, le_rfl, rfl⟩⟩
    | zero => exact ⟨0, (W 0).zero_mem⟩
    | add f h _ _ hf hh =>
      obtain ⟨c, hc⟩ := hf
      obtain ⟨c', hc'⟩ := hh
      exact ⟨c ⊔ c', (W _).add_mem (monoW le_sup_left hc) (monoW le_sup_right hc')⟩
    | smul r f _ hf =>
      obtain ⟨c, hc⟩ := hf
      exact ⟨c, (W c).smul_mem r hc⟩
  have strictBound (c : Fin (n + 1) →₀ ℕ)
      (hc : p ∈ liftProductsBelow n m S g c) : ∃ b < m.toSyn c, p ∈ W b := by
    let U := liftProductsBelow n m S g c
    have H : ∀ f ∈ U, f = 0 ∨ ∃ b < m.toSyn c, f ∈ W b := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨a, e, he, rfl⟩ := hf
        exact Or.inr ⟨_, he, Submodule.subset_span ⟨a, e, le_rfl, rfl⟩⟩
      | zero => exact Or.inl rfl
      | add f h _ _ hf hh =>
        rcases hf with rfl | ⟨b, hb, hfb⟩
        · simpa only [zero_add] using hh
        rcases hh with rfl | ⟨b', hb', hhb⟩
        · exact Or.inr ⟨b, hb, by simpa only [add_zero] using hfb⟩
        exact Or.inr ⟨b ⊔ b', sup_lt_iff.mpr ⟨hb, hb'⟩,
          (W _).add_mem (monoW le_sup_left hfb) (monoW le_sup_right hhb)⟩
      | smul r f _ hf =>
        rcases hf with rfl | ⟨b, hb, hfb⟩
        · exact Or.inl (smul_zero _)
        exact Or.inr ⟨b, hb, (W b).smul_mem r hfb⟩
    exact (H p hc).resolve_left hp0
  obtain ⟨b, hb⟩ := allBounded p hpT
  induction b using m.wellFoundedLT_syn.induction with
  | ind b ih =>
    let c := m.toSyn.symm b
    have hcb : m.toSyn c = b := m.toSyn.apply_symm_apply b
    let U := liftProductsBelow n m S g c
    by_cases href : ∃ a e, e + (a : S).1 = c
    · obtain ⟨a, e, hae⟩ := href
      by_cases hcp : c = m.degree p
      · exact ⟨a, by rw [← hcp, ← hae]; exact le_add_self⟩
      let L : MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
        LinearMap.id - (lcoeff ℂ c).smulRight (product a e)
      have hle : W b ≤ U.comap L := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a', e', he', rfl⟩
        change product a' e' - (product a' e').coeff c • product a e ∈ U
        rw [← hcb] at he'
        rcases lt_or_eq_of_le he' with hlt | heq
        · rw [m.coeff_eq_zero_of_lt (by rwa [productDegree]), zero_smul, sub_zero]
          exact Submodule.subset_span ⟨a', e', hlt, rfl⟩
        · have hec := m.toSyn.injective heq
          have ea : c - a.1 = e := by rw [← hae, add_tsub_cancel_right]
          have ea' : c - a'.1 = e' := by rw [← hec, add_tsub_cancel_right]
          have ht := hcancel c a' a (by rw [← hec]; exact le_add_self)
            (by rw [← hae]; exact le_add_self)
          rw [ea, ea'] at ht
          rw [← hec, productCoeff, one_smul]
          exact ht
      have hpLe : m.toSyn (m.degree p) ≤ b := by
        let D := {f : MvPolynomial (Fin (n + 1)) ℂ | m.toSyn (m.degree f) ≤ b}
        let B : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
          { carrier := D
            zero_mem' := by
              change m.toSyn (m.degree (0 : MvPolynomial (Fin (n + 1)) ℂ)) ≤ b
              rw [m.degree_zero, map_zero]
              exact m.zero_le b
            add_mem' := fun hf hh => m.degree_add_le.trans (sup_le hf hh)
            smul_mem' := fun _ _ hf => m.degree_smul_le.trans hf }
        have hWB : W b ≤ B := by
          apply Submodule.span_le.mpr
          rintro _ ⟨x, y, hy, rfl⟩
          change m.toSyn (m.degree (product x y)) ≤ b
          rwa [productDegree]
        exact hWB hb
      have hlt : m.toSyn (m.degree p) < m.toSyn c :=
        lt_of_le_of_ne (hcb ▸ hpLe) (fun h => hcp (m.toSyn.injective h).symm)
      have hpU := hle hb
      change p - p.coeff c • product a e ∈ U at hpU
      rw [m.coeff_eq_zero_of_lt hlt, zero_smul, sub_zero] at hpU
      obtain ⟨b', hb', hp'⟩ := strictBound c hpU
      exact ih b' (hcb ▸ hb') hp'
    · have hle : W b ≤ U := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a, e, he, rfl⟩
        rw [← hcb] at he
        exact Submodule.subset_span ⟨a, e,
          lt_of_le_of_ne he (fun h => href ⟨a, e, m.toSyn.injective h⟩), rfl⟩
      obtain ⟨b', hb', hp'⟩ := strictBound c (hle hb)
      exact ih b' (hcb ▸ hb') hp'

end HodgeLean.Foundations.Library.Hilbert.GotzmannStableGapCancellation
