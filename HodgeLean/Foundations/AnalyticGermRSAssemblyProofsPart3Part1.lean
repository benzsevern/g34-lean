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
public import HodgeLean.Foundations.AnalyticGermRSAssemblyProofsPart2

@[expose] public section


/-! # Homogeneous cone projection and vertex extension

Implication from punctured homogeneous analytic cone data to a finite pure
cover of the cone, from a pure cone to a surjective finite proper whole-cone
projection, and from such a projection to vertex analyticity, glued over the
finite cover. The six confinement and sheet interfaces and the attained
dimension projection are preserved.
-/

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open scoped NNReal ENNReal MeasureTheory
namespace HodgeLean.Foundations

private theorem adim9b_simultaneous_division
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (n : ℕ) (k : Fin n → ℕ) (a : (i : Fin n) → Fin (k i) → E → ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (a i j) 0) (ha0 : ∀ i j, a i j 0 = 0)
    (f : E × (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ (q : Fin n → E × (Fin n → ℂ) → ℂ)
      (b : ((i : Fin n) → Fin (k i)) → E → ℂ),
      (∀ i, AnalyticAt ℂ (q i) 0) ∧ (∀ e, AnalyticAt ℂ (b e) 0) ∧
      f =ᶠ[𝓝 0] fun p ↦
        (∑ i, q i p * (p.2 i ^ k i + ∑ j, a i j p.1 * p.2 i ^ (j : ℕ))) +
        ∑ e, b e p.1 * ∏ i, p.2 i ^ (e i : ℕ) := by
  classical
  induction n with
  | zero =>
      refine ⟨Fin.elim0, fun _ x ↦ f (x, 0), (fun i ↦ Fin.elim0 i), ?_, ?_⟩
      · intro e
        exact hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      · exact Filter.Eventually.of_forall fun p ↦ by
          simp only [Fin.sum_univ_zero, Fin.prod_univ_zero, mul_one, zero_add]
          rw [Fintype.sum_unique]
          congr 1
          exact Prod.ext rfl (Subsingleton.elim _ _)
  | succ n ih =>
      let L := adim9b_split_fibre (E := E) n
      obtain ⟨q₀, hq₀, b₀, hb₀, hdiv⟩ := adim9b_division_with_parameters
        (g := fun p ↦ f (L.symm p)) (a := fun j p ↦ a 0 j p.1)
        (hf.comp_of_eq (L.symm.analyticAt 0) (map_zero _))
        (fun j ↦ (ha 0 j).comp_of_eq analyticAt_fst rfl)
        (fun j ↦ ha0 0 j)
      have hrec (j : Fin (k 0)) := ih (fun i ↦ k i.succ) (fun i ↦ a i.succ)
        (fun i ↦ ha i.succ) (fun i ↦ ha0 i.succ) (b₀ j) (hb₀ j)
      choose q b hq hb heq using hrec
      let tailMap : (E × (Fin (n + 1) → ℂ)) →L[ℂ] E × (Fin n → ℂ) :=
        (ContinuousLinearMap.fst ℂ (E × (Fin n → ℂ)) ℂ).comp L.toContinuousLinearMap
      let q' : Fin (n + 1) → E × (Fin (n + 1) → ℂ) → ℂ :=
        Fin.cons (fun p ↦ q₀ (L p))
          (fun i p ↦ ∑ j, q j i (tailMap p) * p.2 0 ^ (j : ℕ))
      let b' : ((i : Fin (n + 1)) → Fin (k i)) → E → ℂ :=
        fun e ↦ b (e 0) (fun i ↦ e i.succ)
      refine ⟨q', b', ?_, fun e ↦ hb _ _, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · exact hq₀.comp_of_eq (L.analyticAt 0) (map_zero _)
        · change AnalyticAt ℂ (fun p ↦ ∑ j, q j i (tailMap p) * p.2 0 ^ (j : ℕ)) 0
          apply Finset.analyticAt_fun_sum
          intro j _
          apply AnalyticAt.mul
          · exact (hq j i).comp_of_eq (tailMap.analyticAt 0) (map_zero _)
          · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ)
              0).analyticAt 0 |>.comp_of_eq analyticAt_snd rfl).pow _
      · have hL : Tendsto L (𝓝 0) (𝓝 0) := by
          simpa only [ContinuousAt, map_zero] using L.continuous.continuousAt (x := 0)
        have htail : Tendsto tailMap (𝓝 0) (𝓝 0) := by
          simpa only [ContinuousAt, map_zero] using tailMap.continuous.continuousAt (x := 0)
        filter_upwards [hL.eventually hdiv,
          htail.eventually (Filter.eventually_all.mpr heq)] with p hp hr
        rw [L.symm_apply_apply] at hp
        rw [hp]
        change q₀ (L p) * _ + (∑ j, b₀ j (tailMap p) * p.2 0 ^ (j : ℕ)) = _
        simp_rw [hr]
        rw [Fin.sum_univ_succ]
        simp only [q', Fin.cons_zero, Fin.cons_succ]
        have hrem :
            (∑ j : Fin (k 0), (∑ e : (i : Fin n) → Fin (k i.succ),
              b j e p.1 * ∏ i, p.2 i.succ ^ (e i : ℕ)) * p.2 0 ^ (j : ℕ)) =
            ∑ e : (i : Fin (n + 1)) → Fin (k i),
              b' e p.1 * ∏ i, p.2 i ^ (e i : ℕ) := by
          rw [← Equiv.sum_comp (Fin.consEquiv (fun i ↦ Fin (k i)))]
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro e _
          simp only [b', Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
            Fin.prod_univ_succ]
          ring
        have hcor :
            (∑ j : Fin (k 0), (∑ i : Fin n, q j i (tailMap p) *
              (p.2 i.succ ^ k i.succ + ∑ l, a i.succ l p.1 * p.2 i.succ ^ (l : ℕ))) *
              p.2 0 ^ (j : ℕ)) =
            ∑ i : Fin n, (∑ j : Fin (k 0), q j i (tailMap p) * p.2 0 ^ (j : ℕ)) *
              (p.2 i.succ ^ k i.succ + ∑ l, a i.succ l p.1 * p.2 i.succ ^ (l : ℕ)) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        simp only [add_mul, Finset.sum_add_distrib]
        change q₀ (L p) * _ +
          ((∑ j : Fin (k 0), (∑ i : Fin n, q j i (tailMap p) *
            (p.2 i.succ ^ k i.succ + ∑ l, a i.succ l p.1 * p.2 i.succ ^ (l : ℕ))) *
            p.2 0 ^ (j : ℕ)) + _) = _
        simp only [show (tailMap p).1 = p.1 from rfl,
          show (tailMap p).2 = Fin.tail p.2 from rfl, Fin.tail]
        rw [hcor, hrem]
        simp only [show (L p).2 = p.2 0 from rfl,
          show (L p).1.1 = p.1 from rfl, add_assoc]

private theorem adim9b_polynomial_simultaneous_division (n d : ℕ)
    (W : Fin n → Polynomial (AnalyticGerm d))
    (u : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (hW : ∀ i, IsWeierstrassPolynomial (W i))
    (hu : ∀ i j, AnalyticAt ℂ ((u i).coeff j) 0 ∧
      Germ.ofFun ((u i).coeff j) = ((W i).coeff j).val)
    (f : (Fin d → ℂ) × (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ (k : Fin n → ℕ) (q : Fin n → (Fin d → ℂ) × (Fin n → ℂ) → ℂ)
      (b : ((i : Fin n) → Fin (k i)) → (Fin d → ℂ) → ℂ),
      (∀ i, 0 < k i) ∧ (∀ i, AnalyticAt ℂ (q i) 0) ∧
      (∀ e, AnalyticAt ℂ (b e) 0) ∧
      f =ᶠ[𝓝 0] fun p ↦
        (∑ i, q i p * (u i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) p.1) (p.2 i)) +
        ∑ e, b e p.1 * ∏ i, p.2 i ^ (e i : ℕ) := by
  classical
  have hform (i : Fin n) := adim9b_weierstrass_representative d (W i) (u i) (hW i) (hu i)
  choose k a hk ha ha0 heq using hform
  obtain ⟨q, b, hq, hb, hdiv⟩ := adim9b_simultaneous_division n k a ha ha0 f hf
  refine ⟨k, q, b, hk, hq, hb, ?_⟩
  have ht : Tendsto (Prod.fst : (Fin d → ℂ) × (Fin n → ℂ) → (Fin d → ℂ))
      (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [hdiv, ht.eventually (Filter.eventually_all.mpr heq)] with p hp he
  rw [hp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [he i]
  rfl

private def adim9b_parameter_pullback {n d : ℕ}
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) : AnalyticGerm d →+* AnalyticGerm n := by
  have ht : Tendsto π (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, map_zero] using π.continuous.continuousAt (x := 0)
  let t : Germ (𝓝 (0 : Fin d → ℂ)) ℂ →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
    { toFun := fun g ↦ g.compTendsto π ht
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun g h ↦ Germ.inductionOn g fun _ ↦ Germ.inductionOn h fun _ ↦ rfl
      map_add' := fun g h ↦ Germ.inductionOn g fun _ ↦ Germ.inductionOn h fun _ ↦ rfl }
  refine
    { toFun := fun a ↦ ⟨t a.val, ?_⟩
      map_one' := Subtype.ext t.map_one
      map_zero' := Subtype.ext t.map_zero
      map_mul' := fun a b ↦ Subtype.ext (t.map_mul a.val b.val)
      map_add' := fun a b ↦ Subtype.ext (t.map_add a.val b.val) }
  obtain ⟨f, hf, hrep⟩ := a.property
  refine ⟨fun z ↦ f (π z), hf.comp_of_eq (π.analyticAt 0) (map_zero _), ?_⟩
  change _ = a.val.compTendsto π ht
  rw [← hrep]
  rfl

private theorem adim9b_parameter_pullback_rep {n d : ℕ}
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (a : AnalyticGerm d) (f : (Fin d → ℂ) → ℂ) (hrep : Germ.ofFun f = a.val) :
    Germ.ofFun (fun z ↦ f (π z)) = (adim9b_parameter_pullback π a).val := by
  change _ = a.val.compTendsto π (by
    simpa only [ContinuousAt, map_zero] using π.continuous.continuousAt (x := 0))
  rw [← hrep]
  rfl

private theorem adim9b_parameter_pullback_quotient {n d : ℕ} (P : Ideal (AnalyticGerm n))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b) :
    (Ideal.Quotient.mk P).comp (adim9b_parameter_pullback π) = θ := by
  ext a
  obtain ⟨f, hf, hrep⟩ := a.property
  exact (hcomp a f hf hrep _ (adim9b_parameter_pullback_rep π a f hrep)).symm

private theorem adim9b_polynomial_eval_germ (n : ℕ)
    (p : Polynomial ((Fin n → ℂ) → ℂ)) (x : (Fin n → ℂ) → ℂ) :
    Germ.ofFun (fun z ↦ p.eval₂ (Pi.evalRingHom (fun _ : Fin n → ℂ ↦ ℂ) z) (x z)) =
      (p.map (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)))).eval (Germ.ofFun x) := by
  have heq : (fun z ↦ p.eval₂ (Pi.evalRingHom (fun _ : Fin n → ℂ ↦ ℂ) z) (x z)) =
      p.eval x := by
    funext z
    exact Polynomial.eval₂_at_apply _ _
  rw [heq, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) x).symm

private theorem adim9b_coordinate_polynomial_rep (n d : ℕ)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (W : Polynomial (AnalyticGerm d)) (u : Polynomial ((Fin d → ℂ) → ℂ))
    (hu : ∀ j, Germ.ofFun (u.coeff j) = (W.coeff j).val)
    (i : Fin n) (c : AnalyticGerm n)
    (hc : c.val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i)) :
    Germ.ofFun (fun z ↦ u.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (π z)) (z i)) =
      (W.eval₂ (adim9b_parameter_pullback π) c).val := by
  let τ : ((Fin d → ℂ) → ℂ) →+* ((Fin n → ℂ) → ℂ) :=
    RingHom.pi (fun z ↦ Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (π z))
  have hm : (u.map τ).map (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) =
      W.map ((analyticGermSubring n).subtype.comp (adim9b_parameter_pullback π)) := by
    ext j
    simp only [Polynomial.coeff_map, RingHom.comp_apply]
    exact adim9b_parameter_pullback_rep π (W.coeff j) (u.coeff j) (hu j)
  have heq := adim9b_polynomial_eval_germ n (u.map τ) (fun z ↦ z i)
  rw [hm, ← hc] at heq
  have hl : (fun z ↦ (u.map τ).eval₂
      (Pi.evalRingHom (fun _ : Fin n → ℂ ↦ ℂ) z) (z i)) =
      (fun z ↦ u.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (π z)) (z i)) := by
    funext z
    rw [Polynomial.eval₂_map]
    rfl
  rw [hl] at heq
  rw [Polynomial.eval_map] at heq
  exact heq.trans (Polynomial.hom_eval₂ W (adim9b_parameter_pullback π)
    (analyticGermSubring n).subtype c).symm

private theorem adim9b_division_remainder_in_quotient (n d : ℕ)
    {ι : Type*} [Fintype ι] (P : Ideal (AnalyticGerm n))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hcomp : (Ideal.Quotient.mk P).comp (adim9b_parameter_pullback π) = θ)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i))
    (W : Fin n → Polynomial (AnalyticGerm d))
    (u : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (hu : ∀ i j, Germ.ofFun ((u i).coeff j) = ((W i).coeff j).val)
    (hW : ∀ i, (W i).eval₂ θ (Ideal.Quotient.mk P (c i)) = 0)
    (g : AnalyticGerm n) (hg : g ∈ P) (f : (Fin n → ℂ) → ℂ)
    (hf : Germ.ofFun f = g.val)
    (q : Fin n → (Fin n → ℂ) → ℂ) (hq : ∀ i, AnalyticAt ℂ (q i) 0)
    (B : ι → AnalyticGerm d) (b : ι → (Fin d → ℂ) → ℂ)
    (hb : ∀ j, Germ.ofFun (b j) = (B j).val) (e : ι → Fin n → ℕ)
    (hid : f =ᶠ[𝓝 0] fun z ↦
      (∑ i, q i z * (u i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (π z)) (z i)) +
      ∑ j, b j (π z) * ∏ i, z i ^ e j i) :
    ∑ j, θ (B j) * ∏ i, Ideal.Quotient.mk P (c i) ^ e j i = 0 := by
  classical
  let qg : Fin n → AnalyticGerm n := fun i ↦ ⟨Germ.ofFun (q i), q i, hq i, rfl⟩
  have heq : g = (∑ i, qg i * (W i).eval₂ (adim9b_parameter_pullback π) (c i)) +
      ∑ j, adim9b_parameter_pullback π (B j) * ∏ i, c i ^ e j i := by
    apply Subtype.ext
    change g.val = (analyticGermSubring n).subtype
      ((∑ i, qg i * (W i).eval₂ (adim9b_parameter_pullback π) (c i)) +
        ∑ j, adim9b_parameter_pullback π (B j) * ∏ i, c i ^ e j i)
    rw [map_add, map_sum, map_sum]
    simp only [map_mul, map_prod, map_pow, Subring.subtype_apply]
    simp_rw [← hf, ← adim9b_coordinate_polynomial_rep n d π _ _ (hu _) _ _ (hc _),
      ← adim9b_parameter_pullback_rep π _ _ (hb _), hc]
    change Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) f =
      (∑ i, Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (q i) *
        Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))
          (fun z ↦ (u i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (π z)) (z i))) +
      ∑ j, Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (fun z ↦ b j (π z)) *
        ∏ i, Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (fun z ↦ z i) ^ e j i
    simp only [← map_pow, ← map_prod, ← map_mul, ← map_sum, ← map_add]
    apply Germ.coe_eq.mpr
    filter_upwards [hid] with z hz
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply] using hz
  have hmap := congrArg (Ideal.Quotient.mk P) heq
  simp only [map_add, map_sum, map_mul, map_prod, map_pow] at hmap
  simp_rw [Polynomial.hom_eval₂, hcomp, hW, mul_zero] at hmap
  have hB (j : ι) : Ideal.Quotient.mk P (adim9b_parameter_pullback π (B j)) = θ (B j) :=
    RingHom.congr_fun hcomp (B j)
  simpa only [hB, Finset.sum_const_zero, zero_add,
    Ideal.Quotient.eq_zero_iff_mem.mpr hg] using hmap.symm

theorem adim9b_analytic_equation_at_roots (n d : ℕ) (P : Ideal (AnalyticGerm n))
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
    (g : AnalyticGerm n) (hg : g ∈ P) (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) (hfrep : Germ.ofFun f = g.val) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      f (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w) = 0 := by
  classical
  choose W hW hWzero using adim9b_coordinate_weierstrass n d P hP π θ hfinite hcomp c hc
  have hurep (i : Fin n) := adim9b_monic_representative d (W i) (hW i).1
  choose u humonic hu using hurep
  obtain ⟨k, a, b, _, ha, hb, hdiv⟩ := adim9b_polynomial_simultaneous_division n d W u hW hu
    (fun p ↦ f p.2) (hf.comp_of_eq analyticAt_snd rfl)
  let B : ((i : Fin n) → Fin (k i)) → AnalyticGerm d :=
    fun e ↦ ⟨Germ.ofFun (b e), b e, hb e, rfl⟩
  have hgraph : Tendsto (fun z ↦ (π z, z)) (𝓝 (0 : Fin n → ℂ)) (𝓝 0) := by
    let L : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin n → ℂ) :=
      π.prod (ContinuousLinearMap.id ℂ (Fin n → ℂ))
    have ht : Tendsto L (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt, map_zero] using L.continuous.continuousAt (x := 0)
    exact ht
  have hF := adim9b_division_remainder_in_quotient n d P π θ
    (adim9b_parameter_pullback_quotient P π θ hcomp) c hc W u (fun i j ↦ (hu i j).2)
    hWzero g hg f hfrep (fun i z ↦ a i (π z, z))
    (fun i ↦ (ha i).comp_of_eq ((π.analyticAt 0).prod analyticAt_id) (by simp))
    B b (fun _ ↦ rfl) (fun e i ↦ (e i : ℕ)) (hgraph.eventually hdiv)
  let J := Fintype.equivFin ((i : Fin n) → Fin (k i))
  let N := ∑ j : Fin (Fintype.card ((i : Fin n) → Fin (k i))), ∑ i, (J.symm j i : ℕ)
  have hN (j : Fin (Fintype.card ((i : Fin n) → Fin (k i)))) :
      ∑ i, (J.symm j i : ℕ) ≤ N := Finset.single_le_sum (f := fun j ↦ ∑ i, (J.symm j i : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hF' : ∑ j, θ (B (J.symm j)) * ∏ i, Ideal.Quotient.mk P (c i) ^ (J.symm j i : ℕ) = 0 :=
    (Equiv.sum_comp J.symm _).trans hF
  have hrem := adim9b_polynomial_equations_at_roots n d _ N θ (Ideal.Quotient.mk P v)
    Q δ (fun i ↦ Ideal.Quotient.mk P (c i)) R hmin hcoord (fun j ↦ B (J.symm j))
    (fun j i ↦ (J.symm j i : ℕ)) hN hF' q Δ r (fun j ↦ b (J.symm j)) hq hΔ hr (fun _ ↦ rfl)
  have hrelations (i : Fin n) := adim9b_coordinate_relation d θ (Ideal.Quotient.mk P v)
    (Ideal.Quotient.mk P (c i)) Q (W i) (R i) δ hmin (hcoord i) (hW i).1 (hWzero i)
    q (u i) (r i) Δ hq (fun j ↦ (hu i j).2) (humonic i) (hr i) hΔ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hdiv
  have hsmall := adim9b_reconstructed_coordinates_small n d P hP π θ hfinite hcomp c hc v Q δ R
    hmin hcoord q Δ r hq hΔ hr ε hε
  filter_upwards [hrem, Filter.eventually_all.mpr hrelations, hsmall,
    Metric.ball_mem_nhds (0 : Fin d → ℂ) hε] with w hwrem hwrel hwsmall hwnear
  intro t hΔw ht
  let z : Fin n → ℂ := fun i ↦ (r i).eval₂
    (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w
  have hz : ‖z‖ < ε := (pi_norm_lt_iff hε).mpr (hwsmall t hΔw ht)
  have hp := hball (show (w, z) ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hwnear) hz)
  have hrzero : ∑ e, b e w * ∏ i, z i ^ (e i : ℕ) = 0 :=
    (Equiv.sum_comp J.symm _).symm.trans (hwrem t hΔw ht)
  change f z = _ at hp
  dsimp only at hp
  rw [hp, hrzero, add_zero]
  apply Finset.sum_eq_zero
  intro i _
  rw [hwrel i t hΔw ht, mul_zero]

/-- Every nearby primitive root reconstructs a point satisfying all defining equations. -/
theorem adim9b_all_roots_off_discriminant (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P ≠ ⊤) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i))
    (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm n)
    (hv : v.val = Germ.ofFun (fun z ↦ ℓ z))
    (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
    (R : Fin n → Polynomial (AnalyticGerm d))
    (hmin : ∀ T : Polynomial (AnalyticGerm d),
      T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T)
    (hcoord : ∀ i, θ δ * Ideal.Quotient.mk P (c i) =
      (R i).eval₂ θ (Ideal.Quotient.mk P v))
    (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (hq : ∀ i, Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔrep : Germ.ofFun Δ = δ.val)
    (hr : ∀ j i, Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val)
    (m : ℕ) (g : Fin m → AnalyticGerm n) (hgen : Ideal.span (Set.range g) = P)
    (f : Fin m → (Fin n → ℂ) → ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hrep : ∀ j, Germ.ofFun (f j) = (g j).val) :
    ∃ V : Set (Fin d → ℂ), IsOpen V ∧ (0 : Fin d → ℂ) ∈ V ∧
      ∀ w ∈ V, ∀ t : ℂ, Δ w ≠ 0 →
        q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
        let z : Fin n → ℂ := fun i ↦
          (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w
        z ∈ U ∧ π z = w ∧ ℓ z = t ∧ ∀ j, f j z = 0 := by
  have hzero (j : Fin m) := adim9b_analytic_equation_at_roots n d P hP π θ hfinite
    hcomp c hc v Q δ R hmin hcoord q Δ r hq hΔrep hr (g j)
    (hgen ▸ Ideal.subset_span (Set.mem_range_self j)) (f j) (hf j 0 hU0) (hrep j)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hU0)
  have hsmall := adim9b_reconstructed_coordinates_small n d P hP π θ hfinite
    hcomp c hc v Q δ R hmin hcoord q Δ r hq hΔrep hr ε hε
  have hlinear := adim9b_reconstructed_projection_and_primitive n d P π θ hcomp c hc v
    Q δ R hmin hcoord q Δ r hq hΔrep hr ℓ hv
  obtain ⟨V, hVsub, hVopen, hVzero⟩ :=
    mem_nhds_iff.mp (hsmall.and (hlinear.and (Filter.eventually_all.mpr hzero)))
  refine ⟨V, hVopen, hVzero, ?_⟩
  intro w hw t hΔw ht
  refine ⟨?_, (hVsub hw).2.1 t hΔw ht |>.1,
    (hVsub hw).2.1 t hΔw ht |>.2, fun j ↦ (hVsub hw).2.2 j t hΔw ht⟩
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  exact (pi_norm_lt_iff hε).mpr ((hVsub hw).1 t hΔw ht)

#print axioms adim9b_all_roots_off_discriminant

/-- A regular primitive equation and its reconstruction map produce a local
analytic section, with explicit image and retraction identities. -/
theorem adim9b_section_of_regular_model (n d : ℕ)
    (V : Set (Fin n → ℂ))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) (ℓ : (Fin n → ℂ) →L[ℂ] ℂ)
    (F : (Fin d → ℂ) × ℂ → ℂ) (G : (Fin d → ℂ) × ℂ → (Fin n → ℂ))
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) (hreg : fderiv ℂ F 0 (0, 1) ≠ 0)
    (hmodel : ∀ᶠ p in 𝓝 (0 : (Fin d → ℂ) × ℂ),
      F p = 0 → G p ∈ V ∧ π (G p) = p.1)
    (hreconstruct : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      z ∈ V → F (π z, ℓ z) = 0 ∧ G (π z, ℓ z) = z) :
    ∃ g : (Fin d → ℂ) → (Fin n → ℂ), AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ w in 𝓝 (0 : Fin d → ℂ), π (g w) = w) ∧
      (∀ᶠ w in 𝓝 (0 : Fin d → ℂ), g w ∈ V) ∧
      (∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ V → g (π z) = z) := by
  obtain ⟨ψ, hψ, hψ0, hgraph⟩ :=
    AnalyticDivisorAlgebraic3.spec_exists_analytic_implicit hF hF0 hreg
  let k : (Fin d → ℂ) → (Fin d → ℂ) × ℂ := fun w ↦ (w, ψ w)
  have hk : AnalyticAt ℂ k 0 := analyticAt_id.prod hψ
  have hk0 : k 0 = 0 := Prod.ext rfl hψ0
  have hkt : Tendsto k (𝓝 0) (𝓝 0) := by
    have h := hk.continuousAt
    change Tendsto k (𝓝 0) (𝓝 (k 0)) at h
    rw [hk0] at h
    exact h
  let g := G ∘ k
  have hgood : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), g w ∈ V ∧ π (g w) = w := by
    filter_upwards [hkt.eventually hmodel, hkt.eventually hgraph] with w hm hg
    exact hm (hg.mpr rfl)
  refine ⟨g, hG.comp_of_eq hk hk0, ?_, hgood.mono (fun _ h ↦ h.2),
    hgood.mono (fun _ h ↦ h.1), ?_⟩
  · exact (congrArg G hk0).trans hG0
  · have hzt : Tendsto (π.prod ℓ) (𝓝 0) (𝓝 0) := by
      have h := (π.prod ℓ).continuous.continuousAt (x := (0 : Fin n → ℂ))
      change Tendsto (π.prod ℓ) (𝓝 0) (𝓝 ((π.prod ℓ) 0)) at h
      rw [map_zero] at h
      exact h
    filter_upwards [hzt.eventually hgraph, hreconstruct] with z hz hr hzV
    have hψz : ψ (π z) = ℓ z := hz.mp (hr hzV).1
    change G (π z, ψ (π z)) = z
    rw [hψz]
    exact (hr hzV).2

theorem adim9b_regular_model_dimension (n d : ℕ)
    (V : Set (Fin n → ℂ))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) (ℓ : (Fin n → ℂ) →L[ℂ] ℂ)
    (F : (Fin d → ℂ) × ℂ → ℂ) (G : (Fin d → ℂ) × ℂ → (Fin n → ℂ))
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) (hreg : fderiv ℂ F 0 (0, 1) ≠ 0)
    (hmodel : ∀ᶠ p in 𝓝 (0 : (Fin d → ℂ) × ℂ),
      F p = 0 → G p ∈ V ∧ π (G p) = p.1)
    (hreconstruct : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      z ∈ V → F (π z, ℓ z) = 0 ∧ G (π z, ℓ z) = z) :
    (adim2_ideal n (adim2_germ n V 0)).IsPrime ∧
      ringKrullDim (AnalyticGerm n ⧸ adim2_ideal n (adim2_germ n V 0)) =
        (d : WithBot ℕ∞) := by
  obtain ⟨g, hg, hg0, hs, hi, hr⟩ :=
    adim9b_section_of_regular_model n d V π ℓ F G hF hG hF0 hG0 hreg hmodel hreconstruct
  exact ⟨adim9b_retractGerm_prime g hg hg0 π π.continuous.continuousAt (map_zero π) V hi hr,
    adim9b_retractGerm_dimension g hg hg0 π (π.analyticAt 0) (map_zero π) V hs hi hr⟩

set_option backward.isDefEq.respectTransparency false in
/-- A regular primitive model at an arbitrary anchor gives a prime germ of the parameter dimension. -/
theorem adim9b_regular_model_dimension_at (n d : ℕ)
    (V : Set (Fin n → ℂ)) (x : Fin n → ℂ)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) (ℓ : (Fin n → ℂ) →L[ℂ] ℂ)
    (F : (Fin d → ℂ) × ℂ → ℂ) (G : (Fin d → ℂ) × ℂ → (Fin n → ℂ))
    (hF : AnalyticAt ℂ F (π x, ℓ x)) (hG : AnalyticAt ℂ G (π x, ℓ x))
    (hF0 : F (π x, ℓ x) = 0) (hG0 : G (π x, ℓ x) = x)
    (hreg : fderiv ℂ F (π x, ℓ x) (0, 1) ≠ 0)
    (hmodel : ∀ᶠ p in 𝓝 (π x, ℓ x),
      F p = 0 → G p ∈ V ∧ π (G p) = p.1)
    (hreconstruct : ∀ᶠ z in 𝓝 x,
      z ∈ V → F (π z, ℓ z) = 0 ∧ G (π z, ℓ z) = z) :
    (adim2_ideal n (adim2_germ n V x)).IsPrime ∧
      ringKrullDim (AnalyticGerm n ⧸ adim2_ideal n (adim2_germ n V x)) =
        (d : WithBot ℕ∞) := by
  let a : (Fin d → ℂ) × ℂ := (π x, ℓ x)
  let T : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun p ↦ a + p
  have hT : AnalyticAt ℂ T 0 := analyticAt_const.add analyticAt_id
  have hT0 : T 0 = a := add_zero a
  have hTt : Tendsto T (𝓝 0) (𝓝 a) := by
    simpa only [ContinuousAt, hT0] using hT.continuousAt
  have hxt : Tendsto (fun z : Fin n → ℂ ↦ x + z) (𝓝 0) (𝓝 x) := by
    have hh : ContinuousAt (fun z : Fin n → ℂ ↦ x + z) 0 :=
      continuousAt_const.add continuousAt_id
    simpa only [ContinuousAt, add_zero] using hh
  have hreg' : fderiv ℂ (fun p ↦ F (T p)) 0 (0, 1) ≠ 0 := by
    have ht : HasFDerivAt T (ContinuousLinearMap.id ℂ ((Fin d → ℂ) × ℂ)) 0 :=
      (hasFDerivAt_id (0 : (Fin d → ℂ) × ℂ)).const_add a
    have hf : HasFDerivAt F (fderiv ℂ F a) (T 0) := by
      rw [hT0]; exact hF.differentiableAt.hasFDerivAt
    have hh : HasFDerivAt (fun p ↦ F (T p)) (fderiv ℂ F a) 0 := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using hf.comp 0 ht
    rw [hh.fderiv]
    exact hreg
  have hm : ∀ᶠ p in 𝓝 (0 : (Fin d → ℂ) × ℂ),
      F (T p) = 0 → x + (G (T p) - x) ∈ V ∧ π (G (T p) - x) = p.1 := by
    filter_upwards [hTt.eventually hmodel] with p hp hFp
    obtain ⟨hv, hπ⟩ := hp hFp
    refine ⟨by rw [show x + (G (T p) - x) = G (T p) by abel]; exact hv, ?_⟩
    rw [map_sub, hπ]
    change (π x + p.1) - π x = p.1
    abel
  have hr : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), x + z ∈ V →
      F (T (π z, ℓ z)) = 0 ∧ G (T (π z, ℓ z)) - x = z := by
    filter_upwards [hxt.eventually hreconstruct] with z hz hzV
    have he : T (π z, ℓ z) = (π (x + z), ℓ (x + z)) := by
      simp only [T, a, Prod.add_def, map_add]
    rw [he, (hz hzV).2]
    exact ⟨(hz hzV).1, by abel⟩
  have h := adim9b_regular_model_dimension n d {z | x + z ∈ V} π ℓ
    (fun p ↦ F (T p)) (fun p ↦ G (T p) - x)
    (hF.comp_of_eq hT hT0) ((hG.comp_of_eq hT hT0).sub analyticAt_const)
    (by simpa only [hT0] using hF0) (by change G (T 0) - x = 0; rw [hT0]; exact sub_self x ▸ congrArg (fun z ↦ z - x) hG0) hreg' hm hr
  have he : adim2_germ n {z | x + z ∈ V} 0 = adim2_germ n V x := by
    unfold adim2_germ
    congr 1
    funext z
    simp only [zero_add, Set.mem_setOf_eq]
  rw [he] at h
  exact h

#print axioms adim9b_regular_model_dimension_at

/-- Off a nonzero discriminant, the prime zero set has prime germs of the parameter dimension. -/
theorem adim9b_off_discriminant_germ_dimension (n d : ℕ) (P : Ideal (AnalyticGerm n))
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
        ∀ x ∈ W, (∀ g ∈ G, rep g x = 0) → Δ (π x) ≠ 0 →
          (adim2_ideal n (adim2_germ n {z | ∀ g ∈ G, rep g z = 0} x)).IsPrime ∧
          ringKrullDim (AnalyticGerm n ⧸
            adim2_ideal n (adim2_germ n {z | ∀ g ∈ G, rep g z = 0} x)) =
              (d : WithBot ℕ∞) := by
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
  have hroots : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (ev w) t = 0 →
      (∀ g ∈ G, rep g (fun i ↦ (r i).eval₂ (ev w) t / Δ w) = 0) ∧
      π (fun i ↦ (r i).eval₂ (ev w) t / Δ w) = w := by
    have hz : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ g ∈ G, ∀ t : ℂ, Δ w ≠ 0 →
        q.eval₂ (ev w) t = 0 →
        rep g (fun i ↦ (r i).eval₂ (ev w) t / Δ w) = 0 := by
      rw [Finset.eventually_all]
      intro g hg
      obtain ⟨f, hf, hfrep⟩ := g.property
      have hfa : AnalyticAt ℂ (rep g) 0 :=
        hf.congr (Germ.coe_eq.mp (hfrep.trans (hrep g).symm))
      exact adim9b_analytic_equation_at_roots n d P hP.ne_top π θ hfinite hcomp c hc
        v Q δ R hmin hcoord q Δ r (fun i ↦ (hq i).2) hΔrep (fun j i ↦ (hr j i).2)
        g (hG ▸ Ideal.subset_span hg) (rep g) hfa (hrep g)
    have hl := adim9b_reconstructed_projection_and_primitive n d P π θ hcomp c hc
      v Q δ R hmin hcoord q Δ r (fun i ↦ (hq i).2) hΔrep (fun j i ↦ (hr j i).2) ℓ hv
    filter_upwards [hz, hl] with w hw hz t hΔw ht
    exact ⟨fun g hg ↦ hw g hg t hΔw ht, (hz t hΔw ht).1⟩
  obtain ⟨V, hVsub, hVopen, hV0⟩ := mem_nhds_iff.mp (hnear.and hroots)
  let F : (Fin d → ℂ) × ℂ → ℂ := fun p ↦ q.eval₂ (ev p.1) p.2
  let Gm : (Fin d → ℂ) × ℂ → (Fin n → ℂ) :=
    fun p i ↦ (r i).eval₂ (ev p.1) p.2 / Δ p.1
  obtain ⟨W, hWsub, hWopen, hW0⟩ := mem_nhds_iff.mp (hQzero.and hcoordzero)
  refine ⟨W ∩ π ⁻¹' V, inter_mem (hWopen.mem_nhds hW0)
    (π.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact hVopen.mem_nhds hV0)), ?_⟩
  intro x hx hxG hxΔ
  obtain ⟨hB, hΔa, hqa, hra⟩ := (hVsub hx.2).1
  have hFa : AnalyticAt ℂ F (π x, ℓ x) := adim9b_poly_eval_analyticAt d q _ hqa
  have hGa : AnalyticAt ℂ Gm (π x, ℓ x) := by
    apply AnalyticAt.pi
    intro i
    exact (adim9b_poly_eval_analyticAt d (r i) _ (hra i)).div
      (hΔa.comp_of_eq analyticAt_fst rfl) hxΔ
  have hF0 : F (π x, ℓ x) = 0 := (hWsub hx.1).1 hxG
  have hrec : ∀ z ∈ W, (∀ g ∈ G, rep g z = 0) → Δ (π z) ≠ 0 → Gm (π z, ℓ z) = z := by
    intro z hz hzG hzΔ
    funext i
    change (r i).eval₂ (ev (π z)) (ℓ z) / Δ (π z) = z i
    rw [div_eq_iff hzΔ]
    have hh := (hWsub hz).2 i hzG
    linear_combination -hh
  have hreg : fderiv ℂ F (π x, ℓ x) (0, 1) ≠ 0 := by
    have h1 : HasDerivAt (fun t : ℂ ↦ ((π x, t) : (Fin d → ℂ) × ℂ))
        ((0 : Fin d → ℂ), (1 : ℂ)) (ℓ x) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := hFa.differentiableAt.hasFDerivAt.comp_hasDerivAt (ℓ x) h1
    have h3 : deriv (fun t ↦ F (π x, t)) (ℓ x) = fderiv ℂ F (π x, ℓ x) (0, 1) := h2.deriv
    rw [← h3]
    change deriv (fun t ↦ q.eval₂ (ev (π x)) t) (ℓ x) ≠ 0
    rw [adim9b_poly_deriv]
    intro h0
    apply hxΔ
    rw [← hB (ℓ x), show q.eval₂ (ev (π x)) (ℓ x) = 0 from hF0,
      h0, mul_zero, mul_zero, add_zero]
  apply adim9b_regular_model_dimension_at n d {z | ∀ g ∈ G, rep g z = 0} x π ℓ F Gm
    hFa hGa hF0 (hrec x hx.1 hxG hxΔ) hreg
  · have hVp : ∀ᶠ p in 𝓝 (π x, ℓ x), p.1 ∈ V :=
      continuous_fst.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hx.2)
    have hΔp : ∀ᶠ p in 𝓝 (π x, ℓ x), Δ p.1 ≠ 0 :=
      (hΔa.comp_of_eq analyticAt_fst rfl).continuousAt.eventually_ne hxΔ
    filter_upwards [hVp, hΔp] with p hp hδp hFp
    exact (hVsub hp).2 p.2 hδp hFp
  · have hΔz : ∀ᶠ z in 𝓝 x, Δ (π z) ≠ 0 :=
      (hΔa.comp (π.analyticAt x)).continuousAt.eventually_ne hxΔ
    filter_upwards [hWopen.mem_nhds hx.1, hΔz] with z hz hδz hzG
    exact ⟨(hWsub hz).1 hzG, hrec z hz hzG hδz⟩

#print axioms adim9b_off_discriminant_germ_dimension

/-- Vanishing on a finite union is vanishing on every member. -/
theorem adim9b_ideal_finset_sup {ι : Type*} (n : ℕ)
    (F : Finset ι) (S : ι → adim2_SetGerm n) :
    adim2_ideal n (F.sup S) = F.inf (fun i ↦ adim2_ideal n (S i)) := by
  classical
  induction F using Finset.cons_induction with
  | empty =>
    ext f
    change (⊥ ≤ adim2_zero n f) ↔ f ∈ (⊤ : Ideal (AnalyticGerm n))
    simp
  | cons i F hi ih =>
    rw [Finset.sup_cons, Finset.inf_cons, ← ih]
    ext f
    change (S i ⊔ F.sup S ≤ adim2_zero n f) ↔
      (S i ≤ adim2_zero n f) ∧ (F.sup S ≤ adim2_zero n f)
    exact sup_le_iff

#print axioms adim9b_ideal_finset_sup

/-- No minimal-prime zero germ in a finite component cover is redundant. -/
theorem adim9b_minimal_component_not_le_others (n : ℕ)
    (S : adim2_SetGerm n) (F : Finset (Ideal (AnalyticGerm n)))
    (hF : (F : Set (Ideal (AnalyticGerm n))) = (adim2_ideal n S).minimalPrimes)
    (hcover : S = F.sup (adim2_zeroSet n))
    (P : Ideal (AnalyticGerm n)) (hPF : P ∈ F) :
    ¬ adim2_zeroSet n P ≤ (F.erase P).sup (adim2_zeroSet n) := by
  classical
  intro hle
  have hP : P ∈ (adim2_ideal n S).minimalPrimes := hF ▸ hPF
  have hS : S = (F.erase P).sup (adim2_zeroSet n) := by
    rw [← Finset.insert_erase hPF, Finset.sup_insert] at hcover
    exact hcover.trans (sup_eq_right.mpr hle)
  have hI : (F.erase P).inf (fun Q ↦ adim2_ideal n (adim2_zeroSet n Q)) ≤ P := by
    rw [← adim9b_ideal_finset_sup, ← hS]
    exact hP.le
  obtain ⟨Q, hQ, hQP⟩ := hP.isPrime.inf_le'.mp hI
  have hQF : Q ∈ F := Finset.mem_of_mem_erase hQ
  have hQmin : Q ∈ (adim2_ideal n S).minimalPrimes := hF ▸ hQF
  have hQP' : Q ≤ P := ((adim2_galois n _ Q).mp le_rfl).trans hQP
  exact (Finset.mem_erase.mp hQ).1 (hQP'.antisymm (hP.2 hQmin.1 hQP'))

#print axioms adim9b_minimal_component_not_le_others

/-- Every minimal component has points arbitrarily near the anchor outside all the others. -/
theorem adim9b_frequently_outside_other_components (n : ℕ)
    (S : adim2_SetGerm n) (F : Finset (Ideal (AnalyticGerm n)))
    (hF : (F : Set (Ideal (AnalyticGerm n))) = (adim2_ideal n S).minimalPrimes)
    (hcover : S = F.sup (adim2_zeroSet n))
    (P : Ideal (AnalyticGerm n)) (hPF : P ∈ F)
    (rep : AnalyticGerm n → (Fin n → ℂ) → ℂ)
    (hrep : ∀ g, Germ.ofFun (rep g) = g.val) :
    ∃ᶠ z in 𝓝 (0 : Fin n → ℂ),
      (∀ g ∈ adim2_generators n P, rep g z = 0) ∧
      ∀ Q ∈ F.erase P, ¬ (∀ g ∈ adim2_generators n Q, rep g z = 0) := by
  classical
  change ¬ ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ¬ _
  intro hall
  apply adim9b_minimal_component_not_le_others n S F hF hcover P hPF
  rw [adim9b_zeroSet_eq n rep hrep, adim9b_sup_zeroSet_eq n rep hrep]
  change ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
    (∀ g ∈ adim2_generators n P, rep g z = 0) →
      ∃ Q ∈ F.erase P, ∀ g ∈ adim2_generators n Q, rep g z = 0
  filter_upwards [hall] with z hz hzP
  by_contra hn
  exact hz ⟨hzP, fun Q hQ hzero ↦ hn ⟨Q, hQ, hzero⟩⟩

#print axioms adim9b_frequently_outside_other_components

/-- Minimal primes of a geometric vanishing ideal are recovered from their zero germs. -/
theorem adim9b_minimal_component_ideal (n : ℕ)
    (S : adim2_SetGerm n) (F : Finset (Ideal (AnalyticGerm n)))
    (hF : (F : Set (Ideal (AnalyticGerm n))) = (adim2_ideal n S).minimalPrimes)
    (hcover : S = F.sup (adim2_zeroSet n))
    (P : Ideal (AnalyticGerm n)) (hPF : P ∈ F) :
    adim2_ideal n (adim2_zeroSet n P) = P := by
  have hP : P ∈ (adim2_ideal n S).minimalPrimes := hF ▸ hPF
  have hI : F.inf (fun Q ↦ adim2_ideal n (adim2_zeroSet n Q)) ≤ P := by
    rw [← adim9b_ideal_finset_sup, ← hcover]
    exact hP.le
  obtain ⟨Q, hQ, hQP⟩ := hP.isPrime.inf_le'.mp hI
  have hQmin : Q ∈ (adim2_ideal n S).minimalPrimes := hF ▸ hQ
  have hQP' : Q ≤ P := ((adim2_galois n _ Q).mp le_rfl).trans hQP
  have heq : Q = P := hQP'.antisymm (hP.2 hQmin.1 hQP')
  exact (heq ▸ hQP).antisymm ((adim2_galois n _ P).mp le_rfl)

#print axioms adim9b_minimal_component_ideal

/-- A prime zero germ lying in a set inherits an upper dimension bound from that set's Hausdorff dimension. -/
theorem adim9b_prime_dimension_le_of_dimH (n e : ℕ)
    (A : Set (Fin n → ℂ)) (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
    (hsub : adim2_zeroSet n P ≤ adim2_germ n A 0)
    (hbound : dimH A ≤ ((2 * e : ℕ) : ℝ≥0∞)) :
    ringKrullDim (AnalyticGerm n ⧸ P) ≤ (e : WithBot ℕ∞) := by
  classical
  obtain ⟨d, π, θ, -, hfinite, hinj, hcomp, hdim⟩ := adim5_finite_parameters n P hP
  choose rep hrepa hrep using fun g : AnalyticGerm n ↦ g.property
  let G := adim2_generators n P
  let g : Fin G.card → AnalyticGerm n := fun j ↦ (G.equivFin.symm j).val
  have hg : Ideal.span (Set.range g) = P := by
    have he : Set.range g = (G : Set (AnalyticGerm n)) := by
      ext b
      constructor
      · rintro ⟨j, rfl⟩
        exact (G.equivFin.symm j).property
      · intro hb
        exact ⟨G.equivFin ⟨b, hb⟩, by simp [g]⟩
    rw [he]
    exact adim9b_span_generators n P
  have hinc : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (∀ j, rep (g j) z = 0) → z ∈ A := by
    rw [adim9b_zeroSet_eq n rep hrep] at hsub
    change ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      (∀ b ∈ G, rep b z = 0) → 0 + z ∈ A at hsub
    filter_upwards [hsub] with z hz hzero
    simpa only [zero_add] using hz (fun b hb ↦ by
      simpa [g] using hzero (G.equivFin ⟨b, hb⟩))
  have han : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ j, AnalyticAt ℂ (rep (g j)) z :=
    Filter.eventually_all.mpr fun j ↦ (hrepa (g j)).eventually_analyticAt
  obtain ⟨U, hUsub, hUopen, hU0⟩ := mem_nhds_iff.mp (han.and hinc)
  obtain ⟨W, V, -, -, hWU, hVopen, hV0, p, hp, -, -, hsurj, -⟩ :=
    adim7_surjective_projection n d G.card P hP π θ hfinite hinj hcomp g hg
      (fun j ↦ rep (g j)) U hUopen hU0 (fun j z hz ↦ (hUsub hz).1 j)
      (fun j ↦ hrep (g j))
  have hVA : V ⊆ π '' A := by
    intro w hw
    obtain ⟨z, hz⟩ := hsurj ⟨w, hw⟩
    refine ⟨z.val, (hUsub (hWU z.property.1)).2 z.property.2, ?_⟩
    exact (hp z).symm.trans (congrArg Subtype.val hz)
  have hde : d ≤ e := adim9b_parameter_dimension_le_of_dimH A π hbound
    ⟨0, (hVopen.subset_interior_iff.mpr hVA) hV0⟩
  rw [← hdim, adim6_parameter_dimension]
  exact_mod_cast hde

#print axioms adim9b_prime_dimension_le_of_dimH

theorem adim9b_local_equations_of_representatives (n m : ℕ)
    (A : Set (Fin n → ℂ)) (x : Fin n → ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hxU : x ∈ U)
    (f : Fin m → (Fin n → ℂ) → ℂ)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hA : ∀ z ∈ U, (z ∈ A ↔ ∀ j, f j z = 0)) :
    ∃ s : Finset (AnalyticGerm n), adim2_germ n A x = s.inf (adim2_zero n) := by
  classical
  let g : Fin m → AnalyticGerm n := fun i ↦
    ⟨Germ.ofFun (fun z ↦ f i (x + z)), fun z ↦ f i (x + z),
      (hf i x hxU).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp), rfl⟩
  refine ⟨Finset.univ.image g, ?_⟩
  simp only [adim2_germ, adim2_zero, Finset.inf_image, Finset.inf_apply]
  have hinf : ∀ t : Finset (Fin m),
      t.inf (adim2_zero n ∘ g) =
        Filter.Germ.ofFun (fun z ↦ ∀ i ∈ t, f i (x + z) = 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        apply Filter.Germ.coe_eq.mpr
        exact Filter.Eventually.of_forall (by simp)
    | @insert a t ha ih =>
        rw [Finset.inf_insert, ih]
        apply Filter.Germ.coe_eq.mpr
        exact Filter.Eventually.of_forall (by simp [adim2_zero, g, ha])
  rw [hinf]
  apply Filter.Germ.coe_eq.mpr
  have hc : ContinuousAt (fun z : Fin n → ℂ ↦ x + z) 0 :=
    continuousAt_const.add continuousAt_id
  filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds (by simpa using hxU))] with z hz
  simp only [Finset.mem_univ, forall_const, g]
  exact propext (hA (x + z) hz)


/-- Nearby local components cannot exceed a uniform dimension bound at the anchor. -/
theorem adim9b_component_dimension_upper_near (n e m : ℕ)
    (A : Set (Fin (n + 1) → ℂ))
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin (n + 1) → ℂ) ∈ U)
    (f : Fin m → (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hA : ∀ z ∈ U, (z ∈ A ↔ ∀ j, f j z = 0))
    (hdim : ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A 0)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) ≤ (e : WithBot ℕ∞)) :
    ∃ W : Set (Fin (n + 1) → ℂ), IsOpen W ∧ (0 : Fin (n + 1) → ℂ) ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, ∀ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A y)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) ≤ (e : WithBot ℕ∞) := by
  classical
  have hloc : ∃ U' : Set (Fin (n + 1) → ℂ), IsOpen U' ∧ (0 : Fin (n + 1) → ℂ) ∈ U' ∧
      ∃ s : Finset ((Fin (n + 1) → ℂ) → ℂ), (∀ h ∈ s, AnalyticOnNhd ℂ h U') ∧
        ∀ z ∈ U', (z ∈ A ↔ ∀ h ∈ s, h z = 0) := by
    refine ⟨U, hU, hU0, Finset.univ.image f, ?_, ?_⟩
    · intro h hh
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hh
      exact hf j
    · intro z hz
      simpa only [Finset.forall_mem_image, Finset.mem_univ, forall_const] using hA z hz
  obtain ⟨H, hH, hHdim⟩ := adim9b_local_dimH n e A hloc hdim
  obtain ⟨W, hWsub, hWopen, hW0⟩ := mem_nhds_iff.mp (inter_mem hH (hU.mem_nhds hU0))
  refine ⟨W, hWopen, hW0, fun z hz ↦ (hWsub hz).2, ?_⟩
  intro y hy Q hQ
  obtain ⟨s, hs⟩ := adim9b_local_equations_of_representatives (n + 1) m A y U hU
    (hWsub hy).2 f hf hA
  obtain ⟨F, hF, hcover⟩ := adim3_minimal_prime_cover (n + 1) s
  have hQF : Q ∈ F := by
    rw [← hs] at hF
    change Q ∈ (F : Set (Ideal (AnalyticGerm (n + 1))))
    rw [hF]
    exact hQ
  have hsub : adim2_zeroSet (n + 1) Q ≤ adim2_germ (n + 1) A y := by
    rw [hs, hcover]
    exact Finset.le_sup hQF
  let B : Set (Fin (n + 1) → ℂ) := {z | y + z ∈ A ∩ H}
  have hB : adim2_germ (n + 1) B 0 = adim2_germ (n + 1) A y := by
    apply Germ.coe_eq.mpr
    have ht : ContinuousAt (fun z : Fin (n + 1) → ℂ ↦ y + z) 0 :=
      continuousAt_const.add continuousAt_id
    have hHy : H ∈ 𝓝 y := mem_of_superset (hWopen.mem_nhds hy) fun z hz ↦ (hWsub hz).1
    filter_upwards [ht.preimage_mem_nhds (by simpa only [add_zero] using hHy)] with z hz
    apply propext
    rw [zero_add]
    change (y + z ∈ A ∧ y + z ∈ H) ↔ y + z ∈ A
    exact ⟨And.left, fun ha ↦ ⟨ha, hz⟩⟩
  apply adim9b_prime_dimension_le_of_dimH (n + 1) e B Q hQ.isPrime (hB.symm ▸ hsub)
  exact (isometry_add_left y).antilipschitzWith.dimH_preimage_le (A ∩ H) |>.trans hHdim

#print axioms adim9b_component_dimension_upper_near

/-- The upper inequality in local purity follows from the local Hausdorff bound. -/
theorem adim9b_local_purity_upper (n e m : ℕ)
    (P : Ideal (AnalyticGerm (n + 1)))
    (hdim : ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (e : WithBot ℕ∞))
    (g : Fin m → AnalyticGerm (n + 1))
    (hgen : Ideal.span (Set.range g) = P)
    (f : Fin m → (Fin (n + 1) → ℂ) → ℂ)
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin (n + 1) → ℂ) ∈ U)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hrep : ∀ j, Germ.ofFun (f j) = (g j).val) :
    ∃ W : Set (Fin (n + 1) → ℂ), IsOpen W ∧ (0 : Fin (n + 1) → ℂ) ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, ∀ Q ∈ (adim2_ideal (n + 1)
        (adim2_germ (n + 1) {z | ∀ j, f j z = 0} y)).minimalPrimes,
          ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) ≤ (e : WithBot ℕ∞) := by
  have hPI : P ≤ adim2_ideal (n + 1)
      (adim2_germ (n + 1) {z | ∀ j, f j z = 0} 0) := by
    rw [← hgen]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change adim2_germ (n + 1) {z | ∀ j, f j z = 0} 0 ≤ adim2_zero (n + 1) (g j)
    unfold adim2_germ adim2_zero
    rw [← hrep j]
    change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), (∀ j, f j (0 + z) = 0) → f j z = 0
    filter_upwards with z hz
    simpa only [zero_add] using hz j
  apply adim9b_component_dimension_upper_near n e m {z | ∀ j, f j z = 0}
    U hU hU0 f hf (fun _ _ ↦ Iff.rfl)
  intro Q hQ
  rw [← hdim]
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor (hPI.trans hQ.le))
    (Ideal.Quotient.factor_surjective (hPI.trans hQ.le))

#print axioms adim9b_local_purity_upper

/-- Finite equations for a prime germ are pure of the expected dimension off a nonzero discriminant. -/
theorem adim9b_prime_regular_locus (n e m : ℕ)
    (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
    (hdim : ringKrullDim (AnalyticGerm n ⧸ P) = (e : WithBot ℕ∞))
    (g : Fin m → AnalyticGerm n) (hgen : Ideal.span (Set.range g) = P)
    (f : Fin m → (Fin n → ℂ) → ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
    (hrep : ∀ j, Germ.ofFun (f j) = (g j).val) :
    ∃ (π : (Fin n → ℂ) →L[ℂ] (Fin e → ℂ))
      (δ : AnalyticGerm e) (Δ : (Fin e → ℂ) → ℂ),
      δ ≠ 0 ∧ AnalyticAt ℂ Δ 0 ∧ Germ.ofFun Δ = δ.val ∧
      ∃ W : Set (Fin n → ℂ), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
        ∀ y ∈ W, (∀ j, f j y = 0) → Δ (π y) ≠ 0 →
          ∀ Q ∈ (adim2_ideal n (adim2_germ n {z | ∀ j, f j z = 0} y)).minimalPrimes,
            ringKrullDim (AnalyticGerm n ⧸ Q) = (e : WithBot ℕ∞) := by
  classical
  obtain ⟨d, π, θ, -, hfinite, hinj, hcomp, hparam⟩ := adim5_finite_parameters n P hP
  have hde : d = e := by
    have hh := (adim6_parameter_dimension d).symm.trans (hparam.trans hdim)
    exact_mod_cast hh
  subst d
  choose rep hrepa hr using fun a : AnalyticGerm n ↦ a.property
  let G := Finset.univ.image g
  have hG : Ideal.span (G : Set (AnalyticGerm n)) = P := by
    simpa only [G, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hgen
  obtain ⟨δ, Δ, hδ, hΔ, hΔrep, H, hH, hgood⟩ :=
    adim9b_off_discriminant_germ_dimension n e P hP π θ hfinite hinj hcomp G hG rep hr
  have hbridge : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ j, rep (g j) z = f j z :=
    Filter.eventually_all.mpr fun j ↦ Germ.coe_eq.mp ((hr (g j)).trans (hrep j).symm)
  obtain ⟨W, hWsub, hWopen, hW0⟩ :=
    mem_nhds_iff.mp (inter_mem (inter_mem hH (hU.mem_nhds hU0)) hbridge)
  have hzero (z : Fin n → ℂ) (hz : z ∈ W) :
      (∀ j, f j z = 0) ↔ (∀ a ∈ G, rep a z = 0) := by
    simp only [G, Finset.forall_mem_image, Finset.mem_univ, forall_const]
    have he : ∀ j, rep (g j) z = f j z := (hWsub hz).2
    simp only [he]
  refine ⟨π, δ, Δ, hδ, hΔ, hΔrep, W, hWopen, hW0, fun z hz ↦ (hWsub hz).1.2, ?_⟩
  intro y hy hyf hyΔ Q hQ
  have heq : adim2_germ n {z | ∀ j, f j z = 0} y =
      adim2_germ n {z | ∀ a ∈ G, rep a z = 0} y := by
    apply Germ.coe_eq.mpr
    have ht : ContinuousAt (fun z : Fin n → ℂ ↦ y + z) 0 :=
      continuousAt_const.add continuousAt_id
    filter_upwards [ht.preimage_mem_nhds
      (hWopen.mem_nhds (by simpa only [add_zero] using hy))] with z hz
    exact propext (hzero (y + z) hz)
  obtain ⟨hp, hd⟩ := hgood y (hWsub hy).1.1 ((hzero y hy).mp hyf) hyΔ
  rw [heq] at hQ
  have hQI : Q = adim2_ideal n (adim2_germ n {z | ∀ a ∈ G, rep a z = 0} y) :=
    (hQ.2 ⟨hp, le_rfl⟩ hQ.le).antisymm hQ.le
  rw [hQI]
  exact hd

#print axioms adim9b_prime_regular_locus

open IntermediateField in
theorem adim9b_primitive_pair_in_infinite_set {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra K L] [Finite (IntermediateField K L)]
    (ι : k →+* K) (s : Set k) (hs : s.Infinite) (α β : L) :
    ∃ c ∈ s, IntermediateField.adjoin K {α, β} =
      IntermediateField.adjoin K {α + (ι c) • β} := by
  letI : Infinite s := hs.to_subtype
  let f : s → IntermediateField K L := fun c ↦ adjoin K {α + (ι c.val) • β}
  obtain ⟨x, y, hneq, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨x.val, x.property, le_antisymm ?_ ?_⟩
  · rw [adjoin_le_iff]
    have hx : α + (ι x.val) • β ∈ adjoin K {α + (ι x.val) • β} :=
      mem_adjoin_simple_self K _
    have hy : α + (ι y.val) • β ∈ adjoin K {α + (ι x.val) • β} := by
      rw [show adjoin K {α + (ι x.val) • β} = adjoin K {α + (ι y.val) • β} from heq]
      exact mem_adjoin_simple_self K _
    have hβ := sub_mem hx hy
    rw [show (α + (ι x.val) • β) - (α + (ι y.val) • β) =
      (ι x.val - ι y.val) • β by rw [sub_smul]; abel] at hβ
    replace hβ := smul_mem _ hβ (x := (ι x.val - ι y.val)⁻¹)
    have hdiff : ι x.val - ι y.val ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hneq (Subtype.ext (ι.injective h)))
    rw [smul_smul, inv_mul_cancel₀ hdiff, one_smul] at hβ
    have hα : α ∈ adjoin K {α + (ι x.val) • β} := by
      simpa using sub_mem hx (smul_mem _ hβ (x := ι x.val))
    rintro z (rfl | rfl) <;> assumption
  · rw [adjoin_simple_le_iff]
    have hα : α ∈ adjoin K {α, β} := subset_adjoin K _ (Set.mem_insert α {β})
    have hβ : β ∈ adjoin K {α, β} := subset_adjoin K _ (Set.mem_insert_of_mem α rfl)
    exact (adjoin K {α, β}).add_mem hα ((adjoin K {α, β}).smul_mem hβ)

/-- Only finitely many scalars fail to generate the two-element intermediate field. -/
theorem adim9b_primitive_pair_cofinite {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra K L] [Finite (IntermediateField K L)]
    (ι : k →+* K) (α β : L) :
    ∀ᶠ c in Filter.cofinite, IntermediateField.adjoin K {α, β} =
      IntermediateField.adjoin K {α + (ι c) • β} := by
  rw [Filter.eventually_cofinite]
  by_contra h
  obtain ⟨c, hc, he⟩ := adim9b_primitive_pair_in_infinite_set ι _ h α β
  exact hc he

/-- Perturbing a primitive element has only finitely many exceptional scalars. -/
theorem adim9b_primitive_perturbation_cofinite {k K L : Type*}
    [Field k] [Field K] [Field L] [Algebra K L]
    [Finite (IntermediateField K L)] (ι : k →+* K) (α β : L)
    (hα : IntermediateField.adjoin K {α} = ⊤) :
    ∀ᶠ c in Filter.cofinite, IntermediateField.adjoin K {α + (ι c) • β} = ⊤ := by
  have hpair : IntermediateField.adjoin K {α, β} = ⊤ := by
    apply top_unique
    rw [← hα]
    apply IntermediateField.adjoin.mono
    exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  filter_upwards [adim9b_primitive_pair_cofinite ι α β] with c hc
  exact hc.symm.trans hpair

#print axioms adim9b_primitive_pair_in_infinite_set
#print axioms adim9b_primitive_pair_cofinite
#print axioms adim9b_primitive_perturbation_cofinite

/-- A nonconstant affine scalar expression vanishes at at most one scalar. -/
theorem adim9b_affine_ne_zero_cofinite (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ c : ℂ in Filter.cofinite, a + c * b ≠ 0 := by
  by_cases hb : b = 0
  · exact Filter.Eventually.of_forall (by simpa [hb] using h.resolve_right (not_not.mpr hb))
  · filter_upwards [Filter.eventually_cofinite_ne (-a / b)] with c hc
    intro hz
    apply hc
    apply (eq_div_iff hb).mpr
    linear_combination hz

/-- Finitely many nonzero linear functionals have a simultaneous nonzero value. -/
theorem adim9b_avoid_finite_linear_kernels {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset (V →ₗ[ℂ] ℂ)) (hs : ∀ e ∈ s, e ≠ 0) :
    ∃ v : V, ∀ e ∈ s, e v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert e s he ih =>
    obtain ⟨v, hv⟩ := ih (fun f hf ↦ hs f (Finset.mem_insert_of_mem hf))
    have hene : e ≠ 0 := hs e (Finset.mem_insert_self _ _)
    obtain ⟨x, hx⟩ : ∃ x, e x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hene (LinearMap.ext h)
    have hold : ∀ᶠ c : ℂ in Filter.cofinite, ∀ f ∈ s, f (v + c • x) ≠ 0 := by
      apply (Filter.eventually_all_finite s.finite_toSet).mpr
      intro f hf
      simpa only [map_add, map_smul, smul_eq_mul] using
        adim9b_affine_ne_zero_cofinite (f v) (f x) (Or.inl (hv f hf))
    have hnew : ∀ᶠ c : ℂ in Filter.cofinite, e (v + c • x) ≠ 0 := by
      simpa only [map_add, map_smul, smul_eq_mul] using
        adim9b_affine_ne_zero_cofinite (e v) (e x) (Or.inr hx)
    obtain ⟨c, hc, hc'⟩ := (hold.and hnew).exists
    exact ⟨v + c • x, fun f hf ↦ (Finset.mem_insert.mp hf).elim
      (fun h ↦ h ▸ hc') (hc f)⟩

/-- Primitive linear combinations can preserve any finite list of nonvanishing constraints. -/
theorem adim9b_linear_primitive_with_constraints
    {K L V : Type*} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [Finite (IntermediateField K L)] [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] L) (E : Finset (V →ₗ[ℂ] ℂ))
    (hE : ∀ e ∈ E, e ≠ 0) (s : Finset V) :
    ∃ v : V, (∀ e ∈ E, e v ≠ 0) ∧
      ∀ x ∈ s, T x ∈ IntermediateField.adjoin K {T v} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v, hv⟩ := adim9b_avoid_finite_linear_kernels E hE
    exact ⟨v, hv, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨v, hv, hmem⟩ := ih
    have hgood : ∀ᶠ c : ℂ in Filter.cofinite, ∀ e ∈ E, e (v + c • x) ≠ 0 := by
      apply (Filter.eventually_all_finite E.finite_toSet).mpr
      intro e he
      simpa only [map_add, map_smul, smul_eq_mul] using
        adim9b_affine_ne_zero_cofinite (e v) (e x) (Or.inl (hv e he))
    obtain ⟨c, hc, hfield⟩ := (hgood.and
      (adim9b_primitive_pair_cofinite (algebraMap ℂ K) (T v) (T x))).exists
    have hTv : T (v + c • x) = T v + (algebraMap ℂ K c) • T x := by
      rw [map_add, map_smul, IsScalarTower.algebraMap_smul]
    refine ⟨v + c • x, hc, ?_⟩
    intro y hy
    rw [hTv, ← hfield]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)
    · apply (show IntermediateField.adjoin K {T v} ≤
          IntermediateField.adjoin K {T v, T x} from ?_) (hmem y hy)
      apply IntermediateField.adjoin.mono
      exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)

#print axioms adim9b_affine_ne_zero_cofinite
#print axioms adim9b_avoid_finite_linear_kernels
#print axioms adim9b_linear_primitive_with_constraints

/-- A primitive linear coordinate can avoid finitely many prescribed nonzero vectors. -/
theorem adim9b_primitive_linear_form_avoiding
    {K L : Type*} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [Finite (IntermediateField K L)] (n : ℕ)
    (T : ((Fin n → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] L)
    (F : Finset (Fin n → ℂ)) (hF : ∀ z ∈ F, z ≠ 0) :
    ∃ ℓ : (Fin n → ℂ) →L[ℂ] ℂ, (∀ z ∈ F, ℓ z ≠ 0) ∧
      ∀ i : Fin n, T (ContinuousLinearMap.proj i) ∈ IntermediateField.adjoin K {T ℓ} := by
  classical
  let ev : (Fin n → ℂ) → (((Fin n → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] ℂ) := fun z ↦
    { toFun := fun ℓ ↦ ℓ z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev : ∀ e ∈ F.image ev, e ≠ 0 := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    intro hez
    apply hF z hz
    funext i
    exact congrArg (fun f : ((Fin n → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] ℂ ↦
      f (ContinuousLinearMap.proj i)) hez
  obtain ⟨ℓ, hℓ, hcoords⟩ := adim9b_linear_primitive_with_constraints (K := K) T
    (F.image ev) hev (Finset.univ.image (fun i : Fin n ↦
      (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ)))
  exact ⟨ℓ, fun z hz ↦ hℓ (ev z) (Finset.mem_image.mpr ⟨z, hz, rfl⟩),
    fun i ↦ hcoords _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩

/-- Primitivity, finite-fibre separation and nonvanishing on a projection kernel
can be imposed simultaneously on a linear coordinate. -/
theorem adim9b_primitive_linear_form_separating
    {K L : Type*} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [Finite (IntermediateField K L)] (n d : ℕ)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (T : ((Fin n → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] L)
    (F : Finset (Fin n → ℂ)) :
    ∃ ℓ : (Fin n → ℂ) →L[ℂ] ℂ,
      Set.InjOn ℓ (F : Set (Fin n → ℂ)) ∧
      (d < n → ∃ z, π z = 0 ∧ ℓ z ≠ 0) ∧
      ∀ i : Fin n, T (ContinuousLinearMap.proj i) ∈ IntermediateField.adjoin K {T ℓ} := by
  classical
  let D := ((F ×ˢ F).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ p.1 - p.2)
  have hD : ∀ z ∈ D, z ≠ 0 := by
    intro z hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hxy).2
  have hsep (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (hℓ : ∀ z ∈ D, ℓ z ≠ 0) :
      Set.InjOn ℓ (F : Set (Fin n → ℂ)) := by
    intro x hx y hy heq
    by_contra hne
    have hz : x - y ∈ D := Finset.mem_image.mpr ⟨(x, y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩, rfl⟩
    exact hℓ _ hz (by rw [map_sub, heq, sub_self])
  by_cases hnd : d < n
  · have hker : LinearMap.ker π.toLinearMap ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simpa using hnd
    obtain ⟨z, hzπ, hz⟩ := (Submodule.ne_bot_iff _).mp hker
    obtain ⟨ℓ, hℓ, hc⟩ := adim9b_primitive_linear_form_avoiding (K := K) n T
      (insert z D) (by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hz
        · exact hD w hw)
    exact ⟨ℓ, hsep ℓ (fun w hw ↦ hℓ w (Finset.mem_insert_of_mem hw)),
      fun _ ↦ ⟨z, hzπ, hℓ z (Finset.mem_insert_self _ _)⟩, hc⟩
  · obtain ⟨ℓ, hℓ, hc⟩ := adim9b_primitive_linear_form_avoiding (K := K) n T D hD
    exact ⟨ℓ, hsep ℓ hℓ, fun h ↦ (hnd h).elim, hc⟩

#print axioms adim9b_primitive_linear_form_avoiding
#print axioms adim9b_primitive_linear_form_separating

#print axioms adim9b_simultaneous_division
#print axioms adim9b_polynomial_simultaneous_division
#print axioms adim9b_parameter_pullback
#print axioms adim9b_parameter_pullback_rep
#print axioms adim9b_parameter_pullback_quotient
#print axioms adim9b_polynomial_eval_germ
#print axioms adim9b_coordinate_polynomial_rep
#print axioms adim9b_division_remainder_in_quotient

end HodgeLean.Foundations
end
