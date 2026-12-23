module

public import HodgeLean.Foundations.AnalyticGermLyingOverProofsPart1

@[expose] public section

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
namespace HodgeLean.Foundations

private theorem adim7_weierstrass_representative (d : ℕ)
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

private theorem adim7_weierstrass_root_near (d : ℕ)
    (Q : Polynomial (AnalyticGerm d)) (q : Polynomial ((Fin d → ℂ) → ℂ))
    (hQ : IsWeierstrassPolynomial Q)
    (hq : ∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧
      Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Set (Fin d → ℂ), IsOpen V ∧ (0 : Fin d → ℂ) ∈ V ∧
      ∀ w ∈ V, ∃ t : ℂ,
        q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 ∧ ‖t‖ < ε := by
  classical
  obtain ⟨k, a, hk, ha, ha0, hqform⟩ :=
    adim7_weierstrass_representative d Q q hQ hq
  have hsmall : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t,
      AnalyticDivisorAlgebraic4.monicInLast a (w, t) = 0 → ‖t‖ < ε :=
    AnalyticDivisorAlgebraic4.spec_monicInLast_roots_small
      (fun i ↦ (ha i).continuousAt) ha0 hε
  obtain ⟨V, hVsub, hVopen, hV0⟩ := mem_nhds_iff.mp (hqform.and hsmall)
  refine ⟨V, hVopen, hV0, ?_⟩
  intro w hw
  have hform := (hVsub hw).1
  have hroot_small := (hVsub hw).2
  let p : Polynomial ℂ := q.map (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w)
  let p₀ : Polynomial ℂ := X ^ k + ∑ i : Fin k, C (a i w) * X ^ (i : ℕ)
  have hp₀monic : p₀.Monic := by
    exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt (fun i ↦ a i w))
  have hp₀deg : p₀.natDegree = k := by
    have h := Polynomial.natDegree_add_eq_left_of_degree_lt
      (show (∑ i : Fin k, C (a i w) * X ^ (i : ℕ) : Polynomial ℂ).degree <
          (X ^ k : Polynomial ℂ).degree by
        simpa only [Polynomial.degree_X_pow] using
          (Polynomial.degree_sum_fin_lt (fun i ↦ a i w)))
    simpa [p₀] using h
  have hp : p = p₀ := by
    apply Polynomial.funext
    intro t
    rw [show p.eval t = q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t by
      simp [p, Polynomial.eval₂_eq_eval_map]]
    rw [hform]
    simp only [p₀, AnalyticDivisorAlgebraic4.monicInLast, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]
  have hpdeg : 0 < p.degree := by
    rw [hp, ← Polynomial.natDegree_pos_iff_degree_pos, hp₀deg]
    exact hk
  obtain ⟨t, ht⟩ := Complex.exists_root hpdeg
  refine ⟨t, ?_, ?_⟩
  · simpa [p, Polynomial.eval₂_eq_eval_map] using ht.eq_zero
  · apply hroot_small t
    rw [← hform]
    simpa [p, Polynomial.eval₂_eq_eval_map] using ht.eq_zero

/-- All reconstructed coordinates tend uniformly to zero along the primitive roots. -/
private theorem adim7_reconstructed_coordinates_small (n d : ℕ) (P : Ideal (AnalyticGerm n))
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
    obtain ⟨W, hW, hWx⟩ := AnalyticGermLyingOverProofsPart1.adim7_coordinate_weierstrass n d P hP π θ hfinite hcomp c hc i
    obtain ⟨u, humonic, hu⟩ := AnalyticGermLyingOverProofsPart1.adim7_monic_representative d W hW.1
    obtain ⟨k, a, _, ha, ha0, hform⟩ := adim7_weierstrass_representative d W u hW hu
    have hbound := AnalyticDivisorAlgebraic4.spec_monicInLast_roots_small
      (fun j ↦ (ha j).continuousAt) ha0 hε
    have hrelation := AnalyticGermLyingOverProofsPart1.adim7_coordinate_relation d θ (Ideal.Quotient.mk P v)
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

/-- Primitive roots reconstruct points in any prescribed neighbourhood with the correct linear data. -/
private theorem adim7_reconstructed_roots_in_neighbourhood (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P.IsPrime) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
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
    (hQ : IsWeierstrassPolynomial Q)
    (hmin : ∀ T : Polynomial (AnalyticGerm d),
      T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T)
    (hcoord : ∀ i, θ δ * Ideal.Quotient.mk P (c i) =
      (R i).eval₂ θ (Ideal.Quotient.mk P v))
    (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (hq : ∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧
      Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔrep : Germ.ofFun Δ = δ.val)
    (hr : ∀ j i, AnalyticAt ℂ ((r j).coeff i) 0 ∧
      Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U) :
    ∃ V : Set (Fin d → ℂ), IsOpen V ∧ (0 : Fin d → ℂ) ∈ V ∧
      ∀ w ∈ V, Δ w ≠ 0 → ∃ t : ℂ,
        q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 ∧
        let z : Fin n → ℂ := fun i ↦
          (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w
        z ∈ U ∧ π z = w ∧ ℓ z = t := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hU0)
  have hsmall := adim7_reconstructed_coordinates_small n d P hP.ne_top π θ hfinite
    hcomp c hc v Q δ R hmin hcoord q Δ r (fun i ↦ (hq i).2) hΔrep
    (fun j i ↦ (hr j i).2) ε hε
  have hlinear := AnalyticGermLyingOverProofsPart1.adim7_reconstructed_projection_and_primitive n d P π θ hcomp c hc v
    Q δ R hmin hcoord q Δ r (fun i ↦ (hq i).2) hΔrep (fun j i ↦ (hr j i).2) ℓ hv
  obtain ⟨V₀, hV₀sub, hV₀open, hV₀zero⟩ := mem_nhds_iff.mp (hsmall.and hlinear)
  obtain ⟨V₁, hV₁open, hV₁zero, hroot⟩ :=
    adim7_weierstrass_root_near d Q q hQ hq 1 zero_lt_one
  refine ⟨V₀ ∩ V₁, hV₀open.inter hV₁open, ⟨hV₀zero, hV₁zero⟩, ?_⟩
  intro w hw hΔw
  obtain ⟨t, ht, _⟩ := hroot w hw.2
  refine ⟨t, ht, ?_, (hV₀sub hw.1).2 t hΔw ht⟩
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  exact (pi_norm_lt_iff hε).mpr ((hV₀sub hw.1).1 t hΔw ht)

/-- Weierstrass division permits any finite dimensional complex parameter space. -/
private theorem adim7_division_with_parameters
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

/-- Separate the first fibre coordinate, retaining the other coordinates as parameters. -/
private def adim7_split_fibre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (n : ℕ) :
    (E × (Fin (n + 1) → ℂ)) ≃L[ℂ] ((E × (Fin n → ℂ)) × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ ((p.1, Fin.tail p.2), p.2 0)
      invFun := fun p ↦ (p.1.1, Fin.cons p.2 p.1.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- Successive division gives an exact analytic identity with a bounded polynomial remainder. -/
private theorem adim7_simultaneous_division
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
      let L := adim7_split_fibre (E := E) n
      obtain ⟨q₀, hq₀, b₀, hb₀, hdiv⟩ := adim7_division_with_parameters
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

/-- Division by representative coordinate polynomials holds on a common product neighbourhood. -/
private theorem adim7_polynomial_simultaneous_division (n d : ℕ)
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
  have hform (i : Fin n) := adim7_weierstrass_representative d (W i) (u i) (hW i) (hu i)
  choose k a hk ha ha0 heq using hform
  obtain ⟨q, b, hq, hb, hdiv⟩ := adim7_simultaneous_division n k a ha ha0 f hf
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

/-- Pullback of analytic germs along the linear parameter map. -/
private def adim7_parameter_pullback {n d : ℕ}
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

private theorem adim7_parameter_pullback_rep {n d : ℕ}
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (a : AnalyticGerm d) (f : (Fin d → ℂ) → ℂ) (hrep : Germ.ofFun f = a.val) :
    Germ.ofFun (fun z ↦ f (π z)) = (adim7_parameter_pullback π a).val := by
  change _ = a.val.compTendsto π (by
    simpa only [ContinuousAt, map_zero] using π.continuous.continuousAt (x := 0))
  rw [← hrep]
  rfl

/-- Compatibility identifies the parameter map with pullback followed by the quotient map. -/
private theorem adim7_parameter_pullback_quotient {n d : ℕ} (P : Ideal (AnalyticGerm n))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b) :
    (Ideal.Quotient.mk P).comp (adim7_parameter_pullback π) = θ := by
  ext a
  obtain ⟨f, hf, hrep⟩ := a.property
  exact (hcomp a f hf hrep _ (adim7_parameter_pullback_rep π a f hrep)).symm

/-- Polynomial evaluation commutes with passing from functions to germs. -/
private theorem adim7_polynomial_eval_germ (n : ℕ)
    (p : Polynomial ((Fin n → ℂ) → ℂ)) (x : (Fin n → ℂ) → ℂ) :
    Germ.ofFun (fun z ↦ p.eval₂ (Pi.evalRingHom (fun _ : Fin n → ℂ ↦ ℂ) z) (x z)) =
      (p.map (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)))).eval (Germ.ofFun x) := by
  have heq : (fun z ↦ p.eval₂ (Pi.evalRingHom (fun _ : Fin n → ℂ ↦ ℂ) z) (x z)) =
      p.eval x := by
    funext z
    exact Polynomial.eval₂_at_apply _ _
  rw [heq, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) x).symm

/-- Coordinate-polynomial representatives remain exact after parameter pullback. -/
private theorem adim7_coordinate_polynomial_rep (n d : ℕ)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (W : Polynomial (AnalyticGerm d)) (u : Polynomial ((Fin d → ℂ) → ℂ))
    (hu : ∀ j, Germ.ofFun (u.coeff j) = (W.coeff j).val)
    (i : Fin n) (c : AnalyticGerm n)
    (hc : c.val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i)) :
    Germ.ofFun (fun z ↦ u.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (π z)) (z i)) =
      (W.eval₂ (adim7_parameter_pullback π) c).val := by
  let τ : ((Fin d → ℂ) → ℂ) →+* ((Fin n → ℂ) → ℂ) :=
    RingHom.pi (fun z ↦ Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (π z))
  have hm : (u.map τ).map (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) =
      W.map ((analyticGermSubring n).subtype.comp (adim7_parameter_pullback π)) := by
    ext j
    simp only [Polynomial.coeff_map, RingHom.comp_apply]
    exact adim7_parameter_pullback_rep π (W.coeff j) (u.coeff j) (hu j)
  have heq := adim7_polynomial_eval_germ n (u.map τ) (fun z ↦ z i)
  rw [hm, ← hc] at heq
  have hl : (fun z ↦ (u.map τ).eval₂
      (Pi.evalRingHom (fun _ : Fin n → ℂ ↦ ℂ) z) (z i)) =
      (fun z ↦ u.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (π z)) (z i)) := by
    funext z
    rw [Polynomial.eval₂_map]
    rfl
  rw [hl] at heq
  rw [Polynomial.eval_map] at heq
  exact heq.trans (Polynomial.hom_eval₂ W (adim7_parameter_pullback π)
    (analyticGermSubring n).subtype c).symm

/-- An exact analytic division identity puts its finite remainder in the prime ideal. -/
private theorem adim7_division_remainder_in_quotient (n d : ℕ)
    {ι : Type*} [Fintype ι] (P : Ideal (AnalyticGerm n))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hcomp : (Ideal.Quotient.mk P).comp (adim7_parameter_pullback π) = θ)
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
  have heq : g = (∑ i, qg i * (W i).eval₂ (adim7_parameter_pullback π) (c i)) +
      ∑ j, adim7_parameter_pullback π (B j) * ∏ i, c i ^ e j i := by
    apply Subtype.ext
    change g.val = (analyticGermSubring n).subtype
      ((∑ i, qg i * (W i).eval₂ (adim7_parameter_pullback π) (c i)) +
        ∑ j, adim7_parameter_pullback π (B j) * ∏ i, c i ^ e j i)
    rw [map_add, map_sum, map_sum]
    simp only [map_mul, map_prod, map_pow, Subring.subtype_apply]
    simp_rw [← hf, ← adim7_coordinate_polynomial_rep n d π _ _ (hu _) _ _ (hc _),
      ← adim7_parameter_pullback_rep π _ _ (hb _), hc]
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
  have hB (j : ι) : Ideal.Quotient.mk P (adim7_parameter_pullback π (B j)) = θ (B j) :=
    RingHom.congr_fun hcomp (B j)
  simpa only [hB, Finset.sum_const_zero, zero_add,
    Ideal.Quotient.eq_zero_iff_mem.mpr hg] using hmap.symm

/-- Exact simultaneous division transfers analytic equations to reconstructed roots. -/
private theorem adim7_analytic_equation_at_roots (n d : ℕ) (P : Ideal (AnalyticGerm n))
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
  choose W hW hWzero using AnalyticGermLyingOverProofsPart1.adim7_coordinate_weierstrass n d P hP π θ hfinite hcomp c hc
  have hurep (i : Fin n) := AnalyticGermLyingOverProofsPart1.adim7_monic_representative d (W i) (hW i).1
  choose u humonic hu using hurep
  obtain ⟨k, a, b, _, ha, hb, hdiv⟩ := adim7_polynomial_simultaneous_division n d W u hW hu
    (fun p ↦ f p.2) (hf.comp_of_eq analyticAt_snd rfl)
  let B : ((i : Fin n) → Fin (k i)) → AnalyticGerm d :=
    fun e ↦ ⟨Germ.ofFun (b e), b e, hb e, rfl⟩
  have hgraph : Tendsto (fun z ↦ (π z, z)) (𝓝 (0 : Fin n → ℂ)) (𝓝 0) := by
    let L : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin n → ℂ) :=
      π.prod (ContinuousLinearMap.id ℂ (Fin n → ℂ))
    have ht : Tendsto L (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt, map_zero] using L.continuous.continuousAt (x := 0)
    exact ht
  have hF := adim7_division_remainder_in_quotient n d P π θ
    (adim7_parameter_pullback_quotient P π θ hcomp) c hc W u (fun i j ↦ (hu i j).2)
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
  have hrem := AnalyticGermLyingOverProofsPart1.adim7_polynomial_equations_at_roots n d _ N θ (Ideal.Quotient.mk P v)
    Q δ (fun i ↦ Ideal.Quotient.mk P (c i)) R hmin hcoord (fun j ↦ B (J.symm j))
    (fun j i ↦ (J.symm j i : ℕ)) hN hF' q Δ r (fun j ↦ b (J.symm j)) hq hΔ hr (fun _ ↦ rfl)
  have hrelations (i : Fin n) := AnalyticGermLyingOverProofsPart1.adim7_coordinate_relation d θ (Ideal.Quotient.mk P v)
    (Ideal.Quotient.mk P (c i)) Q (W i) (R i) δ hmin (hcoord i) (hW i).1 (hWzero i)
    q (u i) (r i) Δ hq (fun j ↦ (hu i j).2) (humonic i) (hr i) hΔ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hdiv
  have hsmall := adim7_reconstructed_coordinates_small n d P hP π θ hfinite hcomp c hc v Q δ R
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

/-- Roots of one primitive relation realize the simultaneous analytic equations.
Coefficient representatives and the common denominator are explicit data.
Source: Gunning--Rossi, III.C, local parametrization; Nicolaescu, Theorem 9.2.11 and Remark 9.2.12(b). -/
theorem adim7_roots_off_discriminant_aux (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P.IsPrime) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i))
    (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm n)
    (hv : v.val = Germ.ofFun (fun z ↦ ℓ z))
    (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
    (R : Fin n → Polynomial (AnalyticGerm d))
    (hQ : IsWeierstrassPolynomial Q) (hδ : δ ≠ 0)
    (hmin : ∀ T : Polynomial (AnalyticGerm d),
      T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T)
    (hcoord : ∀ i, θ δ * Ideal.Quotient.mk P (c i) =
      (R i).eval₂ θ (Ideal.Quotient.mk P v))
    (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (hq : ∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧
      Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔ : AnalyticAt ℂ Δ 0) (hΔrep : Germ.ofFun Δ = δ.val)
    (hr : ∀ j i, AnalyticAt ℂ ((r j).coeff i) 0 ∧
      Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val)
    (m : ℕ) (g : Fin m → AnalyticGerm n) (hgen : Ideal.span (Set.range g) = P)
    (f : Fin m → (Fin n → ℂ) → ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hrep : ∀ j, Germ.ofFun (f j) = (g j).val) :
    ∃ V : Set (Fin d → ℂ), IsOpen V ∧ (0 : Fin d → ℂ) ∈ V ∧
      ∀ w ∈ V, Δ w ≠ 0 → ∃ t : ℂ,
        q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 ∧
        let z : Fin n → ℂ := fun i ↦
          (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w
        z ∈ U ∧ π z = w ∧ ℓ z = t ∧ ∀ j, f j z = 0 := by
  have hzero (j : Fin m) := adim7_analytic_equation_at_roots n d P hP.ne_top π θ hfinite
    hcomp c hc v Q δ R hmin hcoord q Δ r (fun i ↦ (hq i).2) hΔrep
    (fun i j ↦ (hr i j).2) (g j)
    (hgen ▸ Ideal.subset_span (Set.mem_range_self j)) (f j) (hf j 0 hU0) (hrep j)
  obtain ⟨V₀, hV₀sub, hV₀open, hV₀zero⟩ :=
    mem_nhds_iff.mp (Filter.eventually_all.mpr hzero)
  obtain ⟨V₁, hV₁open, hV₁zero, hroot⟩ := adim7_reconstructed_roots_in_neighbourhood
    n d P hP π θ hfinite hcomp c hc ℓ v hv Q δ R hQ hmin hcoord q Δ r hq hΔrep hr U hU hU0
  refine ⟨V₀ ∩ V₁, hV₀open.inter hV₁open, ⟨hV₀zero, hV₁zero⟩, ?_⟩
  intro w hw hΔw
  obtain ⟨t, ht, hz, hπ, hℓ⟩ := hroot w hw.2 hΔw
  exact ⟨t, ht, hz, hπ, hℓ, fun j ↦ hV₀sub hw.1 j t hΔw ht⟩

#print axioms adim7_roots_off_discriminant_aux

/-- Every root of the primitive relation off the discriminant reconstructs a small point of
the zero germ, with the given parameter and primitive coordinate.
Source: Gunning--Rossi, III.C, local parametrization; Nicolaescu, Theorem 9.2.11 and Remark 9.2.12(b). -/
theorem adim7_reconstructed_roots_realised (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P.IsPrime) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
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
    (hΔ : Germ.ofFun Δ = δ.val)
    (hr : ∀ j i, Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val)
    (ε : ℝ) (hε : 0 < ε)
    (g : AnalyticGerm n) (hg : g ∈ P) (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) (hfrep : Germ.ofFun f = g.val) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      let z : Fin n → ℂ := fun i ↦
        (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w
      ‖z‖ < ε ∧ π z = w ∧ ℓ z = t ∧ f z = 0 := by
  filter_upwards [adim7_reconstructed_coordinates_small n d P hP.ne_top π θ hfinite hcomp c hc
      v Q δ R hmin hcoord q Δ r hq hΔ hr ε hε,
    AnalyticGermLyingOverProofsPart1.adim7_reconstructed_projection_and_primitive n d P π θ hcomp c hc v Q δ R hmin hcoord
      q Δ r hq hΔ hr ℓ hv,
    adim7_analytic_equation_at_roots n d P hP.ne_top π θ hfinite hcomp c hc v Q δ R hmin
      hcoord q Δ r hq hΔ hr g hg f hf hfrep] with w hsmall hlin hzero
  intro t hΔw ht
  exact ⟨(pi_norm_lt_iff hε).mpr (hsmall t hΔw ht), (hlin t hΔw ht).1, (hlin t hΔw ht).2,
    hzero t hΔw ht⟩

private theorem adim7_dense_nonvanishing (d : ℕ)
    (V : Set (Fin d → ℂ)) (hV : IsOpen V) (hV0 : (0 : Fin d → ℂ) ∈ V)
    (hconn : IsPreconnected V) (Δ : (Fin d → ℂ) → ℂ)
    (hΔ : AnalyticOnNhd ℂ Δ V) (hne : ¬ (Δ =ᶠ[𝓝 (0 : Fin d → ℂ)] fun _ ↦ 0)) :
    Dense {w : V | Δ w.val ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hmeet
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU
  obtain ⟨w, hwU⟩ := hUne
  have hwO : w.val ∈ O := by
    have : w ∈ (Subtype.val : V → Fin d → ℂ) ⁻¹' O := by simpa [hOU] using hwU
    exact this
  have hzeroU : ∀ x ∈ U, Δ x.val = 0 := by
    intro x hxU
    by_contra hx
    exact hmeet ⟨x, hxU, hx⟩
  have hlocal : Δ =ᶠ[𝓝 w.val] fun _ ↦ 0 := by
    filter_upwards [hO.mem_nhds hwO, hV.mem_nhds w.property] with x hxO hxV
    have hxU : (⟨x, hxV⟩ : V) ∈ U := by
      rw [← hOU]
      exact hxO
    simpa using hzeroU ⟨x, hxV⟩ hxU
  have hall : Set.EqOn Δ 0 V :=
    hΔ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn w.property hlocal
  apply hne
  filter_upwards [hV.mem_nhds hV0] with x hx
  exact hall hx

/-- A proper image containing the complement of a nonzero analytic discriminant
fills a connected parameter neighbourhood.
Source: Gunning--Rossi, I.A, identity theorem, and III.C, proper finite representatives. -/
theorem adim7_close_across_discriminant_aux (d : ℕ)
    (V : Set (Fin d → ℂ)) (hV : IsOpen V) (hV0 : (0 : Fin d → ℂ) ∈ V)
    (hconn : IsPreconnected V) (Δ : (Fin d → ℂ) → ℂ)
    (hΔ : AnalyticOnNhd ℂ Δ V) (hne : ¬ (Δ =ᶠ[𝓝 (0 : Fin d → ℂ)] fun _ ↦ 0))
    (Z : Type*) [TopologicalSpace Z] (p : Z → V) (hproper : IsProperMap p)
    (hroot : ∀ w : V, Δ w.val ≠ 0 → ∃ z, p z = w) :
    Function.Surjective p := by
  have hdense : Dense {w : V | Δ w.val ≠ 0} :=
    adim7_dense_nonvanishing d V hV hV0 hconn Δ hΔ hne
  have hsub : {w : V | Δ w.val ≠ 0} ⊆ Set.range p := by
    intro w hw
    exact hroot w hw
  have hclosure : closure {w : V | Δ w.val ≠ 0} ⊆ Set.range p :=
    closure_minimal hsub hproper.isClosed_range
  intro w
  apply hclosure
  rw [hdense.closure_eq]
  exact Set.mem_univ w

/-- Source: Gunning--Rossi, III.B--C, local parametrization; Grauert--Remmert, Coherent Analytic Sheaves, Chapter 3. -/
theorem adim7_surjective_projection_aux (n d m : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P.IsPrime) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P)) (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (f : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ f 0 → Germ.ofFun f = a.val → ∀ (b : AnalyticGerm n),
      Germ.ofFun (fun z ↦ f (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (g : Fin m → AnalyticGerm n) (hgen : Ideal.span (Set.range g) = P)
    (f : Fin m → (Fin n → ℂ) → ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hrep : ∀ j, Germ.ofFun (f j) = (g j).val) :
    ∃ (W : Set (Fin n → ℂ)) (V : Set (Fin d → ℂ)),
      IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
      IsOpen V ∧ (0 : Fin d → ℂ) ∈ V ∧
      ∃ p : {z : Fin n → ℂ // z ∈ W ∧ ∀ j, f j z = 0} → V,
        (∀ z, (p z).val = π z.val) ∧ IsProperMap p ∧
        (∀ w : V, (p ⁻¹' {w}).Finite) ∧ Function.Surjective p ∧
        ∀ z, (p z).val = 0 → z.val = 0 := by
  classical
  let c : Fin n → AnalyticGerm n := fun i ↦
    ⟨Germ.ofFun (fun z : Fin n → ℂ ↦ z i),
      fun z ↦ z i,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0, rfl⟩
  have hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i) := fun _ ↦ rfl
  obtain ⟨ℓ, v, Q, δ, R, B, C, hv, hℓ, hQ, hδ, hbezout, hmin, hcoord⟩ :=
    adim7_primitive_form_aux n d P hP π θ hfinite hinj hcomp c hc
  obtain ⟨W₀, V₀, hW₀, hW₀0, hW₀U, hV₀, hV₀0, p₀, hp₀, hproper,
      hfib, hzero⟩ :=
    adim6_confined_projection_aux n d m P hP.ne_top π θ hfinite hcomp
      g hgen f U hU hU0 hf hrep
  choose qa hqa hqrep using fun i ↦ (Q.coeff i).property
  choose Δ hΔ hΔrep using δ.property
  choose ra hra hrrep using fun j i ↦ ((R j).coeff i).property
  let q : Polynomial ((Fin d → ℂ) → ℂ) :=
    Q.sum fun i _ ↦ Polynomial.monomial i (qa i)
  let r : Fin n → Polynomial ((Fin d → ℂ) → ℂ) := fun j ↦
    (R j).sum fun i _ ↦ Polynomial.monomial i (ra j i)
  have coeff_representative (P : Polynomial (AnalyticGerm d))
      (c : ℕ → (Fin d → ℂ) → ℂ) (i : ℕ) :
      (P.sum fun j _ ↦ Polynomial.monomial j (c j)).coeff i =
        if i ∈ P.support then c i else 0 := by
    simp only [Polynomial.sum, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq' P.support i c]
  have hq : ∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧
      Germ.ofFun (q.coeff i) = (Q.coeff i).val := by
    intro i
    by_cases hi : i ∈ Q.support
    · simpa [q, coeff_representative, hi] using
        And.intro (hqa i) (hqrep i)
    · have hQi : Q.coeff i = 0 := by
        simpa [Polynomial.mem_support_iff] using hi
      simpa [q, coeff_representative, hi, hQi] using
        (And.intro (show AnalyticAt ℂ (0 : (Fin d → ℂ) → ℂ) 0 from analyticAt_const)
          (rfl : Germ.ofFun (0 : (Fin d → ℂ) → ℂ) = (0 : AnalyticGerm d).val))
  have hr : ∀ j i, AnalyticAt ℂ ((r j).coeff i) 0 ∧
      Germ.ofFun ((r j).coeff i) = ((R j).coeff i).val := by
    intro j i
    by_cases hi : i ∈ (R j).support
    · simpa [r, coeff_representative, hi] using
        And.intro (hra j i) (hrrep j i)
    · have hRi : (R j).coeff i = 0 := by
        simpa [Polynomial.mem_support_iff] using hi
      simpa [r, coeff_representative, hi, hRi] using
        (And.intro (show AnalyticAt ℂ (0 : (Fin d → ℂ) → ℂ) 0 from analyticAt_const)
          (rfl : Germ.ofFun (0 : (Fin d → ℂ) → ℂ) = (0 : AnalyticGerm d).val))
  obtain ⟨V₁, hV₁, hV₁0, hroots⟩ :=
    adim7_roots_off_discriminant_aux n d P hP π θ hfinite hinj hcomp c hc
      ℓ v hv Q δ R hQ hδ hmin hcoord q Δ r hq hΔ hΔrep hr
      m g hgen f W₀ hW₀ hW₀0 (fun j z hz ↦ hf j z (hW₀U hz)) hrep
  have hnear : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      w ∈ V₀ ∧ w ∈ V₁ ∧ AnalyticAt ℂ Δ w := by
    filter_upwards [hV₀.mem_nhds hV₀0, hV₁.mem_nhds hV₁0,
      hΔ.eventually_analyticAt] with w hw₀ hw₁ hwΔ
    exact ⟨hw₀, hw₁, hwΔ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let V : Set (Fin d → ℂ) := Metric.ball 0 ε
  have hV : IsOpen V := Metric.isOpen_ball
  have hV0 : (0 : Fin d → ℂ) ∈ V := Metric.mem_ball_self hε
  have hVV₀ : V ⊆ V₀ := fun w hw ↦ (hball hw).1
  have hVV₁ : V ⊆ V₁ := fun w hw ↦ (hball hw).2.1
  have hΔV : AnalyticOnNhd ℂ Δ V := fun w hw ↦ (hball hw).2.2
  have hΔne : ¬ (Δ =ᶠ[𝓝 (0 : Fin d → ℂ)] fun _ ↦ 0) := by
    intro he
    apply hδ
    apply Subtype.ext
    rw [← hΔrep]
    exact Filter.EventuallyEq.germ_eq he
  let W : Set (Fin n → ℂ) := W₀ ∩ π ⁻¹' V
  have hW : IsOpen W := hW₀.inter (hV.preimage π.continuous)
  have hW0 : (0 : Fin n → ℂ) ∈ W := by
    exact ⟨hW₀0, by simp [V, hε]⟩
  have hWU : W ⊆ U := fun _ hz ↦ hW₀U hz.1
  let A := {z : Fin n → ℂ // z ∈ W ∧ ∀ j, f j z = 0}
  let V' : Set V₀ := Subtype.val ⁻¹' V
  let A' : Set {z : Fin n → ℂ // z ∈ W₀ ∧ ∀ j, f j z = 0} := p₀ ⁻¹' V'
  let eV : V ≃ₜ V' :=
    { toFun := fun w ↦ ⟨⟨w.val, hVV₀ w.property⟩, w.property⟩
      invFun := fun w ↦ ⟨w.val.val, w.property⟩
      left_inv := by intro w; rfl
      right_inv := by intro w; rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val }
  let e : A ≃ₜ A' :=
    { toFun := fun z ↦ by
        have hzW : z.val ∈ W₀ ∧ π z.val ∈ V := by simpa [W] using z.property.1
        refine ⟨⟨z.val, hzW.1, z.property.2⟩, ?_⟩
        change (p₀ ⟨z.val, hzW.1, z.property.2⟩).val ∈ V
        rw [hp₀]
        exact hzW.2
      invFun := fun z ↦ by
        have hzV : π z.val.val ∈ V := by
          have hzprop := z.property
          change (p₀ z.val).val ∈ V at hzprop
          rwa [hp₀] at hzprop
        exact ⟨z.val.val, ⟨by exact ⟨z.val.property.1, hzV⟩, z.val.property.2⟩⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val }
  let p : A → V := eV.symm ∘ (V'.restrictPreimage p₀ : A' → V') ∘ e
  have hp : ∀ z, (p z).val = π z.val := by
    intro z
    exact hp₀ (e z)
  have hpProper : IsProperMap p :=
    eV.symm.isProperMap.comp ((hproper.restrictPreimage V').comp e.isProperMap)
  have hpFinite : ∀ w : V, (p ⁻¹' {w}).Finite := by
    intro w
    let w₀ : V₀ := ⟨w.val, hVV₀ w.property⟩
    let ι : A → {z : Fin n → ℂ // z ∈ W₀ ∧ ∀ j, f j z = 0} := fun z ↦ (e z).val
    have hι : Function.Injective ι := Subtype.val_injective.comp e.injective
    have hs : p ⁻¹' {w} ⊆ ι ⁻¹' (p₀ ⁻¹' {w₀}) := by
      intro z hz
      change p z = w at hz
      change p₀ (ι z) = w₀
      apply Subtype.ext
      have hzval := congrArg Subtype.val hz
      change (p z).val = w.val at hzval
      rw [hp z] at hzval
      exact (hp₀ (ι z)).trans (by simpa [ι, e] using hzval)
    exact (Set.Finite.preimage hι.injOn (hfib w₀)).subset hs
  have hpRoot : ∀ w : V, Δ w.val ≠ 0 → ∃ z, p z = w := by
    intro w hw
    obtain ⟨t, ht, hrest⟩ := hroots w.val (hVV₁ w.property) hw
    dsimp only at hrest
    let z : Fin n → ℂ := fun i ↦
      (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w.val) t / Δ w.val
    change z ∈ W₀ ∧ π z = w.val ∧ ℓ z = t ∧ ∀ j, f j z = 0 at hrest
    obtain ⟨hzW₀, hzπ, hzℓ, hzf⟩ := hrest
    have hzV : π z ∈ V := by rw [hzπ]; exact w.property
    let za : A := ⟨z, ⟨hzW₀, hzV⟩, hzf⟩
    refine ⟨za, Subtype.ext ?_⟩
    exact (hp za).trans hzπ
  have hpSurj : Function.Surjective p :=
    adim7_close_across_discriminant_aux d V hV hV0
      (convex_ball 0 ε).isPreconnected Δ hΔV hΔne A p hpProper hpRoot
  refine ⟨W, V, hW, hW0, hWU, hV, hV0, p, hp, hpProper, hpFinite, hpSurj, ?_⟩
  intro z hz
  apply hzero (e z)
  exact (hp₀ (e z)).trans ((hp z).symm.trans hz)

private theorem adim7_local_equations_of_representatives (n m : ℕ)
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
  simp only [adim2_germ, Finset.inf_image]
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
        exact Filter.Eventually.of_forall (by simp)
  rw [hinf]
  apply Filter.Germ.coe_eq.mpr
  have hc : ContinuousAt (fun z : Fin n → ℂ ↦ x + z) 0 :=
    continuousAt_const.add continuousAt_id
  filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds (by simpa using hxU))] with z hz
  simp only [Finset.mem_univ, forall_const]
  exact propext (hA (x + z) hz)

/-- Source: Gunning--Rossi, III.B--C, irreducible components and dimension; de Jong--Pfister, Chapters 3--4. -/
theorem adim7_component_comparison_aux (n : ℕ) (A : Set (Fin (n + 1) → ℂ))
    (x : Fin (n + 1) → ℂ) (hx : x ∈ A)
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U) (hxU : x ∈ U)
    (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hA : ∀ z ∈ U, (z ∈ A ↔ ∀ j, f j z = 0))
    (hdim : ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A x)).minimalPrimes,
      (1 : WithBot ℕ∞) ≤ ringKrullDim (AnalyticGerm (n + 1) ⧸ P)) :
    ∃ F : Finset (Ideal (AnalyticGerm (n + 1))),
      (F : Set (Ideal (AnalyticGerm (n + 1)))) =
        (adim2_ideal (n + 1) (adim2_germ (n + 1) A x)).minimalPrimes ∧
      adim2_germ (n + 1) A x = F.sup (adim2_zeroSet (n + 1)) ∧
      ∀ P ∈ F, adim2_zeroSet (n + 1) P ≤ adim2_germ (n + 1) A x ∧
        ∃ (d : ℕ) (π : (Fin (n + 1) → ℂ) →L[ℂ] (Fin d → ℂ))
          (θ : AnalyticGerm d →+* (AnalyticGerm (n + 1) ⧸ P)),
          1 ≤ d ∧ d ≤ n + 1 ∧ θ.Finite ∧ Function.Injective θ ∧
          (∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
            AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm (n + 1),
            Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b) ∧
          ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞) := by
  classical
  obtain ⟨s, hs⟩ :=
    adim7_local_equations_of_representatives (n + 1) m A x U hU hxU f hf hA
  obtain ⟨F, hF, hcover⟩ := adim3_minimal_prime_cover (n + 1) s
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [hs]
    exact hF
  · rw [hs]
    exact hcover
  · intro P hPF
    have hPmin : P ∈
        (adim2_ideal (n + 1) (adim2_germ (n + 1) A x)).minimalPrimes := by
      rw [hs, ← hF]
      exact hPF
    constructor
    · rw [hs, hcover]
      exact Finset.le_sup hPF
    · obtain ⟨d, π, θ, hdle, hfinite, hinj, hcomp, hparam⟩ :=
        adim5_finite_parameters (n + 1) P hPmin.isPrime
      have hquot : ringKrullDim (AnalyticGerm (n + 1) ⧸ P) =
          (d : WithBot ℕ∞) := by
        rw [← adim6_parameter_dimension d]
        exact hparam.symm
      have hdpos : 1 ≤ d := by
        have hdpos' : (1 : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
          rw [← hquot]
          exact hdim P hPmin
        exact_mod_cast hdpos'
      exact ⟨d, π, θ, hdpos, hdle, hfinite, hinj, hcomp, hquot⟩

end HodgeLean.Foundations
