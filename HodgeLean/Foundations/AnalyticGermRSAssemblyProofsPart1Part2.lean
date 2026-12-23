module

public import HodgeLean.Foundations.AnalyticGermRSAssemblyProofsPart1Part1

@[expose] public section

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open scoped NNReal ENNReal MeasureTheory
namespace HodgeLean.Foundations

private theorem adim9_polynomial_roots_of_relation (d : ℕ)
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
  apply AnalyticGermRSAssemblyProofsPart1Part1.adim9_polynomial_roots_of_germ_dvd d p q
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

private theorem adim9_linear_relation {A B : Type*} [CommRing A] [CommRing B]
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

private theorem adim9_linear_reconstruction (n d : ℕ)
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
  have hT := adim9_linear_relation n θ v δ c R hcoord a S hlinear
  filter_upwards [adim9_polynomial_roots_of_relation d θ v Q T hmin hT q p hq hp]
    with w hw
  intro t hΔw ht
  have heq := hw t ht
  simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Pi.evalRingHom_apply, sub_eq_zero] at heq
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, heq, mul_div_cancel_left₀ _ hΔw]

private theorem adim9_linear_germ_identity (n d : ℕ) (P : Ideal (AnalyticGerm n))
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

private theorem adim9_linear_form_reconstruction (n d : ℕ) (P : Ideal (AnalyticGerm n))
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
    exact adim9_linear_germ_identity n d P π θ hcomp c hc L b hb a (fun _ ↦ rfl)
  filter_upwards [adim9_linear_reconstruction n d θ (Ideal.Quotient.mk P v) Q δ
    (fun i ↦ Ideal.Quotient.mk P (c i)) R hmin hcoord a S hlinear q Δ r
    (fun i _ ↦ L (Pi.single i 1)) s hq hΔ hr (fun _ ↦ rfl) hs] with w hw
  intro t hΔw ht
  rw [← hw t hΔw ht]
  conv_lhs => rw [pi_eq_sum_univ'
    (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w)]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

private theorem adim9_reconstructed_projection_and_primitive (n d : ℕ) (P : Ideal (AnalyticGerm n))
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
  have hℓ := adim9_linear_form_reconstruction n d P π θ hcomp c hc v Q δ R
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
      adim9_linear_form_reconstruction n d P π θ hcomp c hc v Q δ R hmin hcoord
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

private theorem adim9_coordinate_relation (d : ℕ) {B : Type*} [CommRing B]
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
  filter_upwards [adim9_polynomial_roots_of_relation d θ v Q T hmin hT q p hq hp]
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

private theorem adim9_coordinate_weierstrass (n d : ℕ) (P : Ideal (AnalyticGerm n))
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

private theorem adim9_weierstrass_representative (d : ℕ)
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

private theorem adim9_reconstructed_coordinates_small (n d : ℕ) (P : Ideal (AnalyticGerm n))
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
    obtain ⟨W, hW, hWx⟩ := adim9_coordinate_weierstrass n d P hP π θ hfinite hcomp c hc i
    obtain ⟨u, humonic, hu⟩ := AnalyticGermRSAssemblyProofsPart1Part1.adim9_monic_representative d W hW.1
    obtain ⟨k, a, _, ha, ha0, hform⟩ := adim9_weierstrass_representative d W u hW hu
    have hbound := AnalyticDivisorAlgebraic4.spec_monicInLast_roots_small
      (fun j ↦ (ha j).continuousAt) ha0 hε
    have hrelation := adim9_coordinate_relation d θ (Ideal.Quotient.mk P v)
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


/-- Finitely supported analytic polynomial coefficients are analytic together
on one neighbourhood, including the zero coefficients outside the support. -/
private theorem adim9_coefficients_eventually_analytic {d : ℕ}
    (q : Polynomial ((Fin d → ℂ) → ℂ))
    (hq : ∀ i, AnalyticAt ℂ (q.coeff i) 0) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ i, AnalyticAt ℂ (q.coeff i) w := by
  classical
  have hfinite : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      ∀ i ∈ q.support, AnalyticAt ℂ (q.coeff i) w := by
    rw [Finset.eventually_all]
    exact fun i _ ↦ (hq i).eventually_analyticAt
  filter_upwards [hfinite] with w hw i
  by_cases hi : i ∈ q.support
  · exact hw i hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    exact analyticAt_const

/-- Primitive representatives yield a regular line on which the denominator and
polynomial discriminant never vanish, inside any prescribed neighbourhood. -/
private theorem adim9_primitive_regular_line {n d : ℕ} (hd : 0 < d)
    (Q B C : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
    (hQ : IsWeierstrassPolynomial Q)
    (hbezout : B * Q + C * Q.derivative = Polynomial.C δ)
    (q : Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ))
    (hq : ∀ i, AnalyticAt ℂ (q.coeff i) 0 ∧
      Germ.ofFun (q.coeff i) = (Q.coeff i).val)
    (hΔ : AnalyticAt ℂ Δ 0) (hΔrep : Germ.ofFun Δ = δ.val)
    (hne : ¬ (Δ =ᶠ[𝓝 0] fun _ ↦ 0))
    (hr : ∀ j i, AnalyticAt ℂ ((r j).coeff i) 0)
    (V : Set (Fin d → ℂ)) (hV : V ∈ 𝓝 (0 : Fin d → ℂ)) :
    ∃ (k : ℕ) (a : Fin k → (Fin d → ℂ) → ℂ) (e : Fin d → ℂ),
      0 < k ∧ e ≠ 0 ∧ (∀ j, a j 0 = 0) ∧
      ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 →
        t • e ∈ V ∧ Δ (t • e) ≠ 0 ∧ AnalyticAt ℂ Δ (t • e) ∧
        (∀ j i, AnalyticAt ℂ ((r j).coeff i) (t • e)) ∧
        (∀ j, AnalyticAt ℂ (a j) (t • e)) ∧
        AnalyticDivisorAlgebraic5.weierstrassDiscr a (t • e) ≠ 0 ∧
        q.map (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (t • e)) =
          AnalyticDivisorAlgebraic5.monicPoly a (t • e) := by
  obtain ⟨k, a, hk, ha, ha0, hform⟩ := adim9_weierstrass_representative d Q q hQ hq
  have hrnear := Filter.eventually_all.mpr fun j ↦
    adim9_coefficients_eventually_analytic (r j) (hr j)
  have hanear := Filter.eventually_all.mpr fun j ↦ (ha j).eventually_analyticAt
  have hsep := AnalyticGermRSAssemblyProofsPart1Part1.adim9_separable_off_denominator Q B C δ hbezout q Δ
    (fun i ↦ (hq i).2) hΔrep
  have hnear : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      w ∈ V ∧ AnalyticAt ℂ Δ w ∧ (∀ j i, AnalyticAt ℂ ((r j).coeff i) w) ∧
      (∀ j, AnalyticAt ℂ (a j) w) ∧
      (Δ w ≠ 0 → (q.map (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w)).Separable) ∧
      q.map (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) =
        AnalyticDivisorAlgebraic5.monicPoly a w := by
    filter_upwards [hV, hΔ.eventually_analyticAt, hrnear, hanear, hsep, hform]
      with w hwV hwΔ hwr hwa hws hwf
    refine ⟨hwV, hwΔ, hwr, hwa, hws, Polynomial.funext fun z ↦ ?_⟩
    rw [Polynomial.eval_map, hwf,
      (AnalyticDivisorAlgebraic5.spec_monicPoly a w).2.2]
  obtain ⟨e, he, hline⟩ := AnalyticGermRSAssemblyProofsPart1Part1.adim9_nonzero_germ_line hd Δ hΔ hne _ hnear
  refine ⟨k, a, e, hk, he, ha0, ?_⟩
  intro t ht
  obtain ⟨⟨hVt, hΔt, hrt, hat, hsept, hformt⟩, hnet⟩ := hline t ht
  refine ⟨hVt, hnet, hΔt, hrt, hat, ?_, hformt⟩
  apply (AnalyticDivisorAlgebraic5.gaga5b_discr_ne_zero_iff_separable
    (AnalyticDivisorAlgebraic5.spec_monicPoly a (t • e)).1).mpr
  rw [← hformt]
  exact hsept hnet


/-- An existentially admissible primitive root over each parameter suffices for
an analytic disc; projection and shrinking hold for all reconstructed roots. -/
private theorem adim9_disc_from_primitive_candidates {n d k : ℕ}
    (a : Fin k → (Fin d → ℂ) → ℂ) (e : Fin d → ℂ) (he : e ≠ 0)
    (r : Fin n → Polynomial ((Fin d → ℂ) → ℂ)) (Δ : (Fin d → ℂ) → ℂ)
    (ha : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∀ j, AnalyticAt ℂ (a j) (t • e))
    (hdiscr : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 →
      AnalyticDivisorAlgebraic5.weierstrassDiscr a (t • e) ≠ 0)
    (hr : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∀ j i,
      AnalyticAt ℂ ((r j).coeff i) (t • e))
    (hΔ : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → AnalyticAt ℂ Δ (t • e))
    (hΔne : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → Δ (t • e) ≠ 0)
    (K : Set (Fin n → ℂ)) (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ V : Set (Fin n → ℂ), IsOpen V ∧ x ∈ V ∧
      ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) V) ∧
        ∀ z ∈ V, (z ∈ K ↔ ∀ j, f j z = 0))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (hroot : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∃ v : ℂ,
      (AnalyticDivisorAlgebraic5.monicPoly a (t • e)).eval v = 0 ∧
      (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (t • e)) v /
        Δ (t • e)) ∈ K)
    (hproj : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1 → ∀ v : ℂ,
      (AnalyticDivisorAlgebraic5.monicPoly a (t • e)).eval v = 0 →
      π (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (t • e)) v /
        Δ (t • e)) = t • e)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ v : ℂ,
      (AnalyticDivisorAlgebraic5.monicPoly a (t • e)).eval v = 0 → ∀ i,
        ‖(r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (t • e)) v /
          Δ (t • e)‖ < ε) :
    ∃ G : ℂ → (Fin n → ℂ), AnalyticOnNhd ℂ G (Metric.ball 0 1) ∧
      MapsTo G (Metric.ball 0 1) K ∧ G 0 = 0 ∧
      ∃ u ∈ Metric.ball (0 : ℂ) 1, ∃ v ∈ Metric.ball (0 : ℂ) 1, G u ≠ G v := by
  obtain ⟨m, hm, ρ, hρ, henum⟩ := AnalyticGermRSAssemblyProofsPart1Part1.adim9_polynomial_power_roots a e ha hdiscr
  let w : ℂ → (Fin d → ℂ) := fun t ↦ t ^ m • e
  let g : Fin k → ℂ → (Fin n → ℂ) := fun j t i ↦
    (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (w t)) (ρ j t) / Δ (w t)
  let U : Set ℂ := {t | t ≠ 0 ∧ ‖t‖ < 1}
  have hU : IsOpen U := (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)
  have hpow (t : ℂ) (ht : t ∈ U) : t ^ m ∈ U := by
    exact ⟨pow_ne_zero m ht.1, by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ht.2 (Nat.ne_of_gt hm)⟩
  have hw (t : ℂ) : AnalyticAt ℂ w t :=
    (analyticAt_id.pow m).smul analyticAt_const
  have hg (j : Fin k) : AnalyticOnNhd ℂ (g j) U := by
    intro t ht
    apply analyticAt_pi_iff.mpr
    intro i
    exact (AnalyticGermRSAssemblyProofsPart1Part1.adim9_analytic_polynomial_eval (r i) w (ρ j) t (hw t) (hρ j t ht)
      (hr (t ^ m) (hpow t ht) i)).div
      ((show AnalyticAt ℂ Δ (w t) from hΔ (t ^ m) (hpow t ht)).comp (hw t))
      (hΔne (t ^ m) (hpow t ht))
  have hcover : ∀ t ∈ U, ∃ j, g j t ∈ K := by
    intro t ht
    obtain ⟨v, hv, hvK⟩ := hroot (t ^ m) (hpow t ht)
    obtain ⟨j, hj⟩ := (henum t ht v).mp hv
    exact ⟨j, by simpa only [g, w, hj] using hvK⟩
  have hUne : U.Nonempty := by
    refine ⟨(1 / 2 : ℂ), ?_, ?_⟩ <;> norm_num
  obtain ⟨j, hjK⟩ := AnalyticGermRSAssemblyProofsPart1Part1.adim9_select_admissible_analytic_branch K hK.isClosed hloc U hU hUne
    AnalyticGermRSAssemblyProofsPart1Part1.adim9_punctured_unit_disc_preconnected g hg hcover
  have hmem (t : ℂ) : t ∈ Metric.ball (0 : ℂ) 1 \ {0} ↔ t ∈ U := by
    simp only [Set.mem_diff, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff, U,
      Set.mem_setOf_eq, and_comm]
  have hjroot (t : ℂ) (ht : t ∈ U) :
      (AnalyticDivisorAlgebraic5.monicPoly a (w t)).eval (ρ j t) = 0 :=
    (henum t ht _).mpr ⟨j, rfl⟩
  have hp : ∀ t ∈ Metric.ball (0 : ℂ) 1 \ {0}, π (g j t) = t ^ m • e := by
    intro t ht
    exact hproj (t ^ m) (hpow t ((hmem t).mp ht)) (ρ j t) (hjroot t ((hmem t).mp ht))
  have hpower : Tendsto (fun t : ℂ ↦ t ^ m) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hct : Continuous (fun t : ℂ ↦ t ^ m) := by fun_prop
      have ht := hct.tendsto (0 : ℂ)
      rw [zero_pow (Nat.ne_of_gt hm)] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_ne_zero m ht
  have hUnear : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ U := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with t ht htb
    exact ⟨ht, by simpa only [Metric.mem_ball, dist_zero_right] using htb⟩
  have hlim : Tendsto (g j) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hpower.eventually (hsmall ε hε), hUnear] with t ht htU
    simpa only [Pi.zero_apply, dist_zero_right] using ht (ρ j t) (hjroot t htU) i
  obtain ⟨G, hG, hGK, _, hG0, hne⟩ := AnalyticGermRSAssemblyProofsPart1Part1.adim9_extend_power_sheet_of_tendsto hK
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one) π m hm e he (g j)
    (fun t ht ↦ hg j t ((hmem t).mp ht))
    (fun t ht ↦ hjK ((hmem t).mp ht)) hp hlim
  exact ⟨G, hG, hGK, hG0, hne⟩


/-- Generators of a component prime can include the original local equations,
so their representatives define points in the original set near the anchor. -/
private theorem adim9_prime_representatives {n : ℕ}
    (K : Set (Fin n → ℂ)) (x : Fin n → ℂ)
    (P : Ideal (AnalyticGerm n))
    (hIP : adim2_ideal n (adim2_germ n K x) ≤ P)
    (U₀ : Set (Fin n → ℂ)) (hU₀ : IsOpen U₀) (hxU₀ : x ∈ U₀)
    (m : ℕ) (f₀ : Fin m → (Fin n → ℂ) → ℂ)
    (hf₀ : ∀ j, AnalyticOnNhd ℂ (f₀ j) U₀)
    (hK₀ : ∀ z ∈ U₀, (z ∈ K ↔ ∀ j, f₀ j z = 0)) :
    ∃ (k : ℕ) (g : Fin k → AnalyticGerm n) (f : Fin k → (Fin n → ℂ) → ℂ)
      (U : Set (Fin n → ℂ)),
      Ideal.span (Set.range g) = P ∧ IsOpen U ∧ (0 : Fin n → ℂ) ∈ U ∧
      (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
      (∀ j, Germ.ofFun (f j) = (g j).val) ∧
      ∀ z ∈ U, (∀ j, f j z = 0) → x + z ∈ K := by
  classical
  let a : Fin m → AnalyticGerm n := fun j ↦
    ⟨Germ.ofFun (fun z ↦ f₀ j (x + z)), _,
      (hf₀ j x hxU₀).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp), rfl⟩
  have haP (j : Fin m) : a j ∈ P := by
    apply hIP
    change ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), x + z ∈ K → f₀ j (x + z) = 0
    have htrans : ContinuousAt (fun z : Fin n → ℂ ↦ x + z) 0 :=
      continuousAt_const.add continuousAt_id
    filter_upwards [htrans.preimage_mem_nhds (hU₀.mem_nhds (by simpa using hxU₀))]
      with z hz hzK
    exact (hK₀ (x + z) hz).mp hzK j
  obtain ⟨k, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    ((isNoetherianRing_iff_ideal_fg _).mp (adim_noetherian n) P)
  choose f₁ hf₁ hrep₁ using fun j ↦ (b j).property
  let g : Fin (m + k) → AnalyticGerm n := Fin.addCases a b
  let f : Fin (m + k) → (Fin n → ℂ) → ℂ :=
    Fin.addCases (fun j z ↦ f₀ j (x + z)) f₁
  have hgen : Ideal.span (Set.range g) = P := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · change g (Fin.castAdd k i) ∈ P
        rw [show g (Fin.castAdd k i) = a i by simp only [g, Fin.addCases_left]]
        exact haP i
      · have hbi : b i ∈ P := by
          rw [← hb]
          exact Submodule.subset_span ⟨i, rfl⟩
        change g (Fin.natAdd m i) ∈ P
        rw [show g (Fin.natAdd m i) = b i by simp only [g, Fin.addCases_right]]
        exact hbi
    · rw [← hb]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.natAdd m i, by simp only [g, Fin.addCases_right]⟩
  have hnear : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      x + z ∈ U₀ ∧ ∀ j, AnalyticAt ℂ (f₁ j) z := by
    have htrans : ContinuousAt (fun z : Fin n → ℂ ↦ x + z) 0 :=
      continuousAt_const.add continuousAt_id
    filter_upwards [htrans.preimage_mem_nhds (hU₀.mem_nhds (by simpa using hxU₀)),
      Filter.eventually_all.mpr fun j ↦ (hf₁ j).eventually_analyticAt] with z hz han
    exact ⟨hz, han⟩
  obtain ⟨U, hUsub, hU, hU0⟩ := mem_nhds_iff.mp hnear
  refine ⟨m + k, g, f, U, hgen, hU, hU0, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp only [f, Fin.addCases_left]
      intro z hz
      exact (hf₀ i (x + z) (hUsub hz).1).comp (analyticAt_const.add analyticAt_id)
    · simp only [f, Fin.addCases_right]
      intro z hz
      exact (hUsub hz).2 i
  · intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp only [f, g, Fin.addCases_left]
      rfl
    · simpa only [f, g, Fin.addCases_right] using hrep₁ i
  · intro z hz hzero
    apply (hK₀ (x + z) (hUsub hz).1).mpr
    intro i
    simpa only [f, Fin.addCases_left] using hzero (Fin.castAdd k i)


/-- A positive-dimensional finite component represented inside a compact locally
analytic set supplies a nonconstant analytic disc through the origin. -/
private theorem adim9_disc_of_finite_component {n d : ℕ}
    (K : Set (Fin n → ℂ)) (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ V : Set (Fin n → ℂ), IsOpen V ∧ x ∈ V ∧
      ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) V) ∧
        ∀ z ∈ V, (z ∈ K ↔ ∀ j, f j z = 0))
    (hd : 0 < d) (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (m : ℕ) (g : Fin m → AnalyticGerm n) (hgen : Ideal.span (Set.range g) = P)
    (f : Fin m → (Fin n → ℂ) → ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hrep : ∀ j, Germ.ofFun (f j) = (g j).val)
    (hUK : ∀ z ∈ U, (∀ j, f j z = 0) → z ∈ K) :
    ∃ G : ℂ → (Fin n → ℂ), AnalyticOnNhd ℂ G (Metric.ball 0 1) ∧
      MapsTo G (Metric.ball 0 1) K ∧ G 0 = 0 ∧
      ∃ u ∈ Metric.ball (0 : ℂ) 1, ∃ v ∈ Metric.ball (0 : ℂ) 1, G u ≠ G v := by
  let c : Fin n → AnalyticGerm n := fun i ↦
    ⟨Germ.ofFun (fun z : Fin n → ℂ ↦ z i), _,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0, rfl⟩
  have hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i) := fun _ ↦ rfl
  obtain ⟨ℓ, v, Q, δ, R, B, C, hv, _, hQ, hδ, hbezout, hmin, hcoord,
    q, Δ, r, _, hq, hΔ, hΔrep, hr, hne⟩ :=
    AnalyticGermRSAssemblyProofsPart1Part1.adim9_primitive_representatives n d P hP π θ hfinite hinj hcomp c hc
  obtain ⟨V₀, hV₀, hV₀0, hroots⟩ := adim7_roots_off_discriminant n d P hP π θ
    hfinite hinj hcomp c hc ℓ v hv Q δ R hQ hδ hmin hcoord
    q Δ r hq hΔ hΔrep hr m g hgen f U hU hU0 hf hrep
  have hprojection := adim9_reconstructed_projection_and_primitive n d P π θ hcomp c hc
    v Q δ R hmin hcoord q Δ r (fun i ↦ (hq i).2) hΔrep (fun j i ↦ (hr j i).2) ℓ hv
  have hV : {w | w ∈ V₀ ∧ ∀ t : ℂ, Δ w ≠ 0 →
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t = 0 →
      let z : Fin n → ℂ := fun i ↦
        (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w
      π z = w ∧ ℓ z = t} ∈ 𝓝 (0 : Fin d → ℂ) :=
    Filter.Eventually.and (hV₀.mem_nhds hV₀0) hprojection
  obtain ⟨k, a, e, _, he, _, hline⟩ := adim9_primitive_regular_line hd Q B C δ hQ hbezout
    q Δ r hq hΔ hΔrep hne (fun j i ↦ (hr j i).1) _ hV
  have hpoly (t : ℂ) (ht : t ≠ 0 ∧ ‖t‖ < 1) (z : ℂ) :
      q.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (t • e)) z =
        (AnalyticDivisorAlgebraic5.monicPoly a (t • e)).eval z := by
    rw [← Polynomial.eval_map, (hline t ht).2.2.2.2.2.2]
  apply adim9_disc_from_primitive_candidates a e he r Δ
    (fun t ht ↦ (hline t ht).2.2.2.2.1)
    (fun t ht ↦ (hline t ht).2.2.2.2.2.1)
    (fun t ht ↦ (hline t ht).2.2.2.1)
    (fun t ht ↦ (hline t ht).2.2.1)
    (fun t ht ↦ (hline t ht).2.1) K hK hloc π
  · intro t ht
    obtain ⟨z, hz, hzU, _, _, hzf⟩ :=
      hroots (t • e) (hline t ht).1.1 (hline t ht).2.1
    exact ⟨z, (hpoly t ht z).symm.trans hz, hUK _ hzU hzf⟩
  · intro t ht z hz
    exact ((hline t ht).1.2 z (hline t ht).2.1 ((hpoly t ht z).trans hz)).1
  · intro ε hε
    have hsmall := adim9_reconstructed_coordinates_small n d P hP.ne_top π θ hfinite
      hcomp c hc v Q δ R hmin hcoord q Δ r (fun i ↦ (hq i).2) hΔrep
      (fun j i ↦ (hr j i).2) ε hε
    have hparam : Tendsto (fun t : ℂ ↦ t • e) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℂ ↦ t • e) 0 :=
        continuousAt_id.smul continuousAt_const
      simpa only [zero_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hunit : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 ∧ ‖t‖ < 1 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with t ht htb
      exact ⟨ht, by simpa only [Metric.mem_ball, dist_zero_right] using htb⟩
    filter_upwards [hparam.eventually hsmall, hunit] with t hst ht
    intro z hz
    exact hst z (hline t ht).2.1 ((hpoly t ht z).trans hz)





private lemma adim9_exists_linear_observable_avoiding (n : ℕ)
    (s : Finset (Fin n → ℂ)) (z : Fin n → ℂ) (hz : z ∉ s) :
    ∃ ℓ : (Fin n → ℂ) →L[ℂ] ℂ, ∀ w ∈ s, ℓ z ≠ ℓ w := by
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero
    (K := ℂ) (v := fun w : {w // w ∈ s} ↦ z - w.1) (fun w ↦ sub_ne_zero.mpr <| by
      intro h
      apply hz
      simpa [h] using w.2)
  let ℓ : (Fin n → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap f
  refine ⟨ℓ, fun w hw h ↦ ?_⟩
  have hzero : f (z - w) = 0 := by
    simpa [ℓ, map_sub] using sub_eq_zero.mpr h
  exact (hf ⟨w, hw⟩) hzero

/-- Source: Demailly, Complex Analytic and Differential Geometry (2012), II, Theorem 5.9, p. 104. -/
theorem adim9_compact_analytic_finite_aux (n : ℕ) (K : Set (Fin n → ℂ))
    (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ x ∈ U ∧
      ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ K ↔ ∀ j, f j z = 0)) :
    K.Finite := by
  apply AnalyticGermRSAssemblyProofsPart1Part1.adim9_finite_of_discs_at_accumulation_points hK
  intro x hxK hx
  obtain ⟨P, hP, d, π, θ, hd, _, hfinite, hinj, hcomp, _⟩ :=
    AnalyticGermRSAssemblyProofsPart1Part1.adim9_component_parameters_at_accumulation K x hxK hx
  obtain ⟨U₀, hU₀, hxU₀, m₀, f₀, hf₀, hK₀⟩ := hloc x hxK
  obtain ⟨m, g, f, U, hgen, hU, hU0, hf, hrep, hUK⟩ :=
    adim9_prime_representatives K x P hP.le U₀ hU₀ hxU₀ m₀ f₀ hf₀ hK₀
  let K' : Set (Fin n → ℂ) := (fun z ↦ x + z) ⁻¹' K
  have hK' : IsCompact K' := (Homeomorph.addLeft x).isCompact_preimage.mpr hK
  have hloc' : ∀ y ∈ K', ∃ V : Set (Fin n → ℂ), IsOpen V ∧ y ∈ V ∧
      ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) V) ∧
        ∀ z ∈ V, (z ∈ K' ↔ ∀ j, f j z = 0) := by
    intro y hy
    obtain ⟨V, hV, hyV, k, F, hF, hKV⟩ := hloc (x + y) hy
    refine ⟨(fun z ↦ x + z) ⁻¹' V,
      hV.preimage (continuous_const.add continuous_id), hyV,
      k, fun j z ↦ F j (x + z), ?_, ?_⟩
    · intro j z hz
      exact (hF j (x + z) hz).comp (analyticAt_const.add analyticAt_id)
    · intro z hz
      exact hKV (x + z) hz
  obtain ⟨G, hG, hGK, hG0, u, hu, v, hv, huv⟩ :=
    adim9_disc_of_finite_component K' hK' hloc' hd P hP.isPrime π θ hfinite hinj hcomp
      m g hgen f U hU hU0 hf hrep hUK
  refine ⟨Metric.ball 0 1, 0, fun t ↦ x + G t, Metric.isOpen_ball,
    (convex_ball (0 : ℂ) 1).isPreconnected, Metric.mem_ball_self zero_lt_one,
    ?_, ?_, ?_, u, hu, v, hv, ?_⟩
  · intro t ht
    exact analyticAt_const.add (hG t ht)
  · intro t ht
    exact hGK ht
  · simp only [hG0, add_zero]
  · exact fun h ↦ huv (add_left_cancel h)


private theorem adim9_exists_boundary_radius (n d : ℕ) (A : Set (Fin n → ℂ))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) (R : ℝ)
    (hboundary : ∀ z ∈ closure A, ‖z‖ = R → π z ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ closure A, ‖z‖ = R → ε < ‖π z‖ := by
  let S : Set (Fin n → ℂ) := closure A ∩ Metric.sphere 0 R
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun z hzA hzR ↦ ?_⟩
    have hzS : z ∈ S := ⟨hzA, by simpa [Metric.mem_sphere, dist_zero_right] using hzR⟩
    simpa [hS] using hzS
  · have hSc : IsCompact S :=
      (isCompact_sphere (0 : Fin n → ℂ) R).inter_left isClosed_closure
    obtain ⟨u, huS, hu⟩ := hSc.exists_isMinOn hS
      (π.continuous.norm.continuousOn)
    have huA : u ∈ closure A := huS.1
    have huR : ‖u‖ = R := by
      simpa [Metric.mem_sphere, dist_zero_right] using huS.2
    have hπu : 0 < ‖π u‖ := norm_pos_iff.mpr (hboundary u huA huR)
    refine ⟨‖π u‖ / 2, half_pos hπu, fun z hzA hzR ↦ ?_⟩
    have hzS : z ∈ S := ⟨hzA, by simpa [Metric.mem_sphere, dist_zero_right] using hzR⟩
    exact (half_lt_self hπu).trans_le (hu hzS)

/-- The boundary input concerns the missing origin, not a germ at a point of A.
Source: Demailly, Complex Analytic and Differential Geometry (2012),
II, proof of Theorem 8.7, pp. 119--120, boundary separation and compact fibres. -/
theorem adim9_punctured_confinement_aux (n d : ℕ) (A : Set (Fin n → ℂ))
    (hzero : (0 : Fin n → ℂ) ∉ A)
    (hclosed : IsClosed {z : {z : Fin n → ℂ // z ≠ 0} | z.val ∈ A})
    (hloc : ∀ x ∈ A, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ A ↔ ∀ j, f j z = 0))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) (R : ℝ) (hR : 0 < R)
    (hboundary : ∀ z ∈ closure A, ‖z‖ = R → π z ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ p : {z : Fin n → ℂ // z ∈ A ∧ ‖z‖ < R ∧ ‖π z‖ < ε ∧ π z ≠ 0} →
        {w : Fin d → ℂ // ‖w‖ < ε ∧ w ≠ 0},
        (∀ z, (p z).val = π z.val) ∧ IsProperMap p ∧
        ∀ w, (p ⁻¹' {w}).Finite := by
  classical
  obtain ⟨ε, hε, hεboundary⟩ := adim9_exists_boundary_radius n d A π R hboundary
  let Z := {z : Fin n → ℂ // z ∈ A ∧ ‖z‖ < R ∧ ‖π z‖ < ε ∧ π z ≠ 0}
  let D := {w : Fin d → ℂ // ‖w‖ < ε ∧ w ≠ 0}
  let p : Z → D := fun z ↦ ⟨π z.val, z.property.2.2⟩
  have hpProper : IsProperMap p := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨?_, ?_⟩
    · apply Continuous.subtype_mk
      exact π.continuous.comp continuous_subtype_val
    intro K hK
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    let KV : Set (Fin d → ℂ) := Subtype.val '' K
    have hKV : IsCompact KV := hK.image continuous_subtype_val
    let C : Set (Fin n → ℂ) := Metric.closedBall 0 R ∩ π ⁻¹' KV
    have hC : IsCompact C :=
      (isCompact_closedBall (0 : Fin n → ℂ) R).inter_right
        (hKV.isClosed.preimage π.continuous)
    have hCπ (z : C) : π z.val ≠ 0 := by
      obtain ⟨w, hwK, hw⟩ := z.property.2
      rw [← hw]
      exact w.property.2
    let q : C → {z : Fin n → ℂ // z ≠ 0} := fun z ↦ ⟨z.val, fun hz ↦ hCπ z (by simp [hz])⟩
    have hq : Continuous q := by fun_prop
    let T : Set C := q ⁻¹' {z : {z : Fin n → ℂ // z ≠ 0} | z.val ∈ A}
    have hT : IsCompact T := by
      have hCu : IsCompact (Set.univ : Set C) := by
        rw [IsEmbedding.subtypeVal.isCompact_iff]
        simpa using hC
      simpa [T] using hCu.inter_right (hclosed.preimage hq)
    have himg := hT.image (show Continuous (fun z : C ↦ z.val) by fun_prop)
    convert himg using 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hpxK : p x ∈ K := by simpa using hx
      let c : C := ⟨x.val, by
        refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using x.property.2.1.le,
          ⟨p x, hpxK, rfl⟩⟩⟩
      refine ⟨c, ?_, rfl⟩
      exact x.property.1
    · rintro ⟨x, hx, rfl⟩
      have hxA : x.val ∈ A := hx
      obtain ⟨w, hwK, hw⟩ := x.property.2
      have hwε : ‖π x.val‖ < ε := by rw [← hw]; exact w.property.1
      have hw0 : π x.val ≠ 0 := by rw [← hw]; exact w.property.2
      have hxRle : ‖x.val‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using x.property.1
      have hxR : ‖x.val‖ < R := by
        apply lt_of_le_of_ne hxRle
        intro heq
        have hcl : x.val ∈ closure A := subset_closure hxA
        exact (not_lt_of_ge (hεboundary x.val hcl heq).le) hwε
      let z : Z := ⟨x.val, hxA, hxR, hwε, hw0⟩
      refine ⟨z, ?_, rfl⟩
      change p z ∈ K
      have : p z = w := Subtype.ext (by simpa [p, z] using hw.symm)
      simpa [this] using hwK
  refine ⟨ε, hε, p, fun _ ↦ rfl, hpProper, ?_⟩
  · intro w
    have hc : IsCompact (p ⁻¹' {w}) :=
      hpProper.isCompact_preimage isCompact_singleton
    have hvfinite : (Subtype.val '' (p ⁻¹' {w}) : Set (Fin n → ℂ)).Finite := by
      apply adim9_compact_analytic_finite_aux n _ (hc.image continuous_subtype_val)
      rintro x ⟨z, hz, rfl⟩
      obtain ⟨U, hU, hzU, hU0, m, f, hf, hzero⟩ := hloc z.val z.property.1
      let W := U ∩ {x | ‖x‖ < R} ∩ π ⁻¹' Metric.ball (π z.val) 1
      refine ⟨W, hU.inter (isOpen_lt continuous_norm continuous_const) |>.inter
          (Metric.isOpen_ball.preimage π.continuous), ?_, m + d, ?_, ?_, ?_⟩
      · refine ⟨⟨hzU, z.property.2.1⟩, ?_⟩
        simp
      · intro i x
        exact Sum.elim f (fun j y ↦ π y j - (π z.val) j) (finSumFinEquiv.symm i) x
      · intro i
        rcases finSumFinEquiv.symm i with i | j
        · exact (hf i).mono (inter_subset_left.trans inter_subset_left)
        · exact ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).comp π).analyticOnNhd W).sub
            analyticOnNhd_const)
      · intro y hy
        constructor
        · rintro ⟨a, ha, rfl⟩
          have hpw : p a = w := by simpa using ha
          intro i
          rcases finSumFinEquiv.symm i with i | j
          · exact (hzero a.val (inter_subset_left (inter_subset_left hy))).mp a.property.1 i
          · have hpaz : π a.val = π z.val := by
              calc π a.val = (p a).val := rfl
                _ = w.val := congrArg Subtype.val hpw
                _ = (p z).val := congrArg Subtype.val hz.symm
                _ = π z.val := rfl
            exact sub_eq_zero.mpr (congrFun hpaz j)
        · intro hall
          have hyA : y ∈ A := (hzero y (inter_subset_left (inter_subset_left hy))).mpr fun i ↦
            by simpa using hall (finSumFinEquiv (Sum.inl i))
          have hπy : π y = π z.val := by
            ext j
            exact sub_eq_zero.mp (by simpa using hall (finSumFinEquiv (Sum.inr j)))
          have hyε : ‖π y‖ < ε := by simpa [hπy] using z.property.2.2.1
          have hy0 : π y ≠ 0 := by simpa [hπy] using z.property.2.2.2
          let a : Z := ⟨y, hyA, hy.1.2, hyε, hy0⟩
          refine ⟨a, ?_, rfl⟩
          change p a = w
          exact (Subtype.ext hπy).trans hz
    exact Set.Finite.of_finite_image hvfinite Subtype.val_injective.injOn

private theorem adim9_analytic_coeff_root_product {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set E} (u : Finset ι) {r : ι → E → ℂ}
    (hr : ∀ j ∈ u, AnalyticOnNhd ℂ (r j) D) (i : ℕ) :
    AnalyticOnNhd ℂ (fun x ↦ (∏ j ∈ u, (Polynomial.X - Polynomial.C (r j x))).coeff i) D := by
  classical
  induction u using Finset.induction_on generalizing i with
  | empty => simpa only [Finset.prod_empty] using analyticOnNhd_const
  | @insert j u hju ih =>
      simp only [Finset.prod_insert hju, Polynomial.coeff_mul]
      apply Finset.analyticOnNhd_fun_sum
      intro q hq
      apply AnalyticOnNhd.mul _ (ih (fun l hl ↦ hr l (Finset.mem_insert_of_mem hl)) q.2)
      have hj := hr j (Finset.mem_insert_self j u)
      cases q.1 with
      | zero =>
          simpa only [Polynomial.coeff_sub, Polynomial.coeff_X_zero,
            Polynomial.coeff_C_zero, zero_sub] using! hj.neg
      | succ l =>
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero]
          exact analyticOnNhd_const

private theorem adim9_norm_coeff_root_product_le {ι : Type*} (u : Finset ι)
    (r : ι → ℂ) (R : ℝ) (hR : 0 ≤ R) (hr : ∀ j ∈ u, ‖r j‖ ≤ R) (i : ℕ) :
    ‖(∏ j ∈ u, (Polynomial.X - Polynomial.C (r j))).coeff i‖ ≤ (1 + R) ^ u.card := by
  classical
  induction u using Finset.induction_on generalizing i with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]
      split <;> simp
  | @insert j u hju ih =>
      rw [Finset.prod_insert hju, Finset.card_insert_of_notMem hju, pow_succ']
      cases i with
      | zero =>
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
            neg_mul, norm_neg, norm_mul, ← Polynomial.coeff_zero_eq_eval_zero]
          calc
            ‖r j‖ * ‖(∏ l ∈ u, (X - C (r l))).coeff 0‖
                ≤ R * (1 + R) ^ u.card := mul_le_mul (hr j (Finset.mem_insert_self j u))
                  (ih (fun l hl ↦ hr l (Finset.mem_insert_of_mem hl)) 0) (norm_nonneg _) hR
            _ ≤ (1 + R) * (1 + R) ^ u.card := by gcongr <;> linarith
      | succ i =>
          rw [Polynomial.coeff_X_sub_C_mul]
          calc
            ‖(∏ l ∈ u, (X - C (r l))).coeff i -
                r j * (∏ l ∈ u, (X - C (r l))).coeff (i + 1)‖
                ≤ ‖(∏ l ∈ u, (X - C (r l))).coeff i‖ +
                    ‖r j * (∏ l ∈ u, (X - C (r l))).coeff (i + 1)‖ := norm_sub_le _ _
            _ = ‖(∏ l ∈ u, (X - C (r l))).coeff i‖ +
                    ‖r j‖ * ‖(∏ l ∈ u, (X - C (r l))).coeff (i + 1)‖ := by rw [norm_mul]
            _ ≤ (1 + R) ^ u.card + R * (1 + R) ^ u.card := by
                  gcongr
                  · exact ih (fun l hl ↦ hr l (Finset.mem_insert_of_mem hl)) i
                  · exact hr j (Finset.mem_insert_self j u)
                  · exact ih (fun l hl ↦ hr l (Finset.mem_insert_of_mem hl)) (i + 1)
            _ = (1 + R) * (1 + R) ^ u.card := by ring

/-- The polynomial is constructed from the actual finite fibre, without a global root labeling.
Source: Gunning--Rossi, III.C, symmetric functions of local sheets;
Demailly, Complex Analytic and Differential Geometry (2012), II, proof of Theorem 8.7, p. 120. -/
theorem adim9_sheet_coefficients_aux (n d k : ℕ) (D : Set (Fin d → ℂ))
    (s : (Fin d → ℂ) → Finset (Fin n → ℂ))
    (hsheets : ∀ x ∈ D, ∃ (W : Set (Fin d → ℂ))
      (r : Fin k → (Fin d → ℂ) → (Fin n → ℂ)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ s y ↔ ∃ j, r j y = z)
    (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ x ∈ D, ∀ z ∈ s x, ‖ℓ z‖ ≤ R) :
    (∀ i : ℕ, AnalyticOnNhd ℂ (fun x ↦ (adim9_fibrePolynomial n (s x) ℓ).coeff i) D) ∧
    ∀ x ∈ D, (adim9_fibrePolynomial n (s x) ℓ).Monic ∧
      (adim9_fibrePolynomial n (s x) ℓ).natDegree = k ∧
      (∀ i : ℕ, ‖(adim9_fibrePolynomial n (s x) ℓ).coeff i‖ ≤ (1 + R) ^ k) ∧
      ∀ t : ℂ, (adim9_fibrePolynomial n (s x) ℓ).eval t = 0 ↔
        ∃ z ∈ s x, ℓ z = t := by
  classical
  have hfinset : ∀ x ∈ D, ∀ (W : Set (Fin d → ℂ))
      (r : Fin k → (Fin d → ℂ) → (Fin n → ℂ)),
      (∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ s y ↔ ∃ j, r j y = z) →
      ∀ y ∈ W, s y = Finset.univ.image (fun j ↦ r j y) := by
    intro x hx W r hs y hy
    ext z
    rw [hs y hy |>.2 z]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro i x hx
    obtain ⟨W, r, hWopen, hxW, hWD, hr, hs⟩ := hsheets x hx
    have ha : AnalyticOnNhd ℂ
        (fun y ↦ (∏ j : Fin k, (X - C (ℓ (r j y)))).coeff i) W :=
      adim9_analytic_coeff_root_product Finset.univ
        (fun j _ ↦ ℓ.comp_analyticOnNhd (hr j)) i
    apply (ha x hxW).congr
    filter_upwards [hWopen.mem_nhds hxW] with y hy
    rw [adim9_fibrePolynomial, hfinset x hx W r hs y hy,
      Finset.prod_image (hs y hy).1.injOn]
  · intro x hx
    obtain ⟨W, r, hWopen, hxW, hWD, hr, hs⟩ := hsheets x hx
    have hsx := hs x hxW
    have hs_eq := hfinset x hx W r hs x hxW
    have hcard : (s x).card = k := by
      rw [hs_eq, Finset.card_image_of_injective Finset.univ hsx.1]
      simp
    have hmonic : (adim9_fibrePolynomial n (s x) ℓ).Monic := by
      unfold adim9_fibrePolynomial
      exact Polynomial.monic_prod_of_monic (s x) _ (fun z _ ↦ Polynomial.monic_X_sub_C _)
    refine ⟨hmonic, ?_, ?_, ?_⟩
    · unfold adim9_fibrePolynomial
      rw [Polynomial.natDegree_prod (s x) _ (fun z _ ↦ Polynomial.X_sub_C_ne_zero _)]
      simpa only [Polynomial.natDegree_X_sub_C, Finset.sum_const_zero,
        Finset.sum_const, smul_eq_mul, mul_one] using hcard
    · intro i
      unfold adim9_fibrePolynomial
      simpa only [hcard] using
        (adim9_norm_coeff_root_product_le (s x) (fun z ↦ ℓ z) R hR
          (fun z hz ↦ hbound x hx z hz) i)
    · intro t
      simp only [adim9_fibrePolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
      constructor
      · rintro ⟨z, hz, hzt⟩
        exact ⟨z, hz, hzt.symm⟩
      · rintro ⟨z, hz, hzt⟩
        exact ⟨z, hz, hzt.symm⟩

private lemma adim9_sheet_membership_stable (n d k : ℕ) (D : Set (Fin d → ℂ))
    (s : (Fin d → ℂ) → Finset (Fin n → ℂ))
    (S : Set ((Fin d → ℂ) × (Fin n → ℂ)))
    (hS : IsClopen (((↑) : {p : (Fin d → ℂ) × (Fin n → ℂ) |
      p.1 ∈ D ∧ p.2 ∈ s p.1} → (Fin d → ℂ) × (Fin n → ℂ)) ⁻¹' S))
    (W : Set (Fin d → ℂ)) (r : Fin k → (Fin d → ℂ) → (Fin n → ℂ))
    (x : Fin d → ℂ)
    (hWo : IsOpen W) (hxW : x ∈ W) (hWD : W ⊆ D)
    (hr : ∀ j, AnalyticOnNhd ℂ (r j) W)
    (hcover : ∀ y ∈ W, ∀ z, z ∈ s y ↔ ∃ j, r j y = z) :
    ∃ V : Set (Fin d → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ∀ y ∈ V, ∀ j, ((y, r j y) ∈ S ↔ (x, r j x) ∈ S) := by
  classical
  let E := {p : (Fin d → ℂ) × (Fin n → ℂ) | p.1 ∈ D ∧ p.2 ∈ s p.1}
  let g : Fin k → W → E := fun j y ↦
    ⟨(y.1, r j y.1), hWD y.2, (hcover y.1 y.2 (r j y.1)).2 ⟨j, rfl⟩⟩
  have hg : ∀ j, Continuous (g j) := by
    intro j
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk ((hr j).continuousOn.restrict)
  let U : Set W := ⋂ j, if (x, r j x) ∈ S then (g j) ⁻¹' ((↑) ⁻¹' S)
    else (g j) ⁻¹' (((↑) ⁻¹' S)ᶜ)
  have hUo : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro j
    split_ifs
    · exact hS.isOpen.preimage (hg j)
    · exact hS.compl.isOpen.preimage (hg j)
  have hxU : (⟨x, hxW⟩ : W) ∈ U := by
    simp only [U, Set.mem_iInter]
    intro j
    dsimp [g]
    split_ifs <;> simp_all
  refine ⟨Subtype.val '' U, hWo.isOpenMap_subtype_val U hUo,
    ⟨⟨x, hxW⟩, hxU, rfl⟩, ?_, ?_⟩
  · rintro y ⟨hy, -, rfl⟩
    exact hy.2
  · rintro y ⟨hy, hyU, rfl⟩ j
    have hj := Set.mem_iInter.mp hyU j
    simp only [U, g] at hj
    split_ifs at hj with h
    · exact ⟨fun _ ↦ h, fun _ ↦ hj⟩
    · exact ⟨fun hyS ↦ (hj hyS).elim, fun hxS ↦ (h hxS).elim⟩

private lemma adim9_selected_card_eq (n d k : ℕ)
    (s : Finset (Fin n → ℂ)) (r : Fin k → (Fin n → ℂ))
    (S : Set (Fin n → ℂ)) [DecidablePred fun z ↦ z ∈ S]
    [DecidablePred fun j ↦ r j ∈ S] (hinj : Function.Injective r)
    (hcover : ∀ z, z ∈ s ↔ ∃ j, r j = z) :
    (s.filter fun z ↦ z ∈ S).card =
      (Finset.univ.filter fun j ↦ r j ∈ S).card := by
  classical
  symm
  apply Finset.card_bij (fun j _ ↦ r j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨(hcover (r j)).2 ⟨j, rfl⟩, hj⟩
  · intro i _ j _ hij
    exact hinj hij
  · intro z hz
    simp only [Finset.mem_filter] at hz
    obtain ⟨j, hj⟩ := (hcover z).1 hz.1
    refine ⟨j, ?_, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj]
    exact hz.2

/-- A clopen part of a finite analytic cover has a constant number of sheets on a connected base.
Source: Gunning--Rossi, III.C, unramified local parametrization and monodromy. -/
theorem adim9_clopen_sheet_selection_aux (n d k : ℕ) (D : Set (Fin d → ℂ))
    (hconn : IsConnected D) (s : (Fin d → ℂ) → Finset (Fin n → ℂ))
    (hsheets : ∀ x ∈ D, ∃ (W : Set (Fin d → ℂ))
      (r : Fin k → (Fin d → ℂ) → (Fin n → ℂ)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, z ∈ s y ↔ ∃ j, r j y = z)
    (S : Set ((Fin d → ℂ) × (Fin n → ℂ)))
    (hS : IsClopen (((↑) : {p : (Fin d → ℂ) × (Fin n → ℂ) |
      p.1 ∈ D ∧ p.2 ∈ s p.1} → (Fin d → ℂ) × (Fin n → ℂ)) ⁻¹' S)) :
    ∃ l : ℕ, l ≤ k ∧ ∀ x ∈ D, ∃ (W : Set (Fin d → ℂ))
      (r : Fin l → (Fin d → ℂ) → (Fin n → ℂ)),
      IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧ (∀ j, AnalyticOnNhd ℂ (r j) W) ∧
      ∀ y ∈ W, Function.Injective (fun j ↦ r j y) ∧
        ∀ z, (z ∈ s y ∧ (y, z) ∈ S) ↔ ∃ j, r j y = z := by
  classical
  let q : (Fin d → ℂ) → ℕ := fun x ↦
    (s x |>.filter fun z ↦ (x, z) ∈ S).card
  have hq_local : IsLocallyConstant (fun x : D ↦ q x.1) := by
    rw [IsLocallyConstant.iff_exists_open]
    rintro ⟨x, hxD⟩
    obtain ⟨W, r, hWo, hxW, hWD, hr, hsheet⟩ := hsheets x hxD
    obtain ⟨V, hVo, hxV, hVW, hstable⟩ :=
      adim9_sheet_membership_stable n d k D s S hS W r x hWo hxW hWD hr
        (fun y hy ↦ (hsheet y hy).2)
    refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, hxV, ?_⟩
    rintro ⟨y, hyD⟩ hyV
    have hyW := hVW hyV
    rw [show q y = (Finset.univ.filter fun j ↦ (y, r j y) ∈ S).card by
      exact adim9_selected_card_eq n d k (s y) (fun j ↦ r j y)
        {z | (y, z) ∈ S} (hsheet y hyW).1 (hsheet y hyW).2]
    rw [show q x = (Finset.univ.filter fun j ↦ (x, r j x) ∈ S).card by
      exact adim9_selected_card_eq n d k (s x) (fun j ↦ r j x)
        {z | (x, z) ∈ S} (hsheet x hxW).1 (hsheet x hxW).2]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hstable y hyV j
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  let l := q x₀
  have hql : ∀ x ∈ D, q x = l := by
    intro x hx
    letI : PreconnectedSpace D :=
      isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
    change q x = q x₀
    exact (inferInstance : PreconnectedSpace D).constant hq_local.continuous
      (x := ⟨x, hx⟩) (y := ⟨x₀, hx₀⟩)
  refine ⟨l, ?_, ?_⟩
  · obtain ⟨W, r, -, hxW, -, -, hsheet⟩ := hsheets x₀ hx₀
    change (s x₀ |>.filter fun z ↦ (x₀, z) ∈ S).card ≤ k
    rw [show (s x₀ |>.filter fun z ↦ (x₀, z) ∈ S).card =
        (Finset.univ.filter fun j ↦ (x₀, r j x₀) ∈ S).card by
      simpa only [Set.mem_setOf_eq] using
        (adim9_selected_card_eq n d k (s x₀) (fun j ↦ r j x₀)
          {z | (x₀, z) ∈ S} (hsheet x₀ hxW).1 (hsheet x₀ hxW).2)]
    simpa using Finset.card_filter_le Finset.univ (fun j ↦ (x₀, r j x₀) ∈ S)
  · intro x hxD
    obtain ⟨W, r, hWo, hxW, hWD, hr, hsheet⟩ := hsheets x hxD
    let J := Finset.univ.filter fun j ↦ (x, r j x) ∈ S
    have hJ : J.card = l := by
      rw [← hql x hxD]
      exact (adim9_selected_card_eq n d k (s x) (fun j ↦ r j x)
        {z | (x, z) ∈ S} (hsheet x hxW).1 (hsheet x hxW).2).symm
    obtain ⟨V, hVo, hxV, hVW, hstable⟩ :=
      adim9_sheet_membership_stable n d k D s S hS W r x hWo hxW hWD hr
        (fun y hy ↦ (hsheet y hy).2)
    let e : Fin l ≃ J := (finCongr hJ.symm).trans (Finset.equivFin J).symm
    let r' : Fin l → (Fin d → ℂ) → (Fin n → ℂ) := fun j ↦ r (e j).1
    refine ⟨V, r', hVo, hxV, hVW.trans hWD, ?_, ?_⟩
    · intro j
      exact (hr (e j).1).mono hVW
    · intro y hyV
      have hyW := hVW hyV
      refine ⟨fun i j hij ↦ e.injective (Subtype.ext ((hsheet y hyW).1 hij)), ?_⟩
      intro z
      constructor
      · rintro ⟨hzs, hzS⟩
        obtain ⟨j, rfl⟩ := (hsheet y hyW).2 _ |>.1 hzs
        have hjS : (x, r j x) ∈ S := (hstable y hyV j).mp hzS
        have hjJ : j ∈ J := by simp [J, hjS]
        exact ⟨e.symm ⟨j, hjJ⟩, by simp [r']⟩
      · rintro ⟨j, rfl⟩
        have hjJ := (e j).2
        change (e j).1 ∈ Finset.univ.filter (fun i ↦ (x, r i x) ∈ S) at hjJ
        have hjS : (x, r (e j).1 x) ∈ S := (Finset.mem_filter.mp hjJ).2
        exact ⟨(hsheet y hyW).2 _ |>.2 ⟨(e j).1, rfl⟩,
          (hstable y hyV (e j).1).mpr hjS⟩

/-- Using all linear observables retains the coupling between fibre coordinates.
Source: Demailly, Complex Analytic and Differential Geometry (2012),
II, proof of Theorem 8.7, p. 120; finite avoidance of proper linear hyperplanes. -/
theorem adim9_linear_observables_separate_aux (n : ℕ) (s : Finset (Fin n → ℂ)) (z : Fin n → ℂ) :
    (∀ ℓ : (Fin n → ℂ) →L[ℂ] ℂ,
      (adim9_fibrePolynomial n s ℓ).eval (ℓ z) = 0) ↔ z ∈ s := by
  classical
  constructor
  · intro h
    by_contra hz
    obtain ⟨ℓ, hℓ⟩ := adim9_exists_linear_observable_avoiding n s z hz
    have hzero := h ℓ
    simp only [adim9_fibrePolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff] at hzero
    obtain ⟨w, hw, heq⟩ := hzero
    exact hℓ w hw (sub_eq_zero.mp heq)
  · intro hz ℓ
    rw [adim9_fibrePolynomial, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero hz (sub_self _)

private theorem adim9_evaluation_kernel_isNowhereDense (n : ℕ) (z : Fin n → ℂ)
    (hz : z ≠ 0) :
    IsNowhereDense {ℓ : (Fin n → ℂ) →L[ℂ] ℂ | ℓ z = 0} := by
  let e : ((Fin n → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ z
  have hset : {ℓ : (Fin n → ℂ) →L[ℂ] ℂ | ℓ z = 0} = (e.ker : Set _) := by
    ext ℓ
    simp [e]
  rw [hset, e.isClosed_ker.isNowhereDense_iff]
  by_contra hne
  have htop : e.ker = ⊤ :=
    e.ker.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    funext i
    exact h i
  have hp : ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i ∈ e.ker := by
    rw [htop]
    trivial
  exact hi (by simpa [e] using hp)

/-- Source: Chirka, Complex Analytic Sets, §§3--4, generic linear projections;
Baire category applied to the dual of a finite-dimensional complex vector space. -/
theorem adim9_countable_linear_avoidance_aux (n : ℕ) (S : Set (Fin n → ℂ))
    (hcount : S.Countable) (hzero : (0 : Fin n → ℂ) ∉ S) :
    ∃ ℓ : (Fin n → ℂ) →L[ℂ] ℂ, ∀ z ∈ S, ℓ z ≠ 0 := by
  have hclosed : ∀ z ∈ S,
      IsClosed {ℓ : (Fin n → ℂ) →L[ℂ] ℂ | ℓ z = 0} := by
    intro z _
    let e : ((Fin n → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ z
    have hset : {ℓ : (Fin n → ℂ) →L[ℂ] ℂ | ℓ z = 0} = (e.ker : Set _) := by
      ext ℓ
      simp [e]
    rw [hset]
    exact e.isClosed_ker
  have hinterior :
      interior (⋃ z ∈ S, {ℓ : (Fin n → ℂ) →L[ℂ] ℂ | ℓ z = 0}) = ∅ :=
    interior_biUnion_of_isClosed hclosed hcount fun z hz ↦
      adim9_evaluation_kernel_isNowhereDense n z fun hz0 ↦ hzero (hz0 ▸ hz)
  have hne : (⋃ z ∈ S, {ℓ : (Fin n → ℂ) →L[ℂ] ℂ | ℓ z = 0}) ≠ univ := by
    intro hall
    rw [hall, interior_univ] at hinterior
    exact Set.univ_nonempty.ne_empty hinterior
  obtain ⟨ℓ, hℓ⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  refine ⟨ℓ, fun z hz heq ↦ hℓ ?_⟩
  exact Set.mem_iUnion_of_mem z (Set.mem_iUnion_of_mem hz heq)

private theorem adim9_isClosed_insert_zero_of_punctured_isClosed (n : ℕ)
    (C : Set (Fin n → ℂ)) (hzero : (0 : Fin n → ℂ) ∉ C)
    (hclosed : IsClosed {z : {z : Fin n → ℂ // z ≠ 0} | z.val ∈ C}) :
    IsClosed (insert 0 C) := by
  rw [isClosed_iff_clusterPt]
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hmem : (⟨x, hx0⟩ : {z : Fin n → ℂ // z ≠ 0}) ∈
        closure {z : {z : Fin n → ℂ // z ≠ 0} | z.val ∈ C} := by
      rw [closure_subtype]
      have hx' : x ∈ closure (insert 0 C) := by
        rwa [mem_closure_iff_clusterPt]
      have hxC : x ∈ closure C := by
        rw [insert_eq, closure_union, isClosed_singleton.closure_eq] at hx'
        rcases hx' with hx' | hx'
        · exact False.elim (hx0 (by simpa using hx'))
        · exact hx'
      have himage : ((↑) : {z : Fin n → ℂ // z ≠ 0} → (Fin n → ℂ)) ''
          {z | z.val ∈ C} = C := by
        ext y
        change (∃ z : {z : Fin n → ℂ // z ≠ 0}, z.val ∈ C ∧ z.val = y) ↔ y ∈ C
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz
        · intro hy
          exact ⟨⟨y, fun hy0 ↦ hzero (hy0 ▸ hy)⟩, hy, rfl⟩
      rw [himage]
      exact hxC
    exact mem_insert_iff.mpr (Or.inr (hclosed.closure_subset hmem))

private theorem adim9_isCompact_unit_link (n : ℕ) (C : Set (Fin n → ℂ))
    (hzero : (0 : Fin n → ℂ) ∉ C)
    (hclosed : IsClosed {z : {z : Fin n → ℂ // z ≠ 0} | z.val ∈ C}) :
    IsCompact {z | z ∈ C ∧ ‖z‖ = 1} := by
  have hcompleted := adim9_isClosed_insert_zero_of_punctured_isClosed n C hzero hclosed
  have hcompact : IsCompact
      (Metric.sphere (0 : Fin n → ℂ) 1 ∩ insert 0 C) :=
    (isCompact_sphere (0 : Fin n → ℂ) 1).inter_right hcompleted
  convert hcompact using 1
  ext z
  simp only [Metric.mem_sphere, dist_zero_right, mem_inter_iff, mem_insert_iff, mem_singleton_iff,
    mem_setOf_eq]
  constructor
  · rintro ⟨hzC, hzNorm⟩
    exact ⟨hzNorm, Or.inr hzC⟩
  · rintro ⟨hzNorm, rfl | hzC⟩
    · norm_num at hzNorm
    · exact ⟨hzC, hzNorm⟩

private theorem adim9_cone_norm_lower_bound (n d : ℕ) (C : Set (Fin n → ℂ))
    (hzero : (0 : Fin n → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin n → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (L : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ insert 0 C, c * ‖z‖ ≤ ‖L z‖ := by
  have hnormalize : ∀ z ∈ C,
      ((‖z‖⁻¹ : ℝ) : ℂ) • z ∈ {z | z ∈ C ∧ ‖z‖ = 1} := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ hzero (h ▸ hz)
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    refine ⟨hscale _ (by exact_mod_cast inv_ne_zero hn) z hz, ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ hn]
  obtain ⟨z, hz⟩ := hne
  obtain ⟨u, hu, hmin⟩ :=
    (adim9_isCompact_unit_link n C hzero hclosed).exists_isMinOn
      ⟨_, hnormalize z hz⟩ (L.continuous.norm.continuousOn)
  have hLu : L u ≠ 0 := by
    intro h
    have hu0 : u ∈ ({0} : Set (Fin n → ℂ)) := by
      rw [← hcentral]
      exact ⟨h, mem_insert_of_mem _ hu.1⟩
    have : u = 0 := hu0
    simpa [this] using hu.2
  refine ⟨‖L u‖, norm_pos_iff.mpr hLu, ?_⟩
  intro z hz
  rcases hz with rfl | hz
  · simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun h ↦ hzero (h ▸ hz))
  have hm : ‖L u‖ ≤ ‖L (((‖z‖⁻¹ : ℝ) : ℂ) • z)‖ := hmin (hnormalize z hz)
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn)] at hm
  calc
    ‖L u‖ * ‖z‖ ≤ (‖z‖⁻¹ * ‖L z‖) * ‖z‖ := mul_le_mul_of_nonneg_right hm hn.le
    _ = ‖L z‖ := by field_simp

theorem adim9_cone_proper_of_central (n d : ℕ) (C : Set (Fin n → ℂ))
    (hzero : (0 : Fin n → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin n → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (L : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0}) :
    IsProperMap (fun z : {z : Fin n → ℂ // z ∈ insert 0 C} ↦ L z.val) := by
  obtain ⟨c, hc, hbound⟩ := adim9_cone_norm_lower_bound n d C hzero hne hclosed hscale L hcentral
  refine isProperMap_iff_isCompact_preimage.mpr ⟨L.continuous.comp continuous_subtype_val, ?_⟩
  intro K hK
  rw [Subtype.isCompact_iff]
  have heq : Subtype.val ''
      ((fun z : {z : Fin n → ℂ // z ∈ insert 0 C} ↦ L z.val) ⁻¹' K) =
      insert 0 C ∩ L ⁻¹' K := by
    ext z
    simp only [mem_image, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · rintro ⟨hz, hLz⟩
      exact ⟨⟨z, hz⟩, hLz, rfl⟩
  rw [heq]
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨
    (adim9_isClosed_insert_zero_of_punctured_isClosed n C hzero hclosed).inter
      (hK.isClosed.preimage L.continuous), ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R / c, ?_⟩
  intro z hz
  exact (le_div_iff₀ hc).mpr (by
    simpa only [mul_comm] using (hbound z hz.1).trans (hR (L z) hz.2))

end HodgeLean.Foundations
end
