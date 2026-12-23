module

public import HodgeLean.Foundations.AnalyticGermRSAssemblyProofsPart3Part1

@[expose] public section

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open scoped NNReal ENNReal MeasureTheory
namespace HodgeLean.Foundations

private def adim9b_sep_constantGerm (n : ℕ) : ℂ →+* AnalyticGerm n where
  toFun c := ⟨Germ.ofFun (fun _ ↦ c), fun _ ↦ c, analyticAt_const, rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def adim9b_sep_linearGerm {n : ℕ} (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) : AnalyticGerm n :=
  ⟨Germ.ofFun (fun z ↦ ℓ z), fun z ↦ ℓ z, ℓ.analyticAt 0, rfl⟩

private def adim9b_sep_linearGermMap {n : ℕ} {L : Type*} [CommRing L] [Algebra ℂ L]
    (f : AnalyticGerm n →+* L)
    (hconst : ∀ c, f (adim9b_sep_constantGerm n c) = algebraMap ℂ L c) :
    ((Fin n → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] L where
  toFun ℓ := f (adim9b_sep_linearGerm ℓ)
  map_add' ℓ m := by
    have h : adim9b_sep_linearGerm (ℓ + m) = adim9b_sep_linearGerm ℓ + adim9b_sep_linearGerm m := rfl
    rw [h, map_add]
  map_smul' c ℓ := by
    have h : adim9b_sep_linearGerm (c • ℓ) =
        adim9b_sep_constantGerm n c * adim9b_sep_linearGerm ℓ := rfl
    rw [h, map_mul, hconst, Algebra.smul_def]
    rfl

private theorem adim9b_sep_finite_fraction_extension
    (A S K L : Type*) [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Field K] [Field L] [CharZero K]
    [Algebra A S] [FaithfulSMul A S] [Module.Finite A S]
    [Algebra A K] [IsFractionRing A K] [Algebra S L] [IsFractionRing S L]
    [Algebra A L] [Algebra K L] [IsScalarTower A S L] [IsScalarTower A K L] :
    Module.Finite K L ∧ Algebra.IsSeparable K L ∧
      ∃ x : L, IntermediateField.adjoin K {x} = ⊤ := by
  letI : Module.Finite K L := Module.Finite.of_isLocalization A S (nonZeroDivisors A)
  exact ⟨inferInstance, inferInstance, Field.exists_primitive_element K L⟩

private theorem adim9b_sep_bezout_of_separable_fraction_map
    {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K]
    (Q : Polynomial A) (hdeg : 0 < Q.natDegree)
    (hsep : (Q.map (algebraMap A K)).Separable) :
    ∃ (δ : A) (B C : Polynomial A), δ ≠ 0 ∧
      B * Q + C * Q.derivative = Polynomial.C δ := by
  let δ := Q.resultant Q.derivative
  have hinj := IsFractionRing.injective A K
  have hnz : δ ≠ 0 := by
    have h := Polynomial.resultant_ne_zero _ _ hsep
    rw [Polynomial.derivative_map] at h
    simp only [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.resultant_map_map] at h
    exact fun hz ↦ h (by change algebraMap A K δ = 0; rw [hz, map_zero])
  obtain ⟨B, C, _, _, hBC⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    Q Q.derivative le_rfl le_rfl (Or.inl (Nat.ne_of_gt hdeg))
  exact ⟨δ, B, C, hnz, by simpa only [mul_comm] using hBC⟩

private theorem adim9b_sep_clear_one_coordinate {A S K L : Type*} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra A S] [Algebra A K] [IsFractionRing A K]
    [Algebra S L] [IsFractionRing S L] [Algebra A L] [Algebra K L]
    [IsScalarTower A S L] [IsScalarTower A K L]
    (v x : S) (hx : algebraMap S L x ∈ Algebra.adjoin K {algebraMap S L v}) :
    ∃ (a : A) (R : Polynomial A), a ≠ 0 ∧
      algebraMap A S a * x = Polynomial.aeval v R := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx
  obtain ⟨p, hp⟩ := hx
  obtain ⟨a, ha, hR⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) p
  refine ⟨a, IsLocalization.integerNormalization (nonZeroDivisors A) p,
    nonZeroDivisors.ne_zero ha, ?_⟩
  apply IsFractionRing.injective S L
  rw [← IsScalarTower.algebraMap_smul K a p] at hR
  have he := congrArg (Polynomial.aeval (algebraMap S L v)) hR
  simp only [Polynomial.aeval_map_algebraMap, map_smul, hp,
    Polynomial.aeval_algebraMap_apply] at he
  simpa only [map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def] using he.symm

private theorem adim9b_sep_clear_coordinates
    {A S K L : Type*} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra A S] [Algebra A K] [IsFractionRing A K]
    [Algebra S L] [IsFractionRing S L] [Algebra A L] [Algebra K L]
    [IsScalarTower A S L] [IsScalarTower A K L]
    {n : ℕ} (v : S) (x : Fin n → S)
    (hx : ∀ i, algebraMap S L (x i) ∈ Algebra.adjoin K {algebraMap S L v}) :
    ∃ (a : A) (R : Fin n → Polynomial A), a ≠ 0 ∧
      ∀ i, algebraMap A S a * x i = Polynomial.aeval v (R i) := by
  classical
  choose a R ha hR using fun i ↦ adim9b_sep_clear_one_coordinate (A := A) v (x i) (hx i)
  let b : Fin n → A := fun i ↦ ∏ j ∈ Finset.univ.erase i, a j
  refine ⟨∏ i, a i, fun i ↦ Polynomial.C (b i) * R i,
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ ha i), fun i ↦ ?_⟩
  have hprod : (∏ j, a j) = b i * a i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  rw [hprod, map_mul, mul_assoc, hR i, map_mul, Polynomial.aeval_C]

private theorem adim9b_sep_weierstrass_of_monic_dvd {d : ℕ}
    {Q W : Polynomial (AnalyticGerm d)} (hW : IsWeierstrassPolynomial W)
    (hQ : Q.Monic) (hdeg : 0 < Q.natDegree) (hdiv : Q ∣ W) :
    IsWeierstrassPolynomial Q := by
  have hWmap : W.map (analyticGermValue d) = X ^ W.natDegree := by
    ext j
    rw [coeff_map, coeff_X_pow]
    split_ifs with hj
    · subst j
      rw [← leadingCoeff, hW.1, map_one]
    · by_cases hjlt : j < W.natDegree
      · exact hW.2.2 j hjlt
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hmapdiv : Q.map (analyticGermValue d) ∣ X ^ W.natDegree := by
    rw [← hWmap]
    exact Polynomial.map_dvd _ hdiv
  obtain ⟨k, _, hk⟩ := (dvd_prime_pow (prime_X (R := ℂ)) W.natDegree).mp hmapdiv
  have heq : Q.map (analyticGermValue d) = X ^ k :=
    eq_of_monic_of_associated (hQ.map _) (monic_X_pow k) hk
  have hkdeg : k = Q.natDegree := by
    simpa only [hQ.natDegree_map, natDegree_X_pow] using
      (congrArg Polynomial.natDegree heq).symm
  refine ⟨hQ, hdeg, fun j hj ↦ ?_⟩
  change analyticGermValue d (Q.coeff j) = 0
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff j) heq
  simpa only [coeff_map, coeff_X_pow, hkdeg, if_neg (ne_of_lt hj)] using hcoeff

private theorem adim9b_sep_map_preserves_germ_value (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P ≠ ⊤) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hcomp : ∀ (a : AnalyticGerm d) (f : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ f 0 → Germ.ofFun f = a.val → ∀ (b : AnalyticGerm n),
      Germ.ofFun (fun z ↦ f (π z)) = b.val → θ a = Ideal.Quotient.mk P b) :
    ∀ (a : AnalyticGerm d) (b : AnalyticGerm n),
      θ a = Ideal.Quotient.mk P b → analyticGermValue d a = analyticGermValue n b := by
  letI : IsLocalRing (AnalyticGerm n) := by
    apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
    intro x y hxy
    rw [analyticGerm_isUnit_iff] at hxy
    simp only [map_add] at hxy
    by_cases hx : analyticGermValue n x = 0
    · right
      rw [analyticGerm_isUnit_iff]
      simpa [hx] using hxy
    · left
      rwa [analyticGerm_isUnit_iff]
  have hmax : IsLocalRing.maximalIdeal (AnalyticGerm n) = analyticGermMaximalIdeal n := by
    symm
    apply IsLocalRing.eq_maximalIdeal
    apply RingHom.ker_isMaximal_of_surjective
    intro z
    exact ⟨⟨Germ.ofFun (fun _ ↦ z), fun _ ↦ z, analyticAt_const, rfl⟩, rfl⟩
  intro a b hab
  obtain ⟨fa, hfa, hfarep⟩ := a.property
  let c : AnalyticGerm n :=
    ⟨Germ.ofFun (fun z ↦ fa (π z)), fun z ↦ fa (π z),
      hfa.comp_of_eq (π.analyticAt 0) (map_zero π), rfl⟩
  have hac : θ a = Ideal.Quotient.mk P c := hcomp a fa hfa hfarep c rfl
  have hbc : b - c ∈ P :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem b c).mp (hab.symm.trans hac)
  have hbc' : b - c ∈ analyticGermMaximalIdeal n := by
    rw [← hmax]
    exact IsLocalRing.le_maximalIdeal hP hbc
  have hval : analyticGermValue n b = analyticGermValue n c := by
    change analyticGermValue n (b - c) = 0 at hbc'
    exact sub_eq_zero.mp (by simpa using hbc')
  rw [hval]
  change a.val.value = c.val.value
  rw [← hfarep]
  change (Germ.ofFun fa).value = (Germ.ofFun (fun z ↦ fa (π z))).value
  simp only [Germ.value_ofFun, map_zero]

private theorem adim9b_sep_distinguished_exact_bezout (n d : ℕ)
    (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (f : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ f 0 → Germ.ofFun f = a.val → ∀ (b : AnalyticGerm n),
      Germ.ofFun (fun z ↦ f (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (v : AnalyticGerm n) (hv : analyticGermValue n v = 0) :
    ∃ (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
      (B C : Polynomial (AnalyticGerm d)),
      IsWeierstrassPolynomial Q ∧ δ ≠ 0 ∧
      B * Q + C * Q.derivative = Polynomial.C δ ∧
      ∀ T : Polynomial (AnalyticGerm d),
        T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T := by
  letI : P.IsPrime := hP
  letI : UniqueFactorizationMonoid (AnalyticGerm d) := spec_analyticGerm_ufd d
  letI : IsDomain (AnalyticGerm d) := {}
  letI : CharZero (AnalyticGerm d) := (analyticGermValue d).charZero
  letI : Algebra (AnalyticGerm d) (AnalyticGerm n ⧸ P) := θ.toAlgebra
  letI : Module.IsTorsionFree (AnalyticGerm d) (AnalyticGerm n ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hvint : IsIntegral (AnalyticGerm d) (Ideal.Quotient.mk P v) := hfinite.to_isIntegral _
  let Q := minpoly (AnalyticGerm d) (Ideal.Quotient.mk P v)
  have hQ : Q.Monic := minpoly.monic hvint
  have hdeg : 0 < Q.natDegree := minpoly.natDegree_pos hvint
  have hmin : ∀ T, T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T :=
    fun T ↦ minpoly.isIntegrallyClosed_dvd_iff hvint T
  have hsep : (Q.map (algebraMap (AnalyticGerm d) (FractionRing (AnalyticGerm d)))).Separable :=
    ((hQ.irreducible_iff_irreducible_map_fraction_map).mp (minpoly.irreducible hvint)).separable
  obtain ⟨δ, B, C, hδ, hBC⟩ := adim9b_sep_bezout_of_separable_fraction_map Q hdeg hsep
  obtain ⟨W, hW, hroot⟩ := adim5_distinguished_relation n d P hP.ne_top θ hfinite
    (adim9b_sep_map_preserves_germ_value n d P hP.ne_top π θ hcomp) v hv
  exact ⟨Q, δ, B, C, adim9b_sep_weierstrass_of_monic_dvd hW hQ hdeg ((hmin W).mp hroot),
    hδ, hBC, hmin⟩

/-- Primitive distinguished relation and reconstruction data with separation of a finite set. -/
theorem adim9b_primitive_form_separating (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P.IsPrime) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i))
    (F : Finset (Fin n → ℂ)) :
    ∃ (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm n)
      (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
      (R : Fin n → Polynomial (AnalyticGerm d))
      (B C : Polynomial (AnalyticGerm d)),
      v.val = Germ.ofFun (fun z ↦ ℓ z) ∧
      Set.InjOn ℓ (F : Set (Fin n → ℂ)) ∧
      (d < n → ∃ z, π z = 0 ∧ ℓ z ≠ 0) ∧
      IsWeierstrassPolynomial Q ∧ δ ≠ 0 ∧
      B * Q + C * Q.derivative = Polynomial.C δ ∧
      (∀ T : Polynomial (AnalyticGerm d),
        T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T) ∧
      ∀ i, θ δ * Ideal.Quotient.mk P (c i) =
        (R i).eval₂ θ (Ideal.Quotient.mk P v) := by
  classical
  let A := AnalyticGerm d
  let S := AnalyticGerm n ⧸ P
  letI : P.IsPrime := hP
  letI : UniqueFactorizationMonoid A := spec_analyticGerm_ufd d
  letI : IsDomain A := {}
  letI : CharZero A := (analyticGermValue d).charZero
  letI : Algebra A S := θ.toAlgebra
  letI : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr hinj
  letI : Module.Finite A S := hfinite
  let K := FractionRing A
  let L := FractionRing S
  letI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr
    ((IsFractionRing.injective S L).comp hinj)
  letI : Algebra K L := FractionRing.liftAlgebra A L
  letI : SMul K L := (inferInstance : Algebra K L).toSMul
  letI : Module K L := Algebra.toModule
  letI : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  letI : Algebra ℂ A := (adim9b_sep_constantGerm d).toAlgebra
  letI : Algebra ℂ K := ((algebraMap A K).comp (adim9b_sep_constantGerm d)).toAlgebra
  letI : Algebra ℂ L := ((algebraMap A L).comp (adim9b_sep_constantGerm d)).toAlgebra
  letI : SMul ℂ K := (inferInstance : Algebra ℂ K).toSMul
  letI : Module ℂ K := Algebra.toModule
  letI : SMul ℂ L := (inferInstance : Algebra ℂ L).toSMul
  letI : Module ℂ L := Algebra.toModule
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq fun z ↦ by
    change algebraMap A L (adim9b_sep_constantGerm d z) =
      algebraMap K L (algebraMap A K (adim9b_sep_constantGerm d z))
    exact IsScalarTower.algebraMap_apply A K L _
  obtain ⟨hfin, hsep, hprim⟩ := adim9b_sep_finite_fraction_extension A S K L
  letI : Module.Finite K L := hfin
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  letI : Algebra.IsSeparable K L := hsep
  letI : Finite (IntermediateField K L) :=
    Field.finite_intermediateField_of_exists_primitive_element K L hprim
  let f : AnalyticGerm n →+* L := (algebraMap S L).comp (Ideal.Quotient.mk P)
  have hconst (z : ℂ) : f (adim9b_sep_constantGerm n z) = algebraMap ℂ L z := by
    have hz := hcomp (adim9b_sep_constantGerm d z) (fun _ ↦ z) analyticAt_const rfl
      (adim9b_sep_constantGerm n z) rfl
    change algebraMap S L (Ideal.Quotient.mk P (adim9b_sep_constantGerm n z)) =
      algebraMap S L (θ (adim9b_sep_constantGerm d z))
    rw [hz]
  let T := adim9b_sep_linearGermMap f hconst
  obtain ⟨ℓ, hsepF, hℓ, hcoords⟩ :=
    adim9b_primitive_linear_form_separating (K := K) n d π T F
  let v := adim9b_sep_linearGerm ℓ
  have hcoords' (i : Fin n) : algebraMap S L (Ideal.Quotient.mk P (c i)) ∈
      Algebra.adjoin K {algebraMap S L (Ideal.Quotient.mk P v)} := by
    have hci : c i = adim9b_sep_linearGerm (ContinuousLinearMap.proj i) := Subtype.ext (hc i)
    rw [← IntermediateField.adjoin_toSubalgebra, hci]
    exact hcoords i
  obtain ⟨a, R, ha, hR⟩ := adim9b_sep_clear_coordinates (A := A)
    (Ideal.Quotient.mk P v) (fun i ↦ Ideal.Quotient.mk P (c i)) hcoords'
  have hv : analyticGermValue n v = 0 := by
    change ℓ 0 = 0
    exact map_zero ℓ
  obtain ⟨Q, δ, B, C, hQ, hδ, hBC, hmin⟩ :=
    adim9b_sep_distinguished_exact_bezout n d P hP π θ hfinite hinj hcomp v hv
  refine ⟨ℓ, v, Q, δ * a, fun i ↦ Polynomial.C δ * R i,
    Polynomial.C a * B, Polynomial.C a * C, rfl, hsepF, hℓ, hQ,
    mul_ne_zero hδ ha, ?_, hmin, ?_⟩
  · calc
      Polynomial.C a * B * Q + Polynomial.C a * C * Q.derivative =
          Polynomial.C a * (B * Q + C * Q.derivative) := by ring
      _ = Polynomial.C (δ * a) := by rw [hBC, ← map_mul, mul_comm a δ]
  · intro i
    change θ (δ * a) * Ideal.Quotient.mk P (c i) =
      (Polynomial.C δ * R i).eval₂ θ (Ideal.Quotient.mk P v)
    have hRi : θ a * Ideal.Quotient.mk P (c i) =
        (R i).eval₂ θ (Ideal.Quotient.mk P v) := by
      simpa only [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hR i
    rw [map_mul, mul_assoc, hRi, Polynomial.eval₂_mul, Polynomial.eval₂_C]


#print axioms adim9b_sep_constantGerm
#print axioms adim9b_sep_linearGerm
#print axioms adim9b_sep_linearGermMap
#print axioms adim9b_sep_finite_fraction_extension
#print axioms adim9b_sep_bezout_of_separable_fraction_map
#print axioms adim9b_sep_clear_one_coordinate
#print axioms adim9b_sep_clear_coordinates
#print axioms adim9b_sep_weierstrass_of_monic_dvd
#print axioms adim9b_sep_map_preserves_germ_value
#print axioms adim9b_sep_distinguished_exact_bezout
#print axioms adim9b_primitive_form_separating

/-- Small evaluation of a monic complex polynomial forces a nearby root. -/
theorem adim9b_root_near_of_eval_small (q : Polynomial ℂ) (hq : q.Monic)
    (a : ℂ) (ε : ℝ) (hε : 0 < ε) (hsmall : ‖q.eval a‖ < ε ^ q.natDegree) :
    ∃ b : ℂ, q.eval b = 0 ∧ ‖a - b‖ < ε := by
  classical
  have hs := IsAlgClosed.splits q
  by_contra h
  push_neg at h
  have hfar (b : ℂ) (hb : b ∈ q.roots) : ε ≤ ‖a - b‖ :=
    h b ((Polynomial.mem_roots hq.ne_zero).mp hb)
  have hprod := Multiset.prod_map_le_prod_map₀ (fun _ : ℂ ↦ ε)
    (fun b ↦ ‖a - b‖) (fun _ _ ↦ hε.le) hfar
  have hnorm : (q.roots.map (fun b ↦ ‖a - b‖)).prod = ‖q.eval a‖ := by
    change (q.roots.map (fun b ↦ NormedField.toMulRingNorm ℂ (a - b))).prod = _
    rw [q.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun b ↦ a - b)]
    change ‖(q.roots.map (fun b ↦ a - b)).prod‖ = _
    rw [← hs.eval_eq_prod_roots_of_monic hq]
  rw [hnorm, Multiset.map_const', Multiset.prod_replicate,
    ← hs.natDegree_eq_card_roots] at hprod
  exact (not_lt_of_ge hprod) hsmall

/-- Roots of a continuous monic family of fixed degree persist near every root. -/
theorem adim9b_roots_eventually_near {W : Type*} [TopologicalSpace W]
    (q : W → Polynomial ℂ) (w₀ : W) (a : ℂ) (N : ℕ)
    (ha : (q w₀).eval a = 0)
    (hcont : ContinuousAt (fun w ↦ (q w).eval a) w₀)
    (hmonic : ∀ᶠ w in 𝓝 w₀, (q w).Monic)
    (hdegree : ∀ᶠ w in 𝓝 w₀, (q w).natDegree = N)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 w₀, ∃ b : ℂ, (q w).eval b = 0 ∧ ‖a - b‖ < ε := by
  have hsmall : ∀ᶠ w in 𝓝 w₀, ‖(q w).eval a‖ < ε ^ N :=
    hcont.norm.eventually (gt_mem_nhds (by simpa only [ha, norm_zero] using pow_pos hε N))
  filter_upwards [hmonic, hdegree, hsmall] with w hm hd hs
  exact adim9b_root_near_of_eval_small (q w) hm a ε hε (by simpa only [hd] using hs)

#print axioms adim9b_root_near_of_eval_small
#print axioms adim9b_roots_eventually_near

/-- On a compact set, approximation of an image lifts at a singleton fibre. -/
theorem adim9b_mem_closure_of_compact_fibre {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (K S : Set X) (hK : IsCompact K) (hSK : S ⊆ K)
    (f : X → Y) (hf : Continuous f) (y : X)
    (hunique : ∀ z ∈ K, f z = f y → z = y)
    (himage : f y ∈ closure (f '' S)) : y ∈ closure S := by
  have hc : IsClosed (f '' (K ∩ closure S)) :=
    ((hK.inter_right isClosed_closure).image hf).isClosed
  have hsub : f '' S ⊆ f '' (K ∩ closure S) :=
    Set.image_mono (fun z hz ↦ ⟨hSK hz, subset_closure hz⟩)
  obtain ⟨z, hz, heq⟩ := (closure_minimal hsub hc) himage
  exact hunique z hz.1 heq ▸ hz.2

/-- Realization of nearby roots in a compact set gives density at a separated fibre. -/
theorem adim9b_density_of_compact_root_realization
    {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] [T2Space W]
    (K : Set X) (hK : IsCompact K) (π : X → W) (ℓ : X → ℂ)
    (hπ : Continuous π) (hℓ : Continuous ℓ) (y : X)
    (hunique : ∀ z ∈ K, π z = π y → ℓ z = ℓ y → z = y)
    (G : Set W) (hG : π y ∈ closure G)
    (q : W → Polynomial ℂ) (N : ℕ)
    (hroot : (q (π y)).eval (ℓ y) = 0)
    (hcont : ContinuousAt (fun w ↦ (q w).eval (ℓ y)) (π y))
    (hmonic : ∀ᶠ w in 𝓝 (π y), (q w).Monic)
    (hdegree : ∀ᶠ w in 𝓝 (π y), (q w).natDegree = N)
    (hreal : ∀ᶠ w in 𝓝 (π y), w ∈ G → ∀ t : ℂ, (q w).eval t = 0 →
      ∃ z ∈ K, π z = w ∧ ℓ z = t) :
    y ∈ closure {z | z ∈ K ∧ π z ∈ G} := by
  let f : X → W × ℂ := fun z ↦ (π z, ℓ z)
  apply adim9b_mem_closure_of_compact_fibre K {z | z ∈ K ∧ π z ∈ G} hK
    (fun _ hz ↦ hz.1) f (hπ.prodMk hℓ) y
  · intro z hz heq
    exact hunique z hz (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  · apply mem_closure_iff_nhds.mpr
    intro O hO
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hO
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
    have hnear := adim9b_roots_eventually_near q (π y) (ℓ y) N hroot hcont
      hmonic hdegree ε hε
    obtain ⟨w, hw, hwG⟩ := mem_closure_iff_nhds.mp hG _
      (inter_mem hU (inter_mem hreal hnear))
    obtain ⟨t, ht, htdist⟩ := hw.2.2
    obtain ⟨z, hzK, hzπ, hzℓ⟩ := hw.2.1 hwG t ht
    refine ⟨f z, ?_, ⟨z, ⟨hzK, hzπ ▸ hwG⟩, rfl⟩⟩
    apply hUV
    change π z ∈ U ∧ ℓ z ∈ V
    rw [hzπ, hzℓ]
    exact ⟨hw.1, hεV (by simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using htdist)⟩

#print axioms adim9b_mem_closure_of_compact_fibre
#print axioms adim9b_density_of_compact_root_realization

/-- A finite family of primitive forms suffices for every tuple of a fixed length
of nonzero vectors. The family is chosen before the tuple. -/
theorem adim9b_finite_primitive_forms_avoiding_tuples
    {K L : Type*} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [Finite (IntermediateField K L)] (n k : ℕ)
    (T : ((Fin n → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] L) :
    ∃ F : Finset ((Fin n → ℂ) →L[ℂ] ℂ),
      (∀ ℓ ∈ F, ∀ i : Fin n,
        T (ContinuousLinearMap.proj i) ∈ IntermediateField.adjoin K {T ℓ}) ∧
      ∀ v : Fin k → (Fin n → ℂ), (∀ i, v i ≠ 0) →
        ∃ ℓ ∈ F, ∀ i, ℓ (v i) ≠ 0 := by
  classical
  let A : Set (Fin k → (Fin n → ℂ)) := {v | ∀ i, v i ∈ Metric.sphere 0 1}
  have hA : IsCompact A := isCompact_pi_infinite (fun _ ↦ isCompact_sphere 0 1)
  have hex (a : A) : ∃ ℓ : (Fin n → ℂ) →L[ℂ] ℂ,
      (∀ i, ℓ (a.val i) ≠ 0) ∧ ∀ i : Fin n,
        T (ContinuousLinearMap.proj i) ∈ IntermediateField.adjoin K {T ℓ} := by
    obtain ⟨ℓ, hℓ, hc⟩ := adim9b_primitive_linear_form_avoiding (K := K) n T
      (Finset.univ.image a.val) (by
        intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        have hi := a.property i
        intro hzero
        simpa only [hzero, Metric.mem_sphere, dist_self, zero_ne_one] using hi)
    exact ⟨ℓ, fun i ↦ hℓ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), hc⟩
  choose ℓ hℓ hc using hex
  let U : A → Set (Fin k → (Fin n → ℂ)) := fun a ↦ {v | ∀ i, ℓ a (v i) ≠ 0}
  have hU (a : A) : IsOpen (U a) := by
    change IsOpen {v : Fin k → (Fin n → ℂ) | ∀ i, ℓ a (v i) ≠ 0}
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite (fun i ↦ isOpen_ne.preimage
      ((ℓ a).continuous.comp (continuous_apply i)))
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U hU (by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hℓ ⟨a, ha⟩⟩)
  refine ⟨s.image ℓ, ?_, ?_⟩
  · intro l hl
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
    exact hc a
  · intro v hv
    let u : Fin k → (Fin n → ℂ) := fun i ↦ (‖v i‖⁻¹ : ℂ) • v i
    have hu : u ∈ A := by
      intro i
      change dist ((‖v i‖⁻¹ : ℂ) • v i) 0 = 1
      rw [dist_zero_right]
      exact norm_smul_inv_norm (hv i)
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hs hu)
    obtain ⟨has, hau⟩ := Set.mem_iUnion.mp ha
    refine ⟨ℓ a, Finset.mem_image.mpr ⟨a, has, rfl⟩, ?_⟩
    intro i hzero
    apply hau i
    change ℓ a ((‖v i‖⁻¹ : ℂ) • v i) = 0
    rw [map_smul, hzero, smul_zero]

#print axioms adim9b_finite_primitive_forms_avoiding_tuples

/-- For a fixed cardinal bound, finitely many primitive forms separate every
finite set of at most that cardinality. -/
theorem adim9b_finite_primitive_forms_separating
    {K L : Type*} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [Finite (IntermediateField K L)] (n N : ℕ)
    (T : ((Fin n → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] L) :
    ∃ F : Finset ((Fin n → ℂ) →L[ℂ] ℂ), F.Nonempty ∧
      (∀ ℓ ∈ F, ∀ i : Fin n,
        T (ContinuousLinearMap.proj i) ∈ IntermediateField.adjoin K {T ℓ}) ∧
      ∀ S : Finset (Fin n → ℂ), S.card ≤ N →
        ∃ ℓ ∈ F, Set.InjOn ℓ (S : Set (Fin n → ℂ)) := by
  classical
  obtain ⟨F, hF, havoid⟩ := adim9b_finite_primitive_forms_avoiding_tuples (K := K) n (N * N) T
  obtain ⟨ℓ₀, _, hℓ₀⟩ := adim9b_primitive_linear_form_avoiding (K := K) n T ∅ (by simp)
  refine ⟨insert ℓ₀ F, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro ℓ hℓ
    rcases Finset.mem_insert.mp hℓ with rfl | hℓ
    · exact hℓ₀
    · exact hF ℓ hℓ
  · intro S hS
    let D := ((S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ p.1 - p.2)
    have hD : ∀ z ∈ D, z ≠ 0 := by
      intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
      exact sub_ne_zero.mpr (Finset.mem_filter.mp hxy).2
    have hcard : D.card ≤ N * N := calc
      D.card ≤ ((S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)).card := Finset.card_image_le
      _ ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
      _ = S.card * S.card := Finset.card_product _ _
      _ ≤ N * N := Nat.mul_le_mul hS hS
    by_cases hne : D.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      let v : Fin (N * N) → (Fin n → ℂ) := fun i ↦
        if hi : i.val < D.card then (D.equivFin.symm ⟨i.val, hi⟩).val else z₀
      have hv : ∀ i, v i ≠ 0 := by
        intro i
        dsimp only [v]
        split_ifs with hi
        · exact hD _ (D.equivFin.symm ⟨i.val, hi⟩).property
        · exact hD z₀ hz₀
      obtain ⟨ℓ, hℓ, hℓv⟩ := havoid v hv
      have hav : ∀ z ∈ D, ℓ z ≠ 0 := by
        intro z hz
        let j := D.equivFin ⟨z, hz⟩
        have h := hℓv (Fin.castLE hcard j)
        have hj : (Fin.castLE hcard j).val < D.card := j.isLt
        simpa only [v, dif_pos hj, Fin.coe_castLE, Fin.eta, j,
          Equiv.symm_apply_apply] using h
      refine ⟨ℓ, Finset.mem_insert_of_mem hℓ, ?_⟩
      intro x hx y hy heq
      by_contra hxy
      apply hav (x - y) (Finset.mem_image.mpr ⟨(x, y),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩)
      rw [map_sub, heq, sub_self]
    · refine ⟨ℓ₀, Finset.mem_insert_self _ _, ?_⟩
      intro x hx y hy _
      by_contra hxy
      exact hne ⟨x - y, Finset.mem_image.mpr ⟨(x, y),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩⟩

#print axioms adim9b_finite_primitive_forms_separating

/-- A finite family of primitive reconstruction presentations separates all fibres
with a prescribed cardinal bound. -/
theorem adim9b_uniform_primitive_reconstruction (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P.IsPrime) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i))
    (N : ℕ) :
    ∃ F : Finset ((Fin n → ℂ) →L[ℂ] ℂ), F.Nonempty ∧
      (∀ S : Finset (Fin n → ℂ), S.card ≤ N →
        ∃ ℓ ∈ F, Set.InjOn ℓ (S : Set (Fin n → ℂ))) ∧
      ∀ ℓ ∈ F, ∃ (v : AnalyticGerm n)
        (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
        (R : Fin n → Polynomial (AnalyticGerm d))
        (B C : Polynomial (AnalyticGerm d)),
        v.val = Germ.ofFun (fun z ↦ ℓ z) ∧
        IsWeierstrassPolynomial Q ∧ δ ≠ 0 ∧
        B * Q + C * Q.derivative = Polynomial.C δ ∧
        (∀ H : Polynomial (AnalyticGerm d),
          H.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ H) ∧
        ∀ i, θ δ * Ideal.Quotient.mk P (c i) =
          (R i).eval₂ θ (Ideal.Quotient.mk P v) := by
  classical
  let A := AnalyticGerm d
  let S := AnalyticGerm n ⧸ P
  letI : P.IsPrime := hP
  letI : UniqueFactorizationMonoid A := spec_analyticGerm_ufd d
  letI : IsDomain A := {}
  letI : CharZero A := (analyticGermValue d).charZero
  letI : Algebra A S := θ.toAlgebra
  letI : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr hinj
  letI : Module.Finite A S := hfinite
  let K := FractionRing A
  let L := FractionRing S
  letI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr
    ((IsFractionRing.injective S L).comp hinj)
  letI : Algebra K L := FractionRing.liftAlgebra A L
  letI : SMul K L := (inferInstance : Algebra K L).toSMul
  letI : Module K L := Algebra.toModule
  letI : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  letI : Algebra ℂ A := (adim9b_sep_constantGerm d).toAlgebra
  letI : Algebra ℂ K := ((algebraMap A K).comp (adim9b_sep_constantGerm d)).toAlgebra
  letI : Algebra ℂ L := ((algebraMap A L).comp (adim9b_sep_constantGerm d)).toAlgebra
  letI : SMul ℂ K := (inferInstance : Algebra ℂ K).toSMul
  letI : Module ℂ K := Algebra.toModule
  letI : SMul ℂ L := (inferInstance : Algebra ℂ L).toSMul
  letI : Module ℂ L := Algebra.toModule
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq fun z ↦ by
    change algebraMap A L (adim9b_sep_constantGerm d z) =
      algebraMap K L (algebraMap A K (adim9b_sep_constantGerm d z))
    exact IsScalarTower.algebraMap_apply A K L _
  obtain ⟨hfin, hsep, hprim⟩ := adim9b_sep_finite_fraction_extension A S K L
  letI : Module.Finite K L := hfin
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  letI : Algebra.IsSeparable K L := hsep
  letI : Finite (IntermediateField K L) :=
    Field.finite_intermediateField_of_exists_primitive_element K L hprim
  let f : AnalyticGerm n →+* L := (algebraMap S L).comp (Ideal.Quotient.mk P)
  have hconst (z : ℂ) : f (adim9b_sep_constantGerm n z) = algebraMap ℂ L z := by
    have hz := hcomp (adim9b_sep_constantGerm d z) (fun _ ↦ z) analyticAt_const rfl
      (adim9b_sep_constantGerm n z) rfl
    change algebraMap S L (Ideal.Quotient.mk P (adim9b_sep_constantGerm n z)) =
      algebraMap S L (θ (adim9b_sep_constantGerm d z))
    rw [hz]
  let T := adim9b_sep_linearGermMap f hconst
  obtain ⟨F, hF, hcoordsF, hsepF⟩ :=
    adim9b_finite_primitive_forms_separating (K := K) n N T
  refine ⟨F, hF, hsepF, ?_⟩
  intro ℓ hℓ
  have hcoords := hcoordsF ℓ hℓ
  let v := adim9b_sep_linearGerm ℓ
  have hcoords' (i : Fin n) : algebraMap S L (Ideal.Quotient.mk P (c i)) ∈
      Algebra.adjoin K {algebraMap S L (Ideal.Quotient.mk P v)} := by
    have hci : c i = adim9b_sep_linearGerm (ContinuousLinearMap.proj i) := Subtype.ext (hc i)
    rw [← IntermediateField.adjoin_toSubalgebra, hci]
    exact hcoords i
  obtain ⟨a, R, ha, hR⟩ := adim9b_sep_clear_coordinates (A := A)
    (Ideal.Quotient.mk P v) (fun i ↦ Ideal.Quotient.mk P (c i)) hcoords'
  have hv : analyticGermValue n v = 0 := by
    change ℓ 0 = 0
    exact map_zero ℓ
  obtain ⟨Q, δ, B, C, hQ, hδ, hBC, hmin⟩ :=
    adim9b_sep_distinguished_exact_bezout n d P hP π θ hfinite hinj hcomp v hv
  refine ⟨v, Q, δ * a, fun i ↦ Polynomial.C δ * R i,
    Polynomial.C a * B, Polynomial.C a * C, rfl, hQ,
    mul_ne_zero hδ ha, ?_, hmin, ?_⟩
  · calc
      Polynomial.C a * B * Q + Polynomial.C a * C * Q.derivative =
          Polynomial.C a * (B * Q + C * Q.derivative) := by ring
      _ = Polynomial.C (δ * a) := by rw [hBC, ← map_mul, mul_comm a δ]
  · intro i
    change θ (δ * a) * Ideal.Quotient.mk P (c i) =
      (Polynomial.C δ * R i).eval₂ θ (Ideal.Quotient.mk P v)
    have hRi : θ a * Ideal.Quotient.mk P (c i) =
        (R i).eval₂ θ (Ideal.Quotient.mk P v) := by
      simpa only [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hR i
    rw [map_mul, mul_assoc, hRi, Polynomial.eval₂_mul, Polynomial.eval₂_C]


#print axioms adim9b_uniform_primitive_reconstruction

/-- Separate monic equations bound the number of simultaneous coordinate roots. -/
theorem adim9b_finite_coordinate_roots (n : ℕ) (p : Fin n → Polynomial ℂ)
    (hp : ∀ i, p i ≠ 0) :
    ∃ B : Finset (Fin n → ℂ), B.card ≤ ∏ i, (p i).natDegree ∧
      ∀ z : Fin n → ℂ, z ∈ B ↔ ∀ i, (p i).eval (z i) = 0 := by
  classical
  refine ⟨Fintype.piFinset (fun i ↦ (p i).roots.toFinset), ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod' (fun i _ ↦
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p i)))
  · intro z
    simp only [Fintype.mem_piFinset, Multiset.mem_toFinset, Polynomial.mem_roots (hp _), Polynomial.IsRoot.def]

/-- Coordinate equations with uniform degree bounds give a uniform finite fibre bound. -/
theorem adim9b_finite_fibre_of_coordinate_equations {W : Type*} (n : ℕ)
    (S : Set (Fin n → ℂ)) (π : (Fin n → ℂ) → W)
    (p : W → Fin n → Polynomial ℂ) (N : Fin n → ℕ)
    (w : W) (hp : ∀ i, p w i ≠ 0) (hdeg : ∀ i, (p w i).natDegree ≤ N i)
    (hrel : ∀ z ∈ S, π z = w → ∀ i, (p w i).eval (z i) = 0) :
    ∃ F : Finset (Fin n → ℂ), F.card ≤ ∏ i, N i ∧
      ∀ z : Fin n → ℂ, z ∈ F ↔ z ∈ S ∧ π z = w := by
  classical
  obtain ⟨B, hB, hroots⟩ := adim9b_finite_coordinate_roots n (p w) hp
  refine ⟨B.filter (fun z ↦ z ∈ S ∧ π z = w),
    (Finset.card_filter_le _ _).trans (hB.trans (Finset.prod_le_prod' (fun i _ ↦ hdeg i))), ?_⟩
  intro z
  simp only [Finset.mem_filter]
  exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨(hroots z).mpr (hrel z hz.1 hz.2), hz⟩⟩

#print axioms adim9b_finite_coordinate_roots
#print axioms adim9b_finite_fibre_of_coordinate_equations

/-- Finite analytic parameters give a uniform cardinal bound for nearby fibres. -/
theorem adim9b_uniform_fibre_bound (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P ≠ ⊤) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P)) (hfinite : θ.Finite)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (G : Finset (AnalyticGerm n)) (hG : Ideal.span (G : Set (AnalyticGerm n)) = P)
    (rep : AnalyticGerm n → (Fin n → ℂ) → ℂ) (hrep : ∀ g, Germ.ofFun (rep g) = g.val) :
    ∃ (N : ℕ) (W : Set (Fin n → ℂ)), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧
      ∀ w : Fin d → ℂ, ∃ F : Finset (Fin n → ℂ), F.card ≤ N ∧
        ∀ z : Fin n → ℂ,
          z ∈ F ↔ z ∈ W ∧ (∀ g ∈ G, rep g z = 0) ∧ π z = w := by
  classical
  let c : Fin n → AnalyticGerm n := fun i ↦
    ⟨Germ.ofFun (fun z : Fin n → ℂ ↦ z i), fun z ↦ z i,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0, rfl⟩
  have hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i) := fun _ ↦ rfl
  choose Q hQ hQrel using fun i ↦
    adim9b_coordinate_weierstrass n d P hP π θ hfinite hcomp c hc i
  choose q hqm hqr using fun i ↦ adim9b_monic_representative d (Q i) (hQ i).1
  let ev : (Fin d → ℂ) → ((Fin d → ℂ) → ℂ) →+* ℂ := fun w ↦
    Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w
  have hnear : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ i : Fin n,
      (∀ g ∈ G, rep g z = 0) → ((q i).map (ev (π z))).eval (z i) = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨b, hb, hbe⟩ := adim9b_eval_germ n d P π θ hcomp
      (ContinuousLinearMap.proj i) (c i) rfl (Q i) (q i) (hqr i)
    have hmem : b ∈ Ideal.span (G : Set (AnalyticGerm n)) := by
      rw [hG, ← Ideal.Quotient.eq_zero_iff_mem, ← hbe]
      exact hQrel i
    filter_upwards [adim9b_vanish_of_mem_span n G rep hrep b hmem _ hb.symm] with z hz
    simpa only [Polynomial.eval_map, ContinuousLinearMap.proj_apply] using hz
  obtain ⟨W, hWsub, hWopen, hW0⟩ := mem_nhds_iff.mp hnear
  refine ⟨∏ i, (q i).natDegree, W, hWopen, hW0, ?_⟩
  intro w
  obtain ⟨F, hF, hFm⟩ := adim9b_finite_fibre_of_coordinate_equations n
    {z | z ∈ W ∧ ∀ g ∈ G, rep g z = 0} π
    (fun w i ↦ (q i).map (ev w)) (fun i ↦ (q i).natDegree) w
    (fun i ↦ ((hqm i).map (ev w)).ne_zero)
    (fun i ↦ Polynomial.natDegree_map_le) (by
      intro z hz heq i
      rw [← heq]
      exact hWsub hz.1 i hz.2)
  exact ⟨F, hF, fun z ↦ (hFm z).trans (by simp only [Set.mem_setOf_eq, and_assoc])⟩

#print axioms adim9b_uniform_fibre_bound

/-- A nonzero analytic germ has dense nonvanishing locus on a connected representative. -/
theorem adim9b_dense_nonvanishing_on (d : ℕ)
    (V : Set (Fin d → ℂ)) (hV : IsOpen V) (hV0 : (0 : Fin d → ℂ) ∈ V)
    (hconn : IsPreconnected V) (δ : AnalyticGerm d) (hδ : δ ≠ 0)
    (Δ : (Fin d → ℂ) → ℂ) (hΔ : AnalyticOnNhd ℂ Δ V)
    (hrep : Germ.ofFun Δ = δ.val) :
    V ⊆ closure {w | w ∈ V ∧ Δ w ≠ 0} := by
  intro w hw
  apply mem_closure_iff_nhds.mpr
  intro O hO
  obtain ⟨B, hBO, hB, hwB⟩ := mem_nhds_iff.mp hO
  by_contra hn
  have hz : ∀ x ∈ B ∩ V, Δ x = 0 := by
    intro x hx
    by_contra hne
    exact hn ⟨x, hBO hx.1, hx.2, hne⟩
  have he : Δ =ᶠ[𝓝 w] fun _ ↦ 0 := by
    filter_upwards [(hB.inter hV).mem_nhds ⟨hwB, hw⟩] with x hx
    exact hz x hx
  have hall := hΔ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hw he
  apply hδ
  apply Subtype.ext
  rw [← hrep]
  apply Germ.coe_eq.mpr
  filter_upwards [hV.mem_nhds hV0] with x hx
  exact hall hx

#print axioms adim9b_dense_nonvanishing_on

/-- The good locus of finite parameters is dense on a neighbourhood of a prime zero germ. -/
theorem adim9b_good_locus_dense_near (n d m : ℕ)
    (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (g : Fin m → AnalyticGerm n)
    (hgen : Ideal.span (Set.range g) = P)
    (f : Fin m → (Fin n → ℂ) → ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (hU0 : (0 : Fin n → ℂ) ∈ U)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hrep : ∀ j, Germ.ofFun (f j) = (g j).val)
    (δ : AnalyticGerm d) (hδ : δ ≠ 0)
    (Δ : (Fin d → ℂ) → ℂ) (hΔ : AnalyticAt ℂ Δ 0)
    (hΔrep : Germ.ofFun Δ = δ.val) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, (∀ j, f j y = 0) →
        y ∈ closure {z | z ∈ W ∧ (∀ j, f j z = 0) ∧ Δ (π z) ≠ 0} := by
  classical
  choose rep hrepa hr using fun a : AnalyticGerm n ↦ a.property
  let G := Finset.univ.image g
  have hG : Ideal.span (G : Set (AnalyticGerm n)) = P := by
    simpa only [G, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hgen
  have hbridge : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ j, rep (g j) z = f j z :=
    Filter.eventually_all.mpr fun j ↦ Germ.coe_eq.mp ((hr (g j)).trans (hrep j).symm)
  obtain ⟨O, hOsub, hOo, hO0⟩ := mem_nhds_iff.mp hbridge
  have hzbridge (z : Fin n → ℂ) (hz : z ∈ O) :
      (∀ j, f j z = 0) ↔ (∀ a ∈ G, rep a z = 0) := by
    simp only [G, Finset.forall_mem_image, Finset.mem_univ, forall_const]
    have he : ∀ j, rep (g j) z = f j z := hOsub hz
    simp only [he]
  obtain ⟨N, H, hHo, hH0, hbound⟩ :=
    adim9b_uniform_fibre_bound n d P hP.ne_top π θ hfinite hcomp G hG rep hr
  let c : Fin n → AnalyticGerm n := fun i ↦
    ⟨Germ.ofFun (fun z : Fin n → ℂ ↦ z i), fun z ↦ z i,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0, rfl⟩
  have hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i) := fun _ ↦ rfl
  obtain ⟨L, -, hsep, hdata⟩ :=
    adim9b_uniform_primitive_reconstruction n d P hP π θ hfinite hinj hcomp c hc N
  let I := {ℓ // ℓ ∈ L}
  choose v Q D R B C hv hQ hD hBC hmin hcoord using fun i : I ↦ hdata i.val i.property
  choose q hqm hqr using fun i : I ↦ adim9b_monic_representative d (Q i) (hQ i).1
  choose r hrr using fun (i : I) (j : Fin n) ↦ adim9b_poly_rep d (R i j)
  choose E hEa hEr using fun i : I ↦ (D i).property
  let ev : (Fin d → ℂ) → ((Fin d → ℂ) → ℂ) →+* ℂ := fun w ↦
    Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w
  have hrelation : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ i : I,
      (∀ a ∈ G, rep a z = 0) → (q i).eval₂ (ev (π z)) (i.val z) = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨b, hb, hbe⟩ := adim9b_eval_germ n d P π θ hcomp i.val (v i) (hv i)
      (Q i) (q i) (hqr i)
    have hmem : b ∈ Ideal.span (G : Set (AnalyticGerm n)) := by
      rw [hG, ← Ideal.Quotient.eq_zero_iff_mem, ← hbe]
      exact (hmin i (Q i)).mpr dvd_rfl
    exact adim9b_vanish_of_mem_span n G rep hr b hmem _ hb.symm
  obtain ⟨J, hJsub, hJo, hJ0⟩ := mem_nhds_iff.mp hrelation
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp
    ((hU.inter (hHo.inter (hOo.inter hJo))).mem_nhds ⟨hU0, hH0, hO0, hJ0⟩)
  let a := ρ / 2
  have ha : 0 < a := half_pos hρ
  have hball : Metric.closedBall (0 : Fin n → ℂ) a ⊆ U ∩ (H ∩ (O ∩ J)) := by
    intro z hz
    apply hρsub
    exact lt_of_le_of_lt hz (half_lt_self hρ)
  let K := {z : Fin n → ℂ | z ∈ Metric.closedBall 0 a ∧ ∀ j, f j z = 0}
  have hK : IsCompact K := by
    have hfc : ContinuousOn (fun z ↦ fun j ↦ f j z) (Metric.closedBall 0 a) :=
      continuousOn_pi.mpr fun j ↦ (hf j).continuousOn.mono (fun z hz ↦ (hball hz).1)
    have hclosed := Metric.isClosed_closedBall.isClosed_eq hfc
      (continuousOn_const : ContinuousOn (fun _ : Fin n → ℂ ↦ (0 : Fin m → ℂ)) _)
    have hclosedK : IsClosed K := by
      simpa only [K, funext_iff, Pi.zero_apply] using hclosed
    exact (isCompact_closedBall (0 : Fin n → ℂ) a).of_isClosed_subset hclosedK
      (fun z hz ↦ hz.1)
  have hinner : Metric.ball (0 : Fin n → ℂ) a ⊆ U :=
    fun z hz ↦ (hball (Metric.ball_subset_closedBall hz)).1
  choose V hVo hV0 hroots using fun i : I ↦
    adim9b_all_roots_off_discriminant n d P hP.ne_top π θ hfinite hcomp c hc
      i.val (v i) (hv i) (Q i) (D i) (R i) (hmin i) (hcoord i)
      (q i) (E i) (r i) (fun j ↦ (hqr i j).2) (hEr i)
      (fun j k ↦ (hrr i j k).2) m g hgen f (Metric.ball 0 a)
      Metric.isOpen_ball (Metric.mem_ball_self ha) (fun j ↦ (hf j).mono hinner) hrep
  have hbase : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), AnalyticAt ℂ Δ w ∧
      ∀ i : I, w ∈ V i ∧ AnalyticAt ℂ (E i) w ∧ ∀ k, AnalyticAt ℂ ((q i).coeff k) w := by
    apply hΔ.eventually_analyticAt.and
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [(hVo i).mem_nhds (hV0 i), (hEa i).eventually_analyticAt,
      adim9b_poly_coeff_analytic_eventually d (q i) (fun k ↦ (hqr i k).1)] with w hw he hq
    exact ⟨hw, he, hq⟩
  obtain ⟨b, hb, hbsub⟩ := Metric.mem_nhds_iff.mp hbase
  let T := Metric.ball (0 : Fin d → ℂ) b
  have hTo : IsOpen T := Metric.isOpen_ball
  have hT0 : (0 : Fin d → ℂ) ∈ T := Metric.mem_ball_self hb
  let W := Metric.ball (0 : Fin n → ℂ) a ∩ π ⁻¹' T
  have hWo : IsOpen W := Metric.isOpen_ball.inter (hTo.preimage π.continuous)
  have hW0 : (0 : Fin n → ℂ) ∈ W := ⟨Metric.mem_ball_self ha, by simpa using hT0⟩
  refine ⟨W, hWo, hW0, fun z hz ↦ hinner hz.1, ?_⟩
  intro y hy hyf
  have hyK : y ∈ K := ⟨Metric.ball_subset_closedBall hy.1, hyf⟩
  obtain ⟨S, hSN, hS⟩ := hbound (π y)
  obtain ⟨ℓ, hℓ, hℓinj⟩ := hsep S hSN
  let i : I := ⟨ℓ, hℓ⟩
  have hmemS (z : Fin n → ℂ) (hz : z ∈ K) (hp : π z = π y) : z ∈ S :=
    (hS z).mpr ⟨(hball hz.1).2.1, (hzbridge z (hball hz.1).2.2.1).mp hz.2, hp⟩
  let Good := {w | w ∈ T ∧ (Δ w * E i w) ≠ 0}
  have hdense : T ⊆ closure Good := by
    apply adim9b_dense_nonvanishing_on d T hTo hT0 (convex_ball 0 b).isPreconnected
      (δ * D i) (mul_ne_zero hδ (hD i)) (fun w ↦ Δ w * E i w)
    · intro w hw
      exact (hbsub hw).1.mul ((hbsub hw).2 i).2.1
    · change Germ.ofFun (fun w ↦ Δ w * E i w) = δ.val * (D i).val
      rw [← hΔrep, ← hEr i]
      rfl
  have hdensity : y ∈ closure {z | z ∈ K ∧ π z ∈ Good} := by
    apply adim9b_density_of_compact_root_realization K hK π ℓ π.continuous ℓ.continuous y
      (fun z hz hp hl ↦ hℓinj (hmemS z hz hp) (hmemS y hyK rfl) hl)
      Good (hdense hy.2) (fun w ↦ (q i).map (ev w)) (q i).natDegree
    · rw [Polynomial.eval_map]
      exact hJsub (hball hyK.1).2.2.2 i ((hzbridge y (hball hyK.1).2.2.1).mp hyf)
    · simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      apply tendsto_finsetSum
      intro k hk
      exact (((hbsub hy.2).2 i).2.2 k).continuousAt.mul continuousAt_const
    · exact Filter.Eventually.of_forall fun w ↦ (hqm i).map (ev w)
    · exact Filter.Eventually.of_forall fun w ↦ (hqm i).natDegree_map (ev w)
    · apply Filter.Eventually.of_forall
      intro w hw t ht
      have hE : E i w ≠ 0 := (mul_ne_zero_iff.mp hw.2).2
      obtain ⟨hz, hp, hl, hfz⟩ := hroots i w ((hbsub hw.1).2 i).1 t hE
        (by simpa only [Polynomial.eval_map] using ht)
      exact ⟨_, ⟨Metric.ball_subset_closedBall hz, hfz⟩, hp, hl⟩
  apply mem_closure_iff_nhds.mpr
  intro O hO
  obtain ⟨z, hz, hzK, hzG⟩ := mem_closure_iff_nhds.mp hdensity _
    (inter_mem hO (hWo.mem_nhds hy))
  exact ⟨z, hz.1, hz.2, hzK.2, (mul_ne_zero_iff.mp hzG.2).1⟩

#print axioms adim9b_good_locus_dense_near

/-- Dense prime points of fixed dimension bound every local component from below. -/
theorem adim9b_component_lower_of_dense_prime_locus (n e m : ℕ)
    (A Good U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (f : Fin m → (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hA : ∀ z ∈ U, (z ∈ A ↔ ∀ j, f j z = 0))
    (hdense : ∀ y ∈ U, y ∈ A → y ∈ closure (A ∩ U ∩ Good))
    (hgood : ∀ z ∈ A ∩ U ∩ Good,
      (adim2_ideal (n + 1) (adim2_germ (n + 1) A z)).IsPrime ∧
      ringKrullDim (AnalyticGerm (n + 1) ⧸
        adim2_ideal (n + 1) (adim2_germ (n + 1) A z)) = (e : WithBot ℕ∞))
    (y : Fin (n + 1) → ℂ) (hy : y ∈ U) (hyA : y ∈ A)
    (Q : Ideal (AnalyticGerm (n + 1)))
    (hQ : Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A y)).minimalPrimes) :
    (e : WithBot ℕ∞) ≤ ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) := by
  classical
  obtain ⟨s, hs⟩ := adim9b_local_equations_of_representatives (n + 1) m A y U hU hy f hf hA
  obtain ⟨F, hF, hcover⟩ := adim3_minimal_prime_cover (n + 1) s
  rw [← hs] at hF hcover
  have hQF : Q ∈ F := by
    change Q ∈ (F : Set (Ideal (AnalyticGerm (n + 1))))
    rwa [hF]
  choose rep hrepa hrep using fun a : AnalyticGerm (n + 1) ↦ a.property
  let Z : Ideal (AnalyticGerm (n + 1)) → Set (Fin (n + 1) → ℂ) :=
    fun P ↦ {z | ∀ a ∈ adim2_generators (n + 1) P, rep a z = 0}
  have hZ (P : Ideal (AnalyticGerm (n + 1))) :
      adim2_germ (n + 1) (Z P) 0 = adim2_zeroSet (n + 1) P := by
    rw [adim9b_zeroSet_eq (n + 1) rep hrep P]
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z ↦ by simp only [zero_add]; rfl
  have hZQ : adim2_ideal (n + 1) (adim2_germ (n + 1) (Z Q) 0) = Q := by
    rw [hZ]
    exact adim9b_minimal_component_ideal (n + 1) _ F hF hcover Q hQF
  obtain ⟨d, π, θ, -, hfinite, hinj, hcomp, hdim⟩ :=
    adim5_finite_parameters (n + 1) Q hQ.isPrime
  have hdimQ : ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) = (d : WithBot ℕ∞) :=
    hdim.symm.trans (adim6_parameter_dimension d)
  let G := adim2_generators (n + 1) Q
  let fQ : Fin G.card → (Fin (n + 1) → ℂ) → ℂ := fun j ↦ rep (G.equivFin.symm j).val
  have han : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ P ∈ F,
      ∀ a ∈ adim2_generators (n + 1) P, AnalyticAt ℂ (rep a) z := by
    rw [Finset.eventually_all]
    intro P hPF
    rw [Finset.eventually_all]
    exact fun a ha ↦ (hrepa a).eventually_analyticAt
  have hcov : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ),
      y + z ∈ A ↔ ∃ P ∈ F, z ∈ Z P := by
    rw [adim9b_sup_zeroSet_eq (n + 1) rep hrep F] at hcover
    exact (Germ.coe_eq.mp hcover).mono fun z hz ↦ Iff.of_eq hz
  have htrans : ContinuousAt (fun z : Fin (n + 1) → ℂ ↦ y + z) 0 :=
    continuousAt_const.add continuousAt_id
  obtain ⟨H, hHsub, hHo, hH0⟩ := mem_nhds_iff.mp
    (han.and (hcov.and (htrans.preimage_mem_nhds (by simpa using hU.mem_nhds hy))))
  have hfQ : ∀ j, AnalyticOnNhd ℂ (fQ j) H :=
    fun j z hz ↦ (hHsub hz).1 Q hQF _ (G.equivFin.symm j).property
  have hAQ : ∀ z ∈ H, (z ∈ Z Q ↔ ∀ j, fQ j z = 0) := by
    intro z hz
    constructor
    · exact fun h j ↦ h _ (G.equivFin.symm j).property
    · intro h a ha
      simpa only [fQ, Equiv.symm_apply_apply] using h (G.equivFin ⟨a, ha⟩)
  obtain ⟨W, hWo, hW0, hWH, hupper⟩ := adim9b_component_dimension_upper_near n d G.card
    (Z Q) H hHo hH0 fQ hfQ hAQ (by
      intro P hP
      rw [hZQ] at hP
      have heq : P = Q := (hP.2 ⟨hQ.isPrime, le_rfl⟩ hP.le).antisymm hP.le
      rw [heq, hdimQ])
  have hfreq := adim9b_frequently_outside_other_components (n + 1) _ F hF hcover Q hQF rep hrep
  obtain ⟨t, ht, htW⟩ := (hfreq.and_eventually (hWo.mem_nhds hW0)).exists
  have htH := hWH htW
  have havoid : ∀ᶠ z in 𝓝 t, ∀ P ∈ F.erase Q, z ∉ Z P := by
    rw [Finset.eventually_all]
    intro P hP
    obtain ⟨a, ha, hane⟩ : ∃ a ∈ adim2_generators (n + 1) P, rep a t ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact ht.2 P hP hn
    have hac := ((hHsub htH).1 P (Finset.mem_of_mem_erase hP) a ha).continuousAt
    filter_upwards [hac.eventually_ne hane] with z hz hzero
    exact hz (hzero a ha)
  obtain ⟨T, hTsub, hTo, htT⟩ := mem_nhds_iff.mp
    (inter_mem (hWo.mem_nhds htW) havoid)
  have hlocal (z : Fin (n + 1) → ℂ) (hz : z ∈ T) : y + z ∈ A ↔ z ∈ Z Q := by
    rw [(hHsub (hWH (hTsub hz).1)).2.1]
    constructor
    · rintro ⟨P, hPF, hzP⟩
      by_cases heq : P = Q
      · simpa only [heq] using hzP
      · exact False.elim ((hTsub hz).2 P (Finset.mem_erase.mpr ⟨heq, hPF⟩) hzP)
    · exact fun hzQ ↦ ⟨Q, hQF, hzQ⟩
  have hytA : y + t ∈ A := (hlocal t htT).mpr ht.1
  have hytU : y + t ∈ U := (hHsub htH).2.2
  have hneigh : {z : Fin (n + 1) → ℂ | z - y ∈ T} ∈ 𝓝 (y + t) := by
    have hc : ContinuousAt (fun z : Fin (n + 1) → ℂ ↦ z - y) (y + t) :=
      continuousAt_id.sub continuousAt_const
    apply hc.preimage_mem_nhds
    simpa only [add_sub_cancel_left] using hTo.mem_nhds htT
  obtain ⟨z, hzT, hzgood⟩ := mem_closure_iff_nhds.mp (hdense (y + t) hytU hytA) _ hneigh
  obtain ⟨hp, hdimz⟩ := hgood z hzgood
  have heq : adim2_germ (n + 1) A z = adim2_germ (n + 1) (Z Q) (z - y) := by
    apply Germ.coe_eq.mpr
    have hc : ContinuousAt (fun w : Fin (n + 1) → ℂ ↦ z - y + w) 0 :=
      continuousAt_const.add continuousAt_id
    filter_upwards [hc.preimage_mem_nhds (by simpa using hTo.mem_nhds hzT)] with w hw
    apply propext
    have hh := hlocal (z - y + w) hw
    have hid : y + (z - y + w) = z + w := by abel
    simpa only [hid] using hh
  have hself : adim2_ideal (n + 1) (adim2_germ (n + 1) A z) ∈
      (adim2_ideal (n + 1) (adim2_germ (n + 1) (Z Q) (z - y))).minimalPrimes := by
    rw [← heq]
    exact ⟨⟨hp, le_rfl⟩, fun _ hI hle ↦ hI.2⟩
  have hb := hupper (z - y) (hTsub hzT).1 _ hself
  rw [hdimz, ← hdimQ] at hb
  exact hb

#print axioms adim9b_component_lower_of_dense_prime_locus

/-- Every nearby minimal component of a prime analytic germ has at least its dimension. -/
theorem adim9b_local_purity_lower (n e m : ℕ)
    (P : Ideal (AnalyticGerm (n + 1))) (hP : P.IsPrime)
    (hdim : ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (e : WithBot ℕ∞))
    (g : Fin m → AnalyticGerm (n + 1))
    (hgen : Ideal.span (Set.range g) = P)
    (f : Fin m → (Fin (n + 1) → ℂ) → ℂ)
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (hU0 : (0 : Fin (n + 1) → ℂ) ∈ U)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hrep : ∀ j, Germ.ofFun (f j) = (g j).val) :
    ∃ W : Set (Fin (n + 1) → ℂ), IsOpen W ∧
      (0 : Fin (n + 1) → ℂ) ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, (∀ j, f j y = 0) →
        ∀ Q ∈ (adim2_ideal (n + 1)
          (adim2_germ (n + 1) {z | ∀ j, f j z = 0} y)).minimalPrimes,
          (e : WithBot ℕ∞) ≤ ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) := by
  classical
  obtain ⟨d, π, θ, -, hfinite, hinj, hcomp, hparam⟩ := adim5_finite_parameters (n + 1) P hP
  have hde : d = e := by
    have hh := (adim6_parameter_dimension d).symm.trans (hparam.trans hdim)
    exact_mod_cast hh
  subst d
  choose rep hrepa hr using fun a : AnalyticGerm (n + 1) ↦ a.property
  let G := Finset.univ.image g
  have hG : Ideal.span (G : Set (AnalyticGerm (n + 1))) = P := by
    simpa only [G, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hgen
  obtain ⟨δ, Δ, hδ, hΔ, hΔrep, H, hH, hgood⟩ :=
    adim9b_off_discriminant_germ_dimension (n + 1) e P hP π θ hfinite hinj hcomp G hG rep hr
  obtain ⟨D, hDo, hD0, hDU, hdense⟩ := adim9b_good_locus_dense_near (n + 1) e m
    P hP π θ hfinite hinj hcomp g hgen f U hU hU0 hf hrep δ hδ Δ hΔ hΔrep
  have hbridge : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ j, rep (g j) z = f j z :=
    Filter.eventually_all.mpr fun j ↦ Germ.coe_eq.mp ((hr (g j)).trans (hrep j).symm)
  obtain ⟨W, hWsub, hWo, hW0⟩ :=
    mem_nhds_iff.mp (inter_mem (inter_mem hH (hDo.mem_nhds hD0)) hbridge)
  have hWD : W ⊆ D := fun z hz ↦ (hWsub hz).1.2
  have hWU : W ⊆ U := hWD.trans hDU
  have hzero (z : Fin (n + 1) → ℂ) (hz : z ∈ W) :
      (∀ j, f j z = 0) ↔ (∀ a ∈ G, rep a z = 0) := by
    simp only [G, Finset.forall_mem_image, Finset.mem_univ, forall_const]
    have he : ∀ j, rep (g j) z = f j z := (hWsub hz).2
    simp only [he]
  refine ⟨W, hWo, hW0, hWU, ?_⟩
  intro y hy hyf Q hQ
  refine adim9b_component_lower_of_dense_prime_locus n e m
    {z | ∀ j, f j z = 0} {z | Δ (π z) ≠ 0} W hWo f
    (fun j ↦ (hf j).mono hWU) (fun _ _ ↦ Iff.rfl) ?_ ?_ y hy hyf Q hQ
  · intro y hy hyf
    apply mem_closure_iff_nhds.mpr
    intro O hO
    obtain ⟨z, hz, hzD, hzf, hzΔ⟩ := mem_closure_iff_nhds.mp (hdense y (hWD hy) hyf) _
      (inter_mem hO (hWo.mem_nhds hy))
    exact ⟨z, hz.1, ⟨hzf, hz.2⟩, hzΔ⟩
  · intro y hy
    have heq : adim2_germ (n + 1) {z | ∀ j, f j z = 0} y =
        adim2_germ (n + 1) {z | ∀ a ∈ G, rep a z = 0} y := by
      apply Germ.coe_eq.mpr
      have ht : ContinuousAt (fun z : Fin (n + 1) → ℂ ↦ y + z) 0 :=
        continuousAt_const.add continuousAt_id
      filter_upwards [ht.preimage_mem_nhds
        (by simpa using hWo.mem_nhds hy.1.2)] with z hz
      exact propext (hzero (y + z) hz)
    rw [heq]
    exact hgood y (hWsub hy.1.2).1.1 ((hzero y hy.1.2).mp hy.1.1) hy.2

#print axioms adim9b_local_purity_lower

/-- Prime analytic zero germs have representatives with constant local component dimension. -/
theorem adim9b_local_purity (n e m : ℕ)
    (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
    (hdim : ringKrullDim (AnalyticGerm n ⧸ P) = (e : WithBot ℕ∞))
    (g : Fin m → AnalyticGerm n)
    (hgen : Ideal.span (Set.range g) = P)
    (f : Fin m → (Fin n → ℂ) → ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hrep : ∀ j, Germ.ofFun (f j) = (g j).val) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ (0 : Fin n → ℂ) ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, (∀ j, f j y = 0) →
        ∀ Q ∈ (adim2_ideal n
          (adim2_germ n {z | ∀ j, f j z = 0} y)).minimalPrimes,
          ringKrullDim (AnalyticGerm n ⧸ Q) = (e : WithBot ℕ∞) := by
  cases n with
  | zero =>
    have hzero (I : Ideal (AnalyticGerm 0)) (hI : I.IsPrime) :
        ringKrullDim (AnalyticGerm 0 ⧸ I) = 0 := by
      letI : I.IsPrime := hI
      apply le_antisymm
      · calc
          ringKrullDim (AnalyticGerm 0 ⧸ I) ≤ ringKrullDim (AnalyticGerm 0) :=
            ringKrullDim_le_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
          _ = 0 := adim6_parameter_dimension 0
      · exact ringKrullDim_nonneg_of_nontrivial
    refine ⟨U, hU, hU0, subset_rfl, ?_⟩
    intro y hy hyf Q hQ
    exact (hzero Q hQ.isPrime).trans ((hzero P hP).symm.trans hdim)
  | succ n =>
    obtain ⟨W₁, hW₁o, hW₁0, hW₁U, hupper⟩ :=
      adim9b_local_purity_upper n e m P hdim g hgen f U hU hU0 hf hrep
    obtain ⟨W₂, hW₂o, hW₂0, hW₂U, hlower⟩ :=
      adim9b_local_purity_lower n e m P hP hdim g hgen f U hU hU0 hf hrep
    refine ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨hW₁0, hW₂0⟩,
      fun z hz ↦ hW₁U hz.1, ?_⟩
    intro y hy hyf Q hQ
    exact (hupper y hy.1 Q hQ).antisymm (hlower y hy.2 hyf Q hQ)

#print axioms adim9b_local_purity

#print axioms adim9b_polynomial_roots_of_germ_dvd
#print axioms adim9b_polynomial_roots_of_relation
#print axioms adim9b_linear_relation
#print axioms adim9b_clear_monomial
#print axioms adim9b_polynomial_equations_at_roots
#print axioms adim9b_linear_reconstruction
#print axioms adim9b_linear_germ_identity
#print axioms adim9b_linear_form_reconstruction
#print axioms adim9b_reconstructed_projection_and_primitive
#print axioms adim9b_monic_representative
#print axioms adim9b_coordinate_relation
#print axioms adim9b_coordinate_weierstrass
#print axioms adim9b_weierstrass_representative
#print axioms adim9b_reconstructed_coordinates_small
#print axioms adim9b_division_with_parameters
#print axioms adim9b_split_fibre
#print axioms adim9b_analytic_equation_at_roots
#print axioms adim9b_local_equations_of_representatives

#print axioms adim9b_dimH_le_of_local
#print axioms adim9b_dimH_le_of_approximatesLinearOn
#print axioms adim9b_finrank_real_pi
#print axioms adim9b_dimH_regular_zero_set
#print axioms adim9b_krullDim_drop
#print axioms adim9b_le_pred_of_succ_le
#print axioms adim9b_vanish_of_mem_span
#print axioms adim9b_poly_rep
#print axioms adim9b_eval_germ
#print axioms adim9b_polynomial_representatives_eq
#print axioms adim9b_poly_coeff_analytic_eventually
#print axioms adim9b_poly_eval_analyticAt
#print axioms adim9b_poly_deriv
#print axioms adim9b_off_discriminant_dimH
#print axioms adim9b_point_germ
#print axioms adim9b_zeroSet_eq
#print axioms adim9b_sup_zeroSet_eq
#print axioms adim9b_span_generators
#print axioms adim9b_mem_ideal_of_vanish
#print axioms adim9b_local_dimH
#print axioms adim9b_germPullback
#print axioms adim9b_germPullback_rep
#print axioms adim9b_germPullback_surjective
#print axioms adim9b_germPullback_ker
#print axioms adim9b_retractGermEquiv
#print axioms adim9b_retractGerm_dimension
#print axioms adim9b_retractGerm_prime
#print axioms adim9b_parameter_dimension_le_of_dimH
#print axioms adim9b_germ_ideal_ne_top
#print axioms adim9b_componentDimensionParts_cover
#print axioms adim9b_germPullback_leftInverse
#print axioms adim9b_germLinearEquiv
#print axioms adim9b_minimalPrime_comap_equiv
#print axioms adim9b_quotient_dimension_comap_equiv
#print axioms adim9b_ideal_linear_change
#print axioms adim9b_componentDimensionPart_linear_change
#print axioms adim9b_componentDimensionPart_scale
#print axioms adim9b_dimension_lower_of_open_projection
#print axioms adim9b_dimension_le_of_finite_parameters
#print axioms adim9b_section_of_regular_model
#print axioms adim9b_regular_model_dimension

/-- The germ at the origin of a function analytic at a point, after translating that point to the origin. -/
def adim9b_transGerm {N : ℕ} (h : (Fin N → ℂ) → ℂ) (y : Fin N → ℂ) (hy : AnalyticAt ℂ h y) :
    AnalyticGerm N :=
  ⟨Germ.ofFun (fun z ↦ h (y + z)), fun z ↦ h (y + z),
    hy.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp), rfl⟩

#print axioms adim9b_transGerm

/-- The zero germ of an ideal containing local equations of a set lies in the germ of that set. -/
theorem adim9b_zeroSet_le_germ_of_equations {N : ℕ} (Q : Ideal (AnalyticGerm N))
    (B : Set (Fin N → ℂ)) (y : Fin N → ℂ) (t : Finset ((Fin N → ℂ) → ℂ))
    (ht : ∀ h ∈ t, AnalyticAt ℂ h y)
    (hB : ∀ᶠ z in 𝓝 y, (z ∈ B ↔ ∀ h ∈ t, h z = 0))
    (hQ : ∀ h (hh : h ∈ t), adim9b_transGerm h y (ht h hh) ∈ Q) :
    adim2_zeroSet N Q ≤ adim2_germ N B y := by
  have hle : ∀ h (hh : h ∈ t),
      adim2_zeroSet N Q ≤ adim2_zero N (adim9b_transGerm h y (ht h hh)) :=
    fun h hh ↦ (adim2_galois N _ Q).mp le_rfl (hQ h hh)
  have hB' : ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), (y + z ∈ B ↔ ∀ h ∈ t, h (y + z) = 0) := by
    have hc : Tendsto (fun z : Fin N → ℂ ↦ y + z) (𝓝 0) (𝓝 y) := by
      have h := (tendsto_id (x := 𝓝 (0 : Fin N → ℂ))).const_add y
      rw [add_zero] at h
      exact h
    exact hc.eventually hB
  generalize adim2_zeroSet N Q = S at hle ⊢
  induction S using Filter.Germ.inductionOn with | h S =>
  have hall : ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), ∀ h ∈ t, S z → h (y + z) = 0 :=
    (eventually_all_finset t).mpr fun h hh ↦ hle h hh
  change ∀ᶠ z in 𝓝 (0 : Fin N → ℂ), S z → y + z ∈ B
  filter_upwards [hall, hB'] with z h1 h2 hS
  exact h2.mpr fun h hh ↦ h1 h hh hS

#print axioms adim9b_zeroSet_le_germ_of_equations

/-- A finite union of finite zero sets is a finite zero set, with products as equations. -/
theorem adim9b_union_zero_equations {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (F : Finset ι) (s : ι → Finset (E → ℂ))
    (hs : ∀ i ∈ F, ∀ h ∈ s i, AnalyticOnNhd ℂ h U) :
    ∃ t : Finset (E → ℂ), (∀ h ∈ t, AnalyticOnNhd ℂ h U) ∧
      ∀ z, (∀ h ∈ t, h z = 0) ↔ ∃ i ∈ F, ∀ h ∈ s i, h z = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨{fun _ ↦ 1}, ?_, ?_⟩
    · intro h hh
      rw [Finset.mem_singleton.mp hh]
      exact analyticOnNhd_const
    · intro z
      simp
  | insert i F hi ih =>
    obtain ⟨t, ht, htz⟩ := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    refine ⟨Finset.image₂ (· * ·) (s i) t, ?_, ?_⟩
    · intro h hh
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hh
      exact (hs i (Finset.mem_insert_self i F) a ha).mul (ht b hb)
    · intro z
      constructor
      · intro H
        by_cases ha : ∀ a ∈ s i, a z = 0
        · exact ⟨i, Finset.mem_insert_self i F, ha⟩
        · push Not at ha
          obtain ⟨a, ha, haz⟩ := ha
          have hb : ∀ b ∈ t, b z = 0 := fun b hb ↦
            (mul_eq_zero.mp (H _ (Finset.mem_image₂_of_mem ha hb))).resolve_left haz
          obtain ⟨j, hj, hjz⟩ := (htz z).mp hb
          exact ⟨j, Finset.mem_insert_of_mem hj, hjz⟩
      · rintro ⟨j, hj, hjz⟩ h hh
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hh
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [hjz a ha]
        · simp [(htz z).mpr ⟨j, hj, hjz⟩ b hb]

#print axioms adim9b_union_zero_equations

/-- A minimal prime over a finite intersection is minimal over one of the intersected ideals. -/
theorem adim9b_minimalPrime_of_finset_inf {R ι : Type*} [CommRing R] (F : Finset ι)
    (J : ι → Ideal R) (Q : Ideal R) (hQ : Q ∈ (F.inf J).minimalPrimes) :
    ∃ i ∈ F, Q ∈ (J i).minimalPrimes := by
  obtain ⟨i, hi, hiQ⟩ := hQ.1.1.inf_le'.mp hQ.1.2
  exact ⟨i, hi, ⟨hQ.1.1, hiQ⟩, fun Q' hQ' hQ'Q ↦
    hQ.2 ⟨hQ'.1, (Finset.inf_le hi).trans hQ'.2⟩ hQ'Q⟩

#print axioms adim9b_minimalPrime_of_finset_inf

/-- Germs of a finite union of sets are the finite supremum of their germs. -/
theorem adim9b_finset_sup_germ {ι : Type*} (N : ℕ) (F : Finset ι)
    (S : ι → Set (Fin N → ℂ)) (y : Fin N → ℂ) :
    F.sup (fun i ↦ adim2_germ N (S i) y) = adim2_germ N {z | ∃ i ∈ F, z ∈ S i} y := by
  classical
  induction F using Finset.induction_on with
  | empty => simp; rfl
  | insert i F hi ih =>
    rw [Finset.sup_insert, ih]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z ↦ by simp

#print axioms adim9b_finset_sup_germ

/-- Near the anchor, primes containing the vanishing ideal of a set whose
minimal primes all have codimension one inside a bound inherit that bound. -/
theorem adim9b_prime_dimension_drop_near (n e : ℕ) (B : Set (Fin (n + 1) → ℂ))
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U) (hU0 : (0 : Fin (n + 1) → ℂ) ∈ U)
    (s : Finset ((Fin (n + 1) → ℂ) → ℂ)) (hs : ∀ f ∈ s, AnalyticOnNhd ℂ f U)
    (hB : ∀ z ∈ U, (z ∈ B ↔ ∀ f ∈ s, f z = 0))
    (hdim : ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) B 0)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) + 1 ≤ (e : WithBot ℕ∞)) :
    ∀ᶠ y in 𝓝 (0 : Fin (n + 1) → ℂ), y ∈ B →
      ∀ Q : Ideal (AnalyticGerm (n + 1)), Q.IsPrime →
        adim2_zeroSet (n + 1) Q ≤ adim2_germ (n + 1) B y →
        ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) + 1 ≤ (e : WithBot ℕ∞) := by
  rcases e with _ | k
  · have htop : adim2_ideal (n + 1) (adim2_germ (n + 1) B 0) = ⊤ := by
      by_contra hne
      obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
      have := hP.isPrime
      have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (AnalyticGerm (n + 1) ⧸ P) :=
        ringKrullDim_nonneg_of_nontrivial
      have h1 : (0 : WithBot ℕ∞) + 1 ≤ ((0 : ℕ) : WithBot ℕ∞) :=
        (by gcongr : (0 : WithBot ℕ∞) + 1 ≤ ringKrullDim (AnalyticGerm (n + 1) ⧸ P) + 1).trans
          (hdim P hP)
      simp only [zero_add, Nat.cast_zero] at h1
      exact not_le.mpr zero_lt_one h1
    have h1 : (1 : AnalyticGerm (n + 1)) ∈ adim2_ideal (n + 1) (adim2_germ (n + 1) B 0) := by
      rw [htop]
      trivial
    change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), 0 + z ∈ B → (1 : ℂ) = 0 at h1
    filter_upwards [h1] with y hy hyB
    exact absurd (hy (by simpa using hyB)) one_ne_zero
  · obtain ⟨H, hH, hHdim⟩ := adim9b_local_dimH n k B ⟨U, hU, hU0, s, hs, hB⟩
      (fun P hP ↦ adim9b_le_pred_of_succ_le _ k (hdim P hP))
    filter_upwards [eventually_mem_nhds_iff.mpr hH] with y hyH _ Q hQ hsub
    let B' : Set (Fin (n + 1) → ℂ) := {z | y + z ∈ B ∩ H}
    have hB' : adim2_germ (n + 1) B' 0 = adim2_germ (n + 1) B y := by
      apply Germ.coe_eq.mpr
      have ht : ContinuousAt (fun z : Fin (n + 1) → ℂ ↦ y + z) 0 :=
        continuousAt_const.add continuousAt_id
      filter_upwards [ht.preimage_mem_nhds (by simpa only [add_zero] using hyH)] with z hz
      apply propext
      rw [zero_add]
      change (y + z ∈ B ∧ y + z ∈ H) ↔ y + z ∈ B
      exact ⟨And.left, fun ha ↦ ⟨ha, hz⟩⟩
    have hle := adim9b_prime_dimension_le_of_dimH (n + 1) k B' Q hQ (hB'.symm ▸ hsub)
      ((isometry_add_left y).antilipschitzWith.dimH_preimage_le (B ∩ H) |>.trans hHdim)
    calc ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) + 1 ≤ (k : WithBot ℕ∞) + 1 :=
          by gcongr
      _ = ((k + 1 : ℕ) : WithBot ℕ∞) := by push_cast; rfl

#print axioms adim9b_prime_dimension_drop_near

end HodgeLean.Foundations
end
