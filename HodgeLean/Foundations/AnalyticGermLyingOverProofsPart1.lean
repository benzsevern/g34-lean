module

public import HodgeLean.Foundations.AnalyticGermExtension
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

/-! # Finite analytic images and component comparison

Implication from finite proper representatives to analytic images, from faithful finite parameters to
neighbourhood surjectivity. Component dimensions use calibrated parameters.
Coefficient continuation, exact equations and point extension remain deferred.
-/

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
namespace HodgeLean.Foundations

private def adim7_constantGerm (n : ℕ) : ℂ →+* AnalyticGerm n where
  toFun c := ⟨Germ.ofFun (fun _ ↦ c), fun _ ↦ c, analyticAt_const, rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def adim7_linearGerm {n : ℕ} (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) : AnalyticGerm n :=
  ⟨Germ.ofFun (fun z ↦ ℓ z), fun z ↦ ℓ z, ℓ.analyticAt 0, rfl⟩

private def adim7_linearGermMap {n : ℕ} {L : Type*} [CommRing L] [Algebra ℂ L]
    (f : AnalyticGerm n →+* L)
    (hconst : ∀ c, f (adim7_constantGerm n c) = algebraMap ℂ L c) :
    ((Fin n → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] L where
  toFun ℓ := f (adim7_linearGerm ℓ)
  map_add' ℓ m := by
    have h : adim7_linearGerm (ℓ + m) = adim7_linearGerm ℓ + adim7_linearGerm m := rfl
    rw [h, map_add]
  map_smul' c ℓ := by
    have h : adim7_linearGerm (c • ℓ) =
        adim7_constantGerm n c * adim7_linearGerm ℓ := rfl
    rw [h, map_mul, hconst, Algebra.smul_def]
    rfl

private theorem adim7_finite_fraction_extension
    (A S K L : Type*) [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Field K] [Field L] [CharZero K]
    [Algebra A S] [FaithfulSMul A S] [Module.Finite A S]
    [Algebra A K] [IsFractionRing A K] [Algebra S L] [IsFractionRing S L]
    [Algebra A L] [Algebra K L] [IsScalarTower A S L] [IsScalarTower A K L] :
    Module.Finite K L ∧ Algebra.IsSeparable K L ∧
      ∃ x : L, IntermediateField.adjoin K {x} = ⊤ := by
  letI : Module.Finite K L := Module.Finite.of_isLocalization A S (nonZeroDivisors A)
  exact ⟨inferInstance, inferInstance, Field.exists_primitive_element K L⟩

private theorem adim7_bezout_of_separable_fraction_map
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

private theorem adim7_clear_one_coordinate {A S K L : Type*} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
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

private theorem adim7_clear_coordinates
    {A S K L : Type*} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra A S] [Algebra A K] [IsFractionRing A K]
    [Algebra S L] [IsFractionRing S L] [Algebra A L] [Algebra K L]
    [IsScalarTower A S L] [IsScalarTower A K L]
    {n : ℕ} (v : S) (x : Fin n → S)
    (hx : ∀ i, algebraMap S L (x i) ∈ Algebra.adjoin K {algebraMap S L v}) :
    ∃ (a : A) (R : Fin n → Polynomial A), a ≠ 0 ∧
      ∀ i, algebraMap A S a * x i = Polynomial.aeval v (R i) := by
  classical
  choose a R ha hR using fun i ↦ adim7_clear_one_coordinate (A := A) v (x i) (hx i)
  let b : Fin n → A := fun i ↦ ∏ j ∈ Finset.univ.erase i, a j
  refine ⟨∏ i, a i, fun i ↦ Polynomial.C (b i) * R i,
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ ha i), fun i ↦ ?_⟩
  have hprod : (∏ j, a j) = b i * a i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  rw [hprod, map_mul, mul_assoc, hR i, map_mul, Polynomial.aeval_C]

open IntermediateField in
private theorem adim7_primitive_pair_in_infinite_set {k K L : Type*} [Field k] [Field K] [Field L]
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

private theorem adim7_good_scalars_infinite (a b : ℂ) (ha : a ≠ 0) :
    {c : ℂ | a + c * b ≠ 0}.Infinite := by
  by_cases hb : b = 0
  · have hset : {c : ℂ | a + c * b ≠ 0} = Set.univ := by ext c; simp [hb, ha]
    rw [hset]
    exact Set.infinite_univ
  · apply Set.infinite_of_finite_compl
    apply (Set.finite_singleton (-a / b)).subset
    intro c hc
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hc
    simp only [Set.mem_singleton_iff]
    apply (eq_div_iff hb).mpr
    linear_combination hc


private theorem adim7_linear_primitive_with_constraint
    {K L V : Type*} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [Finite (IntermediateField K L)] [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] L) (e : V →ₗ[ℂ] ℂ) (v₀ : V) (hv₀ : e v₀ ≠ 0 ∨ e = 0)
    (s : Finset V) :
    ∃ v : V, (e v ≠ 0 ∨ e = 0) ∧
      ∀ x ∈ s, T x ∈ IntermediateField.adjoin K {T v} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v₀, hv₀, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨v, hv, hmem⟩ := ih
    let good : Set ℂ := {c | e v + c * e x ≠ 0 ∨ e = 0}
    have hgood : good.Infinite := by
      rcases hv with hv | he
      · exact (adim7_good_scalars_infinite (e v) (e x) hv).mono
          (fun c hc ↦ Or.inl hc)
      · simpa only [good, he, or_true, Set.setOf_true] using (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)
    obtain ⟨c, hc, hfield⟩ := adim7_primitive_pair_in_infinite_set
      (algebraMap ℂ K) good hgood (T v) (T x)
    have hTv : T (v + c • x) = T v + (algebraMap ℂ K c) • T x := by
      rw [map_add, map_smul, IsScalarTower.algebraMap_smul]
    refine ⟨v + c • x, ?_, ?_⟩
    · simpa only [good, Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] using hc
    · intro y hy
      rw [hTv, ← hfield]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)
      · apply (show IntermediateField.adjoin K {T v} ≤
            IntermediateField.adjoin K {T v, T x} from ?_) (hmem y hy)
        apply IntermediateField.adjoin.mono
        exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)

private theorem adim7_weierstrass_of_monic_dvd {d : ℕ}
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

private theorem adim7_exists_exact_monic_relation (n d : ℕ)
    (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (v : AnalyticGerm n) :
    ∃ Q : Polynomial (AnalyticGerm d), Q.Monic ∧ 0 < Q.natDegree ∧
      ∀ T : Polynomial (AnalyticGerm d),
        T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T := by
  letI : P.IsPrime := hP
  letI : UniqueFactorizationMonoid (AnalyticGerm d) := spec_analyticGerm_ufd d
  letI : IsDomain (AnalyticGerm d) := {}
  letI : Algebra (AnalyticGerm d) (AnalyticGerm n ⧸ P) := θ.toAlgebra
  letI : Module.IsTorsionFree (AnalyticGerm d) (AnalyticGerm n ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hv : IsIntegral (AnalyticGerm d) (Ideal.Quotient.mk P v) :=
    hfinite.to_isIntegral _
  exact ⟨minpoly (AnalyticGerm d) (Ideal.Quotient.mk P v),
    minpoly.monic hv, minpoly.natDegree_pos hv,
    fun T ↦ minpoly.isIntegrallyClosed_dvd_iff hv T⟩

private theorem adim7_exists_linear_form_ne_zero_on_ker (n d : ℕ)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) (hnd : d < n) :
    ∃ (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (z : Fin n → ℂ), π z = 0 ∧ ℓ z ≠ 0 := by
  have hker : LinearMap.ker π.toLinearMap ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hnd
  obtain ⟨z, hzker, hz⟩ := (Submodule.ne_bot_iff _).mp hker
  have hzi : ∃ i, z i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz (funext h)
  obtain ⟨i, hi⟩ := hzi
  exact ⟨ContinuousLinearMap.proj i, z, hzker, hi⟩

private theorem adim7_exists_primitive_linear_form
    {K L : Type*} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [Finite (IntermediateField K L)] (n d : ℕ)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (T : ((Fin n → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] L) :
    ∃ ℓ : (Fin n → ℂ) →L[ℂ] ℂ,
      (d < n → ∃ z, π z = 0 ∧ ℓ z ≠ 0) ∧
      ∀ i : Fin n, T (ContinuousLinearMap.proj i) ∈ IntermediateField.adjoin K {T ℓ} := by
  classical
  let s := Finset.univ.image (fun i : Fin n ↦ (ContinuousLinearMap.proj i :
    (Fin n → ℂ) →L[ℂ] ℂ))
  have hmem (i : Fin n) : (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ) ∈ s :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  by_cases hnd : d < n
  · obtain ⟨ℓ₀, z, hzπ, hzℓ⟩ := adim7_exists_linear_form_ne_zero_on_ker n d π hnd
    let e : ((Fin n → ℂ) →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun ℓ ↦ ℓ z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    obtain ⟨ℓ, hℓ, hcoords⟩ := adim7_linear_primitive_with_constraint (K := K) T e ℓ₀ (Or.inl hzℓ) s
    have he : e ≠ 0 := fun he ↦ hzℓ (by change e ℓ₀ = 0; rw [he]; rfl)
    exact ⟨ℓ, fun _ ↦ ⟨z, hzπ, hℓ.resolve_right he⟩, fun i ↦ hcoords _ (hmem i)⟩
  · obtain ⟨ℓ, _, hcoords⟩ := adim7_linear_primitive_with_constraint (K := K) T 0 0 (Or.inr rfl) s
    exact ⟨ℓ, fun h ↦ (hnd h).elim, fun i ↦ hcoords _ (hmem i)⟩

private theorem adim7_map_preserves_germ_value (n d : ℕ) (P : Ideal (AnalyticGerm n))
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

private theorem adim7_exists_linear_germ (n d : ℕ)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ)) :
    ∃ (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm n),
      v.val = Germ.ofFun (fun z ↦ ℓ z) ∧
      analyticGermValue n v = 0 ∧
      (d < n → ∃ z, π z = 0 ∧ ℓ z ≠ 0) := by
  by_cases hnd : d < n
  · obtain ⟨ℓ, z, hzπ, hzℓ⟩ := adim7_exists_linear_form_ne_zero_on_ker n d π hnd
    let v : AnalyticGerm n :=
      ⟨Germ.ofFun (fun x ↦ ℓ x), fun x ↦ ℓ x, ℓ.analyticAt 0, rfl⟩
    refine ⟨ℓ, v, rfl, ?_, fun _ ↦ ⟨z, hzπ, hzℓ⟩⟩
    change ℓ 0 = 0
    exact map_zero ℓ
  · let ℓ : (Fin n → ℂ) →L[ℂ] ℂ := 0
    let v : AnalyticGerm n :=
      ⟨Germ.ofFun (fun x ↦ ℓ x), fun x ↦ ℓ x, ℓ.analyticAt 0, rfl⟩
    refine ⟨ℓ, v, rfl, ?_, fun h ↦ (hnd h).elim⟩
    change ℓ 0 = 0
    exact map_zero ℓ

private theorem adim7_exists_distinguished_linear_relation (n d : ℕ)
    (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P)) (θfinite : θ.Finite)
    (hcomp : ∀ (a : AnalyticGerm d) (f : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ f 0 → Germ.ofFun f = a.val → ∀ (b : AnalyticGerm n),
      Germ.ofFun (fun z ↦ f (π z)) = b.val → θ a = Ideal.Quotient.mk P b) :
    ∃ (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm n)
      (Q : Polynomial (AnalyticGerm d)),
      v.val = Germ.ofFun (fun z ↦ ℓ z) ∧
      (d < n → ∃ z, π z = 0 ∧ ℓ z ≠ 0) ∧
      IsWeierstrassPolynomial Q ∧
      Q.eval₂ θ (Ideal.Quotient.mk P v) = 0 := by
  obtain ⟨ℓ, v, hv, hv0, hℓ⟩ := adim7_exists_linear_germ n d π
  have hlocal := adim7_map_preserves_germ_value n d P hP.ne_top π θ hcomp
  obtain ⟨Q, hQ, hQroot⟩ :=
    adim5_distinguished_relation n d P hP.ne_top θ θfinite hlocal v hv0
  exact ⟨ℓ, v, Q, hv, hℓ, hQ, hQroot⟩

private theorem adim7_exists_distinguished_exact_linear_relation (n d : ℕ)
    (P : Ideal (AnalyticGerm n)) (hP : P.IsPrime)
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (f : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ f 0 → Germ.ofFun f = a.val → ∀ (b : AnalyticGerm n),
      Germ.ofFun (fun z ↦ f (π z)) = b.val → θ a = Ideal.Quotient.mk P b) :
    ∃ (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm n)
      (Q : Polynomial (AnalyticGerm d)),
      v.val = Germ.ofFun (fun z ↦ ℓ z) ∧
      (d < n → ∃ z, π z = 0 ∧ ℓ z ≠ 0) ∧
      IsWeierstrassPolynomial Q ∧
      ∀ T : Polynomial (AnalyticGerm d),
        T.eval₂ θ (Ideal.Quotient.mk P v) = 0 ↔ Q ∣ T := by
  obtain ⟨ℓ, v, W, hv, hℓ, hW, hroot⟩ :=
    adim7_exists_distinguished_linear_relation n d P hP π θ hfinite hcomp
  obtain ⟨Q, hQ, hdeg, hmin⟩ :=
    adim7_exists_exact_monic_relation n d P hP θ hfinite hinj v
  exact ⟨ℓ, v, Q, hv, hℓ,
    adim7_weierstrass_of_monic_dvd hW hQ hdeg ((hmin W).mp hroot), hmin⟩

private theorem adim7_distinguished_exact_bezout (n d : ℕ)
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
  obtain ⟨δ, B, C, hδ, hBC⟩ := adim7_bezout_of_separable_fraction_map Q hdeg hsep
  obtain ⟨W, hW, hroot⟩ := adim5_distinguished_relation n d P hP.ne_top θ hfinite
    (adim7_map_preserves_germ_value n d P hP.ne_top π θ hcomp) v hv
  exact ⟨Q, δ, B, C, adim7_weierstrass_of_monic_dvd hW hQ hdeg ((hmin W).mp hroot),
    hδ, hBC, hmin⟩

/-- Primitive linear coordinate, distinguished minimal relation and a common denominator.
The Bezout identity includes the branch locus in the denominator's zero germ.
Source: Gunning--Rossi, III.B--C, local parametrization; Nicolaescu, Notes on the Topology of Complex Singularities, Theorem 9.2.11 and Remark 9.2.12(b). -/
theorem adim7_primitive_form_aux (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P.IsPrime) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (c : Fin n → AnalyticGerm n)
    (hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i)) :
    ∃ (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm n)
      (Q : Polynomial (AnalyticGerm d)) (δ : AnalyticGerm d)
      (R : Fin n → Polynomial (AnalyticGerm d))
      (B C : Polynomial (AnalyticGerm d)),
      v.val = Germ.ofFun (fun z ↦ ℓ z) ∧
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
  letI : Algebra ℂ A := (adim7_constantGerm d).toAlgebra
  letI : Algebra ℂ K := ((algebraMap A K).comp (adim7_constantGerm d)).toAlgebra
  letI : Algebra ℂ L := ((algebraMap A L).comp (adim7_constantGerm d)).toAlgebra
  letI : SMul ℂ K := (inferInstance : Algebra ℂ K).toSMul
  letI : Module ℂ K := Algebra.toModule
  letI : SMul ℂ L := (inferInstance : Algebra ℂ L).toSMul
  letI : Module ℂ L := Algebra.toModule
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq fun z ↦ by
    change algebraMap A L (adim7_constantGerm d z) =
      algebraMap K L (algebraMap A K (adim7_constantGerm d z))
    exact IsScalarTower.algebraMap_apply A K L _
  obtain ⟨hfin, hsep, hprim⟩ := adim7_finite_fraction_extension A S K L
  letI : Module.Finite K L := hfin
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  letI : Algebra.IsSeparable K L := hsep
  letI : Finite (IntermediateField K L) :=
    Field.finite_intermediateField_of_exists_primitive_element K L hprim
  let f : AnalyticGerm n →+* L := (algebraMap S L).comp (Ideal.Quotient.mk P)
  have hconst (z : ℂ) : f (adim7_constantGerm n z) = algebraMap ℂ L z := by
    have hz := hcomp (adim7_constantGerm d z) (fun _ ↦ z) analyticAt_const rfl
      (adim7_constantGerm n z) rfl
    change algebraMap S L (Ideal.Quotient.mk P (adim7_constantGerm n z)) =
      algebraMap S L (θ (adim7_constantGerm d z))
    rw [hz]
  let T := adim7_linearGermMap f hconst
  obtain ⟨ℓ, hℓ, hcoords⟩ := adim7_exists_primitive_linear_form (K := K) n d π T
  let v := adim7_linearGerm ℓ
  have hcoords' (i : Fin n) : algebraMap S L (Ideal.Quotient.mk P (c i)) ∈
      Algebra.adjoin K {algebraMap S L (Ideal.Quotient.mk P v)} := by
    have hci : c i = adim7_linearGerm (ContinuousLinearMap.proj i) := Subtype.ext (hc i)
    rw [← IntermediateField.adjoin_toSubalgebra, hci]
    exact hcoords i
  obtain ⟨a, R, ha, hR⟩ := adim7_clear_coordinates (A := A)
    (Ideal.Quotient.mk P v) (fun i ↦ Ideal.Quotient.mk P (c i)) hcoords'
  have hv : analyticGermValue n v = 0 := by
    change ℓ 0 = 0
    exact map_zero ℓ
  obtain ⟨Q, δ, B, C, hQ, hδ, hBC, hmin⟩ :=
    adim7_distinguished_exact_bezout n d P hP π θ hfinite hinj hcomp v hv
  refine ⟨ℓ, v, Q, δ * a, fun i ↦ Polynomial.C δ * R i,
    Polynomial.C a * B, Polynomial.C a * C, rfl, hℓ, hQ,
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

#print axioms adim7_primitive_form_aux

/-- Equality of polynomial coefficient germs holds simultaneously near the origin. -/
private theorem adim7_polynomial_representatives_eq (d : ℕ)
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

/-- Divisibility of coefficient germs forces vanishing at every nearby representative root. -/
private theorem adim7_polynomial_roots_of_germ_dvd (d : ℕ)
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
  filter_upwards [adim7_polynomial_representatives_eq d p (q * s) heq] with w hw
  intro t ht
  have := congrArg (fun a : Polynomial ℂ ↦ a.eval t) hw
  simpa only [Polynomial.eval_map, Polynomial.eval₂_mul, ht, zero_mul] using this

/-- A polynomial relation in the primitive quotient vanishes on the representative roots. -/
private theorem adim7_polynomial_roots_of_relation (d : ℕ)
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
  apply adim7_polynomial_roots_of_germ_dvd d p q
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

/-- Clearing one common denominator preserves linear relations in the primitive quotient. -/
private theorem adim7_linear_relation {A B : Type*} [CommRing A] [CommRing B]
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

/-- A total-degree bound clears a common denominator in one coordinate monomial. -/
private theorem adim7_clear_monomial {A : Type*} [CommRing A]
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

/-- Finite polynomial equations in the quotient hold on every reconstructed primitive root. -/
theorem AnalyticGermLyingOverProofsPart1.adim7_polynomial_equations_at_roots (n d k N : ℕ)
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
    simp_rw [← hcoord, adim7_clear_monomial n N _ _ _ _ (hN _)]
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
  filter_upwards [adim7_polynomial_roots_of_relation d θ v Q T hmin hT q p hq hp]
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
    simpa only [hcoordw] using adim7_clear_monomial n N (a₀ j w) (Δ w)
      (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w)
      (e j) (hN j)
  simp_rw [hclear] at hz
  rw [← Finset.mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hΔw)

/-- Linear relations descend to the reconstructed coordinates at every nearby root. -/
private theorem adim7_linear_reconstruction (n d : ℕ)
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
  have hT := adim7_linear_relation n θ v δ c R hcoord a S hlinear
  filter_upwards [adim7_polynomial_roots_of_relation d θ v Q T hmin hT q p hq hp]
    with w hw
  intro t hΔw ht
  have heq := hw t ht
  simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Pi.evalRingHom_apply, sub_eq_zero] at heq
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, heq, mul_div_cancel_left₀ _ hΔw]

/-- Compatible parameter maps carry the coordinate expansion of a linear form to the quotient. -/
private theorem adim7_linear_germ_identity (n d : ℕ) (P : Ideal (AnalyticGerm n))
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

/-- Polynomial expressions for linear forms agree with the reconstructed point. -/
private theorem adim7_linear_form_reconstruction (n d : ℕ) (P : Ideal (AnalyticGerm n))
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
    exact adim7_linear_germ_identity n d P π θ hcomp c hc L b hb a (fun _ ↦ rfl)
  filter_upwards [adim7_linear_reconstruction n d θ (Ideal.Quotient.mk P v) Q δ
    (fun i ↦ Ideal.Quotient.mk P (c i)) R hmin hcoord a S hlinear q Δ r
    (fun i _ ↦ L (Pi.single i 1)) s hq hΔ hr (fun _ ↦ rfl) hs] with w hw
  intro t hΔw ht
  rw [← hw t hΔw ht]
  conv_lhs => rw [pi_eq_sum_univ'
    (fun i ↦ (r i).eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) t / Δ w)]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- One shared root reconstructs both the parameter and the primitive linear coordinate. -/
theorem AnalyticGermLyingOverProofsPart1.adim7_reconstructed_projection_and_primitive (n d : ℕ) (P : Ideal (AnalyticGerm n))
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
  have hℓ := adim7_linear_form_reconstruction n d P π θ hcomp c hc v Q δ R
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
      adim7_linear_form_reconstruction n d P π θ hcomp c hc v Q δ R hmin hcoord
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

/-- Monic germ polynomials have monic analytic coefficient representatives. -/
theorem AnalyticGermLyingOverProofsPart1.adim7_monic_representative (d : ℕ) (Q : Polynomial (AnalyticGerm d))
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

/-- A monic coordinate relation holds for the quotient reconstructed from a primitive root. -/
theorem AnalyticGermLyingOverProofsPart1.adim7_coordinate_relation (d : ℕ) {B : Type*} [CommRing B]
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
  filter_upwards [adim7_polynomial_roots_of_relation d θ v Q T hmin hT q p hq hp]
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

/-- Finiteness supplies distinguished relations for the ambient coordinate germs. -/
theorem AnalyticGermLyingOverProofsPart1.adim7_coordinate_weierstrass (n d : ℕ) (P : Ideal (AnalyticGerm n))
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

end HodgeLean.Foundations
