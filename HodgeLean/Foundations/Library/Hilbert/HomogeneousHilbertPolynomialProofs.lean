module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.HilbertData
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Polynomial.HilbertPoly
import HodgeConjecture.Mathlib.Algebra.PolynomialCatenary
import HodgeLean.Adapters.KleimanCoheightAlgebra
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Proof target for the degree of the graded Hilbert polynomial -/

@[expose] public section

noncomputable section

open MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem finite_quotient_of_dim_zero
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ K))
    (hd : ringKrullDim (MvPolynomial σ K ⧸ I) = 0) :
    Module.Finite K (MvPolynomial σ K ⧸ I) := by
  let R := MvPolynomial σ K ⧸ I
  letI : Nontrivial R := zero_le_ringKrullDim_iff_nontrivial.mp (le_of_eq hd.symm)
  letI : Algebra.FiniteType K R :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I)
      (Ideal.Quotient.mkₐ_surjective K I)
  obtain ⟨n, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg K R
  letI : Algebra (MvPolynomial (Fin n) K) R := g.toAlgebra
  letI : IsScalarTower K (MvPolynomial (Fin n) K) R := IsScalarTower.of_algebraMap_eq
    (fun c ↦ (g.commutes c).symm)
  letI : Module.Finite (MvPolynomial (Fin n) K) R := hfinite
  have hn : ringKrullDim R = n := by
    rw [PolynomialCatenary.ringKrullDim_eq_of_isIntegral_of_injective hg,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simp
  have hn0 : n = 0 := by
    have hcast : ((n : ℕ∞) : WithBot ℕ∞) = ((0 : ℕ∞) : WithBot ℕ∞) := hn.symm.trans hd
    exact ENat.natCast_inj.mp (WithBot.coe_inj.mp hcast)
  subst n
  let e : MvPolynomial (Fin 0) K ≃ₐ[K] K := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
  letI : Module.Finite K (MvPolynomial (Fin 0) K) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact Module.Finite.trans (MvPolynomial (Fin 0) K) R

private theorem eventual_finrank_zero_of_finite_quotient
    {K : Type*} [Field K] {σ : Type*}
    (I : HomogeneousIdeal (homogeneousSubmodule σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I.toIdeal)] :
    ∃ b : ℕ, ∀ t > b, Module.finrank K ((homogeneousSubmodule σ K t) ⧸
      (I.toIdeal.restrictScalars K).comap (homogeneousSubmodule σ K t).subtype) = 0 := by
  let m := (Ideal.Quotient.mkₐ K I.toIdeal).toLinearMap
  have hm : Function.Surjective m := Ideal.Quotient.mkₐ_surjective K I.toIdeal
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin
    (R := K) (M := MvPolynomial σ K ⧸ I.toIdeal)
  choose w hw using fun i ↦ hm (v i)
  refine ⟨Finset.univ.sup (fun i : Fin n ↦ (w i).totalDegree), fun t ht ↦ ?_⟩
  let G := homogeneousSubmodule σ K t
  let J := (I.toIdeal.restrictScalars K).comap G.subtype
  let p := (homogeneousComponent t : MvPolynomial σ K →ₗ[K] MvPolynomial σ K).codRestrict
    G (homogeneousComponent_mem t)
  let f := J.mkQ.comp p
  have hf : LinearMap.ker m ≤ LinearMap.ker f := by
    intro a ha
    have haI : a ∈ I.toIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp ha)
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact homogeneousComponent_mem_of_mem I.isHomogeneous haI t
  let q := (m.liftOfSurjective hm) ⟨f, hf⟩
  have hq (a : MvPolynomial σ K) : q (m a) = f a :=
    LinearMap.equivOfSurjective_apply hm hf
  have hker : Submodule.span K (Set.range v) ≤ LinearMap.ker q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [← hw i, hq]
    have hdeg : (w i).totalDegree < t :=
      (Finset.le_sup (f := fun i : Fin n ↦ (w i).totalDegree) (Finset.mem_univ i)).trans_lt ht
    have hp : p (w i) = 0 :=
      Subtype.ext (homogeneousComponent_eq_zero t (w i) hdeg)
    change J.mkQ (p (w i)) = 0
    rw [hp, map_zero]
  have hJ : J = ⊤ := by
    apply top_unique
    intro a _
    have ha : m a.val ∈ Submodule.span K (Set.range v) := by
      rw [hv]
      exact Submodule.mem_top
    have hqa : q (m a.val) = 0 := LinearMap.mem_ker.mp (hker ha)
    rw [hq] at hqa
    have hpa : p a.val = a := Subtype.ext (homogeneousComponent_eq_self a.property)
    change J.mkQ (p a.val) = 0 at hqa
    rw [hpa] at hqa
    exact (Submodule.Quotient.mk_eq_zero _).mp hqa
  change Module.finrank K (G ⧸ J) = 0
  rw [hJ]
  exact Module.finrank_zero_of_subsingleton

private theorem finrank_degree_add_span_singleton
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : HomogeneousIdeal (homogeneousSubmodule σ K))
    (f : MvPolynomial σ K) {r : ℕ} (hf : f.IsHomogeneous r) (t : ℕ) :
    let J := Ideal.span {f} ⊔ I.toIdeal
    let C := I.toIdeal.colon (Ideal.span {f})
    let W := homogeneousSubmodule σ K t
    let V := homogeneousSubmodule σ K (t + r)
    Module.finrank K (V ⧸ (J.restrictScalars K).comap V.subtype) +
      Module.finrank K (W ⧸ (C.restrictScalars K).comap W.subtype) =
      Module.finrank K (V ⧸ (I.toIdeal.restrictScalars K).comap V.subtype) := by
  dsimp only
  let W := homogeneousSubmodule σ K t
  let V := homogeneousSubmodule σ K (t + r)
  let A := (I.toIdeal.restrictScalars K).comap V.subtype
  let B := ((Ideal.span {f} ⊔ I.toIdeal).restrictScalars K).comap V.subtype
  let C := ((I.toIdeal.colon (Ideal.span {f})).restrictScalars K).comap W.subtype
  have hAB : A ≤ B := fun _ ha ↦ Ideal.mem_sup_right ha
  let m : W →ₗ[K] V := (((LinearMap.mul K (MvPolynomial σ K)).flip f).comp
    W.subtype).codRestrict V (fun w ↦ w.property.mul hf)
  let g := A.mkQ.comp m
  have hker : LinearMap.ker g = C := by
    ext w
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (m w) : V ⧸ A) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_colon_span_singleton.symm
  have hrange : LinearMap.range g = B.map A.mkQ := by
    ext z
    rw [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨m w, ?_, rfl⟩
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨w.val, rfl⟩)
    · rintro ⟨v, hv, rfl⟩
      have hv' : v.val ∈ Ideal.span {f} ⊔ I.toIdeal := hv
      obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hv'
      let w : W := ⟨homogeneousComponent t a, homogeneousComponent_mem t a⟩
      have hproj := congrArg (homogeneousComponent (t + r)) hab
      have hmul : homogeneousComponent (t + r) (a * f) = w.val * f := by
        have he := DirectSum.coe_decompose_mul_of_right_mem_of_le
          (𝒜 := homogeneousSubmodule σ K) (a := a) hf (Nat.le_add_left r t)
        change (MvPolynomial.decomposition.decompose' (a * f) (t + r) : MvPolynomial σ K) =
          (MvPolynomial.decomposition.decompose' a (t + r - r) : MvPolynomial σ K) * f at he
        simpa only [MvPolynomial.decomposition.decompose'_apply, Nat.add_sub_cancel] using he
      rw [map_add, hmul, homogeneousComponent_eq_self v.property] at hproj
      have hb' : homogeneousComponent (t + r) b ∈ I.toIdeal :=
        homogeneousComponent_mem_of_mem I.isHomogeneous hb _
      refine ⟨w, ?_⟩
      change A.mkQ (m w) = A.mkQ v
      rw [← sub_eq_zero, ← map_sub]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change w.val * f - v.val ∈ I.toIdeal
      rw [← hproj, sub_add_cancel_left]
      exact I.toIdeal.neg_mem hb'
  letI : Module.Finite K V := Module.Finite.of_fg (homogeneousSubmodule_fg σ K (t + r))
  have he := (Submodule.quotientQuotientEquivQuotient A B hAB).finrank_eq
  have hg := g.quotKerEquivRange.finrank_eq
  rw [hker, hrange] at hg
  rw [← he, hg]
  exact Submodule.finrank_quotient_add_finrank (B.map A.mkQ)

private theorem ringKrullDim_quotient_eq_max_section_colon
    {R : Type*} [CommRing R] (I : Ideal R) (f : R) :
    ringKrullDim (R ⧸ I) = max (ringKrullDim (R ⧸ (Ideal.span {f} ⊔ I)))
      (ringKrullDim (R ⧸ I.colon (Ideal.span {f}))) := by
  let J := Ideal.span {f} ⊔ I
  let C := I.colon (Ideal.span {f})
  have hIJ : I ≤ J := le_sup_right
  have hIC : I ≤ C := by
    intro x hx
    exact Ideal.mem_colon_span_singleton.mpr (by simpa only [mul_comm x f] using I.mul_mem_left f hx)
  change ringKrullDim (R ⧸ I) = max (ringKrullDim (R ⧸ J)) (ringKrullDim (R ⧸ C))
  refine le_antisymm ?_ (max_le
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIJ))
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIC)))
  rw [ringKrullDim_quotient I, Order.krullDim]
  apply iSup_le
  intro p
  have hIp : I ≤ p.head.val.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).mp p.head.property
  by_cases hf : f ∈ p.head.val.asIdeal
  · have hJp : J ≤ p.head.val.asIdeal := sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) hIp
    let q : LTSeries (PrimeSpectrum.zeroLocus (J : Set R)) :=
      { length := p.length
        toFun := fun i ↦ ⟨(p i).val, (PrimeSpectrum.mem_zeroLocus _ _).mpr
          (hJp.trans (p.monotone (Fin.zero_le i)))⟩
        step := fun i ↦ p.step i }
    rw [ringKrullDim_quotient J]
    exact (Order.LTSeries.length_le_krullDim q).trans (le_max_left _ _)
  · have hCp : C ≤ p.head.val.asIdeal := by
      intro x hx
      exact (p.head.val.isPrime.mem_or_mem (hIp (Ideal.mem_colon_span_singleton.mp hx))).resolve_right hf
    let q : LTSeries (PrimeSpectrum.zeroLocus (C : Set R)) :=
      { length := p.length
        toFun := fun i ↦ ⟨(p i).val, (PrimeSpectrum.mem_zeroLocus _ _).mpr
          (hCp.trans (p.monotone (Fin.zero_le i)))⟩
        step := fun i ↦ p.step i }
    rw [ringKrullDim_quotient C]
    exact (Order.LTSeries.length_le_krullDim q).trans (le_max_right _ _)

private theorem isHomogeneous_colon_span_singleton
    {K : Type*} [Field K] {σ : Type*}
    (I : HomogeneousIdeal (homogeneousSubmodule σ K))
    (f : MvPolynomial σ K) {r : ℕ} (hf : f.IsHomogeneous r) :
    (I.toIdeal.colon (Ideal.span {f})).IsHomogeneous (homogeneousSubmodule σ K) := by
  apply (Ideal.isHomogeneous_iff_forall_subset _ _).mpr
  intro t a ha
  have hmul : a * f ∈ I.toIdeal := Ideal.mem_colon_span_singleton.mp ha
  have hproj := homogeneousComponent_mem_of_mem I.isHomogeneous hmul (t + r)
  have he := DirectSum.coe_decompose_mul_of_right_mem_of_le
    (𝒜 := homogeneousSubmodule σ K) (a := a) hf (Nat.le_add_left r t)
  change (MvPolynomial.decomposition.decompose' (a * f) (t + r) : MvPolynomial σ K) =
    (MvPolynomial.decomposition.decompose' a (t + r - r) : MvPolynomial σ K) * f at he
  rw [MvPolynomial.decomposition.decompose'_apply, MvPolynomial.decomposition.decompose'_apply,
    Nat.add_sub_cancel] at he
  rw [he] at hproj
  rw [Set.mem_preimage, GradedRing.proj_apply]
  change (MvPolynomial.decomposition.decompose' a t : MvPolynomial σ K) ∈
    I.toIdeal.colon (Ideal.span {f})
  rw [MvPolynomial.decomposition.decompose'_apply]
  exact Ideal.mem_colon_span_singleton.mpr hproj

private theorem prime_section_dim_add_one
    {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    (x : R) (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  obtain ⟨P, hP, hxP⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (fun h ↦ hu (Ideal.span_singleton_eq_top.mp h))
  letI : P.IsMaximal := hP
  obtain ⟨n, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg K R
  let S := MvPolynomial (Fin n) K
  letI : Algebra S R := g.toAlgebra
  letI : FaithfulSMul S R := (faithfulSMul_iff_algebraMap_injective S R).mpr hg
  letI : Module.Finite S R := hfinite
  letI : Algebra.IsIntegral S R := inferInstance
  let Q := P.under S
  letI : Q.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  letI : Field (S ⧸ Q) := Ideal.Quotient.field Q
  have hheight := PolynomialCatenary.MvPolynomial.height_add_ringKrullDim_quotient_eq_fin Q
  rw [ringKrullDim_eq_zero_of_field, add_zero] at hheight
  have hdim : ringKrullDim R = n := by
    rw [PolynomialCatenary.ringKrullDim_eq_of_isIntegral_of_injective hg,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simp
  have hPh : (P.height : WithBot ℕ∞) = ringKrullDim R := by
    rw [HodgeLean.Adapters.hc9k8_height_eq_height_under (R := S) P, hdim]
    exact hheight
  exact Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hx) hPh (hxP (Ideal.mem_span_singleton_self x))

private theorem exists_variable_notMem_of_dim_pos
    {K : Type*} [Field K] {σ : Type*} (I : Ideal (MvPolynomial σ K))
    (hd : 0 < ringKrullDim (MvPolynomial σ K ⧸ I)) :
    ∃ i : σ, X i ∉ I := by
  by_contra h
  push Not at h
  let A := MvPolynomial σ K ⧸ I
  have hmk : Ideal.Quotient.mkₐ K I = aeval (fun _ : σ ↦ (0 : A)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
  have hsurj : Function.Surjective (algebraMap K A) := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    refine ⟨constantCoeff f, ?_⟩
    rw [hmk, aeval_zero']
  exact (not_le_of_gt hd) ((ringKrullDim_le_of_surjective _ hsurj).trans_eq (ringKrullDim_eq_zero_of_field K))

private theorem homogeneous_ideal_le_ker_constantCoeff
    {K : Type*} [Field K] {σ : Type*}
    (I : HomogeneousIdeal (homogeneousSubmodule σ K)) (hI : I.toIdeal ≠ ⊤) :
    I.toIdeal ≤ RingHom.ker (constantCoeff (σ := σ) (R := K)) := by
  intro f hf
  change constantCoeff f = 0
  have h0 := homogeneousComponent_mem_of_mem I.isHomogeneous hf 0
  rw [homogeneousComponent_zero, ← constantCoeff_eq] at h0
  by_contra hc
  apply hI
  apply Ideal.eq_top_of_isUnit_mem _ h0
  exact (isUnit_iff_ne_zero.mpr hc).map C

private def degreeRankSeries {K : Type*} [Field K] {σ : Type*}
    (I : Ideal (MvPolynomial σ K)) : PowerSeries ℚ :=
  PowerSeries.mk fun t ↦ (Module.finrank K ((homogeneousSubmodule σ K t) ⧸
    (I.restrictScalars K).comap (homogeneousSubmodule σ K t).subtype) : ℚ)

private theorem degreeRankSeries_section_colon
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : HomogeneousIdeal (homogeneousSubmodule σ K))
    (f : MvPolynomial σ K) {r : ℕ} (hf : f.IsHomogeneous r) :
    degreeRankSeries I.toIdeal = degreeRankSeries (Ideal.span {f} ⊔ I.toIdeal) +
      PowerSeries.X ^ r * degreeRankSeries (I.toIdeal.colon (Ideal.span {f})) := by
  apply PowerSeries.ext
  intro t
  rw [map_add, PowerSeries.coeff_X_pow_mul']
  by_cases ht : r ≤ t
  · rw [if_pos ht]
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm r v, Nat.add_sub_cancel]
    simp only [degreeRankSeries, PowerSeries.coeff_mk, ← Nat.cast_add]
    exact_mod_cast (finrank_degree_add_span_singleton I f hf v).symm
  · rw [if_neg ht, add_zero]
    let V := homogeneousSubmodule σ K t
    have hspace : ((Ideal.span {f} ⊔ I.toIdeal).restrictScalars K).comap V.subtype =
        (I.toIdeal.restrictScalars K).comap V.subtype := by
      ext v
      change v.val ∈ Ideal.span {f} ⊔ I.toIdeal ↔ v.val ∈ I.toIdeal
      refine ⟨fun hv ↦ ?_, Ideal.mem_sup_right⟩
      obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hv
      have hproj := congrArg (homogeneousComponent t) hab
      have hmul : homogeneousComponent t (a * f) = 0 := by
        have he := DirectSum.coe_decompose_mul_of_right_mem_of_not_le
          (𝒜 := homogeneousSubmodule σ K) (a := a) hf ht
        change (MvPolynomial.decomposition.decompose' (a * f) t : MvPolynomial σ K) = 0 at he
        simpa only [MvPolynomial.decomposition.decompose'_apply] using he
      rw [map_add, hmul, zero_add, homogeneousComponent_eq_self v.property] at hproj
      rw [← hproj]
      exact homogeneousComponent_mem_of_mem I.isHomogeneous hb t
    simp only [degreeRankSeries, PowerSeries.coeff_mk]
    exact congrArg (fun J : Submodule K V ↦ (Module.finrank K (V ⧸ J) : ℚ)) hspace.symm

private theorem exists_positive_numerator_of_dim_zero
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : HomogeneousIdeal (homogeneousSubmodule σ K))
    (hd : ringKrullDim (MvPolynomial σ K ⧸ I.toIdeal) = 0) :
    ∃ Q : Polynomial ℚ, 0 < Q.eval 1 ∧ degreeRankSeries I.toIdeal = (Q : PowerSeries ℚ) := by
  letI : Module.Finite K (MvPolynomial σ K ⧸ I.toIdeal) :=
    finite_quotient_of_dim_zero I.toIdeal hd
  obtain ⟨b, hb⟩ := eventual_finrank_zero_of_finite_quotient I
  let H := degreeRankSeries I.toIdeal
  let Q := PowerSeries.trunc (b + 1) H
  have hQ : H = (Q : PowerSeries ℚ) := by
    apply PowerSeries.ext
    intro t
    by_cases ht : t < b + 1
    · exact (PowerSeries.coeff_coe_trunc_of_lt ht).symm
    · dsimp only [Q]
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_neg ht]
      change PowerSeries.coeff t (degreeRankSeries I.toIdeal) = 0
      rw [degreeRankSeries, PowerSeries.coeff_mk, hb t (by omega), Nat.cast_zero]
  have hcoeff (t : ℕ) : 0 ≤ Q.coeff t := by
    rw [← Polynomial.coeff_coe, ← hQ]
    change 0 ≤ PowerSeries.coeff t (degreeRankSeries I.toIdeal)
    rw [degreeRankSeries, PowerSeries.coeff_mk]
    exact Nat.cast_nonneg _
  let V := homogeneousSubmodule σ K 0
  let J := (I.toIdeal.restrictScalars K).comap V.subtype
  letI : Module.Finite K V := Module.Finite.of_fg (homogeneousSubmodule_fg σ K 0)
  have hI : I.toIdeal ≠ ⊤ := by
    intro h
    have hbot : ringKrullDim (MvPolynomial σ K ⧸ I.toIdeal) = ⊥ := by
      rw [h]
      exact ringKrullDim_eq_bot_of_subsingleton
    exact (by simp : (⊥ : WithBot ℕ∞) ≠ 0) (hbot.symm.trans hd)
  let one : V := ⟨1, isHomogeneous_one σ K⟩
  have hpos : 0 < Module.finrank K (V ⧸ J) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨Submodule.Quotient.mk one, fun h ↦ hI ?_⟩
    exact (Ideal.eq_top_iff_one _).mpr ((Submodule.Quotient.mk_eq_zero J).mp h)
  have hQ0 : 0 < Q.coeff 0 := by
    rw [← Polynomial.coeff_coe, ← hQ]
    change 0 < PowerSeries.coeff 0 (degreeRankSeries I.toIdeal)
    rw [degreeRankSeries, PowerSeries.coeff_mk]
    exact Nat.cast_pos.mpr hpos
  refine ⟨Q, ?_, hQ⟩
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  exact Finset.sum_pos' (fun i _ ↦ hcoeff i)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), hQ0⟩

private theorem exists_nat_dim_quotient
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (hI : I ≠ ⊤) :
    ∃ d : ℕ, ringKrullDim (MvPolynomial σ K ⧸ I) = d := by
  let A := MvPolynomial σ K ⧸ I
  letI : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI
  letI : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ_surjective K I)
  obtain ⟨d, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg K A
  letI : Algebra (MvPolynomial (Fin d) K) A := g.toAlgebra
  letI : Module.Finite (MvPolynomial (Fin d) K) A := hfinite
  refine ⟨d, ?_⟩
  rw [PolynomialCatenary.ringKrullDim_eq_of_isIntegral_of_injective hg,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  simp

private theorem section_by_variable_ne_top
    {K : Type*} [Field K] {σ : Type*}
    (I : HomogeneousIdeal (homogeneousSubmodule σ K))
    (hI : I.toIdeal ≠ ⊤) (i : σ) :
    Ideal.span {X i} ⊔ I.toIdeal ≠ ⊤ := by
  have hspan : Ideal.span {X i} ≤ RingHom.ker (constantCoeff (σ := σ) (R := K)) := by
    apply Ideal.span_le.mpr
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    change constantCoeff (X i : MvPolynomial σ K) = 0
    exact constantCoeff_X K i
  exact ne_top_of_le_ne_top (RingHom.ker_ne_top _) (sup_le hspan
    (homogeneous_ideal_le_ker_constantCoeff I hI))

private theorem raise_denominator (Q : Polynomial ℚ) {k d : ℕ} (h : k ≤ d) :
    ((Q * (1 - Polynomial.X) ^ (d - k) : Polynomial ℚ) : PowerSeries ℚ) *
      PowerSeries.invOneSubPow ℚ d = (Q : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ k := by
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, mul_assoc]
  have he := PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ
    (d := k) (d - k)
  rw [Nat.add_sub_of_le h] at he
  rw [he]

private theorem eval_raise_denominator (Q : Polynomial ℚ) {k d : ℕ} (h : k ≤ d) :
    (Q * (1 - Polynomial.X) ^ (d - k)).eval 1 = if k = d then Q.eval 1 else 0 := by
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, sub_self]
  by_cases he : k = d
  · rw [if_pos he, he, Nat.sub_self, pow_zero, mul_one]
  · rw [if_neg he, zero_pow ((Nat.sub_pos_of_lt (lt_of_le_of_ne h he)).ne'), mul_zero]

private theorem exists_positive_numerator
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (hhom : I.IsHomogeneous (homogeneousSubmodule σ K))
    (d : ℕ) (hd : ringKrullDim (MvPolynomial σ K ⧸ I) = d) :
    ∃ Q : Polynomial ℚ, 0 < Q.eval 1 ∧
      degreeRankSeries I = (Q : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ d := by
  classical
  induction I using WellFoundedGT.induction generalizing d with
  | ind I ih =>
    let I' : HomogeneousIdeal (homogeneousSubmodule σ K) := ⟨I, hhom⟩
    have hI : I ≠ ⊤ := by
      intro he
      have hbot : ringKrullDim (MvPolynomial σ K ⧸ I) = ⊥ := by
        rw [he]
        exact ringKrullDim_eq_bot_of_subsingleton
      exact WithBot.natCast_ne_bot d (hd.symm.trans hbot)
    cases d with
    | zero =>
      obtain ⟨Q, hQ, he⟩ := exists_positive_numerator_of_dim_zero I'
        (by simpa only [Nat.cast_zero] using hd)
      exact ⟨Q, hQ, by simpa only [PowerSeries.invOneSubPow_zero, Units.val_one, mul_one] using he⟩
    | succ d =>
      by_cases hprime : I.IsPrime
      · let S := MvPolynomial σ K
        let A := S ⧸ I
        letI : I.IsPrime := hprime
        letI : Algebra.FiniteType K A :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ_surjective K I)
        have hpos : 0 < ringKrullDim A := by
          rw [hd]
          exact_mod_cast Nat.succ_pos d
        obtain ⟨i, hi⟩ := exists_variable_notMem_of_dim_pos I hpos
        let f : S := X i
        let x : A := Ideal.Quotient.mk I f
        let J := Ideal.span {f} ⊔ I
        have hf : f.IsHomogeneous 1 := isHomogeneous_X K i
        have hJhom : J.IsHomogeneous (homogeneousSubmodule σ K) :=
          (Ideal.homogeneous_span _ _ (fun y hy ↦ ⟨1, (Set.mem_singleton_iff.mp hy).symm ▸ hf⟩)).sup hhom
        have hIJ : I < J := lt_of_le_of_ne le_sup_right (fun h ↦
          hi (h.symm ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self f)))
        have hJproper : J ≠ ⊤ := section_by_variable_ne_top I' hI i
        have hex : Ideal.span {x} = (Ideal.span {f}).map (Ideal.Quotient.mk I) := by
          rw [Ideal.map_span, Set.image_singleton]
        have hu : ¬ IsUnit x := by
          intro hx
          apply hJproper
          have hs : (Ideal.span {f}).map (Ideal.Quotient.mk I) = ⊤ :=
            hex.symm ▸ Ideal.span_singleton_eq_top.mpr hx
          have he := Ideal.comap_map_of_surjective (Ideal.Quotient.mk I)
            Ideal.Quotient.mk_surjective (Ideal.span {f} : Ideal S)
          rw [hs, Ideal.comap_top, ← RingHom.ker, Ideal.mk_ker] at he
          exact he.symm
        have hdrop := prime_section_dim_add_one (K := K) x
          (fun h ↦ hi (Ideal.Quotient.eq_zero_iff_mem.mp h)) hu
        rw [hex, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {f})),
          sup_comm I (Ideal.span {f}), hd] at hdrop
        obtain ⟨e, he⟩ := exists_nat_dim_quotient J hJproper
        have hed : e = d := by
          rw [he] at hdrop
          have hh : ((e + 1 : ℕ) : WithBot ℕ∞) = (d + 1 : ℕ) := by
            simpa only [Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] using hdrop
          exact Nat.add_right_cancel (ENat.natCast_inj.mp (WithBot.coe_inj.mp hh))
        obtain ⟨Q, hQ, hQeq⟩ := ih J hIJ hJhom d (hed ▸ he)
        have hCeq : I.colon (Ideal.span {f}) = I := by
          ext a
          rw [Ideal.mem_colon_span_singleton]
          exact ⟨fun ha ↦ (hprime.mem_or_mem ha).resolve_right hi,
            fun ha ↦ by simpa only [mul_comm a f] using I.mul_mem_left f ha⟩
        have hr := degreeRankSeries_section_colon I' f hf
        change degreeRankSeries I = degreeRankSeries J +
          PowerSeries.X ^ 1 * degreeRankSeries (I.colon (Ideal.span {f})) at hr
        rw [hCeq, pow_one] at hr
        have hc : (1 - PowerSeries.X) * degreeRankSeries I = degreeRankSeries J := by
          rw [sub_mul, one_mul, sub_eq_iff_eq_add]
          exact hr
        have hu' : IsUnit (1 - PowerSeries.X : PowerSeries ℚ) := by
          have heq := PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ 1
          rw [pow_one] at heq
          rw [← heq]
          exact ((PowerSeries.invOneSubPow ℚ 1)⁻¹).isUnit
        refine ⟨Q, hQ, hu'.mul_left_cancel ?_⟩
        rw [hc, hQeq, ← mul_left_comm, ← pow_one (1 - PowerSeries.X),
          PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ
            (d := d) 1]
      · have hw : ∃ (f g : MvPolynomial σ K) (r : ℕ), f.IsHomogeneous r ∧
            f * g ∈ I ∧ f ∉ I ∧ g ∉ I := by
          by_contra hn
          apply hprime
          apply hhom.isPrime_iff.mpr
          refine ⟨hI, ?_⟩
          intro f g hf _ hfg
          by_contra h
          obtain ⟨r, hfr⟩ := hf
          exact hn ⟨f, g, r, hfr, hfg, (not_or.mp h).1, (not_or.mp h).2⟩
        obtain ⟨f, g, r, hf, hfg, hfI, hgI⟩ := hw
        let J := Ideal.span {f} ⊔ I
        let C := I.colon (Ideal.span {f})
        have hJhom : J.IsHomogeneous (homogeneousSubmodule σ K) :=
          (Ideal.homogeneous_span _ _ (fun y hy ↦ ⟨r, (Set.mem_singleton_iff.mp hy).symm ▸ hf⟩)).sup hhom
        have hChom : C.IsHomogeneous (homogeneousSubmodule σ K) :=
          isHomogeneous_colon_span_singleton I' f hf
        have hIJ : I < J := lt_of_le_of_ne le_sup_right (fun h ↦
          hfI (h.symm ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self f)))
        have hgC : g ∈ C := Ideal.mem_colon_span_singleton.mpr (mul_comm f g ▸ hfg)
        have hICle : I ≤ C := by
          intro a ha
          exact Ideal.mem_colon_span_singleton.mpr (by simpa only [mul_comm a f] using I.mul_mem_left f ha)
        have hIC : I < C := lt_of_le_of_ne hICle (fun h ↦ hgI (h.symm ▸ hgC))
        have hCproper : C ≠ ⊤ := by
          intro he
          have hone : (1 : MvPolynomial σ K) ∈ C := (Ideal.eq_top_iff_one _).mp he
          exact hfI (by simpa only [one_mul] using Ideal.mem_colon_span_singleton.mp hone)
        have hJproper : J ≠ ⊤ := by
          intro he
          have hone : (1 : MvPolynomial σ K) ∈ J := (Ideal.eq_top_iff_one _).mp he
          obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hone
          have hm := I.add_mem (I.mul_mem_left a hfg) (I.mul_mem_left g hb)
          have heq : a * (f * g) + g * b = g := by
            calc
              _ = (a * f + b) * g := by rw [add_mul, mul_assoc, mul_comm b g]
              _ = g := by rw [hab, one_mul]
          exact hgI (heq ▸ hm)
        obtain ⟨j, hj⟩ := exists_nat_dim_quotient J hJproper
        obtain ⟨c, hc⟩ := exists_nat_dim_quotient C hCproper
        have hmax := ringKrullDim_quotient_eq_max_section_colon I f
        change ringKrullDim (MvPolynomial σ K ⧸ I) = max
          (ringKrullDim (MvPolynomial σ K ⧸ J)) (ringKrullDim (MvPolynomial σ K ⧸ C)) at hmax
        rw [hd, hj, hc] at hmax
        have hmono : Monotone (fun n : ℕ ↦ (n : WithBot ℕ∞)) :=
          fun _ _ h ↦ WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr h)
        have hs : d + 1 = max j c := by
          have he : ((d + 1 : ℕ) : WithBot ℕ∞) = (max j c : ℕ) :=
            hmax.trans (hmono.map_max (a := j) (b := c)).symm
          exact ENat.natCast_inj.mp (WithBot.coe_inj.mp he)
        have hjle : j ≤ d + 1 := hs.symm ▸ le_max_left j c
        have hcle : c ≤ d + 1 := hs.symm ▸ le_max_right j c
        obtain ⟨U, hU, hUeq⟩ := ih J hIJ hJhom j hj
        obtain ⟨V, hV, hVeq⟩ := ih C hIC hChom c hc
        let U' := U * (1 - Polynomial.X) ^ (d + 1 - j)
        let V' := V * (1 - Polynomial.X) ^ (d + 1 - c)
        refine ⟨U' + Polynomial.X ^ r * V', ?_, ?_⟩
        · have hu : U'.eval 1 = if j = d + 1 then U.eval 1 else 0 := eval_raise_denominator U hjle
          have hv : V'.eval 1 = if c = d + 1 then V.eval 1 else 0 := eval_raise_denominator V hcle
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            one_pow, one_mul, hu, hv]
          have heq : j = d + 1 ∨ c = d + 1 := by
            rcases le_total j c with h | h
            · exact Or.inr ((max_eq_right h).symm.trans hs.symm)
            · exact Or.inl ((max_eq_left h).symm.trans hs.symm)
          have hU0 : 0 ≤ (if j = d + 1 then U.eval 1 else 0) := by
            split_ifs
            · exact hU.le
            · exact le_rfl
          have hV0 : 0 ≤ (if c = d + 1 then V.eval 1 else 0) := by
            split_ifs
            · exact hV.le
            · exact le_rfl
          rcases heq with h | h
          · rw [if_pos h]
            exact add_pos_of_pos_of_nonneg hU hV0
          · rw [if_pos h]
            exact add_pos_of_nonneg_of_pos hU0 hV
        · have hr := degreeRankSeries_section_colon I' f hf
          change degreeRankSeries I = degreeRankSeries J + PowerSeries.X ^ r * degreeRankSeries C at hr
          let D : PowerSeries ℚ := PowerSeries.invOneSubPow ℚ (d + 1)
          have hu : (U' : PowerSeries ℚ) * D =
              (U : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ j := raise_denominator U hjle
          have hv : (V' : PowerSeries ℚ) * D =
              (V : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ c := raise_denominator V hcle
          rw [hr, hUeq, hVeq]
          calc
            _ = (U' : PowerSeries ℚ) * D + PowerSeries.X ^ r * ((V' : PowerSeries ℚ) * D) := by
              rw [hu, hv]
            _ = _ := by
              change (U' : PowerSeries ℚ) * D + PowerSeries.X ^ r * ((V' : PowerSeries ℚ) * D) =
                ((U' + Polynomial.X ^ r * V' : Polynomial ℚ) : PowerSeries ℚ) * D
              simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
                Polynomial.coe_X, add_mul, mul_assoc]

namespace HomogeneousHilbertPolynomialProofs

/-- A proper ideal in a polynomial ring over a field has a finite-dimensional spectrum. -/
theorem quotient_dimension_exists_nat
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (hI : I ≠ ⊤) :
    ∃ d : ℕ, ringKrullDim (MvPolynomial σ K ⧸ I) = d :=
  exists_nat_dim_quotient I hI

/-- The degree-wise Hilbert function has a numerator nonvanishing at one over
the denominator indexed by the Krull dimension. -/
theorem exists_normalized_numerator
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : HomogeneousIdeal (homogeneousSubmodule σ K)) (d : ℕ)
    (hd : ringKrullDim (MvPolynomial σ K ⧸ I.toIdeal) = (d : ℕ)) :
    ∃ Q : Polynomial ℚ, Q.eval 1 ≠ 0 ∧ ∀ t : ℕ,
      (Module.finrank K ((homogeneousSubmodule σ K t) ⧸
        (I.toIdeal.restrictScalars K).comap (homogeneousSubmodule σ K t).subtype) : ℚ) =
        ((Q : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ d).coeff t := by
  obtain ⟨Q, hQ, he⟩ := exists_positive_numerator I.toIdeal I.isHomogeneous d hd
  refine ⟨Q, hQ.ne', fun t ↦ ?_⟩
  simpa only [degreeRankSeries, PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff t) he

end HomogeneousHilbertPolynomialProofs

theorem homogeneousQuotient_hilbertPolynomial_degree_aux
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : HomogeneousIdeal (homogeneousSubmodule σ K)) (d : ℕ)
    (hd : ringKrullDim (MvPolynomial σ K ⧸ I.toIdeal) = (d : ℕ))
    (P : Polynomial ℚ)
    (hP : ∃ b : ℕ, ∀ t > b,
      (Module.finrank K ((homogeneousSubmodule σ K t) ⧸
        (I.toIdeal.restrictScalars K).comap (homogeneousSubmodule σ K t).subtype) : ℚ) =
          P.eval (t : ℚ)) :
    P.degree = if d = 0 then ⊥ else ((d - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨Q, hQ, he⟩ := exists_positive_numerator I.toIdeal I.isHomogeneous d hd
  obtain ⟨b, hb⟩ := hP
  have hP : P = Q.hilbertPoly d := Polynomial.eq_hilbertPoly_of_forall_coeff_eq_eval b (by
    intro t ht
    rw [← he, degreeRankSeries, PowerSeries.coeff_mk]
    exact hb t ht)
  subst P
  cases d with
  | zero =>
    rw [if_pos (show (0 : ℕ) = 0 from rfl), Polynomial.hilbertPoly_zero_right]
    exact Polynomial.degree_zero
  | succ d =>
    rw [if_neg (Nat.succ_ne_zero d), Nat.succ_sub_one]
    apply Polynomial.degree_eq_of_le_of_coeff_ne_zero
    · apply Polynomial.degree_le_of_natDegree_le
      rw [Polynomial.hilbertPoly_succ]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_smul_le _ _).trans_eq (Polynomial.natDegree_preHilbertPoly ℚ d i)
    · rw [Polynomial.hilbertPoly_succ, Polynomial.finsetSum_coeff]
      simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        Polynomial.coeff_preHilbertPoly_self, ← Finset.sum_mul]
      have hs : ∑ i ∈ Q.support, Q.coeff i = Q.eval 1 := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        simp only [one_pow, mul_one]
      rw [hs]
      exact mul_ne_zero hQ.ne' (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)))

end HodgeLean.Foundations.Library.Hilbert
