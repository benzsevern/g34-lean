module

public import HodgeLean.Adapters.IntersectionProductScafPart01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart02.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A


section ParameterLengths

/-- Reordering a polynomial ring over a homogeneous coordinate ring sends a scalar
parameter polynomial to the corresponding constant multivariable polynomial. -/
theorem IntersectionProductScaf_polynomialParameter_eq
    {σ : Type} [Fintype σ] [DecidableEq σ] (p : Polynomial ℂ) :
    a3m_eq σ (p.map (algebraMap ℂ (MvPolynomial σ ℂ))) = MvPolynomial.C p := by
  let f : Polynomial ℂ →+* MvPolynomial σ (Polynomial ℂ) :=
    (a3m_eq σ).toRingHom.comp
      (Polynomial.mapRingHom (algebraMap ℂ (MvPolynomial σ ℂ)))
  have hf : f = MvPolynomial.C := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [f, a3m_eq_C]
    · simp [f, a3m_eq_X]
  exact congrArg (fun g : Polynomial ℂ →+* MvPolynomial σ (Polynomial ℂ) => g p) hf

#print axioms IntersectionProductScaf_polynomialParameter_eq

/-- Exclusion of nonzero scalar parameter polynomials from the product-chart prime forces
the corresponding projective parameter to be generic. -/
theorem IntersectionProductScaf_parameter_generic_of_chart_exclusion
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    (w : (a3n_T X).left) (hw : w ∈ a3h_U X)
    (h : ∀ p : Polynomial ℂ, p ≠ 0 →
      p.map (algebraMap ℂ (MvPolynomial (Fin (a3s_N X + 1)) ℂ)) ∉
        a3s_Q X (a3h_pt X w hw)) :
    a3n_h X w = genericPoint (g3c_P 1) := by
  have hb := a3m_line_snd_bot (a3s_CX X) (a3s_hov X) (a3h_pt X w hw) (by
    intro p hp hmem
    apply h p hp
    change MvPolynomial.C p ∈ (a3s_LC X).prime (a3h_pt X w hw) at hmem
    change p.map (algebraMap ℂ (MvPolynomial (Fin (a3s_N X + 1)) ℂ)) ∈
      ((a3s_LC X).prime (a3h_pt X w hw)).comap
        (a3m_eq (Fin (a3s_N X + 1)))
    rw [Ideal.mem_comap, IntersectionProductScaf_polynomialParameter_eq]
    exact hmem)
  change CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.terminal.from X.left)
    (CategoryTheory.Limits.terminal.from (g3c_P 1)) ((a3h_e X).hom w) = _ at hb
  rw [a3h_e_snd_apply] at hb
  rw [a3m_genericPoint_P1, a3m_η1]
  exact hb

#print axioms IntersectionProductScaf_parameter_generic_of_chart_exclusion

/-- Trivial contraction of a product-chart prime to the scalar parameter ring gives
domination of the projective parameter. -/
theorem IntersectionProductScaf_parameter_generic_of_chart_comap
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    (w : (a3n_T X).left) (hw : w ∈ a3h_U X)
    (h : (a3s_Q X (a3h_pt X w hw)).comap
      (Polynomial.mapRingHom
        (algebraMap ℂ (MvPolynomial (Fin (a3s_N X + 1)) ℂ))) = ⊥) :
    a3n_h X w = genericPoint (g3c_P 1) := by
  apply IntersectionProductScaf_parameter_generic_of_chart_exclusion X w hw
  intro p hp hmem
  have : p ∈ (a3s_Q X (a3h_pt X w hw)).comap
      (Polynomial.mapRingHom
        (algebraMap ℂ (MvPolynomial (Fin (a3s_N X + 1)) ℂ))) := hmem
  rw [h, Ideal.mem_bot] at this
  exact hp this

#print axioms IntersectionProductScaf_parameter_generic_of_chart_comap

/-- A point dominating the projective parameter belongs to its standard affine chart. -/
theorem IntersectionProductScaf_parameter_generic_mem_U
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left)
    (hy : a3n_h X y = genericPoint (g3c_P 1)) : y ∈ a3h_U X := by
  rw [a3h_mem_U_iff]
  change _ ∈ Set.range (g3c_chartι 1 0)
  rw [a3h_e_snd_apply, hy, a3m_genericPoint_P1, a3m_η1]
  exact ⟨a3m_bot1, rfl⟩

#print axioms IntersectionProductScaf_parameter_generic_mem_U

/-- A prime avoiding every nonzero parameter polynomial contracts to the generic parameter
prime. -/
theorem IntersectionProductScaf_parameter_comap_eq_bot
    {S : Type*} [CommRing S] (f : Polynomial ℂ →+* S) (Q : Ideal S)
    (hQ : ∀ p : Polynomial ℂ, p ≠ 0 → f p ∉ Q) : Q.comap f = ⊥ := by
  ext p
  constructor
  · intro hp
    by_contra hp0
    exact hQ p hp0 hp
  · intro hp
    rw [Ideal.mem_bot] at hp
    rw [hp]
    exact (Q.comap f).zero_mem

/-- A trivial parameter contraction through a composite ring map remains trivial after
contracting first to the intermediate chart ring. -/
theorem IntersectionProductScaf_parameter_comap_comp
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (u : R →+* S) (f : S →+* T) (Q : Ideal T)
    (hQ : Q.comap (f.comp u) = ⊥) : (Q.comap f).comap u = ⊥ := by
  rw [Ideal.comap_comap]
  exact hQ

#print axioms IntersectionProductScaf_parameter_comap_comp

#print axioms IntersectionProductScaf_parameter_comap_eq_bot

/-- On affine spectra, parameter-polynomial exclusion says that the point lies over the generic
point of the affine parameter line. -/
theorem IntersectionProductScaf_parameter_spec_generic
    {S : Type} [CommRing S] (f : Polynomial ℂ →+* S) (Q : PrimeSpectrum S)
    (hQ : ∀ p : Polynomial ℂ, p ≠ 0 → f p ∉ Q.asIdeal) :
    (Spec.map (CommRingCat.ofHom f)) Q =
      genericPoint (Spec (.of (Polynomial ℂ))) := by
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  exact IntersectionProductScaf_parameter_comap_eq_bot f Q.asIdeal hQ

#print axioms IntersectionProductScaf_parameter_spec_generic

/-- A nonzero complex polynomial acts regularly after extension to any nontrivial complex
algebra's polynomial ring. -/
theorem IntersectionProductScaf_complexPolynomial_regular
    {R : Type} [CommRing R] [Nontrivial R] [Algebra ℂ R]
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    IsSMulRegular (Polynomial R) (p.map (algebraMap ℂ R)) := by
  have hlc : IsUnit p.leadingCoeff := isUnit_iff_ne_zero.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hlcMap : IsUnit (p.map (algebraMap ℂ R)).leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_eq_of_isUnit_leadingCoeff _ hlc]
    exact hlc.map _
  intro x y hxy
  have hxy' : p.map (algebraMap ℂ R) * x =
      p.map (algebraMap ℂ R) * y := by
    simpa [Algebra.smul_def] using hxy
  apply sub_eq_zero.mp
  apply (Polynomial.isUnit_leadingCoeff_mul_right_eq_zero_iff hlcMap).mp
  rw [mul_sub, hxy', sub_self]

/-- Nonzero complex parameter polynomials remain regular after flat extension of a polynomial
algebra. -/
theorem IntersectionProductScaf_complexPolynomial_regular_of_flat
    {R S : Type} [CommRing R] [Nontrivial R] [Algebra ℂ R]
    [CommRing S] [Algebra (Polynomial R) S] [Module.Flat (Polynomial R) S]
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    IsSMulRegular S
      (algebraMap (Polynomial R) S (p.map (algebraMap ℂ R))) :=
  (IntersectionProductScaf_complexPolynomial_regular p hp).of_flat

/-- A nonzero complex parameter polynomial acts regularly on every nontrivial constant-cylinder
quotient. -/
theorem IntersectionProductScaf_complexPolynomial_regular_quotientCylinder
    {R : Type} [CommRing R] [Algebra ℂ R] (I : Ideal R) [Nontrivial (R ⧸ I)]
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    IsSMulRegular (Polynomial R ⧸ I.map Polynomial.C)
      (Ideal.Quotient.mk (I.map Polynomial.C) (p.map (algebraMap ℂ R))) := by
  let e := I.polynomialQuotientEquivQuotientPolynomial
  have hreg : IsSMulRegular (Polynomial (R ⧸ I))
      (p.map (algebraMap ℂ (R ⧸ I))) :=
    IntersectionProductScaf_complexPolynomial_regular p hp
  intro x y hxy
  apply e.symm.injective
  apply hreg
  have hxy' : Ideal.Quotient.mk (I.map Polynomial.C) (p.map (algebraMap ℂ R)) * x =
      Ideal.Quotient.mk (I.map Polynomial.C) (p.map (algebraMap ℂ R)) * y := by
    simpa [Algebra.smul_def] using hxy
  have he := congrArg e.symm hxy'
  simpa [e, Polynomial.map_map, Algebra.smul_def] using he

#print axioms IntersectionProductScaf_complexPolynomial_regular
#print axioms IntersectionProductScaf_complexPolynomial_regular_of_flat
#print axioms IntersectionProductScaf_complexPolynomial_regular_quotientCylinder

/-- Mapping a constant cylinder ideal is the constant cylinder on the mapped coefficient ideal. -/
theorem IntersectionProductScaf_map_cylinder
    {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (I : Ideal R) :
    (I.map Polynomial.C).map (Polynomial.mapRingHom f) =
      (I.map f).map Polynomial.C := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro r
  simp

/-- Nonzero complex parameter polynomials act regularly after mapping a coefficient ideal and
forming its polynomial cylinder. -/
theorem IntersectionProductScaf_complexPolynomial_regular_mappedCylinder
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ S]
    (f : R →+* S) (I : Ideal R) [Nontrivial (S ⧸ I.map f)]
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    IsSMulRegular
      (Polynomial S ⧸ (I.map Polynomial.C).map (Polynomial.mapRingHom f))
      (Ideal.Quotient.mk
        ((I.map Polynomial.C).map (Polynomial.mapRingHom f))
        (p.map (algebraMap ℂ S))) := by
  rw [IntersectionProductScaf_map_cylinder]
  exact IntersectionProductScaf_complexPolynomial_regular_quotientCylinder (I.map f) p hp

#print axioms IntersectionProductScaf_map_cylinder
#print axioms IntersectionProductScaf_complexPolynomial_regular_mappedCylinder

/-- Regular elements remain regular after quotienting a localization by the extended ideal. -/
theorem IntersectionProductScaf_regular_localizedQuotient
    {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]
    (M : Submonoid A) [IsLocalization M L] (I : Ideal A) (r : A)
    (hr : IsSMulRegular (A ⧸ I) (Ideal.Quotient.mk I r)) :
    IsSMulRegular (L ⧸ I.map (algebraMap A L))
      (Ideal.Quotient.mk (I.map (algebraMap A L)) (algebraMap A L r)) := by
  let q := Ideal.quotientMap (I.map (algebraMap A L)) (algebraMap A L) Ideal.le_comap_map
  letI : Algebra (A ⧸ I) (L ⧸ I.map (algebraMap A L)) := q.toAlgebra
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) M)
      (L ⧸ I.map (algebraMap A L)) :=
    IsLocalization.of_surjective M L (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (I.map (algebraMap A L))) Ideal.Quotient.mk_surjective rfl (by simp)
  letI := hloc
  letI : Module.Flat (A ⧸ I) (L ⧸ I.map (algebraMap A L)) :=
    IsLocalization.flat _ (Algebra.algebraMapSubmonoid (A ⧸ I) M)
  have hreg := hr.of_flat (S := L ⧸ I.map (algebraMap A L))
  simpa only [q, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk] using hreg

#print axioms IntersectionProductScaf_regular_localizedQuotient

/-- A ring equivalence carries regularity across corresponding quotient ideals. -/
theorem IntersectionProductScaf_regular_quotientEquiv
    {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) (J : Ideal B) (hJ : J = I.map e.toRingHom)
    (r : A) (hr : IsSMulRegular (A ⧸ I) (Ideal.Quotient.mk I r)) :
    IsSMulRegular (B ⧸ J) (Ideal.Quotient.mk J (e r)) := by
  have hJ' : J = I.map (e : A →+* B) := hJ
  let q := Ideal.quotientEquiv I J e hJ'
  intro x y hxy
  apply q.symm.injective
  apply hr
  change Ideal.Quotient.mk J (e r) * x =
    Ideal.Quotient.mk J (e r) * y at hxy
  change Ideal.Quotient.mk I r * q.symm x = Ideal.Quotient.mk I r * q.symm y
  have he := congrArg q.symm hxy
  rw [map_mul, map_mul] at he
  have hqr : q.symm (Ideal.Quotient.mk J (e r)) = Ideal.Quotient.mk I r := by
    change (Ideal.quotientEquiv I J e hJ').symm
      (Ideal.Quotient.mk J (e r)) = Ideal.Quotient.mk I r
    rw [Ideal.quotientEquiv_symm_mk, RingEquiv.symm_apply_apply]
  rwa [hqr] at he

#print axioms IntersectionProductScaf_regular_quotientEquiv

/-- Regularity descends from an ideal quotient to the quotient by its contraction. -/
theorem IntersectionProductScaf_regular_comap
    {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal B) (r : A)
    (hr : IsSMulRegular (B ⧸ I) (f r)) :
    IsSMulRegular (A ⧸ I.comap f) r := by
  let g := Ideal.quotientMap I f le_rfl
  have hg : Function.Injective g := Ideal.quotientMap_injective
  intro x y hxy
  apply hg
  apply hr
  change Ideal.Quotient.mk I (f r) * g x = Ideal.Quotient.mk I (f r) * g y
  have h := congrArg g hxy
  change g (Ideal.Quotient.mk (I.comap f) r * x) =
    g (Ideal.Quotient.mk (I.comap f) r * y) at h
  simpa only [map_mul, Ideal.quotientMap_mk, g] using h
#print axioms IntersectionProductScaf_regular_comap

/-- A regular equation on an affine inverse image remains regular after extending its ideal. -/
theorem IntersectionProductScaf_map_equation_regular
    {U V : Scheme} (f : U ⟶ V) [QuasiCompact f] (I : U.IdealSheafData)
    (W : V.affineOpens) (hW : IsAffineOpen (f ⁻¹ᵁ W)) (r : Γ(V, W))
    (hr : IsSMulRegular (Γ(U, f ⁻¹ᵁ W) ⧸ I.ideal ⟨_, hW⟩) (f.app W r)) :
    IsSMulRegular (Γ(V, W) ⧸ (I.map f).ideal W) r := by
  rw [Scheme.IdealSheafData.ideal_map I f W hW]
  exact IntersectionProductScaf_regular_comap (f.app W).hom (I.ideal ⟨_, hW⟩) r hr
#print axioms IntersectionProductScaf_map_equation_regular

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A regular affine quotient equation remains regular in the subscheme stalk. -/
theorem IntersectionProductScaf_affine_equation_stalk_regular
    {Y : Scheme} (I : Y.IdealSheafData) (U : Y.affineOpens) (r : Γ(Y, U))
    (hr : IsSMulRegular (Γ(Y, U) ⧸ I.ideal U) r)
    (x : I.subscheme) (hx : I.subschemeι x ∈ U.1) :
    IsSMulRegular (I.subscheme.presheaf.stalk x)
      (I.subschemeι.stalkMap x (Y.presheaf.germ U.1 (I.subschemeι x) hx r)) := by
  let J := I
  let g := (J.subschemeι.stalkMap x).hom
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨J.subschemeι x, hx⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨J.subschemeι x, hx⟩
  let P := (U.2.primeIdealOf ⟨J.subschemeι x, hx⟩).asIdeal
  have hlocal := IntersectionProductScaf_regular_localizedQuotient
    (L := Y.presheaf.stalk (J.subschemeι x)) P.primeCompl (J.ideal U) r
    hr
  have hker := a3l_ker_stalkMap_subschemeι J x U hx
  change RingHom.ker g = (J.ideal U).map (algebraMap Γ(Y, U)
    (Y.presheaf.stalk (J.subschemeι x))) at hker
  rw [← hker] at hlocal
  let e := RingHom.quotientKerEquivOfSurjective (J.subschemeι.stalkMap_surjective x)
  intro a b hab
  apply e.symm.injective
  apply hlocal
  change Ideal.Quotient.mk (RingHom.ker g)
      (Y.presheaf.germ U.1 (J.subschemeι x) hx r) * e.symm a =
    Ideal.Quotient.mk (RingHom.ker g)
      (Y.presheaf.germ U.1 (J.subschemeι x) hx r) * e.symm b
  have he := congrArg e.symm hab
  change e.symm (g (Y.presheaf.germ U.1 (J.subschemeι x) hx r) * a) =
    e.symm (g (Y.presheaf.germ U.1 (J.subschemeι x) hx r) * b) at he
  rw [map_mul, map_mul] at he
  have hg : e.symm (g (Y.presheaf.germ U.1 (J.subschemeι x) hx r)) =
      Ideal.Quotient.mk (RingHom.ker g) (Y.presheaf.germ U.1 (J.subschemeι x) hx r) := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  rwa [hg] at he
#print axioms IntersectionProductScaf_affine_equation_stalk_regular

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Regularity on an affine inverse image reaches the stalks of the extended subscheme. -/
theorem IntersectionProductScaf_extended_equation_stalk_regular
    {U V : Scheme} (f : U ⟶ V) [QuasiCompact f] (I : U.IdealSheafData)
    (W : V.affineOpens) (hW : IsAffineOpen (f ⁻¹ᵁ W)) (r : Γ(V, W))
    (hr : IsSMulRegular (Γ(U, f ⁻¹ᵁ W) ⧸ I.ideal ⟨_, hW⟩) (f.app W r))
    (x : (I.map f).subscheme) (hx : (I.map f).subschemeι x ∈ W.1) :
    IsSMulRegular ((I.map f).subscheme.presheaf.stalk x)
      ((I.map f).subschemeι.stalkMap x
        (V.presheaf.germ W.1 ((I.map f).subschemeι x) hx r)) := by
  exact IntersectionProductScaf_affine_equation_stalk_regular (I.map f) W r
    (IntersectionProductScaf_map_equation_regular f I W hW r hr) x hx
#print axioms IntersectionProductScaf_extended_equation_stalk_regular

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Pulling an ideal back to an embedded subscheme extends its affine ideal. -/
theorem IntersectionProductScaf_closed_comap_ideal
    {Y Z : Scheme} (i : Y ⟶ Z) [IsClosedImmersion i]
    (K : Z.IdealSheafData) (U : Z.affineOpens) :
    (K.comap i).ideal ⟨i ⁻¹ᵁ U, U.2.preimage i⟩ = (K.ideal U).map (i.app U).hom := by
  have he := congrArg (fun J : Z.IdealSheafData => J.ideal U)
    (a2g_ker_sup_eq_map_comap i K)
  rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Scheme.Hom.ker_apply,
    Scheme.IdealSheafData.ideal_map_of_isAffineHom] at he
  have hm := congrArg (Ideal.map (i.app U).hom) he
  rw [Ideal.map_sup, RingHom.map_ker, bot_sup_eq,
    Ideal.map_comap_of_surjective _ (i.app_surjective U U.2)] at hm
  exact hm.symm
#print axioms IntersectionProductScaf_closed_comap_ideal

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The local equation ideal on an embedded inverse image is the image of the ambient stalk ideal. -/
theorem IntersectionProductScaf_closed_comap_stalk_kernel
    {Y Z : Scheme} (i : Y ⟶ Z) [IsClosedImmersion i]
    (K : Z.IdealSheafData) (x : (K.comap i).subscheme)
    (U : Z.affineOpens) (hx : i ((K.comap i).subschemeι x) ∈ U.1) :
    RingHom.ker ((K.comap i).subschemeι.stalkMap x).hom =
      ((K.ideal U).map (Z.presheaf.germ U.1 _ hx).hom).map
        (i.stalkMap ((K.comap i).subschemeι x)).hom := by
  rw [a3l_ker_stalkMap_subschemeι (K.comap i) x ⟨i ⁻¹ᵁ U, U.2.preimage i⟩ hx,
    IntersectionProductScaf_closed_comap_ideal, Ideal.map_map, Ideal.map_map]
  congr 1
  ext r
  exact (Scheme.Hom.germ_stalkMap_apply i U.1 ((K.comap i).subschemeι x) hx r).symm
#print axioms IntersectionProductScaf_closed_comap_stalk_kernel





/-- A parameter quotient of an ideal quotient has the length of the sum-ideal quotient. -/
theorem IntersectionProductScaf_quotient_parameter_length
    {A : Type*} [CommRing A] (P : Ideal A) (r : A) :
    Module.length A (QuotSMulTop r (A ⧸ P)) =
      Module.length A (A ⧸ (P ⊔ Ideal.span {r})) := by
  exact (QuotSMulTop.equivTensorQuot r (A ⧸ P)).length_eq.trans
    (a3l_length_tensor_quot P (Ideal.span {r}))
#print axioms IntersectionProductScaf_quotient_parameter_length

/-- A regular parameter has no kernel contribution to the Herbrand difference. -/
theorem IntersectionProductScaf_herbrand_of_regular
    {R : Type*} [CommRing R] (r : R) (N : Type*) [AddCommGroup N] [Module R N]
    (hr : IsSMulRegular N r) :
    a3e_herbrand r N = ((Module.length R (QuotSMulTop r N)).toNat : ℤ) := by
  have hk : a3e_kerSMul r N = ⊥ :=
    (isSMulRegular_iff_ker_lsmul_eq_bot N r).mp hr
  have : Subsingleton (a3e_kerSMul r N) := Submodule.subsingleton_iff_eq_bot.mpr hk
  have hz : Module.length R (a3e_kerSMul r N) = 0 := Module.length_eq_zero
  rw [a3e_herbrand, hz]
  simp only [ENat.toNat_zero, Nat.cast_zero, sub_zero]

#print axioms IntersectionProductScaf_herbrand_of_regular

universe u

/-- An element outside a prime ideal acts regularly on the corresponding prime quotient. -/
theorem IntersectionProductScaf_primeQuotient_regular
    {A : Type u} [CommRing A] (P : Ideal A) [P.IsPrime] (r : A) (hr : r ∉ P) :
    IsSMulRegular (A ⧸ P) r := by
  intro x y hxy
  have hrp : Ideal.Quotient.mk P r ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hr
  change Ideal.Quotient.mk P r * x = Ideal.Quotient.mk P r * y at hxy
  exact mul_left_cancel₀ hrp hxy

/-- A regular element on an ideal quotient is excluded from every minimal prime over the
ideal. -/
theorem IntersectionProductScaf_regular_not_mem_minimal
    {A : Type u} [CommRing A] (I : Ideal A) (r : A)
    (hr : IsSMulRegular (A ⧸ I) r) (Q : Ideal A) (hQ : Q ∈ I.minimalPrimes) :
    r ∉ Q := by
  apply hr.notMem_of_mem_minimalPrimes
  rwa [I.annihilator_quotient]

/-- Multiplicative regularity in an ideal quotient may be read using scalars from the
original ring. -/
theorem IntersectionProductScaf_regular_quotient_restrictScalars
    {A : Type u} [CommRing A] (I : Ideal A) (r : A)
    (hr : IsSMulRegular (A ⧸ I) (Ideal.Quotient.mk I r)) :
    IsSMulRegular (A ⧸ I) r := by
  intro x y hxy
  apply hr
  simpa [Algebra.smul_def] using hxy

#print axioms IntersectionProductScaf_primeQuotient_regular
#print axioms IntersectionProductScaf_regular_not_mem_minimal
#print axioms IntersectionProductScaf_regular_quotient_restrictScalars

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On affine schemes, inverse images of ideal sheaves are extensions of the corresponding ideals. -/
theorem IntersectionProductScaf_affine_comap_ideal
    {Y Z : Scheme} [IsAffine Y] [IsAffine Z] (f : Y ⟶ Z)
    (K : Z.IdealSheafData) :
    Scheme.IdealSheafData.equivOfIsAffine (K.comap f) =
      (Scheme.IdealSheafData.equivOfIsAffine K).map f.appTop.hom := by
  let eY := Scheme.IdealSheafData.equivOfIsAffine (X := Y)
  let eZ := Scheme.IdealSheafData.equivOfIsAffine (X := Z)
  have hm (J : Y.IdealSheafData) : eZ (J.map f) = (eY J).comap f.appTop.hom := by
    dsimp [eZ, eY]
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    rfl
  apply le_antisymm
  · change eY (K.comap f) ≤ _
    rw [← eY.apply_symm_apply ((eZ K).map f.appTop.hom)]
    apply eY.map_le_map_iff'.mpr
    apply Scheme.IdealSheafData.le_map_iff_comap_le.mp
    apply eZ.map_le_map_iff'.mp
    change eZ K ≤ eZ ((eY.symm ((eZ K).map f.appTop.hom)).map f)
    rw [hm, eY.apply_symm_apply]
    exact Ideal.le_comap_map
  · rw [Ideal.map_le_iff_le_comap, ← hm]
    apply eZ.map_le_map_iff'.mpr
    exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl
#print axioms IntersectionProductScaf_affine_comap_ideal

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Restricting an ideal to an affine open agrees with its affine ideal under the top-sections isomorphism. -/
theorem IntersectionProductScaf_restrict_ideal_top
    {Y : Scheme} (I : Y.IdealSheafData) (U : Y.affineOpens) :
    ((I.comap U.1.ι).ideal ⟨⊤, @isAffineOpen_top U.1.toScheme U.2⟩).map U.1.topIso.hom.hom = I.ideal U := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  change (I.ideal ⟨U.1.ι ''ᵁ ⊤, _⟩).map
    (Y.presheaf.map (eqToHom U.1.ι_image_top.symm).op).hom = I.ideal U
  exact I.map_ideal (le_of_eq (Subtype.ext U.1.ι_image_top.symm))
#print axioms IntersectionProductScaf_restrict_ideal_top

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Pulling an ideal back between affine charts extends it along the restriction ring map. -/
theorem IntersectionProductScaf_comap_ideal_affine_charts
    {Y Z : Scheme} (f : Y ⟶ Z) (K : Z.IdealSheafData)
    (U : Z.affineOpens) (V : Y.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1) :
    (K.comap f).ideal V = (K.ideal U).map (f.appLE U.1 V.1 h).hom := by
  let : IsAffine U.1.toScheme := U.2
  let : IsAffine V.1.toScheme := V.2
  let g := f.resLE U.1 V.1 h
  have hg : g ≫ U.1.ι = V.1.ι ≫ f := by simp [g]
  have hc : (K.comap f).comap V.1.ι = (K.comap U.1.ι).comap g := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hg]
  have he := IntersectionProductScaf_affine_comap_ideal g (K.comap U.1.ι)
  change ((K.comap U.1.ι).comap g).ideal ⟨⊤, isAffineOpen_top _⟩ =
    ((K.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩).map g.appTop.hom at he
  rw [← hc] at he
  have hm := congrArg (Ideal.map V.1.topIso.hom.hom) he
  rw [IntersectionProductScaf_restrict_ideal_top, Ideal.map_map] at hm
  have ha : g.appTop ≫ V.1.topIso.hom = U.1.topIso.hom ≫ f.appLE U.1 V.1 h := by
    simp [g, Scheme.Hom.resLE_app_top]
  have ha' := congrArg CommRingCat.Hom.hom ha
  simp only [CommRingCat.hom_comp] at ha'
  rw [ha', ← Ideal.map_map, IntersectionProductScaf_restrict_ideal_top] at hm
  exact hm
#print axioms IntersectionProductScaf_comap_ideal_affine_charts

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The stalk kernel of an inverse-image subscheme is the extended ambient localized ideal. -/
theorem IntersectionProductScaf_comap_stalk_kernel
    {Y Z : Scheme} (f : Y ⟶ Z) (K : Z.IdealSheafData)
    (x : (K.comap f).subscheme) (U : Z.affineOpens)
    (hx : f ((K.comap f).subschemeι x) ∈ U.1) :
    RingHom.ker ((K.comap f).subschemeι.stalkMap x).hom =
      ((K.ideal U).map (Z.presheaf.germ U.1 _ hx).hom).map
        (f.stalkMap ((K.comap f).subschemeι x)).hom := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    hx (f ⁻¹ᵁ U.1).2
  rw [a3l_ker_stalkMap_subschemeι (K.comap f) x ⟨V, hV⟩ hxV,
    IntersectionProductScaf_comap_ideal_affine_charts f K U ⟨V, hV⟩ hVU,
    Ideal.map_map, Ideal.map_map]
  have hg : f.appLE U.1 V hVU ≫ Y.presheaf.germ V ((K.comap f).subschemeι x) hxV =
      Z.presheaf.germ U.1 _ hx ≫ f.stalkMap ((K.comap f).subschemeι x) := by
    rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact (f.germ_stalkMap U.1 _ hx).symm
  exact congrArg (Ideal.map · (K.ideal U)) (congrArg CommRingCat.Hom.hom hg)
#print axioms IntersectionProductScaf_comap_stalk_kernel

/-- Flat local base change multiplies quotient length by the length of the residue fibre. -/
theorem IntersectionProductScaf_flat_local_quotient_length
    {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B] (I : Ideal A) :
    Module.length B (B ⧸ I.map (algebraMap A B)) =
      Module.length A (A ⧸ I) *
        Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) := by
  rw [(Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv.length_eq]
  exact IsLocalRing.length_baseChange A B (A ⧸ I)
#print axioms IntersectionProductScaf_flat_local_quotient_length

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The stalk length of a flat inverse image retains the input multiplicity and the residue-fibre multiplicity. -/
theorem IntersectionProductScaf_flat_comap_stalk_length
    {Y Z : Scheme} (f : Y ⟶ Z) [Flat f] (K : Z.IdealSheafData)
    (x : (K.comap f).subscheme) (U : Z.affineOpens)
    (hx : f ((K.comap f).subschemeι x) ∈ U.1) :
    let y := (K.comap f).subschemeι x
    let A := Z.presheaf.stalk (f y)
    let B := Y.presheaf.stalk y
    let I := (K.ideal U).map (Z.presheaf.germ U.1 (f y) hx).hom
    Module.length ((K.comap f).subscheme.presheaf.stalk x)
        ((K.comap f).subscheme.presheaf.stalk x) =
      Module.length A (A ⧸ I) *
        Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map (f.stalkMap y).hom) := by
  dsimp only
  let y := (K.comap f).subschemeι x
  let := (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (Z.presheaf.stalk (f y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (Z.presheaf.stalk (f y)) (Y.presheaf.stalk y) := Flat.stalkMap f y
  rw [← a3l_length_quot_ker ((K.comap f).subschemeι.stalkMap x).hom
    ((K.comap f).subschemeι.stalkMap_surjective x) _ rfl,
    IntersectionProductScaf_comap_stalk_kernel f K x U hx]
  exact IntersectionProductScaf_flat_local_quotient_length _
#print axioms IntersectionProductScaf_flat_comap_stalk_length

section RegularModuleFreeness
universe v
open IsLocalRing RingTheory.Sequence

/-- A finite module is free when generators of the maximal ideal form a regular sequence on it. -/
theorem IntersectionProductScaf_free_of_regular_maximal_generators : ∀ (n : ℕ)
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R), rs.length = n → Ideal.ofList rs = maximalIdeal R →
      IsWeaklyRegular M rs → Module.Free R M := by
  intro n
  induction n with
  | zero =>
    intro R _ _ _ M _ _ _ rs hlen hspan hreg
    have he : rs = [] := List.length_eq_zero_iff.mp hlen
    rw [he, Ideal.ofList_nil] at hspan
    letI := (isField_iff_maximalIdeal_eq.mpr hspan.symm).toField
    infer_instance
  | succ n ih =>
    intro R _ _ _ M _ _ _ rs hlen hspan hreg
    cases rs with
    | nil => simp at hlen
    | cons x xs =>
      have hx : x ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
      have hproper : Ideal.span {x} ≠ ⊤ := by
        exact ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      letI : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hproper
      have : IsLocalRing (R ⧸ Ideal.span {x}) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
      have hregs := (isWeaklyRegular_cons_iff' M x xs).mp hreg
      have hspan' : Ideal.ofList (xs.map (Ideal.Quotient.mk (Ideal.span {x}))) =
          maximalIdeal (R ⧸ Ideal.span {x}) := by
        rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
          Ideal.Quotient.mk_surjective, ← hspan, Ideal.ofList_cons, Ideal.map_sup,
          Ideal.map_quotient_self, bot_sup_eq, Ideal.map_ofList]
      have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
        Module.Finite.of_restrictScalars_finite R _ _
      have hfree := ih (R ⧸ Ideal.span {x}) (QuotSMulTop x M)
        (xs.map (Ideal.Quotient.mk (Ideal.span {x}))) (by simpa using Nat.succ.inj hlen)
        hspan' hregs.2
      apply (Module.free_quotSMulTop_iff_free R M ?_ hregs.1).mp hfree
      rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]
#print axioms IntersectionProductScaf_free_of_regular_maximal_generators
/-- Regular maximal-ideal generators at every localized module imply flatness. -/
theorem IntersectionProductScaf_flat_of_regular_localized_generators
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hreg : ∀ (P : Ideal R) [P.IsMaximal],
      ∃ rs : List (Localization.AtPrime P),
        Ideal.ofList rs = maximalIdeal (Localization.AtPrime P) ∧
        IsWeaklyRegular (LocalizedModule P.primeCompl M) rs) :
    Module.Flat R M := by
  apply Module.flat_of_localized_maximal
  intro P hP
  obtain ⟨rs, hs, hr⟩ := hreg P
  have : Module.Finite (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
    Module.Finite.of_isLocalizedModule P.primeCompl
      (LocalizedModule.mkLinearMap P.primeCompl M)
  have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
    IntersectionProductScaf_free_of_regular_maximal_generators rs.length
      (Localization.AtPrime P) (LocalizedModule P.primeCompl M) rs rfl hs hr
  have : Module.Flat (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := inferInstance
  have : Module.Flat R (Localization.AtPrime P) := IsLocalization.flat _ P.primeCompl
  exact Module.Flat.trans R (Localization.AtPrime P) _
#print axioms IntersectionProductScaf_flat_of_regular_localized_generators

open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Regular parameter sequences in localized affine coordinate modules imply flatness of a finite affine morphism. -/
theorem IntersectionProductScaf_finite_affine_flat_of_regular_parameters
    {Y Z : Scheme} [IsAffine Y] [IsAffine Z] [IsLocallyNoetherian Z]
    (f : Y ⟶ Z) [AlgebraicGeometry.IsFinite f]
    (hreg : letI := f.appTop.hom.toAlgebra
      ∀ (P : Ideal Γ(Z, ⊤)) [P.IsMaximal],
        ∃ rs : List (Localization.AtPrime P),
          Ideal.ofList rs = maximalIdeal (Localization.AtPrime P) ∧
          IsWeaklyRegular (LocalizedModule P.primeCompl Γ(Y, ⊤)) rs) :
    Flat f := by
  letI := f.appTop.hom.toAlgebra
  have : Module.Finite Γ(Z, ⊤) Γ(Y, ⊤) := f.finite_appTop
  have : IsNoetherianRing Γ(Z, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top Z⟩
  have : Module.Flat Γ(Z, ⊤) Γ(Y, ⊤) :=
    IntersectionProductScaf_flat_of_regular_localized_generators Γ(Z, ⊤) Γ(Y, ⊤) hreg
  exact (HasRingHomProperty.iff_of_isAffine (P := @Flat) (f := f)).mpr this
#print axioms IntersectionProductScaf_finite_affine_flat_of_regular_parameters

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A finite morphism is flat when regular parameter sequences exist on every localized affine inverse image. -/
theorem IntersectionProductScaf_finite_flat_of_regular_parameters
    {Y Z : Scheme} [IsLocallyNoetherian Z] (f : Y ⟶ Z) [AlgebraicGeometry.IsFinite f]
    (hreg : ∀ U : Z.affineOpens,
      let g := f ∣_ U.1
      letI := g.appTop.hom.toAlgebra
      ∀ (P : Ideal Γ(U.1.toScheme, ⊤)) [P.IsMaximal],
        ∃ rs : List (Localization.AtPrime P),
          Ideal.ofList rs = maximalIdeal (Localization.AtPrime P) ∧
          IsWeaklyRegular (LocalizedModule P.primeCompl Γ((f ⁻¹ᵁ U.1).toScheme, ⊤)) rs) :
    Flat f := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat) _ (iSup_affineOpens_eq_top Z)]
  intro U
  letI : IsAffine U.1.toScheme := U.2
  letI : IsAffine (f ⁻¹ᵁ U.1).toScheme := U.2.preimage f
  exact IntersectionProductScaf_finite_affine_flat_of_regular_parameters (f ∣_ U.1) (hreg U)
#print axioms IntersectionProductScaf_finite_flat_of_regular_parameters

open CategoryTheory.Limits in
open scoped MonoidalCategory in
/-- Vanishing of first Tor with the residue field makes a finite module over a Noetherian local ring free. -/
theorem IntersectionProductScaf_free_of_residue_tor_vanish
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hTor : IsZero (((Tor (ModuleCat.{u} R) 1).obj M).obj
      (ModuleCat.of R (ResidueField R)))) : Module.Free R M := by
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
  let S := f.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
  have : Module.Projective R (Fin m → R) := Module.Projective.of_free
  have : Projective S.X₂ := (IsProjective.iff_projective (R := R) S.X₂).mp this
  have : Module.Finite R (LinearMap.ker f) := Module.Finite.of_injective
    (LinearMap.ker f).subtype Subtype.val_injective
  let k := ModuleCat.of R (ResidueField R)
  let Q := ProjectiveResolution.of k
  have hz : IsZero ((a3c_tensC M Q.complex).homology 1) :=
    hTor.of_iso (a3c_torIso M k Q 1).symm
  have hker : IsZero (kernel (S.f ▷ k)) := hz.of_iso (a3c_H1IsoA Q S hS).symm
  have hm : Mono (S.f ▷ k) := Preadditive.mono_of_isZero_kernel _ hker
  have hi : Function.Injective ((LinearMap.ker f).subtype.rTensor (ResidueField R)) :=
    (ModuleCat.mono_iff_injective _).mp hm
  exact Module.free_of_lTensor_residueField_injective (LinearMap.ker f).subtype f hf
    f.exact_subtype_ker_map ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mpr hi)
#print axioms IntersectionProductScaf_free_of_residue_tor_vanish

open CategoryTheory.Limits in
/-- A full-length regular sequence makes a finite module over a regular local ring free. -/
theorem IntersectionProductScaf_free_of_full_regular_sequence
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (rs : List R) (hreg : RingTheory.Sequence.IsWeaklyRegular M rs)
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R)
    (hlen : (rs.length : WithBot ℕ∞) = ringKrullDim R) : Module.Free R M := by
  obtain ⟨xs, hxslen, hxs, -, hxsreg⟩ := a3c_exists_regular_sop R
  have hlength : xs.length = rs.length := by exact_mod_cast hxslen.trans hlen.symm
  have : IsArtinian R (ResidueField R) :=
    isArtinian_of_surjective_algebraMap (R := ResidueField R) Ideal.Quotient.mk_surjective
  apply IntersectionProductScaf_free_of_residue_tor_vanish R M
  obtain ⟨e⟩ := a3c_tor_symm (ModuleCat.of R (ResidueField R)) 1 M
  apply IsZero.of_iso _ e
  exact a3c_isZero_tor_of_finiteLength_left xs hxsreg hxs
    (ModuleCat.of R (ResidueField R)) (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
    rs M hreg hmem 1 (by omega)
#print axioms IntersectionProductScaf_free_of_full_regular_sequence

open CategoryTheory.Limits in
/-- A nilpotent endomorphism on tensor homology forces vanishing when the next quotient homology vanishes. -/
theorem IntersectionProductScaf_tor_vanish_of_nilpotent_endomorphism
    {R : Type u} [CommRing R] (M N C : ModuleCat.{u} R)
    (f : M ⟶ M) (g : M ⟶ C) (hfg : f ≫ g = 0)
    (hex : (ShortComplex.mk f g hfg).ShortExact)
    (Q : ProjectiveResolution N) (n K : ℕ)
    (hnext : IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj C).obj N))
    (hnil : ∀ t : (a3c_tensC M Q.complex).homology n,
      ((HomologicalComplex.homologyMap (a3c_tensMap f Q.complex) n).hom^[K]) t = 0) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj M).obj N) := by
  have hm := a3c_mono_of_isZero Q (ShortComplex.mk f g hfg) hex n
    (hnext.of_iso (a3c_torIso C N Q (n + 1)).symm)
  have hinj : Function.Injective
      (HomologicalComplex.homologyMap (a3c_tensMap f Q.complex) n).hom :=
    (ModuleCat.mono_iff_injective _).mp hm
  apply IsZero.of_iso _ (a3c_torIso M N Q n)
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun a b => (hinj.iterate K) ((hnil a).trans (hnil b).symm)⟩
#print axioms IntersectionProductScaf_tor_vanish_of_nilpotent_endomorphism

/-- Tensor homology as a functor of the coefficient module. -/
def IntersectionProductScaf_tensorHomologyFunctor
    {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := (a3c_tensC M C).homology n
  map f := HomologicalComplex.homologyMap (a3c_tensMap f C) n
  map_id M := by
    have h : a3c_tensMap (𝟙 M) C = 𝟙 _ := by ext i; simp
    rw [h, HomologicalComplex.homologyMap_id]
  map_comp f g := by
    have h : a3c_tensMap (f ≫ g) C = a3c_tensMap f C ≫ a3c_tensMap g C := by
      ext i
      simp [← MonoidalCategory.comp_whiskerRight]
    rw [h, HomologicalComplex.homologyMap_comp]
#print axioms IntersectionProductScaf_tensorHomologyFunctor


/-- Tensor homology preserves addition of coefficient maps. -/
theorem IntersectionProductScaf_tensorHomologyFunctor_additive
    {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (IntersectionProductScaf_tensorHomologyFunctor C n).Additive where
  map_add {M N f g} := by
    change HomologicalComplex.homologyMap (a3c_tensMap (f + g) C) n = _
    have h : a3c_tensMap (f + g) C = a3c_tensMap f C + a3c_tensMap g C := by
      ext i
      simp
    rw [h, HomologicalComplex.homologyMap_add]
    rfl
#print axioms IntersectionProductScaf_tensorHomologyFunctor_additive

/-- Coefficient endomorphisms act as a ring on tensor homology. -/
def IntersectionProductScaf_tensorHomologyEnd
    {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    (M : ModuleCat.{u} R) :
    Module.End R M →+* Module.End R ((a3c_tensC M C).homology n) := by
  let F := IntersectionProductScaf_tensorHomologyFunctor C n
  have : F.Additive := IntersectionProductScaf_tensorHomologyFunctor_additive C n
  let q : End M →+* End (F.obj M) :=
    { F.mapEnd M with
      map_zero' := by apply End.ext; exact F.map_zero _ _
      map_add' := by intro a b; apply End.ext; exact F.map_add }
  exact (ModuleCat.endRingEquiv (F.obj M)).toRingHom.comp
    (q.comp (ModuleCat.endRingEquiv M).symm.toRingHom)
#print axioms IntersectionProductScaf_tensorHomologyEnd

/-- The endomorphism action of a base scalar is its usual action on tensor homology. -/
theorem IntersectionProductScaf_tensorHomologyEnd_scalar
    {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    (M : ModuleCat.{u} R) (r : R) :
    IntersectionProductScaf_tensorHomologyEnd C n M (r • LinearMap.id) = r • LinearMap.id := by
  exact congrArg ModuleCat.Hom.hom (a3c_homologyMap_tensMap_smul M r C n)
#print axioms IntersectionProductScaf_tensorHomologyEnd_scalar

/-- The extended annihilator of the second factor kills the coefficient action on tensor homology. -/
theorem IntersectionProductScaf_tensorHomologyEnd_annihilator
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (M N : ModuleCat.{u} R) [Module B M] [IsScalarTower R B M]
    (Q : ProjectiveResolution N) (n : ℕ) :
    (Module.annihilator R N).map (algebraMap R B) ≤
      RingHom.ker ((IntersectionProductScaf_tensorHomologyEnd Q.complex n M).comp
        (Algebra.lsmul R R M (A := B)).toRingHom) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  change IntersectionProductScaf_tensorHomologyEnd Q.complex n M
    (Algebra.lsmul R R M (algebraMap R B r)) = 0
  have hs : Algebra.lsmul R R M (algebraMap R B r) = r • LinearMap.id := by
    ext m
    simp
  rw [hs, IntersectionProductScaf_tensorHomologyEnd_scalar]
  ext t
  obtain ⟨t, rfl⟩ := (a3c_torIso M N Q n).toLinearEquiv.surjective t
  change r • (a3c_torIso M N Q n).toLinearEquiv t = 0
  rw [← map_smul, a3c_smul_tor_eq_zero_of_mem_annihilator_right M N r hr n t, map_zero]
#print axioms IntersectionProductScaf_tensorHomologyEnd_annihilator

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A regular coefficient from a larger algebra descends Tor vanishing when a power lies in the extended annihilator. -/
theorem IntersectionProductScaf_tor_vanish_of_regular_coefficient
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (M : ModuleCat.{u} B) (N : ModuleCat.{u} R) (b : B)
    (hb : IsSMulRegular M b) (n : ℕ)
    (hpow : ∃ K : ℕ, b ^ K ∈ (Module.annihilator R N).map (algebraMap R B))
    (hnext : IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj
      ((ModuleCat.restrictScalars (algebraMap R B)).obj
        (ModuleCat.of B (QuotSMulTop b M)))).obj N)) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj
      ((ModuleCat.restrictScalars (algebraMap R B)).obj M)).obj N) := by
  let F := ModuleCat.restrictScalars (algebraMap R B)
  let MR := F.obj M
  have : IsScalarTower R B MR := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let S := (M.smulShortComplex b).map F
  have hSB := hb.smulShortComplex_shortExact
  have : Mono (M.smulShortComplex b).f := hSB.mono_f
  have : Epi (M.smulShortComplex b).g := hSB.epi_g
  have hS : S.ShortExact := hSB.map F
  let Q := ProjectiveResolution.of N
  let a : B →+* Module.End R ((a3c_tensC MR Q.complex).homology n) :=
    (IntersectionProductScaf_tensorHomologyEnd Q.complex n MR).comp
      (Algebra.lsmul R R MR (A := B)).toRingHom
  obtain ⟨K, hK⟩ := hpow
  have ha : a b ^ K = 0 := by
    rw [← map_pow]
    exact IntersectionProductScaf_tensorHomologyEnd_annihilator MR N Q n hK
  apply IntersectionProductScaf_tor_vanish_of_nilpotent_endomorphism
    MR N S.X₃ S.f S.g S.zero hS Q n K hnext
  intro t
  change (a b)^[K] t = 0
  rw [← pow_apply_eq_iterate, ha, LinearMap.zero_apply]
#print axioms IntersectionProductScaf_tor_vanish_of_regular_coefficient

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A regular sequence in an algebra lowers the residue-field Tor bound by its length. -/
theorem IntersectionProductScaf_tor_vanish_of_algebra_regular_sequence
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [IsLocalRing R]
    (xs : List R) (hxs : IsWeaklyRegular R xs) (hspan : Ideal.ofList xs = maximalIdeal R)
    (ss : List B) (M : ModuleCat.{u} B) (hreg : IsWeaklyRegular M ss)
    (hpow : ∀ b ∈ ss, ∃ K : ℕ, b ^ K ∈
      (Module.annihilator R (ResidueField R)).map (algebraMap R B))
    (n : ℕ) (hn : xs.length < n + ss.length) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj
      ((ModuleCat.restrictScalars (algebraMap R B)).obj M)).obj
        (ModuleCat.of R (ResidueField R))) := by
  induction ss generalizing M n with
  | nil =>
      obtain ⟨e⟩ := a3c_tor_symm (ModuleCat.of R (ResidueField R)) n
        ((ModuleCat.restrictScalars (algebraMap R B)).obj M)
      apply IsZero.of_iso _ e
      exact a3c_isZero_tor_residue xs hxs hspan _ n (by simpa using hn)
  | cons b ss ih =>
      obtain ⟨hb, hs⟩ := (isWeaklyRegular_cons_iff M b ss).mp hreg
      apply IntersectionProductScaf_tor_vanish_of_regular_coefficient M (ModuleCat.of R (ResidueField R)) b hb n
        (hpow b (by simp))
      exact ih (ModuleCat.of B (QuotSMulTop b M)) hs
        (fun c hc => hpow c (by simp [hc])) (n + 1) (by simp only [List.length_cons] at hn; omega)
#print axioms IntersectionProductScaf_tor_vanish_of_algebra_regular_sequence

/-- In an integral local algebra, the extended maximal ideal has the target maximal ideal as its radical. -/
theorem IntersectionProductScaf_integral_local_maximal_radical
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [IsLocalRing R] [IsLocalRing B] [IsLocalHom (algebraMap R B)]
    [Algebra.IsIntegral R B] :
    ((maximalIdeal R).map (algebraMap R B)).radical = maximalIdeal B := by
  apply le_antisymm
  · exact (Ideal.IsPrime.radical_le_iff (inferInstance : (maximalIdeal B).IsPrime)).mpr (map_maximalIdeal_le (algebraMap R B))
  · rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro P ⟨hP, hprime⟩
    have : P.IsPrime := hprime
    have heq : P.under R = maximalIdeal R :=
      (Ideal.IsMaximal.eq_of_le (maximalIdeal.isMaximal R)
        (Ideal.IsPrime.ne_top (inferInstance : (P.under R).IsPrime))
        (Ideal.map_le_iff_le_comap.mp hP)).symm
    have hmax : (P.under R).IsMaximal := heq.symm ▸ maximalIdeal.isMaximal R
    exact (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_under P hmax)).ge
#print axioms IntersectionProductScaf_integral_local_maximal_radical

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A finite local algebra between regular local rings is free when the target dimension is at least the source dimension. -/
theorem IntersectionProductScaf_finite_local_regular_free
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsRegularLocalRing R] [IsRegularLocalRing B]
    [IsLocalHom (algebraMap R B)] [Module.Finite R B]
    (hdim : ringKrullDim R ≤ ringKrullDim B) : Module.Free R B := by
  obtain ⟨xs, hxlen, hxspan, -, hxreg⟩ := a3c_exists_regular_sop R
  obtain ⟨ss, hslen, hsspan, -, hsreg⟩ := a3c_exists_regular_sop B
  have hlen : xs.length ≤ ss.length := by
    have h := hxlen.trans_le (hdim.trans_eq hslen.symm)
    exact_mod_cast h
  let M := (ModuleCat.restrictScalars (algebraMap R B)).obj (ModuleCat.of B B)
  let e : M ≃ₗ[R] B :=
    { __ := AddEquiv.refl B
      map_smul' := fun r b => (Algebra.smul_def (R := R) (A := B) r b).symm }
  have : Module.Finite R M := Module.Finite.equiv e.symm
  apply Module.Free.of_equiv' (N := B) (P := M) ?_ e
  apply IntersectionProductScaf_free_of_residue_tor_vanish R M
  apply IntersectionProductScaf_tor_vanish_of_algebra_regular_sequence xs hxreg hxspan
    ss (ModuleCat.of B B) hsreg
  · intro b hb
    have hm : b ∈ maximalIdeal B := hsspan ▸ Ideal.subset_span (by simpa using hb)
    rw [← IntersectionProductScaf_integral_local_maximal_radical (R := R)] at hm
    simpa only [ResidueField, Ideal.annihilator_quotient, Ideal.mem_radical_iff] using hm
  · omega
#print axioms IntersectionProductScaf_finite_local_regular_free

/-- A parameter in a local algebra has a power in the extended base maximal ideal when the fibre has dimension zero. -/
theorem IntersectionProductScaf_local_fibre_parameter_power
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [IsLocalRing R] [IsLocalRing B] [IsLocalHom (algebraMap R B)]
    [Ring.KrullDimLE 0 (B ⧸ (maximalIdeal R).map (algebraMap R B))]
    (b : B) (hb : b ∈ maximalIdeal B) :
    ∃ K : ℕ, b ^ K ∈ (maximalIdeal R).map (algebraMap R B) := by
  let I := (maximalIdeal R).map (algebraMap R B)
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (map_maximalIdeal_lt_top (algebraMap R B)).ne
  have : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have hnil : IsNilpotent (Ideal.Quotient.mk I b) :=
    Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr
      (by
        rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ hb)
  obtain ⟨K, hK⟩ := hnil
  exact ⟨K, Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_pow] using hK)⟩
#print axioms IntersectionProductScaf_local_fibre_parameter_power

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Regular local algebras with zero-dimensional fibre have vanishing positive residue-field Tor when their dimension is large enough. -/
theorem IntersectionProductScaf_regular_local_algebra_tor_vanish
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsRegularLocalRing R] [IsRegularLocalRing B]
    [IsLocalHom (algebraMap R B)]
    [Ring.KrullDimLE 0 (B ⧸ (maximalIdeal R).map (algebraMap R B))]
    (hdim : ringKrullDim R ≤ ringKrullDim B) (n : ℕ) (hn : 0 < n) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj
      ((ModuleCat.restrictScalars (algebraMap R B)).obj (ModuleCat.of B B))).obj
        (ModuleCat.of R (ResidueField R))) := by
  obtain ⟨xs, hxlen, hxspan, -, hxreg⟩ := a3c_exists_regular_sop R
  obtain ⟨ss, hslen, hsspan, -, hsreg⟩ := a3c_exists_regular_sop B
  have hlen : xs.length ≤ ss.length := by
    have h := hxlen.trans_le (hdim.trans_eq hslen.symm)
    exact_mod_cast h
  apply IntersectionProductScaf_tor_vanish_of_algebra_regular_sequence xs hxreg hxspan
    ss (ModuleCat.of B B) hsreg
  · intro b hb
    have hm : b ∈ maximalIdeal B := hsspan ▸ Ideal.subset_span (by simpa using hb)
    simpa only [ResidueField, Ideal.annihilator_quotient] using
      (IntersectionProductScaf_local_fibre_parameter_power (R := R) b hm)
  · omega
#print axioms IntersectionProductScaf_regular_local_algebra_tor_vanish

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Tensor homology with algebra coefficients vanishes exactly when the scalar-extended complex has zero homology. -/
theorem IntersectionProductScaf_tensor_algebra_homology_zero_iff
    {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    IsZero ((a3c_tensC ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) C).homology n) ↔
      IsZero ((((ModuleCat.extendScalars f).mapHomologicalComplex _).obj C).homology n) := by
  let D := ((ModuleCat.extendScalars f).mapHomologicalComplex _).obj C
  let F := ModuleCat.restrictScalars f
  let e : (a3c_tensC (F.obj (ModuleCat.of B B)) C).homology n ≅ F.obj (D.homology n) :=
    (D.sc n).mapHomologyIso F
  constructor
  · intro h
    have h' := h.of_iso e.symm
    have hs := ModuleCat.isZero_iff_subsingleton.mp h'
    exact ModuleCat.isZero_iff_subsingleton.mpr hs
  · intro h
    apply IsZero.of_iso _ e
    have hs := ModuleCat.isZero_iff_subsingleton.mp h
    exact ModuleCat.isZero_iff_subsingleton.mpr hs
#print axioms IntersectionProductScaf_tensor_algebra_homology_zero_iff

open CategoryTheory.Limits in
open scoped TensorProduct in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Vanishing after extension to every maximal localization detects a zero module. -/
theorem IntersectionProductScaf_isZero_of_local_extendScalars
    {B : Type u} [CommRing B] (M : ModuleCat.{u} B)
    (h : ∀ (P : Ideal B) [P.IsMaximal],
      IsZero ((ModuleCat.extendScalars (algebraMap B (Localization.AtPrime P))).obj M)) :
    IsZero M := by
  have hz (P : Ideal B) [P.IsMaximal] :
      Subsingleton (Localization.AtPrime P ⊗[B] M) := by
    let L := Localization.AtPrime P
    let N := (ModuleCat.restrictScalars (algebraMap B L)).obj (ModuleCat.of L L)
    let e : N ≃ₗ[B] L :=
      { __ := AddEquiv.refl L
        map_smul' := fun r b => (Algebra.smul_def (R := B) (A := L) r b).symm }
    let eT := TensorProduct.congr e (LinearEquiv.refl B M)
    have : Subsingleton (N ⊗[B] M) := ModuleCat.isZero_iff_subsingleton.mp (h P)
    exact eT.surjective.subsingleton
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun a b => ?_⟩
  apply Module.eq_of_localization_maximal
    (fun (P : Ideal B) (_ : P.IsMaximal) => Localization.AtPrime P ⊗[B] M)
    (fun P _ => TensorProduct.mk B (Localization.AtPrime P) M 1) a b
  intro P hP
  have := hz P
  exact Subsingleton.elim _ _
#print axioms IntersectionProductScaf_isZero_of_local_extendScalars

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Flat extension of coefficient algebras commutes with homology of scalar-extended complexes. -/
theorem IntersectionProductScaf_extended_homology_flat_comp_zero_iff
    {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    (f : R →+* B) (g : B →+* A) (hg : g.Flat)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    IsZero ((((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex _).obj C).homology n) ↔
      IsZero ((ModuleCat.extendScalars g).obj
        ((((ModuleCat.extendScalars f).mapHomologicalComplex _).obj C).homology n)) := by
  have := a3q_extendScalars_preservesHomology g hg
  let D := ((ModuleCat.extendScalars f).mapHomologicalComplex _).obj C
  let e := HomologicalComplex.homologyMapIso
    ((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp f g) _).app C) n ≪≫
    (D.sc n).mapHomologyIso (ModuleCat.extendScalars g)
  exact ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩
#print axioms IntersectionProductScaf_extended_homology_flat_comp_zero_iff

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Residue-field Tor vanishing at all source maximal localizations makes a finite algebra over a local base free. -/
theorem IntersectionProductScaf_finite_algebra_free_of_local_tor
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R B]
    (h : ∀ (P : Ideal B) [P.IsMaximal],
      IsZero (((Tor (ModuleCat.{u} R) 1).obj
        ((ModuleCat.restrictScalars ((algebraMap B (Localization.AtPrime P)).comp
          (algebraMap R B))).obj (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)))).obj
            (ModuleCat.of R (ResidueField R)))) : Module.Free R B := by
  let M := (ModuleCat.restrictScalars (algebraMap R B)).obj (ModuleCat.of B B)
  let e : M ≃ₗ[R] B :=
    { __ := AddEquiv.refl B
      map_smul' := fun r b => (Algebra.smul_def (R := R) (A := B) r b).symm }
  have : Module.Finite R M := Module.Finite.equiv e.symm
  apply Module.Free.of_equiv' (N := B) (P := M) ?_ e
  apply IntersectionProductScaf_free_of_residue_tor_vanish R M
  let N := ModuleCat.of R (ResidueField R)
  let Q := ProjectiveResolution.of N
  apply IsZero.of_iso _ (a3c_torIso M N Q 1)
  apply (IntersectionProductScaf_tensor_algebra_homology_zero_iff
    (algebraMap R B) Q.complex 1).mpr
  apply IntersectionProductScaf_isZero_of_local_extendScalars
  intro P hP
  apply (IntersectionProductScaf_extended_homology_flat_comp_zero_iff
    (algebraMap R B) (algebraMap B (Localization.AtPrime P))
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ P.primeCompl)) Q.complex 1).mp
  apply (IntersectionProductScaf_tensor_algebra_homology_zero_iff _ Q.complex 1).mp
  exact (h P).of_iso (a3c_torIso _ N Q 1).symm
#print axioms IntersectionProductScaf_finite_algebra_free_of_local_tor

/-- Maximal localizations of an integral algebra over a local ring are local over the base. -/
theorem IntersectionProductScaf_integral_maximal_localization_localHom
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsLocalRing R] [Algebra.IsIntegral R B] (P : Ideal B) [P.IsMaximal] :
    IsLocalHom (algebraMap R (Localization.AtPrime P)) := by
  apply ((local_hom_tfae _).out 5 1).mp
  rw [IsScalarTower.algebraMap_eq R B (Localization.AtPrime P), ← Ideal.comap_comap]
  change ((IsLocalRing.maximalIdeal (Localization.AtPrime P)).under B).under R = maximalIdeal R
  rw [IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P]
  exact eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal P)
#print axioms IntersectionProductScaf_integral_maximal_localization_localHom

/-- Fibres at maximal localizations of a finite algebra over a local base are Artinian. -/
theorem IntersectionProductScaf_finite_maximal_localization_fibre_artinian
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsLocalRing R] [Module.Finite R B] (P : Ideal B) [P.IsMaximal] :
    IsArtinianRing (Localization.AtPrime P ⧸
      (maximalIdeal R).map (algebraMap R (Localization.AtPrime P))) := by
  have heq : P.under R = maximalIdeal R :=
    eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal P)
  have : P.LiesOver (maximalIdeal R) := ⟨heq.symm⟩
  infer_instance
#print axioms IntersectionProductScaf_finite_maximal_localization_fibre_artinian

/-- Going down bounds the dimension of a source localization below by the local base dimension. -/
theorem IntersectionProductScaf_goingDown_localization_dimension
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsLocalRing R] [IsNoetherianRing R] [IsNoetherianRing B]
    [Algebra.HasGoingDown R B] (P : Ideal B) [P.IsPrime]
    [P.LiesOver (maximalIdeal R)] :
    ringKrullDim R ≤ ringKrullDim (Localization.AtPrime P) := by
  rw [← maximalIdeal_height_eq_ringKrullDim,
    IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
  exact_mod_cast (show (maximalIdeal R).height ≤ P.height from by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) P]
    exact le_self_add)
#print axioms IntersectionProductScaf_goingDown_localization_dimension

open CategoryTheory.Limits in


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A finite algebra over a regular local base is free when its maximal localizations are regular and going down holds. -/
theorem IntersectionProductScaf_finite_regular_algebra_free_of_goingDown
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsRegularLocalRing R] [Module.Finite R B] [Algebra.HasGoingDown R B]
    (hreg : ∀ (P : Ideal B) [P.IsMaximal], IsRegularLocalRing (Localization.AtPrime P)) :
    Module.Free R B := by
  apply IntersectionProductScaf_finite_algebra_free_of_local_tor R B
  intro P hP
  have := hreg P
  have := IntersectionProductScaf_integral_maximal_localization_localHom R B P
  have := IntersectionProductScaf_finite_maximal_localization_fibre_artinian R B P
  have heq : P.under R = maximalIdeal R :=
    eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal P)
  have : P.LiesOver (maximalIdeal R) := ⟨heq.symm⟩
  have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  have hdim := IntersectionProductScaf_goingDown_localization_dimension R B P
  simpa only [← IsScalarTower.algebraMap_eq R B (Localization.AtPrime P)] using
    (IntersectionProductScaf_regular_local_algebra_tor_vanish R (Localization.AtPrime P) hdim 1
      (by decide))
#print axioms IntersectionProductScaf_finite_regular_algebra_free_of_goingDown

/-- Localization preserves regularity of every prime local ring. -/
theorem IntersectionProductScaf_regularRing_localization
    (B : Type u) [CommRing B] [IsRegularRing B] (M : Submonoid B) :
    IsRegularRing (Localization M) := by
  apply isRegularRing_iff.mpr
  intro P hP
  let L := Localization.AtPrime P
  have : IsLocalization.AtPrime L (P.under B) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M L P
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (P.under B).primeCompl (Localization.AtPrime (P.under B)) L).toRingEquiv
#print axioms IntersectionProductScaf_regularRing_localization

open scoped nonZeroDivisors in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A finite inclusion of regular domains is flat when the base is integrally closed. -/
theorem IntersectionProductScaf_finite_regular_domains_flat
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsDomain R] [IsDomain B] [IsRegularRing R] [IsRegularRing B]
    [IsIntegrallyClosed R] [FaithfulSMul R B] [Module.Finite R B] :
    Module.Flat R B := by
  apply Module.flat_of_isLocalized_maximal R B
    (fun (P : Ideal R) (_ : P.IsMaximal) =>
      Localization (Algebra.algebraMapSubmonoid B P.primeCompl))
    (fun P _ => (IsScalarTower.toAlgHom R B
      (Localization (Algebra.algebraMapSubmonoid B P.primeCompl))).toLinearMap)
  intro P hP
  let A := Localization.AtPrime P
  let S := Algebra.algebraMapSubmonoid B P.primeCompl
  let C := Localization S
  have : IsRegularRing C := IntersectionProductScaf_regularRing_localization B S
  have : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors (M := S) C
    (map_le_nonZeroDivisors_of_injective (algebraMap R B)
      (FaithfulSMul.algebraMap_injective R B) P.primeCompl_le_nonZeroDivisors)
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A P.primeCompl
    P.primeCompl_le_nonZeroDivisors
  have : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective A C).mpr
    (localizationAlgebra_injective (R := R) (S := B) (M := P.primeCompl) A C
      (FaithfulSMul.algebraMap_injective R B))
  have : Module.Free A C := IntersectionProductScaf_finite_regular_algebra_free_of_goingDown A C
    (fun Q _ => inferInstance)
  have : Module.Flat A C := inferInstance
  have : Module.Flat R A := IsLocalization.flat A P.primeCompl
  exact Module.Flat.trans R A C
#print axioms IntersectionProductScaf_finite_regular_domains_flat

end RegularModuleFreeness

end ParameterLengths

end HodgeLean.Adapters
