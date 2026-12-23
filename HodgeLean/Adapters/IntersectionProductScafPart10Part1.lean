module

public import HodgeLean.Adapters.IntersectionProductScafPart09

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart10Part1.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {X} {n : ℕ}


/-- The stalk at a generic component has finite length. -/
theorem IntersectionProductScaf_generic_stalk_length_finite
    (Y : Scheme) [IsLocallyNoetherian Y] (y : Y) (hy : y ∈ genericPoints Y) :
    Module.length (Y.presheaf.stalk y) (Y.presheaf.stalk y) ≠ ⊤ := by
  have hzero : Order.coheight y = 0 := by
    rw [Order.coheight_eq_zero]
    intro z hyz
    apply specializes_iff_closure_subset.mpr
    exact hy.2 isIrreducible_singleton.closure
      (specializes_iff_closure_subset.mp hyz)
  have : Ring.KrullDimLE 0 (Y.presheaf.stalk y) := krullDimLE_of_coheight_le hzero.le
  have : IsArtinianRing (Y.presheaf.stalk y) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact Module.length_ne_top
#print axioms IntersectionProductScaf_generic_stalk_length_finite



/-- Localizing the structure stalk along a specialization recovers the generalization stalk length. -/
theorem IntersectionProductScaf_locLen_stalk
    (Y : Scheme) {x z : Y} (h : z ⤳ x) :
    a3e_locLen ⟨a3i_stalkIdeal Y x z, a3q_stalkIdeal_isPrime Y h⟩
      (Y.presheaf.stalk x) =
      Module.length (Y.presheaf.stalk z) (Y.presheaf.stalk z) := by
  let :=  (Y.presheaf.stalkSpecializes h).hom.toAlgebra
  have := a3q_stalkIdeal_isPrime Y h
  have := a3q_isLocalization_stalkSpecializes Y h
  exact a3q_locLen_eq_length _ _ _
    (Algebra.linearMap (Y.presheaf.stalk x) (Y.presheaf.stalk z))
#print axioms IntersectionProductScaf_locLen_stalk

/-- The coefficient of a fundamental cycle at an embedded point is its generic local length. -/
theorem IntersectionProductScaf_fundCycle_apply_embedded
    {V W : Scheme} (i : V ⟶ W) (hi : Function.Injective i)
    (hfin : (genericPoints V).Finite) (v : V) :
    a2g_fundCycle i (i v) =
      @ite ℚ (v ∈ genericPoints V) (Classical.propDecidable _)
        ((Module.length (V.presheaf.stalk v) (V.presheaf.stalk v)).toNat : ℚ) 0 := by
  classical
  rw [IntersectionProductScaf_fundCycle_eq_sum i hfin, a3m_sum_apply]
  by_cases hv : v ∈ genericPoints V
  · rw [ite_eq_left hv, Finset.sum_eq_single v]
    · simp only [Function.locallyFinsuppWithin.single_apply, ↓reduceIte]
    · intro w hw hne
      rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right]
      exact fun h => hne (hi h).symm
    · intro hn
      exact (hn (hfin.mem_toFinset.mpr hv)).elim
  · rw [ite_eq_right hv]
    apply Finset.sum_eq_zero
    intro w hw
    rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right]
    intro h
    exact hv ((hi h) ▸ (hfin.mem_toFinset.mp hw))
#print axioms IntersectionProductScaf_fundCycle_apply_embedded

/-- A generic component contributes a nonzero coefficient through an injective morphism. -/
theorem IntersectionProductScaf_fundCycle_generic_ne_zero
    {V Z : Scheme} [IsLocallyNoetherian V] (i : V ⟶ Z) (hi : Function.Injective i)
    (hV : (genericPoints V).Finite) (v : V) (hv : v ∈ genericPoints V) :
    a2g_fundCycle i (i v) ≠ 0 := by
  classical
  rw [IntersectionProductScaf_fundCycle_apply_embedded i hi hV v, ite_eq_left hv]
  exact_mod_cast Nat.ne_of_gt (ENat.toNat_pos (ne_of_gt Module.length_pos)
    (IntersectionProductScaf_generic_stalk_length_finite V v hv))
#print axioms IntersectionProductScaf_fundCycle_generic_ne_zero

open scoped Pointwise in
/-- A regular local equation computes a generic fibre coefficient by minimal-prime lengths. -/
theorem IntersectionProductScaf_regularFibre_coefficient
    {F Y : Scheme} [IsLocallyNoetherian Y] (i : F ⟶ Y) [IsClosedImmersion i]
    (x : F) (hx : x ∈ genericPoints F)
    (r : Y.presheaf.stalk (i x)) (hr : IsSMulRegular (Y.presheaf.stalk (i x)) r)
    (hker : RingHom.ker (i.stalkMap x).hom = Ideal.span {r})
    (hfin : (genericPoints F).Finite) :
    a2g_fundCycle i (i x) =
      ∑ p ∈ (PrimeSpectrum.finite_setOfPred_isMin (Y.presheaf.stalk (i x))).toFinset,
        ((a3e_locLen p (Y.presheaf.stalk (i x))).toNat : ℚ) *
          ((Module.length (Y.presheaf.stalk (i x))
            (QuotSMulTop r ((Y.presheaf.stalk (i x)) ⧸ p.asIdeal))).toNat : ℚ) := by
  classical
  have : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian i
  have hspan : Ideal.span {r} = r • (⊤ : Ideal (Y.presheaf.stalk (i x))) := by
    simp [← Submodule.ideal_span_singleton_smul]
  have hl : Module.length (Y.presheaf.stalk (i x))
      (QuotSMulTop r (Y.presheaf.stalk (i x))) =
      Module.length (F.presheaf.stalk x) (F.presheaf.stalk x) := by
    exact (Submodule.quotEquivOfEq _ _ hspan.symm).length_eq.trans
      (a3l_length_quot_ker _ (i.stalkMap_surjective x) _ hker)
  have hm : r ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (i x)) := by
    apply IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (i.stalkMap x).hom)
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton r)
  have hlen : Module.length (Y.presheaf.stalk (i x))
      (QuotSMulTop r (Y.presheaf.stalk (i x))) ≠ ⊤ := by
    rw [hl]
    exact IntersectionProductScaf_generic_stalk_length_finite F x hx
  rw [IntersectionProductScaf_fundCycle_apply_embedded i i.isEmbedding.injective hfin x,
    ite_eq_left hx, ← hl]
  exact_mod_cast IntersectionProductScaf_parameter_length_minimalPrimes r hr hm hlen
#print axioms IntersectionProductScaf_regularFibre_coefficient



/-- An injective ambient morphism preserves all fundamental-cycle coefficients at image points. -/
theorem IntersectionProductScaf_fundCycle_comp_injective_apply
    {V Y Z : Scheme} (i : V ⟶ Y) (j : Y ⟶ Z) (hj : Function.Injective j)
    (hV : (genericPoints V).Finite) (x : Y) :
    a2g_fundCycle (i ≫ j) (j x) = a2g_fundCycle i x := by
  classical
  rw [IntersectionProductScaf_fundCycle_eq_sum _ hV,
    IntersectionProductScaf_fundCycle_eq_sum _ hV, a3m_sum_apply, a3m_sum_apply]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [Function.locallyFinsuppWithin.single_apply, Scheme.Hom.comp_apply, hj.eq_iff]
#print axioms IntersectionProductScaf_fundCycle_comp_injective_apply

/-- Injective scheme morphisms reflect component generic points. -/
theorem IntersectionProductScaf_component_of_injective
    {U W : Scheme} (f : U ⟶ W) (hf : Function.Injective f) (u : U)
    (hu : f u ∈ genericPoints W) : u ∈ genericPoints U := by
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({u} : Set U)) isIrreducible_singleton.closure
  let v := hC.1.genericPoint
  have hv : closure ({v} : Set U) = C :=
    hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
  have hsp : v ⤳ u := by
    apply specializes_iff_mem_closure.mpr
    rw [hv]
    exact hsub (subset_closure (Set.mem_singleton u))
  have he : v = u := hf (IntersectionProductScaf_component_generalization
    (f u) hu (f v) (hsp.map f.continuous))
  change closure ({u} : Set U) ∈ irreducibleComponents U
  rw [← he, hv]
  exact hC
#print axioms IntersectionProductScaf_component_of_injective

/-- A scheme point is a component generic point exactly when every generalization equals it. -/
theorem IntersectionProductScaf_component_iff_generalizations
    (Y : Scheme) (y : Y) :
    y ∈ genericPoints Y ↔ ∀ z : Y, z ⤳ y → z = y := by
  constructor
  · exact fun hy z hz => IntersectionProductScaf_component_generalization y hy z hz
  · intro h
    obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure ({y} : Set Y)) isIrreducible_singleton.closure
    let z := hC.1.genericPoint
    have hz : closure ({z} : Set Y) = C :=
      hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
    have hzy : z ⤳ y := by
      apply specializes_iff_mem_closure.mpr
      rw [hz]
      exact hsub (subset_closure (Set.mem_singleton y))
    change closure ({y} : Set Y) ∈ irreducibleComponents Y
    rw [← h z hzy, hz]
    exact hC
#print axioms IntersectionProductScaf_component_iff_generalizations
/-- A generic component of a flat inverse image maps to a generic component of the input subscheme. -/
theorem IntersectionProductScaf_flat_comap_component_image
    {Y Z : Scheme} (f : Y ⟶ Z) [Flat f] (K : Z.IdealSheafData)
    (u : (K.comap f).subscheme) (hu : u ∈ genericPoints (K.comap f).subscheme)
    (z : K.subscheme) (hz : f ((K.comap f).subschemeι u) = K.subschemeι z) :
    z ∈ genericPoints K.subscheme := by
  apply (IntersectionProductScaf_component_iff_generalizations _ z).mpr
  intro v hv
  have hsp : K.subschemeι v ⤳ f ((K.comap f).subschemeι u) := by
    rw [hz]
    exact hv.map K.subschemeι.continuous
  obtain ⟨w, hwu, hfw⟩ := (Flat.generalizingMap f) hsp
  have hw : w ∈ (K.comap f).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change f w ∈ (K.support : Set Z)
    rw [hfw, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨v, rfl⟩
  obtain ⟨w', hw'⟩ := Set.mem_range.mp
    ((K.comap f).range_subschemeι.symm.subset hw)
  have hsp' : w' ⤳ u := by
    apply (K.comap f).subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
    simpa only [hw'] using hwu
  have he : w' = u := IntersectionProductScaf_component_generalization u hu w' hsp'
  apply K.subschemeι.isClosedEmbedding.injective
  rw [← hfw, ← hw', he, hz]
#print axioms IntersectionProductScaf_flat_comap_component_image

/-- A component in a flat inverse image is characterized by its input component and its prime-fibre component. -/
theorem IntersectionProductScaf_flat_comap_component_iff
    {Y Z : Scheme} (f : Y ⟶ Z) [Flat f] (K : Z.IdealSheafData)
    (u : (K.comap f).subscheme) (z : K.subscheme)
    (hz : f ((K.comap f).subschemeι u) = K.subschemeι z)
    (v : (ccm3_inverseIdeal f (K.subschemeι z)).subscheme)
    (hv : (ccm3_inverseIdeal f (K.subschemeι z)).subschemeι v =
      (K.comap f).subschemeι u) :
    u ∈ genericPoints (K.comap f).subscheme ↔
      z ∈ genericPoints K.subscheme ∧
        v ∈ genericPoints (ccm3_inverseIdeal f (K.subschemeι z)).subscheme := by
  constructor
  · intro hu
    refine ⟨IntersectionProductScaf_flat_comap_component_image f K u hu z hz, ?_⟩
    apply (IntersectionProductScaf_component_iff_generalizations _ v).mpr
    intro w hw
    have hfw := IntersectionProductScaf_inverseIdeal_image f (K.subschemeι z) w
    have hwK : (ccm3_inverseIdeal f (K.subschemeι z)).subschemeι w ∈
        (K.comap f).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact (closure_minimal (Set.singleton_subset_iff.mpr (by
        rw [← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨z, rfl⟩)) K.support.isClosed) hfw
    obtain ⟨w', hw'⟩ := Set.mem_range.mp
      ((K.comap f).range_subschemeι.symm.subset hwK)
    have hwu : w' ⤳ u := by
      apply (K.comap f).subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
      rw [hw', ← hv]
      exact hw.map (ccm3_inverseIdeal f (K.subschemeι z)).subschemeι.continuous
    apply (ccm3_inverseIdeal f (K.subschemeι z)).subschemeι.isClosedEmbedding.injective
    rw [← hw', IntersectionProductScaf_component_generalization u hu w' hwu, hv]
  · rintro ⟨hzgen, hvgen⟩
    apply (IntersectionProductScaf_component_iff_generalizations _ u).mpr
    intro w hw
    have hfw : f ((K.comap f).subschemeι w) ∈ K.support := by
      have := (K.comap f).range_subschemeι.subset (Set.mem_range_self w)
      rwa [Scheme.IdealSheafData.support_comap] at this
    obtain ⟨z', hz'⟩ := Set.mem_range.mp (K.range_subschemeι.symm.subset hfw)
    have hzz : z' ⤳ z := by
      apply K.subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
      rw [hz', ← hz]
      exact (hw.map (K.comap f).subschemeι.continuous).map f.continuous
    have hez := IntersectionProductScaf_component_generalization z hzgen z' hzz
    have hwI : (K.comap f).subschemeι w ∈
        (ccm3_inverseIdeal f (K.subschemeι z)).support := by
      change _ ∈ ((ccm3_primeIdeal Z (K.subschemeι z)).comap f).support
      rw [Scheme.IdealSheafData.support_comap]
      change f _ ∈ ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({K.subschemeι z} : Set Z), isClosed_closure⟩).support : Set Z)
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, ← hz', hez]
      exact subset_closure (Set.mem_singleton _)
    obtain ⟨w', hw'⟩ := Set.mem_range.mp
      ((ccm3_inverseIdeal f (K.subschemeι z)).range_subschemeι.symm.subset hwI)
    have hwv : w' ⤳ v := by
      apply (ccm3_inverseIdeal f (K.subschemeι z)).subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
      rw [hw', hv]
      exact hw.map (K.comap f).subschemeι.continuous
    apply (K.comap f).subschemeι.isClosedEmbedding.injective
    rw [← hw', IntersectionProductScaf_component_generalization v hvgen w' hwv, hv]
#print axioms IntersectionProductScaf_flat_comap_component_iff

/-- The local quotient by a subscheme ideal has the intrinsic subscheme stalk length. -/
theorem IntersectionProductScaf_subscheme_quotient_stalk_length
    {Z : Scheme} (K : Z.IdealSheafData) (z : K.subscheme)
    (U : Z.affineOpens) (hz : K.subschemeι z ∈ U.1) :
    Module.length (Z.presheaf.stalk (K.subschemeι z))
      (Z.presheaf.stalk (K.subschemeι z) ⧸
        (K.ideal U).map (Z.presheaf.germ U.1 (K.subschemeι z) hz).hom) =
      Module.length (K.subscheme.presheaf.stalk z) (K.subscheme.presheaf.stalk z) := by
  rw [← a3l_ker_stalkMap_subschemeι K z U hz]
  exact a3l_length_quot_ker (K.subschemeι.stalkMap z).hom
    (K.subschemeι.stalkMap_surjective z) _ rfl
#print axioms IntersectionProductScaf_subscheme_quotient_stalk_length

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- At a point over the input prime, its inverse-image stalk length is the residue-fibre length. -/
theorem IntersectionProductScaf_prime_inverse_stalk_length
    {Y Z : Scheme} (f : Y ⟶ Z) (z : Z)
    (v : (ccm3_inverseIdeal f z).subscheme)
    (hv : f ((ccm3_inverseIdeal f z).subschemeι v) = z) :
    ccm3_genericLength f z v =
      Module.length (Y.presheaf.stalk ((ccm3_inverseIdeal f z).subschemeι v))
        (Y.presheaf.stalk ((ccm3_inverseIdeal f z).subschemeι v) ⧸
          (IsLocalRing.maximalIdeal
            (Z.presheaf.stalk (f ((ccm3_inverseIdeal f z).subschemeι v)))).map
              (f.stalkMap ((ccm3_inverseIdeal f z).subschemeι v)).hom) := by
  dsimp only [ccm3_inverseIdeal] at v hv
  let y := ((ccm3_primeIdeal Z z).comap f).subschemeι v
  obtain ⟨U, hU, hyU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f y ∈ (⊤ : Z.Opens) from trivial)
  have hker : RingHom.ker ((ccm3_inverseIdeal f z).subschemeι.stalkMap v).hom =
      (IsLocalRing.maximalIdeal (Z.presheaf.stalk (f y))).map (f.stalkMap y).hom := by
    change RingHom.ker (((ccm3_primeIdeal Z z).comap f).subschemeι.stalkMap v).hom = _
    rw [IntersectionProductScaf_comap_stalk_kernel f (ccm3_primeIdeal Z z) v ⟨U, hU⟩ hyU]
    rw [a3l_map_primeIdeal_eq_stalkIdeal (show z ⤳ f y from by rw [hv]) ⟨U, hU⟩ hyU]
    apply congrArg (Ideal.map (f.stalkMap y).hom)
    exact (congrArg (a3i_stalkIdeal Z (f y)) hv.symm).trans (a3c_stalkIdeal_self Z (f y))
  unfold ccm3_genericLength
  exact (a3l_length_quot_ker ((ccm3_inverseIdeal f z).subschemeι.stalkMap v).hom
    ((ccm3_inverseIdeal f z).subschemeι.stalkMap_surjective v) _ hker).symm
#print axioms IntersectionProductScaf_prime_inverse_stalk_length

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Flat inverse-image stalk lengths multiply the intrinsic input and prime-fibre lengths. -/
theorem IntersectionProductScaf_flat_comap_intrinsic_stalk_length
    {Y Z : Scheme} (f : Y ⟶ Z) [Flat f] (K : Z.IdealSheafData)
    (u : (K.comap f).subscheme) (z : K.subscheme)
    (hz : f ((K.comap f).subschemeι u) = K.subschemeι z)
    (v : (ccm3_inverseIdeal f (K.subschemeι z)).subscheme)
    (hv : (ccm3_inverseIdeal f (K.subschemeι z)).subschemeι v =
      (K.comap f).subschemeι u) :
    Module.length ((K.comap f).subscheme.presheaf.stalk u)
        ((K.comap f).subscheme.presheaf.stalk u) =
      Module.length (K.subscheme.presheaf.stalk z) (K.subscheme.presheaf.stalk z) *
        ccm3_genericLength f (K.subschemeι z) v := by
  obtain ⟨U, hU, hzU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show K.subschemeι z ∈ (⊤ : Z.Opens) from trivial)
  have huU : f ((K.comap f).subschemeι u) ∈ U := by rwa [hz]
  have hi : Module.length (Z.presheaf.stalk (f ((K.comap f).subschemeι u)))
      (Z.presheaf.stalk (f ((K.comap f).subschemeι u)) ⧸
        (K.ideal ⟨U, hU⟩).map
          (Z.presheaf.germ U (f ((K.comap f).subschemeι u)) huU).hom) =
      Module.length (K.subscheme.presheaf.stalk z) (K.subscheme.presheaf.stalk z) := by
    generalize he : f ((K.comap f).subschemeι u) = w at huU ⊢
    have hw : w = K.subschemeι z := he.symm.trans hz
    clear he
    subst w
    exact IntersectionProductScaf_subscheme_quotient_stalk_length K z ⟨U, hU⟩ hzU
  rw [IntersectionProductScaf_flat_comap_stalk_length f K u ⟨U, hU⟩ huU]
  dsimp only
  rw [hi]
  congr 1
  rw [IntersectionProductScaf_prime_inverse_stalk_length f (K.subschemeι z) v (by rw [hv, hz])]
  rw [hv]
#print axioms IntersectionProductScaf_flat_comap_intrinsic_stalk_length

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Minimal primes of a stalk correspond to component generic points specializing to its point. -/
theorem IntersectionProductScaf_fromSpecStalk_component_iff
    (Y : Scheme) (x : Y) (p : PrimeSpectrum (Y.presheaf.stalk x)) :
    Y.fromSpecStalk x p ∈ genericPoints Y ↔ IsMin p := by
  constructor
  · intro hp q hq
    have he := IntersectionProductScaf_component_generalization _ hp
      (Y.fromSpecStalk x q)
      (((PrimeSpectrum.le_iff_specializes q p).mp hq).map (Y.fromSpecStalk x).continuous)
    have he' : q = p := (Y.fromSpecStalk x).isEmbedding.injective he
    exact le_of_eq he'.symm
  · intro hp
    obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure ({Y.fromSpecStalk x p} : Set Y)) isIrreducible_singleton.closure
    let z := hC.1.genericPoint
    have hz : closure ({z} : Set Y) = C :=
      hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
    have hsp : z ⤳ Y.fromSpecStalk x p := by
      apply specializes_iff_mem_closure.mpr
      rw [hz]
      exact hsub (subset_closure (Set.mem_singleton _))
    have hzx : z ⤳ x := hsp.trans (a3y_specializes_fromSpecStalk x p)
    have hle : a3y_pt x z hzx ≤ p := by
      rw [PrimeSpectrum.le_iff_specializes,
        ← (Y.fromSpecStalk x).isEmbedding.isInducing.specializes_iff,
        a3y_fromSpecStalk_pt]
      exact hsp
    have he : a3y_pt x z hzx = p := le_antisymm hle (hp hle)
    have hzp : Y.fromSpecStalk x p = z := by
      rw [← he, a3y_fromSpecStalk_pt]
    change closure ({Y.fromSpecStalk x p} : Set Y) ∈ irreducibleComponents Y
    rwa [hzp, hz]
#print axioms IntersectionProductScaf_fromSpecStalk_component_iff

/-- The localized length at a stalk prime is the length at the corresponding scheme point. -/
theorem IntersectionProductScaf_locLen_fromSpecStalk
    (Y : Scheme) (x : Y) (p : PrimeSpectrum (Y.presheaf.stalk x)) :
    a3e_locLen p (Y.presheaf.stalk x) =
      Module.length (Y.presheaf.stalk (Y.fromSpecStalk x p))
        (Y.presheaf.stalk (Y.fromSpecStalk x p)) := by
  have h := IntersectionProductScaf_locLen_stalk Y (a3y_specializes_fromSpecStalk x p)
  change a3e_locLen (a3y_pt x _ (a3y_specializes_fromSpecStalk x p)) _ = _ at h
  rwa [a3y_pt_fromSpecStalk] at h
#print axioms IntersectionProductScaf_locLen_fromSpecStalk

/-- The local regular-fibre formula uses the actual coefficients of an embedded fundamental cycle. -/
theorem IntersectionProductScaf_regularFibre_embedded_coefficients
    {F Y Z : Scheme} [IsLocallyNoetherian Y] (i : F ⟶ Y) [IsClosedImmersion i]
    (j : Y ⟶ Z) (hj : Function.Injective j)
    (x : F) (hx : x ∈ genericPoints F)
    (r : Y.presheaf.stalk (i x)) (hr : IsSMulRegular (Y.presheaf.stalk (i x)) r)
    (hker : RingHom.ker (i.stalkMap x).hom = Ideal.span {r})
    (hF : (genericPoints F).Finite) (hY : (genericPoints Y).Finite) :
    a2g_fundCycle (i ≫ j) (j (i x)) =
      ∑ p ∈ (PrimeSpectrum.finite_setOfPred_isMin (Y.presheaf.stalk (i x))).toFinset,
        a2g_fundCycle j (j (Y.fromSpecStalk (i x) p)) *
          ((Module.length (Y.presheaf.stalk (i x))
            (QuotSMulTop r ((Y.presheaf.stalk (i x)) ⧸ p.asIdeal))).toNat : ℚ) := by
  classical
  have hc : Function.Injective (i ≫ j) := hj.comp i.isEmbedding.injective
  have he : a2g_fundCycle (i ≫ j) (j (i x)) = a2g_fundCycle i (i x) := by
    change a2g_fundCycle (i ≫ j) ((i ≫ j) x) = _
    rw [IntersectionProductScaf_fundCycle_apply_embedded _ hc hF,
      IntersectionProductScaf_fundCycle_apply_embedded _ i.isEmbedding.injective hF]
  rw [he, IntersectionProductScaf_regularFibre_coefficient i x hx r hr hker hF]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : IsMin p := by simpa using hp
  rw [IntersectionProductScaf_fundCycle_apply_embedded j hj hY,
    ite_eq_left ((IntersectionProductScaf_fromSpecStalk_component_iff Y (i x) p).mpr hp'),
    IntersectionProductScaf_locLen_fromSpecStalk]
#print axioms IntersectionProductScaf_regularFibre_embedded_coefficients

/-- Component generic points correspond along an open immersion. -/
theorem IntersectionProductScaf_open_component_iff
    {U W : Scheme} (j : U ⟶ W) [IsOpenImmersion j] (u : U) :
    j u ∈ genericPoints W ↔ u ∈ genericPoints U := by
  exact ⟨IntersectionProductScaf_component_of_injective j j.isOpenEmbedding.injective u,
    IntersectionProductScaf_generalizing_component j j.isOpenEmbedding.generalizingMap u⟩
#print axioms IntersectionProductScaf_open_component_iff
/-- Fundamental-cycle coefficients are preserved when an ideal is restricted to an open subscheme. -/
theorem IntersectionProductScaf_fundCycle_comap_open_at
    {U W : Scheme} (j : U ⟶ W) [IsOpenImmersion j]
    (I : W.IdealSheafData)
    (hI : (genericPoints I.subscheme).Finite)
    (hJ : (genericPoints (I.comap j).subscheme).Finite)
    (u : (I.comap j).subscheme) :
    a2g_fundCycle I.subschemeι (j ((I.comap j).subschemeι u)) =
      a2g_fundCycle (I.comap j).subschemeι ((I.comap j).subschemeι u) := by
  let g := (I.comap j).subschemeMap I j (I.le_map_comap j)
  have hp : IsPullback (I.comap j).subschemeι g j I.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _
      (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm
      (by simp only [Scheme.IdealSheafData.ker_subschemeι])
  have : IsOpenImmersion g := MorphismProperty.of_isPullback hp (inferInstance : IsOpenImmersion j)
  have he : I.subschemeι (g u) = j ((I.comap j).subschemeι u) :=
    congrArg (fun f : (I.comap j).subscheme ⟶ W => f u)
      (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _)
  rw [← he, IntersectionProductScaf_fundCycle_apply_embedded _
      I.subschemeι.isClosedEmbedding.injective hI,
    IntersectionProductScaf_fundCycle_apply_embedded _
      (I.comap j).subschemeι.isClosedEmbedding.injective hJ,
    IntersectionProductScaf_open_component_iff g u]
  congr 1
  exact congrArg (fun l : ℕ∞ => (l.toNat : ℚ))
    (a2g_length_self_eq (asIso (g.stalkMap u)).commRingCatIsoToRingEquiv)
#print axioms IntersectionProductScaf_fundCycle_comap_open_at
/-- A fundamental cycle has no coefficient outside the image of its defining morphism. -/
theorem IntersectionProductScaf_fundCycle_apply_of_not_mem_range
    {V W : Scheme} (i : V ⟶ W) (hfin : (genericPoints V).Finite)
    (w : W) (hw : w ∉ Set.range i) : a2g_fundCycle i w = 0 := by
  rw [IntersectionProductScaf_fundCycle_eq_sum i hfin, a3m_sum_apply]
  apply Finset.sum_eq_zero
  intro v hv
  rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right]
  exact fun h => hw ⟨v, h.symm⟩
#print axioms IntersectionProductScaf_fundCycle_apply_of_not_mem_range

/-- Restricting an ideal to an open subscheme preserves its fundamental-cycle coefficients everywhere. -/
theorem IntersectionProductScaf_fundCycle_comap_open_apply
    {U W : Scheme} (j : U ⟶ W) [IsOpenImmersion j]
    (I : W.IdealSheafData)
    (hI : (genericPoints I.subscheme).Finite)
    (hJ : (genericPoints (I.comap j).subscheme).Finite) (u : U) :
    a2g_fundCycle I.subschemeι (j u) = a2g_fundCycle (I.comap j).subschemeι u := by
  by_cases hu : u ∈ Set.range (I.comap j).subschemeι
  · obtain ⟨v, rfl⟩ := hu
    exact IntersectionProductScaf_fundCycle_comap_open_at j I hI hJ v
  · have hj : j u ∉ Set.range I.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι] at hu ⊢
      rw [Scheme.IdealSheafData.support_comap] at hu
      exact hu
    rw [IntersectionProductScaf_fundCycle_apply_of_not_mem_range _ hI _ hj,
      IntersectionProductScaf_fundCycle_apply_of_not_mem_range _ hJ _ hu]
#print axioms IntersectionProductScaf_fundCycle_comap_open_apply
open TopologicalSpace in
/-- On the parameter open, the original fibre retains the inverse-image fibre lengths. -/
theorem IntersectionProductScaf_originalFibre_open_apply
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (c : ℂ)
    (u : (IntersectionProductScaf_familyOpen X M).left) :
    IntersectionProductScaf_originalFibreCycle M a hfin y c
        ((IntersectionProductScaf_familyInclusion X M).left u) =
      (a1p_degree (a3h_G (a3h_πO X hfin)).left y : ℚ) *
        a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3h_PnO n)).left
          ((a3h_G (a3h_πO X hfin)).left y)).comap
            (a3n_σ (a3h_PnO n) c)).comap
              (IntersectionProductScaf_familyMap₀ X hfin M).left).subschemeι u := by
  let I := (IntersectionProductScaf_squarePrimeIdeal M a hfin y).comap (a3k_ι X c)
  let j := (IntersectionProductScaf_familyInclusion X M).left
  have : IsLocallyNoetherian (a3n_T X).left := LocallyOfFiniteType.isLocallyNoetherian (a3n_T X).hom
  have : IsNoetherian (a3n_T X).left := ⟨⟩
  have : NoetherianSpace I.subscheme := a2g_subscheme_noetherianSpace I
  have : NoetherianSpace (I.comap j).subscheme :=
    (I.comap j).subschemeι.isClosedEmbedding.isInducing.noetherianSpace
  have hI := genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := I.subscheme))
  have hJ := genericPoints.finite
    (NoetherianSpace.finite_irreducibleComponents (α := (I.comap j).subscheme))
  change (a1p_degree (a3h_G (a3h_πO X hfin)).left y : ℚ) *
    a2g_fundCycle I.subschemeι (j u) = _
  rw [IntersectionProductScaf_fundCycle_comap_open_apply j I hI hJ u]
  congr 2
  exact congrArg (fun K : (IntersectionProductScaf_familyOpen X M).left.IdealSheafData =>
      a2g_fundCycle K.subschemeι)
    (IntersectionProductScaf_originalIdeal_open M a hfin
      (ccm3_primeIdeal _ ((a3h_G (a3h_πO X hfin)).left y)) c)
#print axioms IntersectionProductScaf_originalFibre_open_apply
/-- The original fibre equals extension of its open coefficients exactly when its coefficients vanish outside that open. -/
theorem IntersectionProductScaf_originalFibre_eq_open_extension_iff
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (c : ℂ) :
    IntersectionProductScaf_originalFibreCycle M a hfin y c =
      a1p_pushforward (IntersectionProductScaf_familyInclusion X M).left
        (a3m_smul (a1p_degree (a3h_G (a3h_πO X hfin)).left y : ℚ)
          (a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3h_PnO n)).left
            ((a3h_G (a3h_πO X hfin)).left y)).comap
              (a3n_σ (a3h_PnO n) c)).comap
                (IntersectionProductScaf_familyMap₀ X hfin M).left).subschemeι)) ↔
      ∀ x, x ∉ Set.range (IntersectionProductScaf_familyInclusion X M).left →
        IntersectionProductScaf_originalFibreCycle M a hfin y c x = 0 := by
  constructor
  · intro h x hx
    rw [h]
    exact IntersectionProductScaf_open_apply_of_not_mem_range _ _ x hx
  · intro h
    ext x
    by_cases hx : x ∈ Set.range (IntersectionProductScaf_familyInclusion X M).left
    · obtain ⟨u, rfl⟩ := hx
      rw [IntersectionProductScaf_open_apply, a3m_smul_apply]
      exact IntersectionProductScaf_originalFibre_open_apply X M a hfin y c u
    · rw [h x hx, IntersectionProductScaf_open_apply_of_not_mem_range _ _ x hx]
#print axioms IntersectionProductScaf_originalFibre_eq_open_extension_iff

section OriginalDivisorEquations
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
/-- The original parameter divisor is the image of the generic point of its section. -/
theorem IntersectionProductScaf_originalDivisor_generic (c : ℂ) :
    a3k_E X c = a3k_ι X c (genericPoint (a3n_T X).left) := by
  have hspec : a3k_E X c ⤳ a3k_ι X c (genericPoint (a3n_T X).left) := by
    rw [a3n_b_specializes_iff]
    have he := congrArg (fun f => f (genericPoint (a3n_T X).left)) (a3k_ι_q X c)
    simp only [Scheme.Hom.comp_apply] at he
    rw [he]
    exact (genericPoint_specializes _).map (a3n_σ X c).continuous
  by_contra hne
  have hlt := a3y_coheight_lt hspec hne
  rw [a3k_coheight_E, a3k_coheight_ι, a3k_coheight_genericPoint, zero_add] at hlt
  exact (lt_irrefl _ hlt)
#print axioms IntersectionProductScaf_originalDivisor_generic

/-- Original parameter sections are closed immersions. -/
theorem IntersectionProductScaf_originalSection_isClosedImmersion (c : ℂ) :
    IsClosedImmersion (a3k_ι X c) := by
  have : IsClosedImmersion (a3n_σ X c ≫ (a3n_q X).left) := by
    rw [a3n_σ_q]
    infer_instance
  have : IsClosedImmersion (a3n_σ X c) := IsClosedImmersion.of_comp _ (a3n_q X).left
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (a3k_isPullback X c).flip inferInstance
#print axioms IntersectionProductScaf_originalSection_isClosedImmersion

/-- Each original parameter divisor has a regular principal equation at every point of its section. -/
theorem IntersectionProductScaf_originalDivisor_equation (c : ℂ) (x : (a3n_T X).left) :
    ∃ r : (a3n_T (a3n_T X)).left.presheaf.stalk (a3k_ι X c x),
      r ∈ IsLocalRing.maximalIdeal _ ∧
      IsSMulRegular ((a3n_T (a3n_T X)).left.presheaf.stalk (a3k_ι X c x)) r ∧
      a3i_stalkIdeal (a3n_T (a3n_T X)).left (a3k_ι X c x) (a3k_E X c) = Ideal.span {r} := by
  letI := IntersectionProductScaf_originalSection_isClosedImmersion X c
  let B := (a3n_T (a3n_T X)).left.presheaf.stalk (a3k_ι X c x)
  let A := (a3n_T X).left.presheaf.stalk x
  let g : B →+* A := ((a3k_ι X c).stalkMap x).hom
  have hsurj : Function.Surjective g := (a3k_ι X c).stalkMap_surjective x
  have hB : IsRegularLocalRing B := a3c_isRegularLocalRing_stalk (a3n_T (a3n_T X)) _
  have hA : IsRegularLocalRing A := a3c_isRegularLocalRing_stalk (a3n_T X) x
  let e : B ⧸ RingHom.ker g ≃+* A := RingHom.quotientKerEquivOfSurjective hsurj
  have : IsRegularLocalRing (B ⧸ RingHom.ker g) := IsRegularLocalRing.of_ringEquiv e.symm
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top (a3n_T X).left x)
  have hdimA : ringKrullDim A = k := by
    rw [ringKrullDim_stalk_eq_coheight, ← hk]
    rfl
  have hdimB : ringKrullDim B = (k + 1 : ℕ) := by
    rw [ringKrullDim_stalk_eq_coheight, a3k_coheight_ι, ← hk]
    norm_cast
  have hdimQ : ringKrullDim (B ⧸ RingHom.ker g) = k := by
    rw [ringKrullDim_eq_of_ringEquiv e, hdimA]
  obtain ⟨xs, hlen, hmem, hreg, hspan⟩ :=
    a3d_exists_regular_of_quotient B (RingHom.ker g) (k + 1) k hdimB hdimQ
  obtain ⟨r, rfl⟩ : ∃ r, xs = [r] := by
    match xs, hlen with
    | [r], _ => exact ⟨r, rfl⟩
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h; omega
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hreg
  refine ⟨r, hmem r (by simp), hreg, ?_⟩
  have heq : a3i_stalkIdeal (a3n_T (a3n_T X)).left (a3k_ι X c x) (a3k_E X c) =
      RingHom.ker g := by
    rw [IntersectionProductScaf_originalDivisor_generic,
      ← a3y_comap_stalkIdeal (a3k_ι X c) (genericPoint_specializes x),
      a3c_stalkIdeal_genericPoint]
    rfl
  rw [heq, ← hspan, Ideal.ofList_singleton]
#print axioms IntersectionProductScaf_originalDivisor_equation

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every original section pulls back to a locally principal ideal on any ambient subscheme. -/
theorem IntersectionProductScaf_originalSection_pullback_principal
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) (I : (a3n_T (a3n_T X)).left.IdealSheafData)
    (x : ((a3k_ι X c).ker.comap I.subschemeι).subscheme) :
    ∃ r : I.subscheme.presheaf.stalk (((a3k_ι X c).ker.comap I.subschemeι).subschemeι x),
      RingHom.ker ((((a3k_ι X c).ker.comap I.subschemeι).subschemeι).stalkMap x).hom =
        Ideal.span {r} := by
  let := IntersectionProductScaf_originalSection_isClosedImmersion X c
  let Z := (a3n_T (a3n_T X)).left
  let K := (a3k_ι X c).ker
  have hp (w : Z) (hw : w ∈ (K.support : Set Z)) (U : Z.affineOpens) (hU : w ∈ U.1) :
      ∃ r : Z.presheaf.stalk w,
        (K.ideal U).map (Z.presheaf.germ U.1 w hU).hom = Ideal.span {r} := by
    change w ∈ ((a3k_ι X c).ker.support : Set Z) at hw
    rw [Scheme.Hom.support_ker, (a3k_ι X c).isClosedEmbedding.isClosed_range.closure_eq] at hw
    obtain ⟨z, rfl⟩ := hw
    obtain ⟨r, -, -, hr⟩ := IntersectionProductScaf_originalDivisor_equation X c z
    refine ⟨r, ?_⟩
    have hK : K = ccm3_primeIdeal Z (a3k_E X c) := by
      rw [IntersectionProductScaf_originalDivisor_generic]
      exact a2g_ker_eq_primeIdeal (a3k_ι X c)
    rw [hK, a3l_map_primeIdeal_eq_stalkIdeal, hr]
    rw [IntersectionProductScaf_originalDivisor_generic]
    exact (genericPoint_specializes z).map (a3k_ι X c).continuous
  let J := K.comap I.subschemeι
  let w := I.subschemeι (J.subschemeι x)
  have hw : w ∈ (K.support : Set Z) := by
    have hx := x.property
    change J.subschemeι x ∈ (J.support : Set I.subscheme) at hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ w) isOpen_univ
  obtain ⟨r, hr⟩ := hp w hw ⟨U, hU⟩ hwU
  refine ⟨I.subschemeι.stalkMap (J.subschemeι x) r, ?_⟩
  rw [IntersectionProductScaf_closed_comap_stalk_kernel I.subschemeι K x ⟨U, hU⟩ hwU,
    hr, Ideal.map_span, Set.image_singleton]
#print axioms IntersectionProductScaf_originalSection_pullback_principal

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The intrinsic original section ideal is principal at every section point. -/
theorem IntersectionProductScaf_originalSection_principal
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) (z : (a3k_ι X c).ker.subscheme) :
    ∃ r : (a3n_T (a3n_T X)).left.presheaf.stalk ((a3k_ι X c).ker.subschemeι z),
      RingHom.ker ((a3k_ι X c).ker.subschemeι.stalkMap z).hom = Ideal.span {r} := by
  let := IntersectionProductScaf_originalSection_isClosedImmersion X c
  let Y := (a3n_T (a3n_T X)).left
  let K := (a3k_ι X c).ker
  let y := K.subschemeι z
  have hy : y ∈ ((a3k_ι X c).ker.support : Set Y) := z.property
  rw [Scheme.Hom.support_ker, (a3k_ι X c).isClosedEmbedding.isClosed_range.closure_eq] at hy
  obtain ⟨w, hw⟩ := hy
  have hh := IntersectionProductScaf_originalDivisor_equation X c w
  rw [hw] at hh
  obtain ⟨r, -, -, hr⟩ := hh
  refine ⟨r, ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  have hK : K = ccm3_primeIdeal Y (a3k_E X c) := by
    rw [IntersectionProductScaf_originalDivisor_generic]
    exact a2g_ker_eq_primeIdeal (a3k_ι X c)
  rw [a3l_ker_stalkMap_subschemeι K z ⟨U, hU⟩ hyU]
  change (K.ideal ⟨U, hU⟩).map (Y.presheaf.germ U y hyU).hom = Ideal.span {r}
  rw [hK]
  rw [a3l_map_primeIdeal_eq_stalkIdeal (U := ⟨U, hU⟩), hr]
  rw [IntersectionProductScaf_originalDivisor_generic, ← hw]
  exact (genericPoint_specializes w).map (a3k_ι X c).continuous
#print axioms IntersectionProductScaf_originalSection_principal

/-- The local equation of an original endpoint avoids any prime dominating that parameter. -/
theorem IntersectionProductScaf_originalDivisor_equation_not_mem
    (c : ℂ) (hc : c = 0 ∨ c = 1) (x : (a3n_T X).left)
    (w : (a3n_T (a3n_T X)).left) (hw : w ⤳ a3k_ι X c x)
    (hdom : a3n_h X ((a3n_q (a3n_T X)).left w) = genericPoint (g3c_P 1))
    (r : (a3n_T (a3n_T X)).left.presheaf.stalk (a3k_ι X c x))
    (hr : a3i_stalkIdeal (a3n_T (a3n_T X)).left (a3k_ι X c x) (a3k_E X c) = Ideal.span {r}) :
    r ∉ a3i_stalkIdeal (a3n_T (a3n_T X)).left (a3k_ι X c x) w := by
  intro hmem
  have hE : a3k_E X c ⤳ a3k_ι X c x := by
    rw [IntersectionProductScaf_originalDivisor_generic]
    exact (genericPoint_specializes x).map (a3k_ι X c).continuous
  have hle : a3i_stalkIdeal (a3n_T (a3n_T X)).left (a3k_ι X c x) (a3k_E X c) ≤
      a3i_stalkIdeal (a3n_T (a3n_T X)).left (a3k_ι X c x) w := by
    rw [hr, Ideal.span_le, Set.singleton_subset_iff]
    exact hmem
  have hEw := (a3y_pt_le_iff (a3k_ι X c x) (a3k_E X c) w hE hw).mp hle
  rw [a3n_b_specializes_iff] at hEw
  exact a3k_not_mem_range_σ X hdom c hc (a3n_mem_range_σ_of_specializes X c hEw)
#print axioms IntersectionProductScaf_originalDivisor_equation_not_mem

/-- A component dominating the original parameter has the fibre-length Serre multiplicity. -/
theorem IntersectionProductScaf_originalDivisor_serreMult
    (c : ℂ) (hc : c = 0 ∨ c = 1) (x : (a3n_T X).left)
    (w : (a3n_T (a3n_T X)).left) (hw : w ⤳ a3k_ι X c x)
    (hdom : a3n_h X ((a3n_q (a3n_T X)).left w) = genericPoint (g3c_P 1)) :
    a3i_serreMult (a3n_T (a3n_T X)).left (a3k_ι X c x) w (a3k_E X c) =
      ((Module.length ((a3n_T (a3n_T X)).left.presheaf.stalk (a3k_ι X c x))
        (((a3n_T (a3n_T X)).left.presheaf.stalk (a3k_ι X c x)) ⧸
          (a3i_stalkIdeal (a3n_T (a3n_T X)).left (a3k_ι X c x) w ⊔
            a3i_stalkIdeal (a3n_T (a3n_T X)).left (a3k_ι X c x) (a3k_E X c)))).toNat : ℤ) := by
  obtain ⟨r, -, hreg, he⟩ := IntersectionProductScaf_originalDivisor_equation X c x
  have hp := a3q_stalkIdeal_isPrime (a3n_T (a3n_T X)).left hw
  have hnot := IntersectionProductScaf_originalDivisor_equation_not_mem X c hc x w hw hdom r he
  exact IntersectionProductScaf_serreMult_principal_right _ _ w _ r he hreg
    (IntersectionProductScaf_primeQuotient_regular _ r hnot)
#print axioms IntersectionProductScaf_originalDivisor_serreMult

/-- At an original-face component, the prime intersection coefficient is its local fibre length. -/
theorem IntersectionProductScaf_originalDivisor_intersectPrime
    (c : ℂ) (hc : c = 0 ∨ c = 1) (x : (a3n_T X).left)
    (w : (a3n_T (a3n_T X)).left)
    (hx : a3k_ι X c x ∈ a3y_comps w (a3k_E X c))
    (hdom : a3n_h X ((a3n_q (a3n_T X)).left w) = genericPoint (g3c_P 1)) :
    a3i_intersectPrime (a3n_T (a3n_T X)).left w (a3k_E X c) (a3k_ι X c x) =
      ((Module.length ((a3n_T (a3n_T X)).left.presheaf.stalk (a3k_ι X c x))
        (((a3n_T (a3n_T X)).left.presheaf.stalk (a3k_ι X c x)) ⧸
          (a3i_stalkIdeal (a3n_T (a3n_T X)).left (a3k_ι X c x) w ⊔
            a3i_stalkIdeal (a3n_T (a3n_T X)).left (a3k_ι X c x) (a3k_E X c)))).toNat : ℚ) := by
  rw [a3y_intersectPrime_apply]
  erw [ite_eq_left hx,
    IntersectionProductScaf_originalDivisor_serreMult X c hc x w
      (a3y_comps_spec _ _ hx).1 hdom]
  norm_cast
#print axioms IntersectionProductScaf_originalDivisor_intersectPrime

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A prime intersection over a generic subscheme point has its localized quotient coefficient. -/
theorem IntersectionProductScaf_prime_subscheme_coefficient
    (Y : Scheme) [IsNoetherian Y] (J : Y.IdealSheafData) (z : Y)
    (y : (ccm3_primeIdeal Y z ⊔ J).subscheme)
    (hy : Scheme.IdealSheafData.inclusion
      (show J ≤ ccm3_primeIdeal Y z ⊔ J from le_sup_right) y ∈ genericPoints J.subscheme)
    (U : Y.affineOpens) (hU : (ccm3_primeIdeal Y z ⊔ J).subschemeι y ∈ U.1) :
    a2g_fundCycle (ccm3_primeIdeal Y z ⊔ J).subschemeι
      ((ccm3_primeIdeal Y z ⊔ J).subschemeι y) =
      ((Module.length (Y.presheaf.stalk ((ccm3_primeIdeal Y z ⊔ J).subschemeι y))
        ((Y.presheaf.stalk ((ccm3_primeIdeal Y z ⊔ J).subschemeι y)) ⧸
          (a3i_stalkIdeal Y ((ccm3_primeIdeal Y z ⊔ J).subschemeι y) z ⊔
            (J.ideal U).map (Y.presheaf.germ U.1 _ hU).hom))).toNat : ℚ) := by
  classical
  let K := ccm3_primeIdeal Y z ⊔ J
  let k := Scheme.IdealSheafData.inclusion (show J ≤ K from le_sup_right)
  have hk : Function.Injective k := by
    intro a b hab
    apply K.subschemeι.isEmbedding.injective
    have he := congrArg J.subschemeι hab
    simpa only [← Scheme.Hom.comp_apply, Scheme.IdealSheafData.inclusion_subschemeι, k] using he
  have hgen : y ∈ genericPoints K.subscheme :=
    IntersectionProductScaf_component_of_injective k hk y hy
  have hfinite : (genericPoints K.subscheme).Finite := by
    have := a2g_subscheme_noetherianSpace K
    exact genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  rw [IntersectionProductScaf_fundCycle_apply_embedded _ K.subschemeι.isEmbedding.injective
    hfinite y, ite_eq_left hgen]
  have hz : z ⤳ K.subschemeι y := by
    have hs : K.subschemeι y ∈ (K.support : Set Y) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y, rfl⟩
    simp only [K, Scheme.IdealSheafData.support_sup, TopologicalSpace.Closeds.coe_inf,
      ccm3_primeIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      TopologicalSpace.Closeds.coe_mk, Set.mem_inter_iff] at hs
    exact specializes_iff_mem_closure.mpr hs.1
  have he := a3l_ker_stalkMap_subschemeι K y U hU
  rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup,
    a3l_map_primeIdeal_eq_stalkIdeal hz] at he
  rw [← a3l_length_quot_ker _ (K.subschemeι.stalkMap_surjective y) _ he]
#print axioms IntersectionProductScaf_prime_subscheme_coefficient

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Restricting a prime to a generic subscheme point gives its local quotient length. -/
theorem IntersectionProductScaf_prime_restriction_coefficient
    (Y : Scheme) [IsNoetherian Y] (J : Y.IdealSheafData) (z : Y)
    (x : J.subscheme) (hx : x ∈ genericPoints J.subscheme)
    (hz : z ⤳ J.subschemeι x) (U : Y.affineOpens) (hU : J.subschemeι x ∈ U.1) :
    a2g_fundCycle (((ccm3_primeIdeal Y z).comap J.subschemeι).subschemeι) x =
      ((Module.length (Y.presheaf.stalk (J.subschemeι x))
        ((Y.presheaf.stalk (J.subschemeι x)) ⧸
          (a3i_stalkIdeal Y (J.subschemeι x) z ⊔
            (J.ideal U).map (Y.presheaf.germ U.1 _ hU).hom))).toNat : ℚ) := by
  classical
  let K := ccm3_primeIdeal Y z ⊔ J
  have hmem : J.subschemeι x ∈ (K.support : Set Y) := by
    simp only [K, Scheme.IdealSheafData.support_sup, TopologicalSpace.Closeds.coe_inf,
      ccm3_primeIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      TopologicalSpace.Closeds.coe_mk, Set.mem_inter_iff]
    refine ⟨specializes_iff_mem_closure.mp hz, ?_⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  let y : K.subscheme := ⟨J.subschemeι x, hmem⟩
  have he : Scheme.IdealSheafData.inclusion (show J ≤ K from le_sup_right) y = x := by
    apply J.subschemeι.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, Scheme.IdealSheafData.inclusion_subschemeι]
    rfl
  have hc := IntersectionProductScaf_prime_subscheme_coefficient Y J z y (he.symm ▸ hx) U hU
  have hV : (genericPoints ((ccm3_primeIdeal Y z).comap J.subschemeι).subscheme).Finite := by
    have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
    have := a2g_subscheme_noetherianSpace J
    have : IsNoetherian J.subscheme := ⟨⟩
    have := a2g_subscheme_noetherianSpace ((ccm3_primeIdeal Y z).comap J.subschemeι)
    exact genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  change a2g_fundCycle K.subschemeι (J.subschemeι x) = _ at hc
  rw [show K = J.subschemeι.ker ⊔ ccm3_primeIdeal Y z by
    rw [Scheme.IdealSheafData.ker_subschemeι]; exact sup_comm _ _,
    a2g_ker_sup_eq_map_comap, a2g_fundCycle_map,
    IntersectionProductScaf_fundCycle_comp_injective_apply _ _ J.subschemeι.isEmbedding.injective hV] at hc
  exact hc
#print axioms IntersectionProductScaf_prime_restriction_coefficient



set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- At a generic regular-section point the fibre coefficient is the weighted prime-fibre sum. -/
theorem IntersectionProductScaf_regular_section_component_sum_at
    (Y : Scheme) [IsNoetherian Y] (J : Y.IdealSheafData)
    (x : J.subscheme) (hx : x ∈ genericPoints J.subscheme)
    (r : Y.presheaf.stalk (J.subschemeι x))
    (hr : IsSMulRegular (Y.presheaf.stalk (J.subschemeι x)) r)
    (hker : RingHom.ker (J.subschemeι.stalkMap x).hom = Ideal.span {r}) :
    a2g_fundCycle J.subschemeι (J.subschemeι x) =
      ∑ p ∈ (PrimeSpectrum.finite_setOfPred_isMin
        (Y.presheaf.stalk (J.subschemeι x))).toFinset,
        a2g_fundCycle (𝟙 Y) (Y.fromSpecStalk (J.subschemeι x) p) *
          a2g_fundCycle (((ccm3_primeIdeal Y
            (Y.fromSpecStalk (J.subschemeι x) p)).comap J.subschemeι).subschemeι) x := by
  classical
  have hY : (genericPoints Y).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hJ : (genericPoints J.subscheme).Finite := by
    have := a2g_subscheme_noetherianSpace J
    exact genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hc := IntersectionProductScaf_regularFibre_embedded_coefficients J.subschemeι
    (𝟙 Y) Function.injective_id x hx r hr hker hJ hY
  simp only [Category.comp_id] at hc
  change a2g_fundCycle J.subschemeι (J.subschemeι x) = _ at hc
  rw [hc]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (J.subschemeι x)) isOpen_univ
  have hlocal := (a3l_ker_stalkMap_subschemeι J x ⟨U, hU⟩ hxU).symm.trans hker
  have hpideal : a3i_stalkIdeal Y (J.subschemeι x)
      (Y.fromSpecStalk (J.subschemeι x) p) = p.asIdeal :=
    congrArg PrimeSpectrum.asIdeal (a3y_pt_fromSpecStalk (J.subschemeι x) p)
  rw [IntersectionProductScaf_prime_restriction_coefficient Y J _ x hx
    (a3y_specializes_fromSpecStalk (J.subschemeι x) p) ⟨U, hU⟩ hxU,
    hlocal, hpideal, IntersectionProductScaf_quotient_parameter_length]
  rfl
#print axioms IntersectionProductScaf_regular_section_component_sum_at

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A restricted prime cycle has zero coefficient outside the specialization locus of its prime. -/
theorem IntersectionProductScaf_prime_restriction_zero
    (Y : Scheme) [IsNoetherian Y] (J : Y.IdealSheafData) (z : Y) (x : J.subscheme)
    (hz : ¬ z ⤳ J.subschemeι x) :
    a2g_fundCycle (((ccm3_primeIdeal Y z).comap J.subschemeι).subschemeι) x = 0 := by
  classical
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  have := a2g_subscheme_noetherianSpace J
  have : IsNoetherian J.subscheme := ⟨⟩
  have := a2g_subscheme_noetherianSpace ((ccm3_primeIdeal Y z).comap J.subschemeι)
  apply IntersectionProductScaf_fundCycle_apply_of_not_mem_range _
    (genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents)
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap,
    TopologicalSpace.Closeds.coe_preimage]
  change J.subschemeι x ∉ ((ccm3_primeIdeal Y z).support : Set Y)
  simpa only [ccm3_primeIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    TopologicalSpace.Closeds.coe_mk, ← specializes_iff_mem_closure] using hz
#print axioms IntersectionProductScaf_prime_restriction_zero


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A component sum supported on generalizations can be indexed by minimal stalk primes. -/
theorem IntersectionProductScaf_component_sum_fromSpecStalk
    (Y : Scheme) [IsNoetherian Y] (x : Y) (f : Y → ℚ)
    (hf : ∀ z, ¬ z ⤳ x → f z = 0) (hY : (genericPoints Y).Finite) :
    ∑ p ∈ (PrimeSpectrum.finite_setOfPred_isMin (Y.presheaf.stalk x)).toFinset,
      f (Y.fromSpecStalk x p) = ∑ z ∈ hY.toFinset, f z := by
  classical
  apply Finset.sum_bij_ne_zero (fun (p : PrimeSpectrum (Y.presheaf.stalk x)) _ _ => Y.fromSpecStalk x p)
  · intro p hp hn
    apply hY.mem_toFinset.mpr
    exact (IntersectionProductScaf_fromSpecStalk_component_iff Y x p).mpr ((PrimeSpectrum.finite_setOfPred_isMin (Y.presheaf.stalk x)).mem_toFinset.mp hp)
  · intro p hp hn q hq hm he
    exact (Y.fromSpecStalk x).isEmbedding.injective he
  · intro z hz hn
    have hzx : z ⤳ x := by
      by_contra h
      exact hn (hf z h)
    let p := a3y_pt x z hzx
    have he : Y.fromSpecStalk x p = z := a3y_fromSpecStalk_pt x z hzx
    have hp : p ∈ (PrimeSpectrum.finite_setOfPred_isMin (Y.presheaf.stalk x)).toFinset := by
      apply (PrimeSpectrum.finite_setOfPred_isMin (Y.presheaf.stalk x)).mem_toFinset.mpr
      exact (IntersectionProductScaf_fromSpecStalk_component_iff Y x p).mp
        (he.symm ▸ hY.mem_toFinset.mp hz)
    exact ⟨p, hp, he.symm ▸ hn, he⟩
  · intro p hp hn
    rfl
#print axioms IntersectionProductScaf_component_sum_fromSpecStalk



set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The generic regular-section expansion can be indexed by all global components. -/
theorem IntersectionProductScaf_regular_section_global_sum_at
    (Y : Scheme) [IsNoetherian Y] (J : Y.IdealSheafData)
    (x : J.subscheme) (hx : x ∈ genericPoints J.subscheme)
    (r : Y.presheaf.stalk (J.subschemeι x))
    (hr : IsSMulRegular (Y.presheaf.stalk (J.subschemeι x)) r)
    (hker : RingHom.ker (J.subschemeι.stalkMap x).hom = Ideal.span {r})
    (hY : (genericPoints Y).Finite) :
    a2g_fundCycle J.subschemeι (J.subschemeι x) =
      ∑ z ∈ hY.toFinset, a2g_fundCycle (𝟙 Y) z *
        a2g_fundCycle (((ccm3_primeIdeal Y z).comap J.subschemeι).subschemeι) x := by
  rw [IntersectionProductScaf_regular_section_component_sum_at Y J x hx r hr hker]
  refine IntersectionProductScaf_component_sum_fromSpecStalk Y (J.subschemeι x)
    (fun z => a2g_fundCycle (𝟙 Y) z *
      a2g_fundCycle (((ccm3_primeIdeal Y z).comap J.subschemeι).subschemeι) x) ?_ hY
  intro z hz
  rw [IntersectionProductScaf_prime_restriction_zero Y J z x hz, mul_zero]
#print axioms IntersectionProductScaf_regular_section_global_sum_at



set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A regular section with component fibres supported on its generic points has the component cycle expansion. -/
theorem IntersectionProductScaf_regular_section_component_cycle
    (Y : Scheme) [IsNoetherian Y] (J : Y.IdealSheafData)
    (hreg : ∀ x ∈ genericPoints J.subscheme,
      ∃ r : Y.presheaf.stalk (J.subschemeι x),
        IsSMulRegular (Y.presheaf.stalk (J.subschemeι x)) r ∧
        RingHom.ker (J.subschemeι.stalkMap x).hom = Ideal.span {r})
    (hcomponent : ∀ z ∈ genericPoints Y,
      ∀ u ∈ genericPoints ((ccm3_primeIdeal Y z).comap J.subschemeι).subscheme,
        ((ccm3_primeIdeal Y z).comap J.subschemeι).subschemeι u ∈ genericPoints J.subscheme)
    (hY : (genericPoints Y).Finite) :
    a2g_fundCycle (𝟙 J.subscheme) =
      ∑ z ∈ hY.toFinset, a3m_smul (a2g_fundCycle (𝟙 Y) z)
        (a2g_fundCycle (((ccm3_primeIdeal Y z).comap J.subschemeι).subschemeι)) := by
  classical
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  have := a2g_subscheme_noetherianSpace J
  have : IsNoetherian J.subscheme := ⟨⟩
  have hJ : (genericPoints J.subscheme).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  ext x
  rw [a3m_sum_apply]
  by_cases hx : x ∈ genericPoints J.subscheme
  · obtain ⟨r, hr, hker⟩ := hreg x hx
    have hc := IntersectionProductScaf_regular_section_global_sum_at Y J x hx r hr hker hY
    have he := IntersectionProductScaf_fundCycle_comp_injective_apply (𝟙 J.subscheme)
      J.subschemeι J.subschemeι.isEmbedding.injective hJ x
    rw [Category.id_comp] at he
    rw [← he]
    simpa only [a3m_smul_apply] using hc
  · have he := IntersectionProductScaf_fundCycle_apply_embedded (𝟙 J.subscheme)
      Function.injective_id hJ x
    change a2g_fundCycle (𝟙 J.subscheme) x = _ at he
    rw [ite_eq_right hx] at he
    rw [he]
    symm
    apply Finset.sum_eq_zero
    intro z hz
    rw [a3m_smul_apply]
    suffices hzero : a2g_fundCycle (((ccm3_primeIdeal Y z).comap J.subschemeι).subschemeι) x = 0 by
      rw [hzero, mul_zero]
    have := a2g_subscheme_noetherianSpace ((ccm3_primeIdeal Y z).comap J.subschemeι)
    have hV : (genericPoints ((ccm3_primeIdeal Y z).comap J.subschemeι).subscheme).Finite :=
      genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    rw [IntersectionProductScaf_fundCycle_eq_sum _ hV, a3m_sum_apply]
    apply Finset.sum_eq_zero
    intro u hu
    rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right]
    intro he
    exact hx (he ▸ hcomponent z (hY.mem_toFinset.mp hz) u (hV.mem_toFinset.mp hu))
#print axioms IntersectionProductScaf_regular_section_component_cycle

/-- A subscheme embedding has residue-field degree one at every point. -/
theorem IntersectionProductScaf_closed_degree {Y Z : Scheme} (i : Y ⟶ Z)
    [IsClosedImmersion i] (y : Y) : a1p_degree i y = 1 := by
  let _ := (i.residueFieldMap y).hom.toAlgebra
  have hs : Function.Surjective (i.residueFieldMap y) := by
    intro b
    obtain ⟨a, ha⟩ := Y.residue_surjective y b
    obtain ⟨c, hc⟩ := i.stalkMap_surjective y a
    refine ⟨Z.residue (i y) c, ?_⟩
    have he := congrArg (fun f : Z.presheaf.stalk (i y) ⟶ Y.residueField y => f c)
      (Scheme.residue_residueFieldMap i y)
    simpa only [CommRingCat.comp_apply, hc, ha] using he
  let e := RingEquiv.ofBijective (i.residueFieldMap y).hom
    ⟨(i.residueFieldMap y).hom.injective, hs⟩
  change Module.finrank (Z.residueField (i y)) (Y.residueField y) = 1
  rw [Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl _)
    (S₁ := Y.residueField y) (by ext; rfl)]
  exact Module.finrank_self _
#print axioms IntersectionProductScaf_closed_degree

/-- Intersecting a subscheme with an ambient ideal commutes with its embedding.
Source: Hartshorne, *Algebraic Geometry*, II, Exercise 3.11. -/
theorem IntersectionProductScaf_map_intersection {Y Z : Scheme} (i : Y ⟶ Z)
    [IsClosedImmersion i] (P : Y.IdealSheafData) (K : Z.IdealSheafData) :
    (P ⊔ K.comap i).map i = P.map i ⊔ K := by
  conv_lhs => rw [← P.ker_subschemeι, a2g_ker_sup_eq_map_comap]
  rw [← Scheme.IdealSheafData.map_comp, ← Scheme.IdealSheafData.comap_comp,
    ← a2g_ker_sup_eq_map_comap, Scheme.Hom.ker_comp, P.ker_subschemeι]
#print axioms IntersectionProductScaf_map_intersection

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The component expansion of a regular section can be placed in an ambient scheme. -/
theorem IntersectionProductScaf_regular_section_ambient_cycle
    {Y Z : Scheme.{0}} [IsNoetherian Y] (i : Y ⟶ Z) [IsClosedImmersion i]
    (K : Z.IdealSheafData)
    (hreg : ∀ x ∈ genericPoints (K.comap i).subscheme,
      ∃ r : Y.presheaf.stalk ((K.comap i).subschemeι x),
        IsSMulRegular (Y.presheaf.stalk ((K.comap i).subschemeι x)) r ∧
        RingHom.ker ((K.comap i).subschemeι.stalkMap x).hom = Ideal.span {r})
    (hcomponent : ∀ z ∈ genericPoints Y,
      ∀ u ∈ genericPoints ((ccm3_primeIdeal Y z).comap (K.comap i).subschemeι).subscheme,
        ((ccm3_primeIdeal Y z).comap (K.comap i).subschemeι).subschemeι u ∈
          genericPoints (K.comap i).subscheme)
    (hY : (genericPoints Y).Finite) :
    a2g_fundCycle ((K.comap i).subschemeι ≫ i) =
      ∑ z ∈ hY.toFinset, a3m_smul (a2g_fundCycle (𝟙 Y) z)
        (a2g_fundCycle (ccm3_primeIdeal Z (i z) ⊔ K).subschemeι) := by
  let J := K.comap i
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  have := a2g_subscheme_noetherianSpace J
  have : IsNoetherian J.subscheme := ⟨⟩
  have he := congrArg (a1p_pushforward (J.subschemeι ≫ i))
    (IntersectionProductScaf_regular_section_component_cycle Y J hreg hcomponent hY)
  rw [a2g_pushforward_fundCycle, Category.id_comp, a3k_pushforward_sum] at he
  · rw [he]
    apply Finset.sum_congr rfl
    intro z hz
    rw [a3k_pushforward_smul]
    have := a2g_subscheme_noetherianSpace ((ccm3_primeIdeal Y z).comap J.subschemeι)
    rw [a2g_pushforward_fundCycle]
    · congr 1
      rw [← a2g_fundCycle_map, Scheme.IdealSheafData.map_comp,
        ← a2g_ker_sup_eq_map_comap, J.ker_subschemeι, sup_comm,
        IntersectionProductScaf_map_intersection, a2g_map_primeIdeal]
    · intro u hu
      exact IntersectionProductScaf_closed_degree _ _
  · intro x hx
    exact IntersectionProductScaf_closed_degree _ _
#print axioms IntersectionProductScaf_regular_section_ambient_cycle

/-- The support of an embedded fundamental cycle consists exactly of its component images. -/
theorem IntersectionProductScaf_fundCycle_support
    {Y Z : Scheme} [IsLocallyNoetherian Y] (i : Y ⟶ Z) (hi : Function.Injective i)
    (hY : (genericPoints Y).Finite) :
    Function.support (a2g_fundCycle i) = i '' genericPoints Y := by
  ext w
  constructor
  · intro hw
    have hr : w ∈ Set.range i := by
      by_contra hn
      exact hw (IntersectionProductScaf_fundCycle_apply_of_not_mem_range i hY w hn)
    obtain ⟨y, rfl⟩ := hr
    refine ⟨y, ?_, rfl⟩
    by_contra hy
    exact hw ((IntersectionProductScaf_fundCycle_apply_embedded i hi hY y).trans
      (ite_eq_right hy))
  · rintro ⟨y, hy, rfl⟩
    exact IntersectionProductScaf_fundCycle_generic_ne_zero i hi hY y hy
#print axioms IntersectionProductScaf_fundCycle_support

/-- A component sum can be indexed by the support of its embedded fundamental cycle. -/
theorem IntersectionProductScaf_fundCycle_component_sum
    {Y Z Q : Scheme.{0}} [IsNoetherian Y] [IsNoetherian Z]
    (i : Y ⟶ Z) (hi : Function.Injective i) (hY : (genericPoints Y).Finite)
    (F : Z → AlgebraicCycle Q ℚ) :
    ∑ z ∈ hY.toFinset, a3m_smul (a2g_fundCycle (𝟙 Y) z) (F (i z)) =
      ∑ w ∈ (a3m_support_finite (a2g_fundCycle i)).toFinset,
        a3m_smul (a2g_fundCycle i w) (F w) := by
  have hs := IntersectionProductScaf_fundCycle_support i hi hY
  have hc (z : Y) : a2g_fundCycle i (i z) = a2g_fundCycle (𝟙 Y) z := by
    have h := IntersectionProductScaf_fundCycle_comp_injective_apply (𝟙 Y) i hi hY z
    simpa only [Category.id_comp] using h
  apply Finset.sum_bij (fun z _ => i z)
  · intro z hz
    apply (a3m_support_finite (a2g_fundCycle i)).mem_toFinset.mpr
    rw [hs]
    exact ⟨z, hY.mem_toFinset.mp hz, rfl⟩
  · intro z hz w hw he
    exact hi he
  · intro w hw
    have h := (a3m_support_finite (a2g_fundCycle i)).mem_toFinset.mp hw
    rw [hs] at h
    obtain ⟨z, hz, rfl⟩ := h
    exact ⟨z, hY.mem_toFinset.mpr hz, rfl⟩
  · intro z hz
    rw [hc]
#print axioms IntersectionProductScaf_fundCycle_component_sum

/-- An ambient intersection coefficient is its inverse-image coefficient on the section. -/
theorem IntersectionProductScaf_section_intersection_apply
    {F Z : Scheme} [IsNoetherian F] (j : F ⟶ Z) [IsClosedImmersion j]
    (I : Z.IdealSheafData) (x : F) :
    a2g_fundCycle (I ⊔ j.ker).subschemeι (j x) =
      a2g_fundCycle (I.comap j).subschemeι x := by
  have := a2g_subscheme_noetherianSpace (I.comap j)
  have hV : (genericPoints (I.comap j).subscheme).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  rw [sup_comm, a2g_ker_sup_eq_map_comap, a2g_fundCycle_map]
  exact IntersectionProductScaf_fundCycle_comp_injective_apply _ j j.isEmbedding.injective hV x
#print axioms IntersectionProductScaf_section_intersection_apply

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A regular section expands in the scheme-theoretic fibres of the ambient family components. -/
theorem IntersectionProductScaf_regular_section_fibre_cycle
    {F Z : Scheme.{0}} [IsNoetherian F] [IsNoetherian Z]
    (j : F ⟶ Z) [IsClosedImmersion j] (I : Z.IdealSheafData)
    (hreg : ∀ x ∈ genericPoints (j.ker.comap I.subschemeι).subscheme,
      ∃ r : I.subscheme.presheaf.stalk ((j.ker.comap I.subschemeι).subschemeι x),
        IsSMulRegular (I.subscheme.presheaf.stalk ((j.ker.comap I.subschemeι).subschemeι x)) r ∧
        RingHom.ker ((j.ker.comap I.subschemeι).subschemeι.stalkMap x).hom = Ideal.span {r})
    (hcomponent : ∀ z ∈ genericPoints I.subscheme,
      ∀ u ∈ genericPoints ((ccm3_primeIdeal I.subscheme z).comap
        (j.ker.comap I.subschemeι).subschemeι).subscheme,
      ((ccm3_primeIdeal I.subscheme z).comap
        (j.ker.comap I.subschemeι).subschemeι).subschemeι u ∈
          genericPoints (j.ker.comap I.subschemeι).subscheme) :
    a2g_fundCycle (I.comap j).subschemeι =
      ∑ w ∈ (a3m_support_finite (a2g_fundCycle I.subschemeι)).toFinset,
        a3m_smul (a2g_fundCycle I.subschemeι w)
          (a2g_fundCycle ((ccm3_primeIdeal Z w).comap j).subschemeι) := by
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have := a2g_subscheme_noetherianSpace I
  have : IsNoetherian I.subscheme := ⟨⟩
  have hY : (genericPoints I.subscheme).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have he := IntersectionProductScaf_regular_section_ambient_cycle I.subschemeι j.ker
    hreg hcomponent hY
  rw [IntersectionProductScaf_fundCycle_component_sum I.subschemeι
    I.subschemeι.isEmbedding.injective hY
    (fun w => a2g_fundCycle (ccm3_primeIdeal Z w ⊔ j.ker).subschemeι)] at he
  have he' : a2g_fundCycle (I ⊔ j.ker).subschemeι =
      ∑ w ∈ (a3m_support_finite (a2g_fundCycle I.subschemeι)).toFinset,
        a3m_smul (a2g_fundCycle I.subschemeι w)
          (a2g_fundCycle (ccm3_primeIdeal Z w ⊔ j.ker).subschemeι) := by
    conv_lhs => rw [← I.ker_subschemeι, a2g_ker_sup_eq_map_comap, a2g_fundCycle_map]
    exact he
  ext x
  have hx := congrArg (fun c : AlgebraicCycle Z ℚ => c (j x)) he'
  rw [IntersectionProductScaf_section_intersection_apply, a3m_sum_apply] at hx
  rw [a3m_sum_apply]
  refine hx.trans (Finset.sum_congr rfl ?_)
  intro w hw
  rw [a3m_smul_apply, a3m_smul_apply, IntersectionProductScaf_section_intersection_apply]
#print axioms IntersectionProductScaf_regular_section_fibre_cycle

/-- A prime section fibre can be computed after embedding its ambient subscheme. -/
theorem IntersectionProductScaf_prime_section_ambient
    {Y Z : Scheme.{0}} (i : Y ⟶ Z) [IsClosedImmersion i]
    (K : Z.IdealSheafData) (z : Y) :
    a2g_fundCycle ((((ccm3_primeIdeal Y z).comap (K.comap i).subschemeι).subschemeι) ≫
      (K.comap i).subschemeι ≫ i) =
      a2g_fundCycle (ccm3_primeIdeal Z (i z) ⊔ K).subschemeι := by
  rw [← a2g_fundCycle_map, Scheme.IdealSheafData.map_comp,
    ← a2g_ker_sup_eq_map_comap, (K.comap i).ker_subschemeι, sup_comm,
    IntersectionProductScaf_map_intersection, a2g_map_primeIdeal]
#print axioms IntersectionProductScaf_prime_section_ambient


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every scheme point has a component generic point as a generalization. -/
theorem IntersectionProductScaf_exists_component_generalization
    (Y : Scheme) (x : Y) : ∃ z ∈ genericPoints Y, z ⤳ x := by
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({x} : Set Y)) isIrreducible_singleton.closure
  let z := hC.1.genericPoint
  have hz : closure ({z} : Set Y) = C :=
    hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
  refine ⟨z, ?_, ?_⟩
  · change closure ({z} : Set Y) ∈ irreducibleComponents Y
    rwa [hz]
  · apply specializes_iff_mem_closure.mpr
    rw [hz]
    exact hsub (subset_closure (Set.mem_singleton x))
#print axioms IntersectionProductScaf_exists_component_generalization


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Equal dimensions of all component fibres prevent non-generic contributions to the section. -/
theorem IntersectionProductScaf_section_components_of_equal_height
    (Y : Over (Spec ↧ℂ)) [LocallyOfFiniteType Y.hom] (J : Y.left.IdealSheafData)
    (d : ℕ∞)
    (hheight : ∀ z ∈ genericPoints Y.left,
      ∀ u ∈ genericPoints ((ccm3_primeIdeal Y.left z).comap J.subschemeι).subscheme,
        height (J.subschemeι (((ccm3_primeIdeal Y.left z).comap J.subschemeι).subschemeι u)) = d) :
    ∀ z ∈ genericPoints Y.left,
      ∀ u ∈ genericPoints ((ccm3_primeIdeal Y.left z).comap J.subschemeι).subscheme,
        ((ccm3_primeIdeal Y.left z).comap J.subschemeι).subschemeι u ∈ genericPoints J.subscheme := by
  intro z hz u hu
  let w := ((ccm3_primeIdeal Y.left z).comap J.subschemeι).subschemeι u
  obtain ⟨v, hv, hvw⟩ := IntersectionProductScaf_exists_component_generalization J.subscheme w
  obtain ⟨z', hz', hzv⟩ := IntersectionProductScaf_exists_component_generalization Y.left
    (J.subschemeι v)
  let P := (ccm3_primeIdeal Y.left z').comap J.subschemeι
  have hmem : v ∈ (P.support : Set J.subscheme) := by
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    change J.subschemeι v ∈ ((ccm3_primeIdeal Y.left z').support : Set Y.left)
    simpa only [ccm3_primeIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      TopologicalSpace.Closeds.coe_mk] using specializes_iff_mem_closure.mp hzv
  let t : P.subscheme := ⟨v, hmem⟩
  obtain ⟨t', ht', htt⟩ := IntersectionProductScaf_exists_component_generalization P.subscheme t
  have htv : P.subschemeι t' ⤳ v := htt.map P.subschemeι.continuous
  have htw : J.subschemeι (P.subschemeι t') ⤳ J.subschemeι w :=
    (htv.trans hvw).map J.subschemeι.continuous
  have he : J.subschemeι (P.subschemeι t') = J.subschemeι w :=
    IntersectionProductScaf_specialization_eq_of_height Y htw
      ((hheight z' hz' t' ht').trans (hheight z hz u hu).symm)
  have he' : P.subschemeι t' = w := J.subschemeι.isEmbedding.injective he
  have hwv : w ⤳ v := he' ▸ htv
  have hvw' : v = w := (hvw.antisymm hwv).eq
  change w ∈ genericPoints J.subscheme
  exact hvw' ▸ hv
#print axioms IntersectionProductScaf_section_components_of_equal_height

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Uniform dimensions of ambient prime fibres give generic support on the intrinsic section. -/
theorem IntersectionProductScaf_section_components_of_fibre_height
    (Z : Over (Spec ↧ℂ)) [LocallyOfFiniteType Z.hom] [IsNoetherian Z.left]
    {F : Scheme.{0}} [IsNoetherian F] (j : F ⟶ Z.left) [IsClosedImmersion j]
    (I : Z.left.IdealSheafData) (d : ℕ∞)
    (hheight : ∀ w, a2g_fundCycle I.subschemeι w ≠ 0 → ∀ x,
      a2g_fundCycle (((ccm3_primeIdeal Z.left w).comap j).subschemeι) x ≠ 0 →
        height x = d) :
    ∀ z ∈ genericPoints I.subscheme,
      ∀ u ∈ genericPoints ((ccm3_primeIdeal I.subscheme z).comap
        (j.ker.comap I.subschemeι).subschemeι).subscheme,
      ((ccm3_primeIdeal I.subscheme z).comap
        (j.ker.comap I.subschemeι).subschemeι).subschemeι u ∈
          genericPoints (j.ker.comap I.subschemeι).subscheme := by
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have := a2g_subscheme_noetherianSpace I
  have : IsNoetherian I.subscheme := ⟨⟩
  let Y : Over (Spec ↧ℂ) := Over.mk (I.subschemeι ≫ Z.hom)
  have : LocallyOfFiniteType Y.hom := inferInstanceAs
    (LocallyOfFiniteType (I.subschemeι ≫ Z.hom))
  apply IntersectionProductScaf_section_components_of_equal_height Y
    (j.ker.comap I.subschemeι) d
  intro z hz u hu
  let J := j.ker.comap I.subschemeι
  let P := (ccm3_primeIdeal I.subscheme z).comap J.subschemeι
  have := a2g_subscheme_noetherianSpace J
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  have : IsNoetherian J.subscheme := ⟨⟩
  have := a2g_subscheme_noetherianSpace P
  have : IsLocallyNoetherian P.subscheme := LocallyOfFiniteType.isLocallyNoetherian P.subschemeι
  have hP : (genericPoints P.subscheme).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hI : (genericPoints I.subscheme).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let k := P.subschemeι ≫ J.subschemeι ≫ I.subschemeι
  have hk : Function.Injective k := k.isEmbedding.injective
  have hn := IntersectionProductScaf_fundCycle_generic_ne_zero k hk hP u hu
  rw [IntersectionProductScaf_prime_section_ambient] at hn
  have hr : I.subschemeι (J.subschemeι (P.subschemeι u)) ∈ Set.range j := by
    have hm := (P.subschemeι u).property
    change J.subschemeι (P.subschemeι u) ∈ (J.support : Set I.subscheme) at hm
    rw [Scheme.IdealSheafData.support_comap] at hm
    change I.subschemeι (J.subschemeι (P.subschemeι u)) ∈ (j.ker.support : Set Z.left) at hm
    rwa [Scheme.Hom.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq] at hm
  obtain ⟨x, hx⟩ := hr
  change a2g_fundCycle (ccm3_primeIdeal Z.left (I.subschemeι z) ⊔ j.ker).subschemeι
    (I.subschemeι (J.subschemeι (P.subschemeι u))) ≠ 0 at hn
  rw [← hx, IntersectionProductScaf_section_intersection_apply] at hn
  have hd := hheight (I.subschemeι z)
    (IntersectionProductScaf_fundCycle_generic_ne_zero I.subschemeι
      I.subschemeι.isEmbedding.injective hI z hz) x hn
  have he := congrArg height hx
  rw [IntersectionProductScaf_finite_height j,
    IntersectionProductScaf_finite_height I.subschemeι] at he
  exact he.symm.trans hd
#print axioms IntersectionProductScaf_section_components_of_fibre_height


end OriginalDivisorEquations

end HodgeLean.Adapters
