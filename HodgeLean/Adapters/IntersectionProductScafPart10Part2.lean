module

public import HodgeLean.Adapters.IntersectionProductScafPart10Part1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart10Part2.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {X} {n : ℕ}

section OriginalDivisorEquations
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
set_option maxHeartbeats 400000 in
/-- The quotient by the two stalk primes has the intrinsic length of their intersection subscheme. -/
theorem IntersectionProductScaf_primeIntersection_quotient_length
    (Y : Scheme) [IsLocallyNoetherian Y] (u v : Y)
    (y : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) :
    Module.length (Y.presheaf.stalk ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι y))
      (Y.presheaf.stalk ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι y) ⧸
        (a3i_stalkIdeal Y ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι y) u ⊔
          a3i_stalkIdeal Y ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι y) v)) =
      ccm11_intersectionLength Y (ccm3_primeIdeal Y u) (ccm3_primeIdeal Y v) y := by
  obtain ⟨hu, hv⟩ := a3l_specializes_of_subscheme u v y
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι y)) isOpen_univ
  have hker := a3l_ker_stalkMap_subschemeι _ y ⟨U, hU⟩ hzU
  rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup,
    a3l_map_primeIdeal_eq_stalkIdeal hu, a3l_map_primeIdeal_eq_stalkIdeal hv] at hker
  exact a3l_length_quot_ker _
    ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι.stalkMap_surjective y) _ hker
#print axioms IntersectionProductScaf_primeIntersection_quotient_length

/-- At a common specialization, the original endpoint multiplicity is a local quotient length. -/
theorem IntersectionProductScaf_originalDivisor_serreMult_at
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w z : (a3n_T (a3n_T X)).left)
    (hw : w ⤳ z) (hE : a3k_E X c ⤳ z)
    (hdom : a3n_h X ((a3n_q (a3n_T X)).left w) = genericPoint (g3c_P 1)) :
    a3i_serreMult (a3n_T (a3n_T X)).left z w (a3k_E X c) =
      ((Module.length ((a3n_T (a3n_T X)).left.presheaf.stalk z)
        (((a3n_T (a3n_T X)).left.presheaf.stalk z) ⧸
          (a3i_stalkIdeal (a3n_T (a3n_T X)).left z w ⊔
            a3i_stalkIdeal (a3n_T (a3n_T X)).left z (a3k_E X c)))).toNat : ℤ) := by
  rw [IntersectionProductScaf_originalDivisor_generic] at hE
  obtain ⟨x, rfl⟩ := a3k_ι_cl X c _ z hE
  exact IntersectionProductScaf_originalDivisor_serreMult X c hc x w hw hdom
#print axioms IntersectionProductScaf_originalDivisor_serreMult_at

/-- The local intersection multiplicity along an original face equals the intrinsic fibre length. -/
theorem IntersectionProductScaf_originalDivisor_intersectionLength
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w : (a3n_T (a3n_T X)).left)
    (hdom : a3n_h X ((a3n_q (a3n_T X)).left w) = genericPoint (g3c_P 1))
    (y : (ccm3_primeIdeal (a3n_T (a3n_T X)).left w ⊔
      ccm3_primeIdeal (a3n_T (a3n_T X)).left (a3k_E X c)).subscheme) :
    a3i_serreMult (a3n_T (a3n_T X)).left
      ((ccm3_primeIdeal (a3n_T (a3n_T X)).left w ⊔
        ccm3_primeIdeal (a3n_T (a3n_T X)).left (a3k_E X c)).subschemeι y) w (a3k_E X c) =
      ((ccm11_intersectionLength (a3n_T (a3n_T X)).left
        (ccm3_primeIdeal (a3n_T (a3n_T X)).left w)
        (ccm3_primeIdeal (a3n_T (a3n_T X)).left (a3k_E X c)) y).toNat : ℤ) := by
  have : IsLocallyNoetherian (a3n_T (a3n_T X)).left :=
    LocallyOfFiniteType.isLocallyNoetherian (a3n_T (a3n_T X)).hom
  obtain ⟨hw, hE⟩ := a3l_specializes_of_subscheme w (a3k_E X c) y
  rw [IntersectionProductScaf_originalDivisor_serreMult_at X c hc w _ hw hE hdom,
    IntersectionProductScaf_primeIntersection_quotient_length]
#print axioms IntersectionProductScaf_originalDivisor_intersectionLength

/-- The original-face intersection of a dominating prime cycle is the fundamental intersection cycle. -/
theorem IntersectionProductScaf_originalDivisor_prime_fundCycle
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w : (a3n_T (a3n_T X)).left)
    (hdom : a3n_h X ((a3n_q (a3n_T X)).left w) = genericPoint (g3c_P 1)) :
    a3i_intersectPrime (a3n_T (a3n_T X)).left w (a3k_E X c) =
      a2g_fundCycle ((ccm3_primeIdeal (a3n_T (a3n_T X)).left w ⊔
        ccm3_primeIdeal (a3n_T (a3n_T X)).left (a3k_E X c)).subschemeι) := by
  unfold a3i_intersectPrime a2g_fundCycle
  apply finsum_congr
  intro y
  split_ifs
  · rw [IntersectionProductScaf_originalDivisor_intersectionLength X c hc w hdom y]
    congr 1
  · rfl
#print axioms IntersectionProductScaf_originalDivisor_prime_fundCycle

/-- Projecting an original-face intersection of a dominating prime gives its scheme-theoretic fibre cycle. -/
theorem IntersectionProductScaf_originalDivisor_prime_fibre
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w : (a3n_T (a3n_T X)).left)
    (hdom : a3n_h X ((a3n_q (a3n_T X)).left w) = genericPoint (g3c_P 1)) :
    a1p_pushforward (a3k_ρ X)
      (a3i_intersectPrime (a3n_T (a3n_T X)).left w (a3k_E X c)) =
      a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
        (a3k_ι X c)).subschemeι) := by
  letI := IntersectionProductScaf_originalSection_isClosedImmersion X c
  rw [IntersectionProductScaf_originalDivisor_prime_fundCycle X c hc w hdom,
    IntersectionProductScaf_originalDivisor_generic, ← a2g_ker_eq_primeIdeal,
    sup_comm, a2g_ker_sup_eq_map_comap, a2g_fundCycle_map]
  have : IsLocallyNoetherian (a3n_T X).left := LocallyOfFiniteType.isLocallyNoetherian (a3n_T X).hom
  have : IsNoetherian (a3n_T X).left := ⟨⟩
  have : IsLocallyNoetherian (a3n_T X).left := LocallyOfFiniteType.isLocallyNoetherian (a3n_T X).hom
  have : IsNoetherian (a3n_T X).left := ⟨⟩
  have := a2g_subscheme_noetherianSpace
    ((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap (a3k_ι X c))
  rw [a2g_pushforward_fundCycle]
  · rw [Category.assoc, a3k_ι_ρ, Category.comp_id]
  · intro y hy
    simp only [Scheme.Hom.comp_apply]
    exact a3k_degree_r_i _ _ (a3k_ι_ρ X c) _
#print axioms IntersectionProductScaf_originalDivisor_prime_fibre

/-- A prime fibre coefficient equals the original-divisor intersection coefficient at its section image. -/
theorem IntersectionProductScaf_originalDivisor_prime_fibre_apply
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w : (a3n_T (a3n_T X)).left)
    (hdom : a3n_h X ((a3n_q (a3n_T X)).left w) = genericPoint (g3c_P 1))
    (x : (a3n_T X).left) :
    a3i_intersectPrime (a3n_T (a3n_T X)).left w (a3k_E X c) (a3k_ι X c x) =
      a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
        (a3k_ι X c)).subschemeι) x := by
  let := IntersectionProductScaf_originalSection_isClosedImmersion X c
  rw [IntersectionProductScaf_originalDivisor_prime_fundCycle X c hc w hdom,
    IntersectionProductScaf_originalDivisor_generic, ← a2g_ker_eq_primeIdeal,
    sup_comm, a2g_ker_sup_eq_map_comap, a2g_fundCycle_map]
  have : IsLocallyNoetherian (a3n_T X).left := LocallyOfFiniteType.isLocallyNoetherian (a3n_T X).hom
  have : IsNoetherian (a3n_T X).left := ⟨⟩
  have := a2g_subscheme_noetherianSpace
    ((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap (a3k_ι X c))
  exact IntersectionProductScaf_fundCycle_comp_injective_apply _ _
    (a3k_ι X c).isEmbedding.injective
    (genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents) x
#print axioms IntersectionProductScaf_originalDivisor_prime_fibre_apply


/-- Original-face intersection is linear in the scheme-theoretic fibres of dominating prime members. -/
theorem IntersectionProductScaf_originalDivisor_cycle_fibres
    (c : ℂ) (hc : c = 0 ∨ c = 1)
    (W : AlgebraicCycle (a3n_T (a3n_T X)).left ℚ)
    (S : Finset (a3n_T (a3n_T X)).left) (hS : ∀ w ∉ S, W w = 0)
    (hdom : ∀ w, W w ≠ 0 →
      a3n_h X ((a3n_q (a3n_T X)).left w) = genericPoint (g3c_P 1)) :
    a1p_pushforward (a3k_ρ X)
      (a3i_intersect (a3n_T (a3n_T X)).left W
        (Function.locallyFinsuppWithin.single (a3k_E X c) 1)) =
      ∑ w ∈ S, a3m_smul (W w)
        (a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
          (a3k_ι X c)).subschemeι)) := by
  classical
  rw [a3k_intersect_single_eq_sum _ W _ S hS, a3k_pushforward_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [a3k_pushforward_smul]
  by_cases hzero : W w = 0
  · ext z
    simp only [a3m_smul_apply, hzero, zero_mul]
  · rw [IntersectionProductScaf_originalDivisor_prime_fibre X c hc w (hdom w hzero)]
#print axioms IntersectionProductScaf_originalDivisor_cycle_fibres


/-- The pushed prime square family is the fundamental cycle of its extended ideal, with degree. -/
theorem IntersectionProductScaf_squareFamily_fundCycle
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) :
    (IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1)) =
      a3m_smul (a1p_degree (a3h_G (a3h_πO X hfin)).left y : ℚ)
        (a2g_fundCycle (IntersectionProductScaf_squarePrimeIdeal M a hfin y).subschemeι) := by
  rw [IntersectionProductScaf_theta₁_push_single]
  congr 1
  exact IntersectionProductScaf_openFamilyCycle_eq_fundCycle
    (IntersectionProductScaf_familyInclusion (a3n_T X) M)
    (IntersectionProductScaf_familyMap₁ X hfin M)
    ((a3h_G (a3h_πO X hfin)).left y)
#print axioms IntersectionProductScaf_squareFamily_fundCycle

/-- Original faces of the actual square family are the weighted prime-component fibre sums. -/
theorem IntersectionProductScaf_squareFamily_original_fibres
    {n : ℕ} (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    let W := (IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))
    a1p_pushforward (a3k_ρ X)
      (a3i_intersect (a3n_T (a3n_T X)).left W
        (Function.locallyFinsuppWithin.single (a3k_E X c) 1)) =
      ∑ w ∈ (a3m_support_finite W).toFinset, a3m_smul (W w)
        (a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
          (a3k_ι X c)).subschemeι)) := by
  intro W
  apply IntersectionProductScaf_originalDivisor_cycle_fibres X c hc W
  · intro w hw
    simpa using hw
  · intro w hw
    exact IntersectionProductScaf_theta₁_dom_t_of_generalizing X hfin M
      (IntersectionProductScaf_familyMap₁_generalizing X hfin M hn) y hy w hw
#print axioms IntersectionProductScaf_squareFamily_original_fibres

/-- Each parameter section has a regular principal equation in the ambient stalk. -/
theorem IntersectionProductScaf_sectionDivisor_equation (c : ℂ) (x : X.left) :
    ∃ r : (a3n_T X).left.presheaf.stalk (a3n_σ X c x),
      r ∈ IsLocalRing.maximalIdeal _ ∧
      IsSMulRegular ((a3n_T X).left.presheaf.stalk (a3n_σ X c x)) r ∧
      a3i_stalkIdeal (a3n_T X).left (a3n_σ X c x)
        (a3n_σ X c (genericPoint X.left)) = Ideal.span {r} := by
  obtain ⟨r, hm, hr, he⟩ := a3n_ker_g X c x
  refine ⟨r, hm, hr, ?_⟩
  rw [a3n_stalkIdeal_σ X c x _ (genericPoint_specializes x),
    a3c_stalkIdeal_genericPoint]
  exact he
#print axioms IntersectionProductScaf_sectionDivisor_equation

/-- A generator of a parameter-section ideal has order one at its generic point. -/
theorem IntersectionProductScaf_section_generator_order
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ)
    (r : (a3n_T X).left.presheaf.stalk (a3n_σ X c (genericPoint X.left)))
    (hr : r ≠ 0)
    (he : a3i_stalkIdeal (a3n_T X).left (a3n_σ X c (genericPoint X.left))
      (a3n_σ X c (genericPoint X.left)) = Ideal.span {r}) :
    (a3n_T X).left.ord
      (algebraMap ((a3n_T X).left.presheaf.stalk (a3n_σ X c (genericPoint X.left)))
        (a3n_T X).left.functionField r) (a3n_σ X c (genericPoint X.left)) = 1 := by
  have : IsLocallyNoetherian (a3n_T X).left :=
    LocallyOfFiniteType.isLocallyNoetherian (a3n_T X).hom
  let R := (a3n_T X).left.presheaf.stalk (a3n_σ X c (genericPoint X.left))
  have : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
    isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
  rw [a3y_ord_algebraMap _ (a3k_coheight_σ_generic X c) r hr,
    Ring.ord, ← he, a3c_stalkIdeal_self, Module.length_eq_one]
  rfl
#print axioms IntersectionProductScaf_section_generator_order

section ParameterCoordinateRatio
open MvPolynomial HomogeneousLocalization
open AlgebraicGeometry.ComplexProjectiveSpace
attribute [local instance] MvPolynomial.gradedAlgebra
/-- On the overlap of the two affine opens, the chosen rational function has the coordinate ratio. -/
theorem IntersectionProductScaf_parameter_ratio_mul
    (x : g3c_P 1)
    (h0 : x ∈ Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 0))
    (hg : x ∈ Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 1 - MvPolynomial.X 0)) :
    ((g3c_P 1).presheaf.germ _ x hg a3m_T0) *
      (((g3c_P 1).presheaf.germ _ x h0 a3k_S1) - 1) =
      (g3c_P 1).presheaf.germ _ x h0 a3k_S1 := by
  have hs : ((g3c_P 1).presheaf.germ _ x h0 a3k_S1) - 1 =
      (g3c_P 1).presheaf.germ _ x h0 (a3k_Sg a3m_g_mem) := by
    rw [a3k_Sg_sub, map_sub, map_one]
  rw [hs]
  apply (Proj.stalkIso' (UniversalGrading.{0} 1) x).injective
  rw [map_mul, a3m_germ_T0, a3k_germ_Sg, a3k_S1, a3k_germ_Sg]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul]
  simp only [a3m_tz, Away.isLocalizationElem, Away.mk]
  erw [HomogeneousLocalization.map_mk, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  ring
#print axioms IntersectionProductScaf_parameter_ratio_mul
/-- The parameter in the function field is the affine coordinate divided by its shift by one. -/
theorem IntersectionProductScaf_parameter_rational_expression :
    a3m_t1 =
      ((g3c_P 1).presheaf.germ _ (genericPoint (g3c_P 1))
        a3k_generic_mem_basicOpen a3k_S1) /
      (((g3c_P 1).presheaf.germ _ (genericPoint (g3c_P 1))
        a3k_generic_mem_basicOpen a3k_S1) - 1) := by
  have hu := (a3k_isUnit_germ_Sg a3m_g_mem _ a3k_generic_mem_basicOpen).mpr
    a3m_genericPoint_mem
  rw [a3k_Sg_sub, map_sub, map_one] at hu
  apply (eq_div_iff hu.ne_zero).mpr
  exact IntersectionProductScaf_parameter_ratio_mul _ a3k_generic_mem_basicOpen
    a3m_genericPoint_mem
#print axioms IntersectionProductScaf_parameter_rational_expression
/-- Evaluation at a parameter value has the expected principal ideal in the affine chart. -/
theorem IntersectionProductScaf_parameter_evaluation_kernel (c : ℂ) :
    RingHom.ker (a3n_evc c) = Ideal.span
      {a3n_chartEquiv 0 (Polynomial.X - Polynomial.C c)} := by
  change (RingHom.ker (Polynomial.evalRingHom c)).comap
    (a3n_chartEquiv 0).symm.toRingEquiv.toRingHom = _
  rw [Polynomial.ker_evalRingHom]
  calc
    _ = (Ideal.span {Polynomial.X - Polynomial.C c}).map
        (a3n_chartEquiv 0).toRingEquiv.toRingHom :=
      (Ideal.map_comap_of_equiv (a3n_chartEquiv 0).toRingEquiv).symm
    _ = _ := by rw [Ideal.map_span, Set.image_singleton]; rfl
#print axioms IntersectionProductScaf_parameter_evaluation_kernel
/-- Pullback of the parameter is computed from the affine coordinate germ at any chart point. -/
theorem IntersectionProductScaf_parameter_pullback_expression
    {Y : Scheme.{0}} [IsIntegral Y] (h : Y ⟶ g3c_P 1)
    (hgen : h (genericPoint Y) = genericPoint (g3c_P 1))
    (x : Y) (hx : h x ∈ Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 0)) :
    a3m_pullbackFF h hgen a3m_t1 =
      algebraMap (Y.presheaf.stalk x) Y.functionField
        (h.stalkMap x ((g3c_P 1).presheaf.germ _ (h x) hx a3k_S1)) /
      (algebraMap (Y.presheaf.stalk x) Y.functionField
        (h.stalkMap x ((g3c_P 1).presheaf.germ _ (h x) hx a3k_S1)) - 1) := by
  let ψ : (g3c_P 1).functionField →+* Y.functionField :=
    ((g3c_P 1).presheaf.stalkSpecializes (a3m_specializes_genericPoint h hgen) ≫
      h.stalkMap (genericPoint Y)).hom
  have he : ψ ((g3c_P 1).presheaf.germ _ (genericPoint (g3c_P 1))
      a3k_generic_mem_basicOpen a3k_S1) =
      algebraMap (Y.presheaf.stalk x) Y.functionField
        (h.stalkMap x ((g3c_P 1).presheaf.germ _ (h x) hx a3k_S1)) := by
    apply a3m_pullbackFF_eq h hgen _ x _
    exact TopCat.Presheaf.germ_stalkSpecializes_apply (g3c_P 1).presheaf hx
      (genericPoint_specializes (h x)) a3k_S1
  change ψ a3m_t1 = _
  rw [IntersectionProductScaf_parameter_rational_expression, map_div₀, map_sub, map_one, he]
#print axioms IntersectionProductScaf_parameter_pullback_expression
/-- The point-section ideal restricts to the kernel of affine-chart evaluation. -/
theorem IntersectionProductScaf_parameter_point_chart_kernel (c : ℂ) :
    (a3n_pt c).ker.comap (a3m_Pnκ 1 0) =
      (Spec.map (CommRingCat.ofHom (a3n_evc c))).ker := by
  have : IsClosedImmersion (a3n_pt c ≫ a3n_P1.hom) := by
    change IsClosedImmersion (a3n_pt c ≫ ProjectiveSpace.toBase (Fin 2) (Spec ↧ℂ))
    rw [a3n_pt_toBase]
    infer_instance
  have : IsClosedImmersion (a3n_pt c) := IsClosedImmersion.of_comp _ a3n_P1.hom
  have H : IsPullback (Spec.map (CommRingCat.ofHom (a3n_evc c)))
      (𝟙 (Spec ↧ℂ)) (a3m_Pnκ 1 0) (a3n_pt c) :=
    IsPullback.of_vert_isIso_mono ⟨by simp [a3n_pt]⟩
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
#print axioms IntersectionProductScaf_parameter_point_chart_kernel
/-- The ideal of a spectrum-map kernel is the ring kernel transported to global sections. -/
theorem IntersectionProductScaf_spec_kernel_ideal
    {R S : CommRingCat.{0}} (f : R ⟶ S) :
    (Spec.map f).ker.ideal ⟨⊤, isAffineOpen_top _⟩ =
      (RingHom.ker f.hom).map (Scheme.ΓSpecIso R).inv.hom := by
  rw [Scheme.Hom.ker_apply]
  change RingHom.ker (Spec.map f).appTop.hom = _
  rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv]
  change RingHom.ker (((Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom).hom) = _
  rw [Scheme.ΓSpecIso_naturality]
  change (RingHom.ker f.hom).comap (Scheme.ΓSpecIso R).hom.hom = _
  have he := Ideal.map_comap_of_equiv (I := RingHom.ker f.hom)
    (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm
  exact he.symm
#print axioms IntersectionProductScaf_spec_kernel_ideal
/-- The projective point ideal is generated by the shifted coordinate on its affine chart. -/
theorem IntersectionProductScaf_parameter_point_chart_ideal (c : ℂ) :
    ((a3n_pt c).ker.comap (a3m_Pnκ 1 0)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {((Scheme.ΓSpecIso (a3m_PnT 1 0)).inv
        (a3n_chartEquiv 0 (Polynomial.X - Polynomial.C c)))} := by
  rw [IntersectionProductScaf_parameter_point_chart_kernel,
    IntersectionProductScaf_spec_kernel_ideal]
  change (RingHom.ker (a3n_evc c)).map (Scheme.ΓSpecIso (a3m_PnT 1 0)).inv.hom = _
  rw [IntersectionProductScaf_parameter_evaluation_kernel, Ideal.map_span, Set.image_singleton]
#print axioms IntersectionProductScaf_parameter_point_chart_ideal
/-- On the projective affine open, the point ideal has the shifted-coordinate equation. -/
theorem IntersectionProductScaf_parameter_point_open_ideal (c : ℂ) :
    (a3n_pt c).ker.ideal
      ⟨(a3m_Pnκ 1 0) ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion _⟩ =
      Ideal.span {(((a3m_Pnκ 1 0).appIso ⊤).inv
        ((Scheme.ΓSpecIso (a3m_PnT 1 0)).inv
          (a3n_chartEquiv 0 (Polynomial.X - Polynomial.C c))))} := by
  have : IsClosedImmersion (a3n_pt c ≫ a3n_P1.hom) := by
    change IsClosedImmersion (a3n_pt c ≫ ProjectiveSpace.toBase (Fin 2) (Spec ↧ℂ))
    rw [a3n_pt_toBase]
    infer_instance
  have : IsClosedImmersion (a3n_pt c) := IsClosedImmersion.of_comp _ a3n_P1.hom
  have H : IsPullback (Spec.map (CommRingCat.ofHom (a3n_evc c)))
      (𝟙 (Spec ↧ℂ)) (a3m_Pnκ 1 0) (a3n_pt c) :=
    IsPullback.of_vert_isIso_mono ⟨by simp [a3n_pt]⟩
  have he := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    (a3n_pt c) (Spec.map (CommRingCat.ofHom (a3n_evc c)))
    (𝟙 (Spec ↧ℂ)) (a3m_Pnκ 1 0) H ⟨⊤, isAffineOpen_top _⟩
  rw [← IntersectionProductScaf_parameter_point_chart_kernel,
    IntersectionProductScaf_parameter_point_chart_ideal] at he
  dsimp only [Subtype.coe_mk] at he
  have hm := congrArg (Ideal.map
    ((a3m_Pnκ 1 0).appIso ⊤).inv.hom) he
  rw [Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2,
    Ideal.map_span, Set.image_singleton] at hm
  exact hm.symm
#print axioms IntersectionProductScaf_parameter_point_open_ideal
/-- Taking an affine ideal to a stalk commutes with pullback of the ideal sheaf. -/
theorem IntersectionProductScaf_comap_ideal_germ
    {Y Z : Scheme} (f : Y ⟶ Z) (K : Z.IdealSheafData)
    (U : Z.affineOpens) (V : Y.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : Y) (hx : x ∈ V.1) :
    ((K.comap f).ideal V).map (Y.presheaf.germ V.1 x hx).hom =
      ((K.ideal U).map (Z.presheaf.germ U.1 (f x) (h hx)).hom).map
        (f.stalkMap x).hom := by
  rw [IntersectionProductScaf_comap_ideal_affine_charts f K U V h,
    Ideal.map_map, Ideal.map_map]
  have hg : f.appLE U.1 V.1 h ≫ Y.presheaf.germ V.1 x hx =
      Z.presheaf.germ U.1 (f x) (h hx) ≫ f.stalkMap x := by
    rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact (f.germ_stalkMap U.1 x (h hx)).symm
  exact congrArg (Ideal.map · (K.ideal U)) (congrArg CommRingCat.Hom.hom hg)
#print axioms IntersectionProductScaf_comap_ideal_germ
/-- The shifted affine coordinate generates the parameter-section prime in every ambient stalk. -/
theorem IntersectionProductScaf_section_chart_equation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) (x : X.left) :
    let U : (a3m_Pn 1).affineOpens :=
      ⟨(a3m_Pnκ 1 0) ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion _⟩
    let s := ((a3m_Pnκ 1 0).appIso ⊤).inv
      ((Scheme.ΓSpecIso (a3m_PnT 1 0)).inv
        (a3n_chartEquiv 0 (Polynomial.X - Polynomial.C c)))
    ∀ hx : a3n_p X (a3n_σ X c x) ∈ U.1,
      a3i_stalkIdeal (a3n_T X).left (a3n_σ X c x)
        (a3n_σ X c (genericPoint X.left)) =
      Ideal.span {((a3n_p X).stalkMap (a3n_σ X c x)
        ((a3m_Pn 1).presheaf.germ U.1 _ hx s))} := by
  intro U s hx
  have : IsClosedImmersion (a3n_σ X c ≫ (a3n_q X).left) := by
    rw [a3n_σ_q]
    infer_instance
  have : IsClosedImmersion (a3n_σ X c) := IsClosedImmersion.of_comp _ (a3n_q X).left
  have : IsClosedImmersion (a3n_pt c ≫ a3n_P1.hom) := by
    change IsClosedImmersion (a3n_pt c ≫ ProjectiveSpace.toBase (Fin 2) (Spec ↧ℂ))
    rw [a3n_pt_toBase]
    infer_instance
  have : IsClosedImmersion (a3n_pt c) := IsClosedImmersion.of_comp _ a3n_P1.hom
  have hk : (a3n_σ X c).ker = (a3n_pt c).ker.comap (a3n_p X) := by
    rw [← (a3n_isPullback X c).isoPullback_hom_fst,
      Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    (a3n_T X).left.isBasis_affineOpens.exists_subset_of_mem_open
      hx ((a3n_p X) ⁻¹ᵁ U.1).2
  have he := IntersectionProductScaf_comap_ideal_germ (a3n_p X)
    (a3n_pt c).ker U ⟨V, hV⟩ hVU (a3n_σ X c x) hxV
  rw [← hk, a2g_ker_eq_primeIdeal,
    a3l_map_primeIdeal_eq_stalkIdeal
      ((genericPoint_specializes x).map (a3n_σ X c).continuous)] at he
  change _ = (((a3n_pt c).ker.ideal
    ⟨(a3m_Pnκ 1 0) ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion _⟩).map
      ((a3m_Pn 1).presheaf.germ U.1 _ hx).hom).map
      ((a3n_p X).stalkMap (a3n_σ X c x)).hom at he
  rw [IntersectionProductScaf_parameter_point_open_ideal,
    Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at he
  exact he
#print axioms IntersectionProductScaf_section_chart_equation
/-- A section transported through an open chart has the same germ under the chart stalk map. -/
theorem IntersectionProductScaf_open_chart_germ
    {Y Z : Scheme} (j : Y ⟶ Z) [IsOpenImmersion j] (U : Y.Opens)
    (x : Y) (hx : x ∈ U) (s : Γ(Y, U)) :
    j.stalkMap x (Z.presheaf.germ (j ''ᵁ U) (j x) ⟨x, hx, rfl⟩
      ((j.appIso U).inv s)) = Y.presheaf.germ U x hx s := by
  change ((j.appIso U).inv ≫ Z.presheaf.germ (j ''ᵁ U) (j x) ⟨x, hx, rfl⟩ ≫
    j.stalkMap x) s = _
  rw [j.germ_stalkMap, ← Category.assoc, j.appIso_inv_app,
    TopCat.Presheaf.germ_res]
#print axioms IntersectionProductScaf_open_chart_germ
/-- Restricting the affine coordinate section to the standard chart gives its polynomial coordinate. -/
theorem IntersectionProductScaf_parameter_chart_coordinate_app :
    let U := Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 0)
    ∀ h : (⊤ : (Spec (.of a3m_Away1)).Opens) ≤ (g3c_chartι 1 0) ⁻¹ᵁ U,
      (g3c_chartι 1 0).appLE U ⊤ h a3k_S1 =
        (Scheme.ΓSpecIso (.of a3m_Away1)).inv a3m_t₁ := by
  intro U h
  let e := Proj.basicOpenIsoSpec (UniversalGrading.{0} 1)
    (MvPolynomial.X 0) (a3m_X_mem 0) one_pos
  have he : e.hom.appTop ≫ e.inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]
    rfl
  have hi : U.ι.appLE U ⊤ (by intro x hx; exact x.property) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE]
    rfl
  have hj : (g3c_chartι 1 0).appLE U ⊤ h = U.topIso.inv ≫ e.inv.appTop := by
    change (e.inv ≫ U.ι).appLE U ⊤ h = _
    rw [← Scheme.Hom.appLE_comp_appLE e.inv U.ι U ⊤ ⊤
      (by intro x hx; exact x.property) (by simp), hi]
    rfl
  have hf : (Proj.basicOpenIsoAway (UniversalGrading.{0} 1) (MvPolynomial.X 0)
      (a3m_X_mem 0) one_pos).hom ≫ U.topIso.inv ≫ e.inv.appTop =
      (Scheme.ΓSpecIso (.of a3m_Away1)).inv := by
    apply (cancel_epi (Scheme.ΓSpecIso (.of a3m_Away1)).hom).mp
    rw [Iso.hom_inv_id]
    have he' : (Proj.basicOpenToSpec (UniversalGrading.{0} 1) (MvPolynomial.X 0)).appTop ≫
        e.inv.appTop = 𝟙 _ := he
    dsimp only [Scheme.Hom.appTop] at he'
    rw [Proj.basicOpenToSpec_app_top, Category.assoc, Category.assoc] at he'
    exact he'
  rw [hj]
  change (U.topIso.inv ≫ e.inv.appTop)
    ((Proj.basicOpenIsoAway (UniversalGrading.{0} 1) (MvPolynomial.X 0)
      (a3m_X_mem 0) one_pos).hom
      (Away.isLocalizationElem (a3m_X_mem 0) (a3m_X_mem 1))) = _
  rw [a3m_elem_X1]
  exact congrArg (fun f => f a3m_t₁) hf
#print axioms IntersectionProductScaf_parameter_chart_coordinate_app
/-- After extension to complex scalars, the affine coordinate section is the complex chart variable. -/
theorem IntersectionProductScaf_complex_parameter_chart_coordinate_app :
    let U := Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 0)
    ∀ h : (⊤ : (Spec (a3m_PnT 1 0)).Opens) ≤
        ((a3m_Pnκ 1 0) ≫ a3n_π) ⁻¹ᵁ U,
      ((a3m_Pnκ 1 0) ≫ a3n_π).appLE U ⊤ h a3k_S1 =
        (Scheme.ΓSpecIso (a3m_PnT 1 0)).inv (a3n_chartEquiv 0 Polynomial.X) := by
  intro U h
  let φ := CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ) (B := a3n_A 0)).toRingHom
  have he : (a3m_Pnκ 1 0) ≫ a3n_π = Spec.map φ ≫ g3c_chartι 1 0 :=
    a3m_prodChart_snd _ _
  have h0 : (⊤ : (Spec (.of a3m_Away1)).Opens) ≤ (g3c_chartι 1 0) ⁻¹ᵁ U :=
    fun x _ => a3k_mem_basicOpen_X0 _ ⟨x, rfl⟩
  revert h
  rw [he]
  intro h
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) (g3c_chartι 1 0) U ⊤ ⊤ h0 (by simp)]
  change (Spec.map φ).appTop ((g3c_chartι 1 0).appLE U ⊤ h0 a3k_S1) = _
  rw [IntersectionProductScaf_parameter_chart_coordinate_app]
  have H := congrArg (fun f => f a3m_t₁) (Scheme.ΓSpecIso_inv_naturality φ)
  rw [a3n_chartEquiv_X]
  exact H.symm
#print axioms IntersectionProductScaf_complex_parameter_chart_coordinate_app
/-- The chart coordinate germ agrees with the germ pulled back from the integral projective line. -/
theorem IntersectionProductScaf_complex_parameter_coordinate_germ
    (y : a3m_Pn 1)
    (hy : y ∈ (a3m_Pnκ 1 0) ''ᵁ (⊤ : (Spec (a3m_PnT 1 0)).Opens))
    (h0 : a3n_π y ∈ Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 0)) :
    (a3m_Pn 1).presheaf.germ _ y hy
      (((a3m_Pnκ 1 0).appIso ⊤).inv
        ((Scheme.ΓSpecIso (a3m_PnT 1 0)).inv (a3n_chartEquiv 0 Polynomial.X))) =
    a3n_π.stalkMap y ((g3c_P 1).presheaf.germ _ (a3n_π y) h0 a3k_S1) := by
  obtain ⟨z, hz, rfl⟩ := hy
  apply (ConcreteCategory.bijective_of_isIso ((a3m_Pnκ 1 0).stalkMap z)).1
  erw [IntersectionProductScaf_open_chart_germ (a3m_Pnκ 1 0) ⊤ z hz]
  let f := (a3m_Pnκ 1 0) ≫ a3n_π
  let U := Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 0)
  have h : (⊤ : (Spec (a3m_PnT 1 0)).Opens) ≤ f ⁻¹ᵁ U := by
    intro q hq
    change a3n_π ((a3m_Pnκ 1 0) q) ∈ U
    rw [a3n_π_κ]
    exact a3k_mem_basicOpen_X0 _ ⟨_, rfl⟩
  have hg : f.appLE U ⊤ h ≫ (Spec (a3m_PnT 1 0)).presheaf.germ ⊤ z hz =
      (g3c_P 1).presheaf.germ U (f z) h0 ≫ f.stalkMap z := by
    rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact (f.germ_stalkMap U z h0).symm
  have he := congrArg (fun g => g a3k_S1) hg
  simp only [CommRingCat.comp_apply] at he
  rw [IntersectionProductScaf_complex_parameter_chart_coordinate_app] at he
  have hs := congrArg (fun g => g ((g3c_P 1).presheaf.germ _
    (a3n_π ((a3m_Pnκ 1 0) z)) h0 a3k_S1))
    (Scheme.Hom.stalkMap_comp (a3m_Pnκ 1 0) a3n_π z)
  exact he.trans hs
#print axioms IntersectionProductScaf_complex_parameter_coordinate_germ
/-- The affine coordinate itself generates the zero-section prime in every ambient stalk. -/
theorem IntersectionProductScaf_section_zero_coordinate_equation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x : X.left) :
    a3i_stalkIdeal (a3n_T X).left (a3n_σ X 0 x)
      (a3n_σ X 0 (genericPoint X.left)) =
      Ideal.span {a3k_t1 X (a3n_σ X 0 x) (a3k_mem_basicOpen_σ X x 0 (Or.inl rfl))} := by
  have hx : a3n_p X (a3n_σ X 0 x) ∈
      (a3m_Pnκ 1 0) ''ᵁ (⊤ : (Spec (a3m_PnT 1 0)).Opens) := by
    rw [a3k_p_σ]
    exact ⟨Spec.map (CommRingCat.ofHom (a3n_evc 0)) a3n_o, by trivial, rfl⟩
  have he := IntersectionProductScaf_section_chart_equation X 0 x hx
  dsimp only at he
  simp only [Polynomial.C_0, sub_zero] at he
  rw [IntersectionProductScaf_complex_parameter_coordinate_germ _ hx
    (a3k_mem_basicOpen_σ X x 0 (Or.inl rfl))] at he
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.stalkMap_comp] at he
  exact he
#print axioms IntersectionProductScaf_section_zero_coordinate_equation
/-- The affine coordinate minus one generates the one-section prime in every ambient stalk. -/
theorem IntersectionProductScaf_section_one_coordinate_equation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x : X.left) :
    a3i_stalkIdeal (a3n_T X).left (a3n_σ X 1 x)
      (a3n_σ X 1 (genericPoint X.left)) =
      Ideal.span {a3k_t1 X (a3n_σ X 1 x) (a3k_mem_basicOpen_σ X x 1 (Or.inr rfl)) - 1} := by
  have hx : a3n_p X (a3n_σ X 1 x) ∈
      (a3m_Pnκ 1 0) ''ᵁ (⊤ : (Spec (a3m_PnT 1 0)).Opens) := by
    rw [a3k_p_σ]
    exact ⟨Spec.map (CommRingCat.ofHom (a3n_evc 1)) a3n_o, by trivial, rfl⟩
  have he := IntersectionProductScaf_section_chart_equation X 1 x hx
  dsimp only at he
  simp only [Polynomial.C_1, map_sub, map_one] at he
  rw [IntersectionProductScaf_complex_parameter_coordinate_germ _ hx
    (a3k_mem_basicOpen_σ X x 1 (Or.inr rfl))] at he
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.stalkMap_comp] at he
  exact he
#print axioms IntersectionProductScaf_section_one_coordinate_equation
/-- Orders of nonzero rational functions subtract under division. -/
theorem IntersectionProductScaf_order_div
    {Y : Scheme} [IsIntegral Y] [IsLocallyNoetherian Y]
    (x : Y) {f g : Y.functionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    Y.ord (f / g) x = Y.ord f x - Y.ord g x := by
  have h := Scheme.ord_mul (x := x) (div_ne_zero hf hg) hg
  rw [div_mul_cancel₀ f hg] at h
  omega
#print axioms IntersectionProductScaf_order_div
/-- A generator of a parameter-section prime is nonzero in its ambient stalk. -/
theorem IntersectionProductScaf_section_generator_ne_zero
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) (x : X.left)
    (r : (a3n_T X).left.presheaf.stalk (a3n_σ X c x))
    (he : a3i_stalkIdeal (a3n_T X).left (a3n_σ X c x)
      (a3n_σ X c (genericPoint X.left)) = Ideal.span {r}) : r ≠ 0 := by
  obtain ⟨s, -, hs, hI⟩ := IntersectionProductScaf_sectionDivisor_equation X c x
  have hn : s ≠ 0 := by
    intro hz
    exact one_ne_zero (hs (show s • (1 : _) = s • 0 by simp [hz]))
  intro hr
  have hm : s ∈ Ideal.span {r} := by
    rw [← he, hI]
    exact Ideal.subset_span (by simp)
  rw [hr, Ideal.span_singleton_zero, Ideal.mem_bot] at hm
  exact hn hm
#print axioms IntersectionProductScaf_section_generator_ne_zero
/-- A generator of a maximal ideal retains order one under a surjective local ring map. -/
theorem IntersectionProductScaf_surjective_local_generator_order
    {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (f : R →+* S) (hf : Function.Surjective f) (r : R)
    (he : IsLocalRing.maximalIdeal R = Ideal.span {r}) :
    Ring.ord S (f r) = 1 := by
  have hs := IsLocalRing.map_maximalIdeal_of_surjective f hf
  rw [he, Ideal.map_span, Set.image_singleton] at hs
  rw [Ring.ord, hs]
  have : IsSimpleModule S (S ⧸ IsLocalRing.maximalIdeal S) :=
    isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal S, inferInstance, ⟨LinearEquiv.refl S _⟩⟩
  exact Module.length_eq_one S _
#print axioms IntersectionProductScaf_surjective_local_generator_order
/-- At a generic component, a maximal-ideal generator has order one after restriction. -/
theorem IntersectionProductScaf_generic_component_generator_order
    (Y : Scheme.{0}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (x : cycleComponent Y (genericPoint Y)) (hx : coheight x = 1)
    (r : Y.presheaf.stalk (cycleComponentι Y (genericPoint Y) x))
    (hr : r ≠ 0)
    (he : IsLocalRing.maximalIdeal _ = Ideal.span {r}) :
    (cycleComponent Y (genericPoint Y)).ord
      (algebraMap ((cycleComponent Y (genericPoint Y)).presheaf.stalk x)
        (cycleComponent Y (genericPoint Y)).functionField
        ((cycleComponentι Y (genericPoint Y)).stalkMap x r)) x = 1 := by
  have hi : Function.Injective ((cycleComponentι Y (genericPoint Y)).stalkMap x).hom := by
    rw [RingHom.injective_iff_ker_eq_bot, a3y_ker_stalkMap, a3c_stalkIdeal_genericPoint]
  have hn := (map_ne_zero_iff _ hi).mpr hr
  rw [a3y_ord_algebraMap x hx _ hn,
    IntersectionProductScaf_surjective_local_generator_order _
      ((cycleComponentι Y (genericPoint Y)).stalkMap_surjective x) r he]
  rfl
#print axioms IntersectionProductScaf_generic_component_generator_order
/-- The parameter divisor has coefficient one along the zero section. -/
theorem IntersectionProductScaf_parameter_zero_weight
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    a3k_cycT X (a3n_σ X 0 (genericPoint X.left)) = 1 := by
  obtain ⟨D, hD⟩ := a3z_exists_pt (genericPoint (a3n_T X).left)
    (genericPoint_specializes (a3n_σ X 0 (genericPoint X.left)))
  have hD1 : coheight D = 1 := by
    rw [a3y_coheight_eq_one_iff (a3n_T X), hD, a3k_coheight_genericPoint, zero_add,
      a3k_coheight_σ_generic]
  have e1 : a3k_cycT X (a3n_σ X 0 (genericPoint X.left)) =
      ((cycleComponent (a3n_T X).left _).ord (a3o_φ X _ (a3k_hη X)) D : ℚ) := by
    rw [← hD]
    exact a3y_principalCycle_apply _ _ _ (a3o_φ_ne_zero X _ (a3k_hη X)) D
  have h0 : a3n_h X (cycleComponentι (a3n_T X).left _ D) ∈
      Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 0) := by
    rw [hD]
    exact a3k_mem_basicOpen_σ X _ 0 (Or.inl rfl)
  let r := a3k_t1 X (cycleComponentι (a3n_T X).left _ D) h0
  have hlocal : ∀ (τ : (a3n_T X).left)
      (hτ : a3n_h X τ ∈ Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 0)),
      τ = a3n_σ X 0 (genericPoint X.left) →
      IsLocalRing.maximalIdeal _ = Ideal.span {a3k_t1 X τ hτ} ∧
      a3k_t1 X τ hτ ≠ 0 ∧ a3k_t1 X τ hτ ∈ IsLocalRing.maximalIdeal _ := by
    intro τ hτ hEq
    subst τ
    have he := IntersectionProductScaf_section_zero_coordinate_equation X (genericPoint X.left)
    refine ⟨?_, IntersectionProductScaf_section_generator_ne_zero X 0 _ _ he,
      a3k_t1_σ0 X _ hτ⟩
    rwa [a3c_stalkIdeal_self] at he
  obtain ⟨he, hr, hm⟩ := hlocal _ h0 hD
  have hu : IsUnit (r - 1) := by
    have h := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits r hm
    simpa only [neg_sub] using h.neg
  let g := ((cycleComponentι (a3n_T X).left (genericPoint (a3n_T X).left)).stalkMap D).hom
  let F := algebraMap ((cycleComponent (a3n_T X).left (genericPoint (a3n_T X).left)).presheaf.stalk D)
    (cycleComponent (a3n_T X).left (genericPoint (a3n_T X).left)).functionField
  have ho := IntersectionProductScaf_generic_component_generator_order
    (a3n_T X).left D hD1 r hr he
  have hd : (cycleComponent (a3n_T X).left _).ord (F (g r) - 1) D = 0 := by
    have h := a3m_ord_algebraMap_of_isUnit D (g (r - 1)) (hu.map g)
    simpa only [map_sub, map_one] using h
  have hden : F (g r) - 1 ≠ 0 := by
    simpa only [map_sub, map_one] using ((hu.map g).map F).ne_zero
  have hφ := IntersectionProductScaf_parameter_pullback_expression
    (cycleComponentι (a3n_T X).left _ ≫ a3n_h X)
    (a3o_hgen X _ (a3k_hη X)) D h0
  have hs := congrArg (fun f => f ((g3c_P 1).presheaf.germ _
    (a3n_h X (cycleComponentι (a3n_T X).left _ D)) h0 a3k_S1))
    (Scheme.Hom.stalkMap_comp (cycleComponentι (a3n_T X).left _) (a3n_h X) D)
  simp only at hφ
  erw [hs] at hφ
  change a3o_φ X _ (a3k_hη X) = F (g r) / (F (g r) - 1) at hφ
  have hn : F (g r) ≠ 0 := by
    intro hz
    exact a3o_φ_ne_zero X _ (a3k_hη X) (by rw [hφ, hz, zero_div])
  rw [e1, hφ, IntersectionProductScaf_order_div D hn hden, ho, hd]
  norm_num
#print axioms IntersectionProductScaf_parameter_zero_weight
/-- The parameter divisor has coefficient minus one along the one section. -/
theorem IntersectionProductScaf_parameter_one_weight
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    a3k_cycT X (a3n_σ X 1 (genericPoint X.left)) = -1 := by
  obtain ⟨D, hD⟩ := a3z_exists_pt (genericPoint (a3n_T X).left)
    (genericPoint_specializes (a3n_σ X 1 (genericPoint X.left)))
  have hD1 : coheight D = 1 := by
    rw [a3y_coheight_eq_one_iff (a3n_T X), hD, a3k_coheight_genericPoint, zero_add,
      a3k_coheight_σ_generic]
  have e1 : a3k_cycT X (a3n_σ X 1 (genericPoint X.left)) =
      ((cycleComponent (a3n_T X).left _).ord (a3o_φ X _ (a3k_hη X)) D : ℚ) := by
    rw [← hD]
    exact a3y_principalCycle_apply _ _ _ (a3o_φ_ne_zero X _ (a3k_hη X)) D
  have h0 : a3n_h X (cycleComponentι (a3n_T X).left _ D) ∈
      Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 0) := by
    rw [hD]
    exact a3k_mem_basicOpen_σ X _ 1 (Or.inr rfl)
  let r := a3k_t1 X (cycleComponentι (a3n_T X).left _ D) h0
  have hlocal : ∀ (τ : (a3n_T X).left)
      (hτ : a3n_h X τ ∈ Proj.basicOpen (UniversalGrading.{0} 1) (MvPolynomial.X 0)),
      τ = a3n_σ X 1 (genericPoint X.left) →
      IsLocalRing.maximalIdeal _ = Ideal.span {a3k_t1 X τ hτ - 1} ∧
      a3k_t1 X τ hτ - 1 ≠ 0 ∧ a3k_t1 X τ hτ - 1 ∈ IsLocalRing.maximalIdeal _ := by
    intro τ hτ hEq
    subst τ
    have he := IntersectionProductScaf_section_one_coordinate_equation X (genericPoint X.left)
    refine ⟨?_, IntersectionProductScaf_section_generator_ne_zero X 1 _ _ he,
      a3k_t1_σ1 X _ hτ⟩
    rwa [a3c_stalkIdeal_self] at he
  obtain ⟨he, hr, hm⟩ := hlocal _ h0 hD
  have hu : IsUnit r := by
    have h : 1 - r ∈ nonunits _ := by
      apply (IsLocalRing.mem_maximalIdeal _).mp
      simpa only [neg_sub] using
        (IsLocalRing.maximalIdeal ((a3n_T X).left.presheaf.stalk
          (cycleComponentι (a3n_T X).left _ D))).neg_mem hm
    exact IsLocalRing.isUnit_of_mem_nonunits_one_sub_self r h
  let g := ((cycleComponentι (a3n_T X).left (genericPoint (a3n_T X).left)).stalkMap D).hom
  let F := algebraMap ((cycleComponent (a3n_T X).left (genericPoint (a3n_T X).left)).presheaf.stalk D)
    (cycleComponent (a3n_T X).left (genericPoint (a3n_T X).left)).functionField
  have ho := IntersectionProductScaf_generic_component_generator_order
    (a3n_T X).left D hD1 (r - 1) hr he
  simp only [map_sub, map_one] at ho
  change (cycleComponent (a3n_T X).left _).ord (F (g r) - 1) D = 1 at ho
  have hd : (cycleComponent (a3n_T X).left _).ord (F (g r)) D = 0 :=
    a3m_ord_algebraMap_of_isUnit D (g r) (hu.map g)
  have hden : F (g r) - 1 ≠ 0 := by
    intro hz
    simp only [hz, Scheme.ord_zero, Pi.zero_apply] at ho
    norm_num at ho
  have hφ := IntersectionProductScaf_parameter_pullback_expression
    (cycleComponentι (a3n_T X).left _ ≫ a3n_h X)
    (a3o_hgen X _ (a3k_hη X)) D h0
  have hs := congrArg (fun f => f ((g3c_P 1).presheaf.germ _
    (a3n_h X (cycleComponentι (a3n_T X).left _ D)) h0 a3k_S1))
    (Scheme.Hom.stalkMap_comp (cycleComponentι (a3n_T X).left _) (a3n_h X) D)
  simp only at hφ
  erw [hs] at hφ
  change a3o_φ X _ (a3k_hη X) = F (g r) / (F (g r) - 1) at hφ
  have hn : F (g r) ≠ 0 := by
    intro hz
    exact a3o_φ_ne_zero X _ (a3k_hη X) (by rw [hφ, hz, zero_div])
  rw [e1, hφ, IntersectionProductScaf_order_div D hn hden, hd, ho]
  norm_num
#print axioms IntersectionProductScaf_parameter_one_weight
end ParameterCoordinateRatio

/-- Parameter-preserving maps pull back the same endpoint section ideal. -/
theorem IntersectionProductScaf_parameter_section_ker
    (Y Z : Over (Spec ↧ℂ)) {U : Scheme.{0}}
    (f : U ⟶ (a3n_T Y).left) (g : U ⟶ (a3n_T Z).left)
    (h : f ≫ a3n_p Y = g ≫ a3n_p Z) (c : ℂ) :
    (a3n_σ Y c).ker.comap f = (a3n_σ Z c).ker.comap g := by
  have : IsClosedImmersion (a3n_pt c ≫ a3n_P1.hom) := by
    change IsClosedImmersion (a3n_pt c ≫
      ProjectiveSpace.toBase (Fin 2) (Spec ↧ℂ))
    rw [a3n_pt_toBase]
    infer_instance
  have : IsClosedImmersion (a3n_pt c) := IsClosedImmersion.of_comp _ a3n_P1.hom
  have hk (W : Over (Spec ↧ℂ)) :
      (a3n_σ W c).ker = (a3n_pt c).ker.comap (a3n_p W) := by
    rw [← (a3n_isPullback W c).isoPullback_hom_fst,
      Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  rw [hk Y, hk Z, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, h]
#print axioms IntersectionProductScaf_parameter_section_ker
/-- A dominating prime meets every endpoint section in codimension one. -/
theorem IntersectionProductScaf_section_component_coheight
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (w : (a3n_T X).left) (hw : a3n_h X w = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) {z : (a3n_T X).left}
    (hz : z ∈ a3y_comps w (a3n_σ X c (genericPoint X.left))) :
    coheight z = coheight w + 1 := by
  obtain ⟨hwz, hEz, -⟩ := a3y_comps_spec _ _ hz
  have hr := a3n_mem_range_σ_of_specializes X c hEz
  have hne : w ≠ z := by
    rintro rfl
    exact a3k_not_mem_range_σ X hw c hc hr
  refine le_antisymm ?_ (Order.add_one_le_of_lt (a3y_coheight_lt hwz hne))
  have h := a3k_coheight_comps_le X hz
  rwa [a3k_coheight_σ_generic] at h
#print axioms IntersectionProductScaf_section_component_coheight


/-- The parameter section ideal is principal at every section point. -/
theorem IntersectionProductScaf_section_principal
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) (z : (a3n_σ X c).ker.subscheme) :
    ∃ r : (a3n_T X).left.presheaf.stalk ((a3n_σ X c).ker.subschemeι z),
      RingHom.ker ((a3n_σ X c).ker.subschemeι.stalkMap z).hom = Ideal.span {r} := by
  have : IsClosedImmersion (a3n_σ X c ≫ (a3n_q X).left) := by
    rw [a3n_σ_q]
    infer_instance
  have : IsClosedImmersion (a3n_σ X c) := IsClosedImmersion.of_comp _ (a3n_q X).left
  let Y := (a3n_T X).left
  let K := (a3n_σ X c).ker
  let y := K.subschemeι z
  have hy : y ∈ ((a3n_σ X c).ker.support : Set Y) := z.property
  rw [Scheme.Hom.support_ker, (a3n_σ X c).isClosedEmbedding.isClosed_range.closure_eq] at hy
  obtain ⟨w, hw⟩ := hy
  have hh := IntersectionProductScaf_sectionDivisor_equation X c w
  rw [hw] at hh
  obtain ⟨r, -, -, hr⟩ := hh
  refine ⟨r, ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  have hK : K = ccm3_primeIdeal Y (a3n_σ X c (genericPoint X.left)) := by
    exact a2g_ker_eq_primeIdeal (a3n_σ X c)
  rw [a3l_ker_stalkMap_subschemeι K z ⟨U, hU⟩ hyU]
  change (K.ideal ⟨U, hU⟩).map (Y.presheaf.germ U y hyU).hom = Ideal.span {r}
  rw [hK]
  rw [a3l_map_primeIdeal_eq_stalkIdeal (U := ⟨U, hU⟩), hr]
  rw [← hw]
  exact (genericPoint_specializes w).map (a3n_σ X c).continuous
#print axioms IntersectionProductScaf_section_principal

/-- A parameter section equation avoids every prime dominating the parameter. -/
theorem IntersectionProductScaf_sectionDivisor_equation_not_mem
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w z : (a3n_T X).left)
    (hw : w ⤳ z) (hE : a3n_σ X c (genericPoint X.left) ⤳ z)
    (hdom : a3n_h X w = genericPoint (g3c_P 1))
    (r : (a3n_T X).left.presheaf.stalk z)
    (hr : a3i_stalkIdeal (a3n_T X).left z
      (a3n_σ X c (genericPoint X.left)) = Ideal.span {r}) :
    r ∉ a3i_stalkIdeal (a3n_T X).left z w := by
  intro hmem
  have hle : a3i_stalkIdeal (a3n_T X).left z (a3n_σ X c (genericPoint X.left)) ≤
      a3i_stalkIdeal (a3n_T X).left z w := by
    rw [hr, Ideal.span_le, Set.singleton_subset_iff]
    exact hmem
  have hsp := (a3y_pt_le_iff z (a3n_σ X c (genericPoint X.left)) w hE hw).mp hle
  exact a3k_not_mem_range_σ X hdom c hc (a3n_mem_range_σ_of_specializes X c hsp)
#print axioms IntersectionProductScaf_sectionDivisor_equation_not_mem

/-- A dominating integral prime family has regular parameter equations at all points of an endpoint. -/
theorem IntersectionProductScaf_section_prime_stalk_equation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w : (a3n_T X).left)
    (hdom : a3n_h X w = genericPoint (g3c_P 1))
    (x : cycleComponent (a3n_T X).left w)
    (hE : a3n_σ X c (genericPoint X.left) ⤳ cycleComponentι (a3n_T X).left w x) :
    ∃ r : (a3n_T X).left.presheaf.stalk (cycleComponentι (a3n_T X).left w x),
      a3i_stalkIdeal (a3n_T X).left (cycleComponentι (a3n_T X).left w x)
        (a3n_σ X c (genericPoint X.left)) = Ideal.span {r} ∧
      IsSMulRegular ((cycleComponent (a3n_T X).left w).presheaf.stalk x)
        ((cycleComponentι (a3n_T X).left w).stalkMap x r) := by
  have hex : ∃ r : (a3n_T X).left.presheaf.stalk (cycleComponentι (a3n_T X).left w x),
      r ∈ IsLocalRing.maximalIdeal _ ∧
      IsSMulRegular ((a3n_T X).left.presheaf.stalk (cycleComponentι (a3n_T X).left w x)) r ∧
      a3i_stalkIdeal (a3n_T X).left (cycleComponentι (a3n_T X).left w x)
        (a3n_σ X c (genericPoint X.left)) = Ideal.span {r} := by
    obtain ⟨z, hz⟩ := a3n_mem_range_σ_of_specializes X c hE
    rw [← hz]
    exact IntersectionProductScaf_sectionDivisor_equation X c z
  obtain ⟨r, -, -, hr⟩ := hex
  have hnot := IntersectionProductScaf_sectionDivisor_equation_not_mem X c hc w _
    (a3z_specializes_pt w x) hE hdom r hr
  refine ⟨r, hr, ?_⟩
  have hn : (cycleComponentι (a3n_T X).left w).stalkMap x r ≠ 0 := by
    intro hz
    apply hnot
    rw [← a3y_ker_stalkMap]
    exact hz
  exact fun a b hab => mul_left_cancel₀ hn hab
#print axioms IntersectionProductScaf_section_prime_stalk_equation

/-- An original endpoint equation remains regular on the open square inverse image of a dominating prime. -/
theorem IntersectionProductScaf_originalOpen_regular_parameter_of_projection
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    [Flat (a3h_πO X hfin).left]
    (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    letI := IntersectionProductScaf_projectionTarget_integral X hfin hn
    let P := ccm3_primeIdeal (a3n_T (a3h_PnO n)).left ((a3h_G (a3h_πO X hfin)).left y)
    let f := (IntersectionProductScaf_familyMap₁ X hfin M).left
    let g := Scheme.IdealSheafData.subschemeMap (P.comap f) P f (P.le_map_comap f)
    ∀ x : (P.comap f).subscheme,
      a3n_σ (a3h_PnO n) c (genericPoint (a3h_PnO n).left) ⤳ P.subschemeι (g x) →
      ∃ r : (a3n_T (a3h_PnO n)).left.presheaf.stalk (P.subschemeι (g x)),
        a3i_stalkIdeal (a3n_T (a3h_PnO n)).left (P.subschemeι (g x))
          (a3n_σ (a3h_PnO n) c (genericPoint (a3h_PnO n).left)) = Ideal.span {r} ∧
        IsSMulRegular ((P.comap f).subscheme.presheaf.stalk x)
          (g.stalkMap x (P.subschemeι.stalkMap (g x) r)) := by
  intro P f g x hE
  have := IntersectionProductScaf_projectionTarget_integral X hfin hn
  have : Smooth (a3h_PnO n).hom := IntersectionProductScaf_projective_smooth n
  have : IsProjective (a3h_PnO n).hom :=
    ⟨⟨{ ambientDimension := n, immersion := 𝟙 _, immersion_toBase := Category.id_comp _ }⟩⟩
  have : Flat f := IntersectionProductScaf_familyMap₁_flat_of_projection X hfin M
  have hdom : a3n_h (a3h_PnO n) ((a3h_G (a3h_πO X hfin)).left y) =
      genericPoint (g3c_P 1) := by rw [a3h_G_h_apply, hy]
  obtain ⟨r, he, hr⟩ := IntersectionProductScaf_section_prime_stalk_equation
    (a3h_PnO n) c hc _ hdom (g x) hE
  refine ⟨r, he, ?_⟩
  exact IntersectionProductScaf_comap_stalk_regular f P x
    (P.subschemeι.stalkMap (g x) r) hr
#print axioms IntersectionProductScaf_originalOpen_regular_parameter_of_projection

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every endpoint section on a dominating prime input has a regular principal equation. -/
theorem IntersectionProductScaf_primeInput_regular_equation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w : (a3n_T X).left)
    (hdom : a3n_h X w = genericPoint (g3c_P 1)) :
    let I := ccm3_primeIdeal (a3n_T X).left w
    let J := (a3n_σ X c).ker.comap I.subschemeι
    ∀ x : J.subscheme, ∃ r : I.subscheme.presheaf.stalk (J.subschemeι x),
      IsSMulRegular (I.subscheme.presheaf.stalk (J.subschemeι x)) r ∧
      RingHom.ker (J.subschemeι.stalkMap x).hom = Ideal.span {r} := by
  intro I J x
  have : IsClosedImmersion (a3n_σ X c ≫ (a3n_q X).left) := by
    rw [a3n_σ_q]
    infer_instance
  have : IsClosedImmersion (a3n_σ X c) := IsClosedImmersion.of_comp _ (a3n_q X).left
  let z := I.subschemeι (J.subschemeι x)
  have hz : z ∈ ((a3n_σ X c).ker.support : Set (a3n_T X).left) := by
    have hx := x.property
    change J.subschemeι x ∈ (J.support : Set I.subscheme) at hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  rw [Scheme.Hom.support_ker, (a3n_σ X c).isClosedEmbedding.isClosed_range.closure_eq] at hz
  obtain ⟨v, hv⟩ := hz
  have hE : a3n_σ X c (genericPoint X.left) ⤳ z :=
    hv ▸ (genericPoint_specializes v).map (a3n_σ X c).continuous
  have hex := IntersectionProductScaf_section_prime_stalk_equation X c hc w hdom
    (J.subschemeι x) hE
  change ∃ r : (a3n_T X).left.presheaf.stalk z,
    a3i_stalkIdeal (a3n_T X).left z (a3n_σ X c (genericPoint X.left)) = Ideal.span {r} ∧
    IsSMulRegular (I.subscheme.presheaf.stalk (J.subschemeι x))
      (I.subschemeι.stalkMap (J.subschemeι x) r) at hex
  obtain ⟨r, he, hr⟩ := hex
  refine ⟨I.subschemeι.stalkMap (J.subschemeι x) r, hr, ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := (a3n_T X).left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ z) isOpen_univ
  have hloc : ((a3n_σ X c).ker.ideal ⟨U, hU⟩).map
      ((a3n_T X).left.presheaf.germ U z hzU).hom = Ideal.span {r} := by
    have hk := congrArg (fun K : (a3n_T X).left.IdealSheafData => K.ideal ⟨U, hU⟩)
      (a2g_ker_eq_primeIdeal (a3n_σ X c))
    rw [hk]
    exact (a3l_map_primeIdeal_eq_stalkIdeal hE ⟨U, hU⟩ hzU).trans he
  rw [IntersectionProductScaf_closed_comap_stalk_kernel I.subschemeι (a3n_σ X c).ker x
    ⟨U, hU⟩ hzU, hloc, Ideal.map_span, Set.image_singleton]
#print axioms IntersectionProductScaf_primeInput_regular_equation

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Original endpoint sections on the open square family have regular equations under projection flatness. -/
theorem IntersectionProductScaf_originalOpen_regular_equation_of_projection
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    [Flat (a3h_πO X hfin).left]
    (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    let I := ccm3_inverseIdeal (IntersectionProductScaf_familyMap₁ X hfin M).left
      ((a3h_G (a3h_πO X hfin)).left y)
    let J := (IntersectionProductScaf_originalFace X M c).ker.comap I.subschemeι
    ∀ x : J.subscheme, ∃ r : I.subscheme.presheaf.stalk (J.subschemeι x),
      IsSMulRegular (I.subscheme.presheaf.stalk (J.subschemeι x)) r ∧
      RingHom.ker (J.subschemeι.stalkMap x).hom = Ideal.span {r} := by
  intro I J
  have := IntersectionProductScaf_projectionTarget_integral X hfin hn
  have : Smooth (a3h_PnO n).hom := IntersectionProductScaf_projective_smooth n
  have : IsProjective (a3h_PnO n).hom :=
    ⟨⟨{ ambientDimension := n, immersion := 𝟙 _, immersion_toBase := Category.id_comp _ }⟩⟩
  let f := (IntersectionProductScaf_familyMap₁ X hfin M).left
  let P := ccm3_primeIdeal (a3n_T (a3h_PnO n)).left ((a3h_G (a3h_πO X hfin)).left y)
  let g := Scheme.IdealSheafData.subschemeMap (P.comap f) P f (P.le_map_comap f)
  have : Flat f := IntersectionProductScaf_familyMap₁_flat_of_projection X hfin M
  have : Flat g := IntersectionProductScaf_comap_subschemeMap_flat f P
  have hdom : a3n_h (a3h_PnO n) ((a3h_G (a3h_πO X hfin)).left y) =
      genericPoint (g3c_P 1) := by rw [a3h_G_h_apply, hy]
  have hK : ((a3n_σ (a3h_PnO n) c).ker.comap P.subschemeι).comap g = J := by
    rw [← Scheme.IdealSheafData.comap_comp]
    have hg : g ≫ P.subschemeι = I.subschemeι ≫ f :=
      Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
    rw [hg, Scheme.IdealSheafData.comap_comp]
    change _ = (IntersectionProductScaf_originalFace X M c).ker.comap I.subschemeι
    rw [IntersectionProductScaf_originalFace_ker X hfin M c]
  have H := IntersectionProductScaf_flat_comap_regular_equation g
    ((a3n_σ (a3h_PnO n) c).ker.comap P.subschemeι)
    (IntersectionProductScaf_primeInput_regular_equation (a3h_PnO n) c hc _ hdom)
  rw [hK] at H
  exact H
#print axioms IntersectionProductScaf_originalOpen_regular_equation_of_projection

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Under projection flatness every original endpoint has a regular equation on the extended square family. -/
theorem IntersectionProductScaf_originalFibre_regular_equation_of_projection
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp (a3r_lin (a3r_mat a)).toRingHom).Finite)
    [Flat (a3h_πO X hfin).left] (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    let I := IntersectionProductScaf_squarePrimeIdeal M a hfin y
    ∀ x : ((a3k_ι X c).ker.comap I.subschemeι).subscheme,
      ∃ r : I.subscheme.presheaf.stalk (((a3k_ι X c).ker.comap I.subschemeι).subschemeι x),
        IsSMulRegular (I.subscheme.presheaf.stalk
          (((a3k_ι X c).ker.comap I.subschemeι).subschemeι x)) r ∧
        RingHom.ker ((((a3k_ι X c).ker.comap I.subschemeι).subschemeι).stalkMap x).hom =
          Ideal.span {r} := by
  let I := ccm3_inverseIdeal (IntersectionProductScaf_familyMap₁ X hfin M).left
    ((a3h_G (a3h_πO X hfin)).left y)
  let j := (IntersectionProductScaf_familyInclusion (a3n_T X) M).left
  have : IsAffineHom j := IntersectionProductScaf_familyInclusion_affine (a3n_T X) M
  have hreg := IntersectionProductScaf_originalOpen_regular_equation_of_projection
    X hfin hn M y hy c hc
  have hk := IntersectionProductScaf_originalFace_restrict_ker X M c
  have H := IntersectionProductScaf_image_regular_equation j I (a3k_ι X c).ker
    (IntersectionProductScaf_originalSection_principal X c)
  apply H
  dsimp only
  dsimp only [j]
  rw [hk]
  exact hreg
#print axioms IntersectionProductScaf_originalFibre_regular_equation_of_projection

/-- Intersection with a parameter section has the local fibre length for a dominating prime. -/
theorem IntersectionProductScaf_sectionDivisor_serreMult
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w z : (a3n_T X).left)
    (hw : w ⤳ z) (hE : a3n_σ X c (genericPoint X.left) ⤳ z)
    (hdom : a3n_h X w = genericPoint (g3c_P 1)) :
    a3i_serreMult (a3n_T X).left z w (a3n_σ X c (genericPoint X.left)) =
      ((Module.length ((a3n_T X).left.presheaf.stalk z)
        (((a3n_T X).left.presheaf.stalk z) ⧸
          (a3i_stalkIdeal (a3n_T X).left z w ⊔
            a3i_stalkIdeal (a3n_T X).left z
              (a3n_σ X c (genericPoint X.left))))).toNat : ℤ) := by
  obtain ⟨x, rfl⟩ := a3n_mem_range_σ_of_specializes X c hE
  obtain ⟨r, -, hr, he⟩ := IntersectionProductScaf_sectionDivisor_equation X c x
  have hp := a3q_stalkIdeal_isPrime (a3n_T X).left hw
  have hnot : r ∉ a3i_stalkIdeal (a3n_T X).left (a3n_σ X c x) w := by
    intro hmem
    have hle : a3i_stalkIdeal (a3n_T X).left (a3n_σ X c x)
        (a3n_σ X c (genericPoint X.left)) ≤
        a3i_stalkIdeal (a3n_T X).left (a3n_σ X c x) w := by
      rw [he, Ideal.span_le, Set.singleton_subset_iff]
      exact hmem
    have hsp := (a3y_pt_le_iff (a3n_σ X c x)
      (a3n_σ X c (genericPoint X.left)) w hE hw).mp hle
    exact a3k_not_mem_range_σ X hdom c hc
      (a3n_mem_range_σ_of_specializes X c hsp)
  exact IntersectionProductScaf_serreMult_principal_right _ _ w _ r he hr
    (IntersectionProductScaf_primeQuotient_regular _ r hnot)
#print axioms IntersectionProductScaf_sectionDivisor_serreMult
/-- A dominating prime meets a parameter section in its fundamental intersection cycle. -/
theorem IntersectionProductScaf_sectionDivisor_prime_fundCycle
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w : (a3n_T X).left)
    (hdom : a3n_h X w = genericPoint (g3c_P 1)) :
    a3i_intersectPrime (a3n_T X).left w (a3n_σ X c (genericPoint X.left)) =
      a2g_fundCycle ((ccm3_primeIdeal (a3n_T X).left w ⊔
        ccm3_primeIdeal (a3n_T X).left (a3n_σ X c (genericPoint X.left))).subschemeι) := by
  have : IsLocallyNoetherian (a3n_T X).left := LocallyOfFiniteType.isLocallyNoetherian (a3n_T X).hom
  unfold a3i_intersectPrime a2g_fundCycle
  apply finsum_congr
  intro y
  split_ifs
  · obtain ⟨hw, hE⟩ := a3l_specializes_of_subscheme w (a3n_σ X c (genericPoint X.left)) y
    rw [IntersectionProductScaf_sectionDivisor_serreMult X c hc w _ hw hE hdom,
      IntersectionProductScaf_primeIntersection_quotient_length]
    congr 1
  · rfl
#print axioms IntersectionProductScaf_sectionDivisor_prime_fundCycle

/-- Projecting a parameter-section intersection gives the scheme-theoretic prime fibre cycle. -/
theorem IntersectionProductScaf_sectionDivisor_prime_fibre
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w : (a3n_T X).left)
    (hdom : a3n_h X w = genericPoint (g3c_P 1)) :
    a1p_pushforward (a3n_q X).left
      (a3i_intersectPrime (a3n_T X).left w (a3n_σ X c (genericPoint X.left))) =
      a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left w).comap
        (a3n_σ X c)).subschemeι) := by
  have : IsClosedImmersion (a3n_σ X c ≫ (a3n_q X).left) := by
    rw [a3n_σ_q]
    infer_instance
  have : IsClosedImmersion (a3n_σ X c) := IsClosedImmersion.of_comp _ (a3n_q X).left
  rw [IntersectionProductScaf_sectionDivisor_prime_fundCycle X c hc w hdom,
    ← a2g_ker_eq_primeIdeal, sup_comm, a2g_ker_sup_eq_map_comap, a2g_fundCycle_map]
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := ⟨⟩
  have := a2g_subscheme_noetherianSpace
    ((ccm3_primeIdeal (a3n_T X).left w).comap (a3n_σ X c))
  rw [a2g_pushforward_fundCycle]
  · rw [Category.assoc, a3n_σ_q, Category.comp_id]
  · intro y hy
    simp only [Scheme.Hom.comp_apply]
    exact a3k_degree_r_i _ _ (a3n_σ_q X c) _
#print axioms IntersectionProductScaf_sectionDivisor_prime_fibre
/-- A parameter fibre coefficient is its prime intersection coefficient at the section image. -/
theorem IntersectionProductScaf_sectionDivisor_prime_fibre_apply
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) (hc : c = 0 ∨ c = 1) (w : (a3n_T X).left)
    (hdom : a3n_h X w = genericPoint (g3c_P 1)) (x : X.left) :
    a3i_intersectPrime (a3n_T X).left w
        (a3n_σ X c (genericPoint X.left)) (a3n_σ X c x) =
      a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left w).comap
        (a3n_σ X c)).subschemeι) x := by
  have : IsClosedImmersion (a3n_σ X c ≫ (a3n_q X).left) := by
    rw [a3n_σ_q]
    infer_instance
  have : IsClosedImmersion (a3n_σ X c) := IsClosedImmersion.of_comp _ (a3n_q X).left
  rw [IntersectionProductScaf_sectionDivisor_prime_fundCycle X c hc w hdom,
    ← a2g_ker_eq_primeIdeal, sup_comm, a2g_ker_sup_eq_map_comap, a2g_fundCycle_map]
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := ⟨⟩
  have := a2g_subscheme_noetherianSpace
    ((ccm3_primeIdeal (a3n_T X).left w).comap (a3n_σ X c))
  exact IntersectionProductScaf_fundCycle_comp_injective_apply _ _
    (a3n_σ X c).isEmbedding.injective
    (genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents) x
#print axioms IntersectionProductScaf_sectionDivisor_prime_fibre_apply
/-- The boundary piece of a dominating prime is the weighted sum of its two scheme-theoretic fibres. -/
theorem IntersectionProductScaf_piece_fibres
    (w : (a3n_T X).left) (hdom : a3n_h X w = genericPoint (g3c_P 1)) :
    a3k_piece X w =
      a3m_smul (a3k_cycT X (a3n_σ X 0 (genericPoint X.left)))
        (a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left w).comap
          (a3n_σ X 0)).subschemeι)) +
      a3m_smul (a3k_cycT X (a3n_σ X 1 (genericPoint X.left)))
        (a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left w).comap
          (a3n_σ X 1)).subschemeι)) := by
  have hsingle (u v : (a3n_T X).left) :
      a3i_intersect (a3n_T X).left
        (Function.locallyFinsuppWithin.single u 1)
        (Function.locallyFinsuppWithin.single v 1) =
        a3i_intersectPrime (a3n_T X).left u v := by
    ext z
    rw [a3z_intersect_single_apply _ _ _ {u} (by
      intro q hq
      simp only [Finset.mem_singleton] at hq
      rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right hq]) z]
    simp only [Finset.sum_singleton, Function.locallyFinsuppWithin.single_apply,
      ↓reduceIte, one_mul]
  rw [a3k_piece_of_dom X w hdom, a3k_cyc_eq_intersect X w hdom]
  conv_lhs => rw [a3k_cycT_eq X]
  rw [a3o_intersect_add_left, a3o_intersect_smul_left, a3o_intersect_smul_left,
    a1p_pushforward_add, a3k_pushforward_smul, a3k_pushforward_smul,
    hsingle, hsingle, a3k_intersectPrime_symm _ w,
    IntersectionProductScaf_sectionDivisor_prime_fibre X 0 (Or.inl rfl) w hdom,
    a3k_intersectPrime_symm _ w,
    IntersectionProductScaf_sectionDivisor_prime_fibre X 1 (Or.inr rfl) w hdom]
#print axioms IntersectionProductScaf_piece_fibres
/-- The translated input boundary is the weighted line family of its two projected fibre cycles. -/
theorem IntersectionProductScaf_theta₀_boundary_fibres
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1)) :
    (IntersectionProductScaf_data M a hfin).Θ₀
        (a3k_bd (a3h_PnO n)
          (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
            (Function.locallyFinsuppWithin.single y 1))) =
      a3m_smul (a3k_cycT X (a3n_σ X 0 (genericPoint X.left)))
        (IntersectionProductScaf_theta₀ X hfin M
          (a1p_pushforward (a3h_πO X hfin).left
            (a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left y).comap
              (a3n_σ X 0)).subschemeι)))) +
      a3m_smul (a3k_cycT X (a3n_σ X 1 (genericPoint X.left)))
        (IntersectionProductScaf_theta₀ X hfin M
          (a1p_pushforward (a3h_πO X hfin).left
            (a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left y).comap
              (a3n_σ X 1)).subschemeι)))) := by
  rw [IntersectionProductScaf_theta₀_boundary_piece,
    IntersectionProductScaf_piece_fibres X y hy,
    a1p_pushforward_add, a3k_pushforward_smul, a3k_pushforward_smul,
    IntersectionProductScaf_theta₀, IntersectionProductScaf_openFamilyCycle_add,
    IntersectionProductScaf_openFamilyCycle_smul,
    IntersectionProductScaf_openFamilyCycle_smul]
  rfl
#print axioms IntersectionProductScaf_theta₀_boundary_fibres
/-- Translation endpoint equations are regular on the open square inverse image. -/
theorem IntersectionProductScaf_squareOpen_translation_regular_equation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (z : (a3n_T (a3h_PnO n)).left) (c : ℂ) (hc : c = 0 ∨ c = 1) :
    let I := ccm3_inverseIdeal (IntersectionProductScaf_familyMap₁ X hfin M).left z
    let K := (a3n_σ (a3n_T X) c).ker.comap
      (IntersectionProductScaf_familyInclusion (a3n_T X) M).left
    ∀ x : (K.comap I.subschemeι).subscheme,
      ∃ r : I.subscheme.presheaf.stalk ((K.comap I.subschemeι).subschemeι x),
        IsSMulRegular (I.subscheme.presheaf.stalk ((K.comap I.subschemeι).subschemeι x)) r ∧
        RingHom.ker ((K.comap I.subschemeι).subschemeι.stalkMap x).hom = Ideal.span {r} := by
  have := IntersectionProductScaf_projectionTarget_integral X hfin hn
  have : Smooth (a3h_PnO n).hom := IntersectionProductScaf_projective_smooth n
  have : IsProjective (a3h_PnO n).hom :=
    ⟨⟨{ ambientDimension := n, immersion := 𝟙 _, immersion_toBase := Category.id_comp _ }⟩⟩
  have := IntersectionProductScaf_projection_flat X hfin hn
  have := IntersectionProductScaf_retainedSquareMap_flat X hfin M
  let Y := a3n_T (a3h_PnO n)
  let P := ccm3_primeIdeal (a3n_T Y).left (a3n_b Y z)
  let f := (IntersectionProductScaf_retainedSquareMap X hfin M).left ≫
    (IntersectionProductScaf_familyInclusion Y M).left
  have : Flat f := inferInstance
  have he : f ≫ (a3n_q Y).left = (IntersectionProductScaf_familyMap₁ X hfin M).left := by
    dsimp only [f]
    rw [Category.assoc, IntersectionProductScaf_familyInclusion_base_projection]
    exact congrArg Over.Hom.left (IntersectionProductScaf_retainedSquareMap_base X hfin M)
  have hI : P.comap f = ccm3_inverseIdeal
      (IntersectionProductScaf_familyMap₁ X hfin M).left z := by
    dsimp only [P]
    rw [← IntersectionProductScaf_cylinder_primeIdeal Y z,
      ← Scheme.IdealSheafData.comap_comp, he]
    rfl
  have hK : (a3n_σ Y c).ker.comap f = (a3n_σ (a3n_T X) c).ker.comap
      (IntersectionProductScaf_familyInclusion (a3n_T X) M).left :=
    IntersectionProductScaf_parameter_section_ker Y (a3n_T X) f _
      (IntersectionProductScaf_retainedSquareMap_included_parameter X hfin M) c
  dsimp only
  rw [← hI, ← hK]
  let g := (P.comap f).subschemeMap P f (P.le_map_comap f)
  have : Flat g := IntersectionProductScaf_comap_subschemeMap_flat f P
  have H := IntersectionProductScaf_flat_comap_regular_equation g
    ((a3n_σ Y c).ker.comap P.subschemeι)
    (IntersectionProductScaf_primeInput_regular_equation Y c hc (a3n_b Y z) (a3k_h_b Y z))
  have hg : g ≫ P.subschemeι = (P.comap f).subschemeι ≫ f :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hJ : ((a3n_σ Y c).ker.comap P.subschemeι).comap g =
      ((a3n_σ Y c).ker.comap f).comap (P.comap f).subschemeι := by
    calc
      _ = (a3n_σ Y c).ker.comap (g ≫ P.subschemeι) :=
        (Scheme.IdealSheafData.comap_comp _ _ _).symm
      _ = (a3n_σ Y c).ker.comap ((P.comap f).subschemeι ≫ f) := congrArg _ hg
      _ = _ := Scheme.IdealSheafData.comap_comp _ _ _
  rw [hJ] at H
  exact H
#print axioms IntersectionProductScaf_squareOpen_translation_regular_equation
/-- Translation endpoint regularity persists through extension of the square family. -/
theorem IntersectionProductScaf_squareFamily_translation_regular_equation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (y : (a3n_T X).left) (c : ℂ) (hc : c = 0 ∨ c = 1) :
    let I := IntersectionProductScaf_squarePrimeIdeal M a hfin y
    ∀ x : ((a3n_σ (a3n_T X) c).ker.comap I.subschemeι).subscheme,
      ∃ r : I.subscheme.presheaf.stalk
          (((a3n_σ (a3n_T X) c).ker.comap I.subschemeι).subschemeι x),
        IsSMulRegular (I.subscheme.presheaf.stalk
          (((a3n_σ (a3n_T X) c).ker.comap I.subschemeι).subschemeι x)) r ∧
        RingHom.ker ((((a3n_σ (a3n_T X) c).ker.comap I.subschemeι).subschemeι).stalkMap x).hom =
          Ideal.span {r} := by
  let I := ccm3_inverseIdeal (IntersectionProductScaf_familyMap₁ X hfin M).left
    ((a3h_G (a3h_πO X hfin)).left y)
  let j := (IntersectionProductScaf_familyInclusion (a3n_T X) M).left
  have : IsAffineHom j := IntersectionProductScaf_familyInclusion_affine (a3n_T X) M
  exact IntersectionProductScaf_image_regular_equation j I (a3n_σ (a3n_T X) c).ker
    (IntersectionProductScaf_section_principal (a3n_T X) c)
    (IntersectionProductScaf_squareOpen_translation_regular_equation X hfin hn M _ c hc)
#print axioms IntersectionProductScaf_squareFamily_translation_regular_equation
end OriginalDivisorEquations

end HodgeLean.Adapters
