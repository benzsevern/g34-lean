module

public import HodgeLean.Adapters.IntersectionProductScafPart11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart12Part1.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {X} {n : ℕ}


/-- Every original-face component of the actual square family has the input-image dimension. -/
theorem IntersectionProductScaf_squareFamily_original_component_height
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (w : (a3n_T (a3n_T X)).left)
    (hw : ((IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))) w ≠ 0)
    (c : ℂ) (hc : c = 0 ∨ c = 1)
    (z : (a3n_T (a3n_T X)).left) (hz : z ∈ a3y_comps w (a3k_E X c)) :
    height z = height ((a3h_G (a3h_πO X hfin)).left y) := by
  have ht := IntersectionProductScaf_theta₁_dom_t_of_generalizing X hfin M
    (IntersectionProductScaf_familyMap₁_generalizing X hfin M hn) y hy w hw
  have hd := IntersectionProductScaf_codimensionOne_height (a3n_T (a3n_T X)) w z
    (a3k_coheight_comps_E X w ht c hc hz)
  rw [IntersectionProductScaf_theta₁_push_single, a3m_smul_apply] at hw
  have hsingle := (mul_ne_zero_iff.mp hw).2
  rw [IntersectionProductScaf_theta₁_single_height X hfin M hn _ w hsingle] at hd
  exact WithTop.add_right_cancel (show (1 : ℕ∞) ≠ ⊤ from ENat.one_ne_top) hd
#print axioms IntersectionProductScaf_squareFamily_original_component_height



/-- Every nonzero prime-fibre contribution of the square family has the input-image dimension. -/
theorem IntersectionProductScaf_squareFamily_original_fibre_height
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (w : (a3n_T (a3n_T X)).left)
    (hw : ((IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))) w ≠ 0)
    (c : ℂ) (hc : c = 0 ∨ c = 1) (x : (a3n_T X).left)
    (hx : a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
      (a3k_ι X c)).subschemeι) x ≠ 0) :
    height x = height ((a3h_G (a3h_πO X hfin)).left y) := by
  have ht := IntersectionProductScaf_theta₁_dom_t_of_generalizing X hfin M
    (IntersectionProductScaf_familyMap₁_generalizing X hfin M hn) y hy w hw
  rw [← IntersectionProductScaf_originalDivisor_prime_fibre_apply X c hc w ht x,
    a3y_intersectPrime_apply] at hx
  have hz : a3k_ι X c x ∈ a3y_comps w (a3k_E X c) := by
    by_contra h
    exact hx (ite_eq_right h)
  have he := IntersectionProductScaf_squareFamily_original_component_height X hn M a hfin
    y hy w hw c hc (a3k_ι X c x) hz
  rwa [a3k_height_ι] at he
#print axioms IntersectionProductScaf_squareFamily_original_fibre_height

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every translation fibre of a square-family prime member has the input-image dimension. -/
theorem IntersectionProductScaf_squareFamily_translation_fibre_height
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (w : (a3n_T (a3n_T X)).left)
    (hw : ((IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))) w ≠ 0)
    (c : ℂ) (hc : c = 0 ∨ c = 1) (x : (a3n_T X).left)
    (hx : a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
      (a3n_σ (a3n_T X) c)).subschemeι) x ≠ 0) :
    height x = height ((a3h_G (a3h_πO X hfin)).left y) := by
  have ht := IntersectionProductScaf_theta₁_push_single_dom_s X a hfin M hn y w hw
  rw [← IntersectionProductScaf_sectionDivisor_prime_fibre_apply (a3n_T X) c hc w ht x,
    a3y_intersectPrime_apply] at hx
  have hz : a3n_σ (a3n_T X) c x ∈
      a3y_comps w (a3n_σ (a3n_T X) c (genericPoint (a3n_T X).left)) := by
    by_contra h
    exact hx (ite_eq_right h)
  have hd := IntersectionProductScaf_codimensionOne_height (a3n_T (a3n_T X)) w
    (a3n_σ (a3n_T X) c x)
    (IntersectionProductScaf_section_component_coheight (a3n_T X) w ht c hc hz)
  rw [IntersectionProductScaf_theta₁_push_single, a3m_smul_apply] at hw
  have hsingle := (mul_ne_zero_iff.mp hw).2
  rw [IntersectionProductScaf_theta₁_single_height X hfin M hn _ w hsingle,
    a3n_height_σ] at hd
  exact WithTop.add_right_cancel (show (1 : ℕ∞) ≠ ⊤ from ENat.one_ne_top) hd
#print axioms IntersectionProductScaf_squareFamily_translation_fibre_height
/-- Regular equations on the original section give the degree-weighted component fibre expansion. -/
theorem IntersectionProductScaf_originalFibre_expansion_of_regular
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1)
    (hreg : let I := IntersectionProductScaf_squarePrimeIdeal M a hfin y
      ∀ x ∈ genericPoints ((a3k_ι X c).ker.comap I.subschemeι).subscheme,
        ∃ r : I.subscheme.presheaf.stalk (((a3k_ι X c).ker.comap I.subschemeι).subschemeι x),
          IsSMulRegular (I.subscheme.presheaf.stalk
            (((a3k_ι X c).ker.comap I.subschemeι).subschemeι x)) r ∧
          RingHom.ker ((((a3k_ι X c).ker.comap I.subschemeι).subschemeι).stalkMap x).hom =
            Ideal.span {r}) :
    let W := (IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))
    IntersectionProductScaf_originalFibreCycle M a hfin y c =
      ∑ w ∈ (a3m_support_finite W).toFinset, a3m_smul (W w)
        (a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
          (a3k_ι X c)).subschemeι)) := by
  classical
  let := IntersectionProductScaf_originalSection_isClosedImmersion X c
  have : IsLocallyNoetherian (a3n_T X).left := LocallyOfFiniteType.isLocallyNoetherian (a3n_T X).hom
  have : IsNoetherian (a3n_T X).left := ⟨⟩
  have : IsLocallyNoetherian (a3n_T (a3n_T X)).left :=
    LocallyOfFiniteType.isLocallyNoetherian (a3n_T (a3n_T X)).hom
  have : IsNoetherian (a3n_T (a3n_T X)).left := ⟨⟩
  have := IntersectionProductScaf_projectionProduct_finite X hfin
  have hd : 0 < a1p_degree (a3h_G (a3h_πO X hfin)).left y :=
    (a1d_degree_pos_iff _ y).mpr (IntersectionProductScaf_finite_height _ y)
  let q : ℚ := a1p_degree (a3h_G (a3h_πO X hfin)).left y
  have hq : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast Nat.ne_of_gt hd
  let I := IntersectionProductScaf_squarePrimeIdeal M a hfin y
  let C := a2g_fundCycle I.subschemeι
  intro W
  have hW : W = a3m_smul q C := IntersectionProductScaf_squareFamily_fundCycle X M a hfin y
  have hh : ∀ w, C w ≠ 0 → ∀ x,
      a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
        (a3k_ι X c)).subschemeι) x ≠ 0 →
      height x = height ((a3h_G (a3h_πO X hfin)).left y) := by
    intro w hw x hx
    apply IntersectionProductScaf_squareFamily_original_fibre_height X hn M a hfin y hy w
      (show W w ≠ 0 from ?_) c hc x hx
    rw [hW, a3m_smul_apply]
    exact mul_ne_zero hq hw
  have he := IntersectionProductScaf_regular_section_fibre_cycle (a3k_ι X c) I hreg
    (IntersectionProductScaf_section_components_of_fibre_height (a3n_T (a3n_T X))
      (a3k_ι X c) I _ hh)
  have hs : (a3m_support_finite (a3m_smul q C)).toFinset =
      (a3m_support_finite C).toFinset := by
    ext w
    simp only [Set.Finite.mem_toFinset, Function.mem_support, a3m_smul_apply,
      ne_eq, mul_eq_zero, hq, false_or]
  change a3m_smul q (a2g_fundCycle (I.comap (a3k_ι X c)).subschemeι) = _
  rw [he, a3m_smul_sum, hW, hs]
  apply Finset.sum_congr rfl
  intro w hw
  ext x
  simp only [a3m_smul_apply, mul_assoc]
  rfl
#print axioms IntersectionProductScaf_originalFibre_expansion_of_regular




/-- Translation fibres expand with the actual square-family component multiplicities. -/
theorem IntersectionProductScaf_translationFibre_component_expansion
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left)
    (c : ℂ) (hc : c = 0 ∨ c = 1)
    :
    let W := (IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))
    IntersectionProductScaf_translationFibreCycle M a hfin y c =
      ∑ w ∈ (a3m_support_finite W).toFinset, a3m_smul (W w)
        (a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
          (a3n_σ (a3n_T X) c)).subschemeι)) := by
  classical
  have : IsClosedImmersion (a3n_σ (a3n_T X) c ≫ (a3n_q (a3n_T X)).left) := by
    rw [a3n_σ_q]
    infer_instance
  have : IsClosedImmersion (a3n_σ (a3n_T X) c) :=
    IsClosedImmersion.of_comp _ (a3n_q (a3n_T X)).left
  have : IsLocallyNoetherian (a3n_T X).left := LocallyOfFiniteType.isLocallyNoetherian (a3n_T X).hom
  have : IsNoetherian (a3n_T X).left := ⟨⟩
  have : IsLocallyNoetherian (a3n_T (a3n_T X)).left :=
    LocallyOfFiniteType.isLocallyNoetherian (a3n_T (a3n_T X)).hom
  have : IsNoetherian (a3n_T (a3n_T X)).left := ⟨⟩
  have := IntersectionProductScaf_projectionProduct_finite X hfin
  have hd : 0 < a1p_degree (a3h_G (a3h_πO X hfin)).left y :=
    (a1d_degree_pos_iff _ y).mpr (IntersectionProductScaf_finite_height _ y)
  let q : ℚ := a1p_degree (a3h_G (a3h_πO X hfin)).left y
  have hq : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast Nat.ne_of_gt hd
  let I := IntersectionProductScaf_squarePrimeIdeal M a hfin y
  let C := a2g_fundCycle I.subschemeι
  intro W
  have hW : W = a3m_smul q C := IntersectionProductScaf_squareFamily_fundCycle X M a hfin y
  have hh : ∀ w, C w ≠ 0 → ∀ x,
      a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
        (a3n_σ (a3n_T X) c)).subschemeι) x ≠ 0 →
      height x = height ((a3h_G (a3h_πO X hfin)).left y) := by
    intro w hw x hx
    apply IntersectionProductScaf_squareFamily_translation_fibre_height X hn M a hfin y w
      (show W w ≠ 0 from ?_) c hc x hx
    rw [hW, a3m_smul_apply]
    exact mul_ne_zero hq hw
  have he := IntersectionProductScaf_regular_section_fibre_cycle (a3n_σ (a3n_T X) c) I
    (fun x _ => IntersectionProductScaf_squareFamily_translation_regular_equation
      X hfin hn M y c hc x)
    (IntersectionProductScaf_section_components_of_fibre_height (a3n_T (a3n_T X))
      (a3n_σ (a3n_T X) c) I _ hh)
  have hs : (a3m_support_finite (a3m_smul q C)).toFinset =
      (a3m_support_finite C).toFinset := by
    ext w
    simp only [Set.Finite.mem_toFinset, Function.mem_support, a3m_smul_apply,
      ne_eq, mul_eq_zero, hq, false_or]
  change a3m_smul q (a2g_fundCycle (I.comap (a3n_σ (a3n_T X) c)).subschemeι) = _
  rw [he, a3m_smul_sum, hW, hs]
  apply Finset.sum_congr rfl
  intro w hw
  ext x
  simp only [a3m_smul_apply, mul_assoc]
  rfl
#print axioms IntersectionProductScaf_translationFibre_component_expansion
/-- The square boundary is the sum of its fibre cycles with the parameter divisor coefficients. -/
theorem IntersectionProductScaf_squareFamily_boundary_weighted_fibres
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (hn : height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) :
    a3k_bd (a3n_T X) ((IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))) =
      a3m_smul (a3k_cycT (a3n_T X)
        (a3n_σ (a3n_T X) 0 (genericPoint (a3n_T X).left)))
        (IntersectionProductScaf_translationFibreCycle M a hfin y 0) +
      a3m_smul (a3k_cycT (a3n_T X)
        (a3n_σ (a3n_T X) 1 (genericPoint (a3n_T X).left)))
        (IntersectionProductScaf_translationFibreCycle M a hfin y 1) := by
  rw [IntersectionProductScaf_translationFibre_component_expansion X hn M a hfin y 0 (Or.inl rfl),
    IntersectionProductScaf_translationFibre_component_expansion X hn M a hfin y 1 (Or.inr rfl)]
  ext x
  simp only [a3k_bd, a3m_sum_apply, a3m_smul_apply,
    Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  have hnz : ((IntersectionProductScaf_data M a hfin).Θ₁
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))) w ≠ 0 := by simpa using hw
  rw [IntersectionProductScaf_piece_fibres (a3n_T X) w
    (IntersectionProductScaf_theta₁_push_single_dom_s X a hfin M hn y w hnz)]
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, a3m_smul_apply]
  ring
#print axioms IntersectionProductScaf_squareFamily_boundary_weighted_fibres
/-- Original endpoint sections have regular local equations on the extended square family. -/
theorem IntersectionProductScaf_originalFibre_regular_equation
    (S : Finset (a3n_T X).left) (hn : height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
            ∀ c : ℂ, (c = 0 ∨ c = 1) →
              let I := IntersectionProductScaf_squarePrimeIdeal M a hfin y
              ∀ x ∈ genericPoints ((a3k_ι X c).ker.comap I.subschemeι).subscheme,
                ∃ r : I.subscheme.presheaf.stalk
                    (((a3k_ι X c).ker.comap I.subschemeι).subschemeι x),
                  IsSMulRegular (I.subscheme.presheaf.stalk
                    (((a3k_ι X c).ker.comap I.subschemeι).subschemeι x)) r ∧
                  RingHom.ker ((((a3k_ι X c).ker.comap I.subschemeι).subschemeι).stalkMap x).hom =
                    Ideal.span {r}}} := by
  refine a3r_generic_univ.mono fun a _ hfin => ?_
  have := IntersectionProductScaf_projection_flat X hfin hn
  refine a3r_generic_univ.mono fun M _ y _ hy c hc x _ => ?_
  exact IntersectionProductScaf_originalFibre_regular_equation_of_projection
    X hfin hn M y hy c hc x

#print axioms IntersectionProductScaf_originalFibre_regular_equation

/-- The original fibre has the component fibre lengths weighted by the actual family coefficients. -/
theorem IntersectionProductScaf_originalFibre_component_expansion
    (S : Finset (a3n_T X).left) (hn : height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
            ∀ c : ℂ, (c = 0 ∨ c = 1) →
              let W := (IntersectionProductScaf_data M a hfin).Θ₁
                (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
                  (Function.locallyFinsuppWithin.single y 1))
              IntersectionProductScaf_originalFibreCycle M a hfin y c =
                ∑ w ∈ (a3m_support_finite W).toFinset, a3m_smul (W w)
                  (a2g_fundCycle (((ccm3_primeIdeal (a3n_T (a3n_T X)).left w).comap
                    (a3k_ι X c)).subschemeι))}} := by
  refine (IntersectionProductScaf_originalFibre_regular_equation S hn).mono ?_
  intro a ha hfin
  refine (ha hfin).mono ?_
  intro M hM y hy hdom c hc
  exact IntersectionProductScaf_originalFibre_expansion_of_regular X hn M a hfin y hdom c hc
    (hM y hy hdom c hc)

/-- Every nonzero original-fibre coefficient has the dimension of its input point. -/
theorem IntersectionProductScaf_originalFibre_coefficient_height
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (S : Finset (a3n_T X).left) (hn : height (genericPoint X.left) = n) :
    a3r_Generic {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ |
      ∀ hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
          (a3r_lin (a3r_mat a)).toRingHom).Finite,
        a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
          ∀ y ∈ S, a3n_h X y = genericPoint (g3c_P 1) →
            ∀ c : ℂ, (c = 0 ∨ c = 1) → ∀ x : (a3n_T X).left,
              IntersectionProductScaf_originalFibreCycle M a hfin y c x ≠ 0 → height x = height y}} := by
  refine (IntersectionProductScaf_originalFibre_component_expansion S hn).mono ?_
  intro a ha hfin
  have := IntersectionProductScaf_projectionProduct_finite X hfin
  refine (ha hfin).mono ?_
  intro M hM y hy hdom c hc x hx
  rw [hM y hy hdom c hc] at hx
  simp only [a3m_sum_apply, a3m_smul_apply] at hx
  obtain ⟨w, hw, hwx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨hw0, hx0⟩ := mul_ne_zero_iff.mp hwx
  have he := IntersectionProductScaf_squareFamily_original_fibre_height X hn M a hfin
    y hdom w hw0 c hc x hx0
  rwa [IntersectionProductScaf_finite_height] at he
#print axioms IntersectionProductScaf_originalFibre_coefficient_height

/-- A flat pullback coefficient receives a contribution only from the image point. -/
theorem IntersectionProductScaf_flatPullback_apply_image
    {U Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : U ⟶ Z) [Flat f.left] (c : AlgebraicCycle Z.left ℚ) (u : U.left) :
    ccm3_flatPullback f.left c u =
      c (f.left u) * ccm3_flatPullbackPrime f.left (f.left u) u := by
  classical
  let h := a3m_support_finite c
  rw [ccm3_flatPullback, finsum_eq_sum_of_support_subset (s := h.toFinset)]
  · rw [a3m_sum_apply]
    simp only [Function.locallyFinsuppWithin.mapRange_apply]
    apply Finset.sum_eq_single (f.left u)
    · intro z hz hne
      have he : ccm3_flatPullbackPrime f.left z u = 0 := by
        by_contra hn
        exact hne (IntersectionProductScaf_flatPullbackPrime_image f z u hn).symm
      rw [he, mul_zero]
    · intro hn
      have hc : c (f.left u) = 0 := by
        by_contra hc
        exact hn (h.mem_toFinset.mpr hc)
      rw [hc, zero_mul]
  · intro z hz
    by_contra hn
    have hc : c z = 0 := by
      by_contra hc
      exact hn (h.mem_toFinset.mpr hc)
    apply hz
    ext x
    simp only [Function.locallyFinsuppWithin.mapRange_apply, hc, zero_mul]
    rfl
#print axioms IntersectionProductScaf_flatPullback_apply_image

open TopologicalSpace in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Flat inverse image preserves the fundamental cycle with all input and fibre multiplicities. -/
theorem IntersectionProductScaf_flatPullback_fundCycle
    {U Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : U ⟶ Z) [Flat f.left] (K : Z.left.IdealSheafData) :
    ccm3_flatPullback f.left (a2g_fundCycle K.subschemeι) =
      a2g_fundCycle (K.comap f.left).subschemeι := by
  classical
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : IsNoetherian U.left := ⟨⟩
  have : IsNoetherian Z.left := ⟨⟩
  have : NoetherianSpace K.subscheme := a2g_subscheme_noetherianSpace K
  have : NoetherianSpace (K.comap f.left).subscheme :=
    a2g_subscheme_noetherianSpace (K.comap f.left)
  let hK := genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := K.subscheme))
  let hJ := genericPoints.finite
    (NoetherianSpace.finite_irreducibleComponents (α := (K.comap f.left).subscheme))
  ext x
  rw [IntersectionProductScaf_flatPullback_apply_image]
  by_cases hx : x ∈ Set.range (K.comap f.left).subschemeι
  · obtain ⟨u, rfl⟩ := hx
    have hz : f.left ((K.comap f.left).subschemeι u) ∈ K.support := by
      have h := (K.comap f.left).range_subschemeι.subset (Set.mem_range_self u)
      rwa [Scheme.IdealSheafData.support_comap] at h
    obtain ⟨z, hz⟩ := Set.mem_range.mp (K.range_subschemeι.symm.subset hz)
    let I := ccm3_inverseIdeal f.left (K.subschemeι z)
    have hxI : (K.comap f.left).subschemeι u ∈ I.support := by
      change _ ∈ ((ccm3_primeIdeal Z.left (K.subschemeι z)).comap f.left).support
      rw [Scheme.IdealSheafData.support_comap]
      change f.left _ ∈ ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({K.subschemeι z} : Set Z.left), isClosed_closure⟩).support : Set Z.left)
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, ← hz]
      exact subset_closure (Set.mem_singleton _)
    obtain ⟨v, hv⟩ := Set.mem_range.mp (I.range_subschemeι.symm.subset hxI)
    have : NoetherianSpace I.subscheme := a2g_subscheme_noetherianSpace I
    let hI := genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := I.subscheme))
    have hc := IntersectionProductScaf_flat_comap_component_iff f.left K u z hz.symm v hv
    have hlen := IntersectionProductScaf_flat_comap_intrinsic_stalk_length f.left K u z hz.symm v hv
    rw [← hz]
    change a2g_fundCycle K.subschemeι (K.subschemeι z) *
      a2g_fundCycle I.subschemeι ((K.comap f.left).subschemeι u) = _
    rw [← hv, IntersectionProductScaf_fundCycle_apply_embedded I.subschemeι
      I.subschemeι.isClosedEmbedding.injective hI v]
    rw [hv]
    rw [IntersectionProductScaf_fundCycle_apply_embedded K.subschemeι
      K.subschemeι.isClosedEmbedding.injective hK z,
      IntersectionProductScaf_fundCycle_apply_embedded (K.comap f.left).subschemeι
        (K.comap f.left).subschemeι.isClosedEmbedding.injective hJ u]
    by_cases hzgen : z ∈ genericPoints K.subscheme
    · by_cases hvgen : v ∈ genericPoints I.subscheme
      · rw [if_pos hzgen, if_pos hvgen, if_pos (hc.mpr ⟨hzgen, hvgen⟩), hlen]
        simp only [ENat.toNat_mul, Nat.cast_mul, ccm3_genericLength, I]
      · rw [if_pos hzgen, if_neg hvgen, if_neg (fun h => hvgen (hc.mp h).2), mul_zero]
    · rw [if_neg hzgen, if_neg (fun h => hzgen (hc.mp h).1), zero_mul]
  · have hz : f.left x ∉ Set.range K.subschemeι := by
      intro hz
      apply hx
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
      exact K.range_subschemeι.subset hz
    rw [IntersectionProductScaf_fundCycle_apply_of_not_mem_range K.subschemeι hK _ hz,
      IntersectionProductScaf_fundCycle_apply_of_not_mem_range (K.comap f.left).subschemeι hJ _ hx,
      zero_mul]
#print axioms IntersectionProductScaf_flatPullback_fundCycle

open TopologicalSpace in
/-- A fibre with incompatible complex parameter has zero original cycle. -/
theorem IntersectionProductScaf_originalFibre_zero_of_parameter
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (c : ℂ)
    (hc : ¬ a3n_p X y ⤳ a3n_pt c a3n_o) :
    IntersectionProductScaf_originalFibreCycle M a hfin y c = 0 := by
  let I := (IntersectionProductScaf_squarePrimeIdeal M a hfin y).comap (a3k_ι X c)
  have : IsLocallyNoetherian (a3n_T X).left :=
    LocallyOfFiniteType.isLocallyNoetherian (a3n_T X).hom
  have : IsNoetherian (a3n_T X).left := ⟨⟩
  have : NoetherianSpace I.subscheme := a2g_subscheme_noetherianSpace I
  ext x
  change (_ : ℚ) * a2g_fundCycle I.subschemeι x = 0
  suffices h : a2g_fundCycle I.subschemeι x = 0 by rw [h, mul_zero]
  apply IntersectionProductScaf_fundCycle_apply_of_not_mem_range _
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents)
  intro hx
  have hxI := I.range_subschemeι.subset hx
  change x ∈ (I.support : Set (a3n_T X).left) at hxI
  dsimp only [I] at hxI
  rw [Scheme.IdealSheafData.support_comap] at hxI
  have hs := IntersectionProductScaf_squarePrimeIdeal_parameter_specializes
    X M a hfin y (a3k_ι X c x) hxI
  apply hc
  have he : a3n_p X ((a3n_q (a3n_T X)).left (a3k_ι X c x)) =
      a3n_pt c a3n_o := by
    have he := congrArg (fun f : (a3n_T X).left ⟶ a3n_P1.left => f x)
      (show a3k_ι X c ≫ (a3n_q (a3n_T X)).left ≫ a3n_p X =
        (a3n_q X).left ≫ X.hom ≫ a3n_pt c by
        rw [← Category.assoc, a3k_ι_q, Category.assoc, a3n_σ_p])
    exact he.trans (congrArg (a3n_pt c) (Subsingleton.elim _ _))
  rwa [he] at hs
#print axioms IntersectionProductScaf_originalFibre_zero_of_parameter
open TopologicalSpace in
/-- An input fibre with incompatible complex parameter has zero fundamental cycle. -/
theorem IntersectionProductScaf_inputFibre_zero_of_parameter
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (c : ℂ)
    (hc : ¬ a3n_p X y ⤳ a3n_pt c a3n_o) :
    a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left y).comap
      (a3n_σ X c)).subschemeι) = 0 := by
  let I := (ccm3_primeIdeal (a3n_T X).left y).comap (a3n_σ X c)
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := ⟨⟩
  have : NoetherianSpace I.subscheme := a2g_subscheme_noetherianSpace I
  ext x
  apply IntersectionProductScaf_fundCycle_apply_of_not_mem_range _
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents)
  rintro ⟨u, rfl⟩
  have hs := (specializes_iff_mem_closure.mpr
    (IntersectionProductScaf_inverseIdeal_image (a3n_σ X c) y u)).map (a3n_p X).continuous
  apply hc
  have he := congrArg (fun f : X.left ⟶ a3n_P1.left => f (I.subschemeι u)) (a3n_σ_p X c)
  change a3n_p X (a3n_σ X c (I.subschemeι u)) = _ at he
  change a3n_p X y ⤳ a3n_p X (a3n_σ X c (I.subschemeι u)) at hs
  rw [he] at hs
  exact hs.trans (specializes_of_eq (congrArg (a3n_pt c) (Subsingleton.elim _ _)))
#print axioms IntersectionProductScaf_inputFibre_zero_of_parameter
/-- An integral-line dominating input that specializes to an endpoint dominates the complex line. -/
theorem IntersectionProductScaf_parameter_generic_of_endpoint_specializes
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) (hs : a3n_p X y ⤳ a3n_pt c a3n_o) :
    a3n_p X y = genericPoint (a3m_Pn 1) := by
  apply a3k_P1_eq_generic hs
  intro he
  apply a3k_not_mem_range_σ X hy c hc
  rw [a3n_range_σ]
  exact ⟨a3n_o, he.symm⟩
#print axioms IntersectionProductScaf_parameter_generic_of_endpoint_specializes
/-- A finite projection preserves the dimension of the affine relative cone. -/
theorem IntersectionProductScaf_projected_affineCone_dimension
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : y ∈ a3h_U X) :
    ringKrullDim (Polynomial (MvPolynomial (Fin (n + 1)) ℂ) ⧸
      (((a3h_P X y hy).comap (a3r_lin (a3h_block a))).comap
        (a3h_eqT (Fin (n + 1))).symm.toRingHom)) =
      (height y : WithBot ℕ∞) + 1 := by
  let I := (a3h_P X y hy).comap (a3r_lin (a3h_block a))
  have hd := a3r_dim_eq_of_finite (a3h_IXr (a3s_IX X)) (a3h_block a)
    (a3h_finite_rel (a3s_IX X) a hfin) (a3h_P X y hy) (a3h_IXr_le_P X y hy)
  have he := ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquiv _ _ (a3h_eqT (Fin (n + 1))).symm.toRingEquiv
      (Ideal.map_comap_of_surjective _ (a3h_eqT (Fin (n + 1))).symm.surjective I).symm)
  exact he.trans (hd.symm.trans (a3h_height_add_one X y hy).symm)
#print axioms IntersectionProductScaf_projected_affineCone_dimension
/-- Inputs over a nongeneric complex parameter satisfy the original-fibre identity at both endpoints. -/
theorem IntersectionProductScaf_originalFibre_projected_input_of_parameter
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (hp : a3n_p X y ≠ genericPoint (a3m_Pn 1)) (c : ℂ) (hc : c = 0 ∨ c = 1) :
    IntersectionProductScaf_originalFibreCycle M a hfin y c =
      IntersectionProductScaf_theta₀ X hfin M
        (a1p_pushforward (a3h_πO X hfin).left
          (a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left y).comap
            (a3n_σ X c)).subschemeι))) := by
  have hs : ¬ a3n_p X y ⤳ a3n_pt c a3n_o := fun h =>
    hp (IntersectionProductScaf_parameter_generic_of_endpoint_specializes X y hy c hc h)
  rw [IntersectionProductScaf_originalFibre_zero_of_parameter X M a hfin y c hs,
    IntersectionProductScaf_inputFibre_zero_of_parameter X y c hs,
    a3k_pushforward_zero, IntersectionProductScaf_theta₀,
    IntersectionProductScaf_openFamilyCycle, IntersectionProductTrans_flatPullback_zero,
    a3k_pushforward_zero]
#print axioms IntersectionProductScaf_originalFibre_projected_input_of_parameter
/-- The projected relative cone excludes the two original endpoint equations. -/
theorem IntersectionProductScaf_projected_affineCone_endpoint_not_mem
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (y : (a3n_T X).left) (hy : y ∈ a3h_U X)
    (hdom : a3n_h X y = genericPoint (g3c_P 1))
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    Polynomial.X - Polynomial.C (MvPolynomial.C c) ∉
      (((a3h_P X y hy).comap (a3r_lin (a3h_block a))).comap
        (a3h_eqT (Fin (n + 1))).symm.toRingHom) := by
  intro h
  have he : (a3h_eqT (Fin (n + 1))).symm
      (Polynomial.X - Polynomial.C (MvPolynomial.C c)) =
      MvPolynomial.X (Sum.inr ()) - MvPolynomial.C c := by
    apply (a3h_eqT (Fin (n + 1))).injective
    rw [AlgEquiv.apply_symm_apply, map_sub, a3h_eqT_inr]
    exact congrArg (Polynomial.X - ·) ((a3h_eqT (Fin (n + 1))).commutes c).symm
  change a3r_lin (a3h_block a) ((a3h_eqT (Fin (n + 1))).symm
    (Polynomial.X - Polynomial.C (MvPolynomial.C c))) ∈ a3h_P X y hy at h
  rw [he, map_sub, a3h_lin_block_inr, a3r_lin_C] at h
  exact a3k_not_mem_range_σ X hdom c hc
    (IntersectionProductScaf_mem_section_of_parameter_mem X y hy c h)
#print axioms IntersectionProductScaf_projected_affineCone_endpoint_not_mem
/-- Endpoint pencil equations force a strict height bound on actual spatial scheme points. -/
theorem IntersectionProductScaf_generic_endpoint_pencil_height
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (y : (a3n_T X).left) (hy : y ∈ a3h_U X)
    (hdom : a3n_h X y = genericPoint (g3c_P 1)) (hdim : 1 ≤ height y)
    (c : ℂ) (hc : c = 0 ∨ c = 1) :
    a3r_Generic {M : Fin (n + 1) × Fin (n + 1) → ℂ |
      ∀ t : ℂ, ∀ x : X.left,
        let J := (((a3h_P X y hy).comap (a3r_lin (a3h_block a))).comap
          (a3h_eqT (Fin (n + 1))).symm.toRingHom)
        let A := (1 - t) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) +
          t • Matrix.of (fun i j => M (i, j))
        J.map (Polynomial.evalRingHom (MvPolynomial.C c)) ≤
          (((a3s_CX X).prime x).comap (a3r_lin (a3r_mat a))).comap
            (a3r_lin A).toRingHom → height x < height y} := by
  let J := (((a3h_P X y hy).comap (a3r_lin (a3h_block a))).comap
    (a3h_eqT (Fin (n + 1))).symm.toRingHom)
  have : J.IsPrime := Ideal.IsPrime.comap _
  have hdJ := IntersectionProductScaf_projected_affineCone_dimension X a hfin y hy
  obtain ⟨_, my, hmy, _⟩ := a1d_height_eq_trdeg (X := a3n_T X) y
  have hmy1 : 1 ≤ my := by exact_mod_cast (hmy ▸ hdim)
  have hd : 2 ≤ ringKrullDim (Polynomial (MvPolynomial (Fin (n + 1)) ℂ) ⧸ J) := by
    rw [hdJ, hmy]
    exact WithBot.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (my : ℕ∞) + 1 by
      exact_mod_cast (show 2 ≤ my + 1 by omega))
  refine (IntersectionProductScaf_generic_endpoint_pencil_dimension J c
    (IntersectionProductScaf_projected_affineCone_endpoint_not_mem X a y hy hdom c hc) hd).mono ?_
  intro M hM t x J' A heq
  let Q := ((a3s_CX X).prime x).comap (a3r_lin (a3r_mat a))
  have : Q.IsPrime := Ideal.IsPrime.comap _
  have hb := hM t Q inferInstance heq
  have hx : ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ Q) =
      (height x : WithBot ℕ∞) + 1 := by
    rw [← a3r_dim_eq_of_finite (a3s_IX X) (a3r_mat a) hfin
      ((a3s_CX X).prime x) (a3s_IX_le X x)]
    exact (a3s_height_add_one X x).symm
  rw [hx, hdJ] at hb
  obtain ⟨_, mx, hmx, _⟩ := a1d_height_eq_trdeg (X := X) x
  rw [hmx, hmy] at hb ⊢
  have hb' : mx + 1 + 1 ≤ my + 1 := by exact_mod_cast hb
  exact_mod_cast (show mx < my by omega)
#print axioms IntersectionProductScaf_generic_endpoint_pencil_height
/-- A nonzero prime of the complex affine parameter line contains a scalar equation. -/
theorem IntersectionProductScaf_parameter_prime_scalar
    (P : Ideal (Polynomial ℂ)) [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ c : ℂ, Polynomial.X - Polynomial.C c ∈ P := by
  let f := Submodule.IsPrincipal.generator P
  have hf := Submodule.IsPrincipal.prime_generator_of_isPrime P hP
  have hd := IsAlgClosed.degree_eq_one_of_irreducible ℂ hf.irreducible
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root f (by rw [hd]; exact one_ne_zero)
  have hdiv : f ∣ Polynomial.X - Polynomial.C c :=
    (Polynomial.irreducible_X_sub_C c).dvd_symm hf.irreducible
      (Polynomial.dvd_iff_isRoot.mpr hc)
  obtain ⟨r, hr⟩ := hdiv
  refine ⟨c, ?_⟩
  rw [hr]
  exact P.mul_mem_right r (Submodule.IsPrincipal.generator_mem P)
#print axioms IntersectionProductScaf_parameter_prime_scalar
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The affine determinant chart consists exactly of primes avoiding its determinant. -/
theorem IntersectionProductScaf_parameterChart_mem_range_iff
    {σ : Type} [Fintype σ] [DecidableEq σ] (M : σ × σ → ℂ)
    (q : Spec (a3m_PnT 1 0)) :
    q ∈ Set.range (IntersectionProductScaf_parameterChart M) ↔
      IntersectionProductScaf_lineDet M ∉ q.asIdeal.comap (a3n_chartEquiv 0).toRingHom := by
  let r := PrimeSpectrum.comap (a3n_chartEquiv 0).toRingHom q
  have he : Function.Injective (PrimeSpectrum.comap (a3n_chartEquiv 0).toRingHom) :=
    PrimeSpectrum.comap_injective_of_surjective _ (a3n_chartEquiv 0).surjective
  have hmap (u : IntersectionProductScaf_parameterScheme M) :
      PrimeSpectrum.comap (a3n_chartEquiv 0).toRingHom
          (IntersectionProductScaf_parameterChart M u) =
        PrimeSpectrum.comap (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M)) u := by
    apply PrimeSpectrum.ext
    ext p
    change algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M)
      ((a3n_chartEquiv 0).symm ((a3n_chartEquiv 0) p)) ∈ u.asIdeal ↔ _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  have hr : q ∈ Set.range (IntersectionProductScaf_parameterChart M) ↔
      r ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M))) := by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, (hmap u).symm⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, he ((hmap u).trans hu)⟩
  rw [hr, PrimeSpectrum.localization_away_comap_range
    (IntersectionProductScaf_lineRing M) (IntersectionProductScaf_lineDet M)]
  rfl
#print axioms IntersectionProductScaf_parameterChart_mem_range_iff
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every affine point outside the family open lies on a singular scalar pencil fibre. -/
theorem IntersectionProductScaf_affine_boundary_section
    (X : Over (Spec ↧ℂ)) {σ : Type} [Fintype σ] [DecidableEq σ] (M : σ × σ → ℂ)
    (x : (a3n_T X).left) (hxU : x ∈ a3h_U X)
    (hx : x ∉ Set.range (IntersectionProductScaf_familyInclusion X M).left) :
    ∃ t : ℂ, x = a3n_σ X t ((a3n_q X).left x) ∧
      (IntersectionProductScaf_lineDet M).eval t = 0 := by
  have hp : a3n_p X x ∉ Set.range (IntersectionProductScaf_parameterInclusion M) := by
    rwa [IntersectionProductScaf_familyInclusion_range] at hx
  obtain ⟨q, hq⟩ := hxU
  let P := q.asIdeal.comap (a3n_chartEquiv 0).toRingHom
  have : P.IsPrime := Ideal.IsPrime.comap _
  have hd : IntersectionProductScaf_lineDet M ∈ P := by
    by_contra hn
    obtain ⟨u, hu⟩ := (IntersectionProductScaf_parameterChart_mem_range_iff M q).mpr hn
    apply hp
    refine ⟨u, ?_⟩
    change a3m_Pnκ 1 0 (IntersectionProductScaf_parameterChart M u) = _
    rw [hu]
    exact hq
  have hP : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hd
    exact IntersectionProductScaf_lineDet_ne_zero M hd
  obtain ⟨t, ht⟩ := IntersectionProductScaf_parameter_prime_scalar P hP
  have hxsec : x ∈ Set.range (a3n_σ X t) := by
    rw [a3n_range_σ, Set.mem_preimage, ← hq]
    exact a3n_mem_range_pt t q ht
  obtain ⟨z, hz⟩ := hxsec
  refine ⟨t, ?_, ?_⟩
  · rw [← hz, a3n_q_σ_apply]
  · by_contra hd
    apply hx
    rw [← hz]
    exact IntersectionProductScaf_section_mem_familyOpen X M t (isUnit_iff_ne_zero.mpr hd) z
#print axioms IntersectionProductScaf_affine_boundary_section
open TopologicalSpace in
/-- Equations on an ideal support remain valid in every open chart after extension. -/
theorem IntersectionProductScaf_extendedIdeal_chart_vanishing
    {U V W : Scheme} (i : U ⟶ V) [QuasiCompact i] (I : U.IdealSheafData)
    (j : W ⟶ V) [IsOpenImmersion j] (s : Γ(W, ⊤))
    (hs : ∀ w : W, j w ∈ i '' I.support →
      ¬ IsUnit (W.presheaf.germ ⊤ w (by trivial) s))
    (w : W) (hw : j w ∈ (I.map i).support) :
    ¬ IsUnit (W.presheaf.germ ⊤ w (by trivial) s) := by
  rw [Scheme.IdealSheafData.support_map] at hw
  change w ∈ j ⁻¹' closure (i '' I.support) at hw
  rw [j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous] at hw
  have hsub : j ⁻¹' (i '' I.support) ⊆ (W.basicOpen s : Set W)ᶜ := by
    intro x hx
    exact fun h => hs x hx ((W.mem_basicOpen_top s x).mp h)
  have hv := closure_minimal hsub (W.basicOpen s).isOpen.isClosed_compl hw
  exact fun h => hv ((W.mem_basicOpen_top s w).mpr h)
#print axioms IntersectionProductScaf_extendedIdeal_chart_vanishing
open MvPolynomial in
/-- A parameter equation in an ideal specializes every relative polynomial modulo that ideal. -/
theorem IntersectionProductScaf_relative_equation_specialization
    {R σ : Type} [CommRing R] (P : Ideal R) (s : ℂ →+* R) (t : R)
    (v : σ → R) (c : ℂ) (ht : t - s c ∈ P)
    (F : MvPolynomial σ (Polynomial ℂ)) :
    eval₂Hom (Polynomial.eval₂RingHom s t) v F ∈ P ↔
      eval₂Hom s v (MvPolynomial.map (Polynomial.evalRingHom c) F) ∈ P := by
  have he : (Ideal.Quotient.mk P).comp (eval₂Hom (Polynomial.eval₂RingHom s t) v) =
      ((Ideal.Quotient.mk P).comp (eval₂Hom s v)).comp
        (MvPolynomial.map (Polynomial.evalRingHom c)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have ht' : Ideal.Quotient.mk P t = Ideal.Quotient.mk P (s c) :=
        Ideal.Quotient.eq.mpr ht
      induction r using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [Polynomial.coe_eval₂RingHom, ht']
    · intro k
      simp
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.of_eq (congrArg (· = 0) (congrArg (fun h : MvPolynomial σ (Polynomial ℂ) →+* R ⧸ P => h F) he))
#print axioms IntersectionProductScaf_relative_equation_specialization

section ClosedParameterHeight
open CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- A point over a closed complex parameter has the height of its spatial projection. -/
theorem IntersectionProductScaf_height_of_closed_parameter
    (X : Over (Spec ↧ℂ)) (x : (a3n_T X).left)
    (hx : IsClosed ({a3n_p X x} : Set (a3m_Pn 1))) :
    height x = height ((a3n_q X).left x) := by
  let p := a3n_p X x
  let i := (a3m_Pn 1).fromSpecResidueField p
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsFinite (i ≫ a3n_P1.hom) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let f := pullback.fst (a3n_p X) i
  let q := f ≫ (a3n_q X).left
  have ht := (IsPullback.of_hasPullback (a3n_p X) i).flip.paste_vert
    (IsPullback.of_hasPullback X.hom a3n_P1.hom).flip
  have : IsFinite q := MorphismProperty.of_isPullback ht inferInstance
  let r : Spec ((a3m_Pn 1).residueField p) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨z, hzx, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a3n_p X)
    (g := i) x r (by simp [i, p])
  have h₁ := IntersectionProductScaf_finite_height f z
  have h₂ := IntersectionProductScaf_finite_height q z
  rw [show f z = x from hzx] at h₁
  change height ((a3n_q X).left (f z)) = _ at h₂
  rw [hzx] at h₂
  exact h₁.trans h₂.symm
#print axioms IntersectionProductScaf_height_of_closed_parameter
/-- Every nongeneric point of the complex projective line is closed. -/
theorem IntersectionProductScaf_P1_isClosed_of_ne_generic
    (p : a3m_Pn 1) (hp : p ≠ genericPoint (a3m_Pn 1)) :
    IsClosed ({p} : Set (a3m_Pn 1)) := by
  apply isClosed_of_closure_subset
  intro q hq
  apply Set.mem_singleton_iff.mpr
  by_contra h
  exact hp (a3k_P1_eq_generic (specializes_iff_mem_closure.mpr hq) (Ne.symm h))
#print axioms IntersectionProductScaf_P1_isClosed_of_ne_generic

/-- Every point outside the translation open has the height of its spatial projection. -/
theorem IntersectionProductScaf_height_of_family_boundary
    (X : Over (Spec ↧ℂ)) {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : σ × σ → ℂ) (x : (a3n_T X).left)
    (hx : x ∉ Set.range (IntersectionProductScaf_familyInclusion X M).left) :
    height x = height ((a3n_q X).left x) := by
  by_cases hU : x ∈ a3h_U X
  · obtain ⟨t, ht, -⟩ := IntersectionProductScaf_affine_boundary_section X M x hU hx
    exact (congrArg height ht).trans (a3n_height_σ X t ((a3n_q X).left x))
  · apply IntersectionProductScaf_height_of_closed_parameter X x
    apply IntersectionProductScaf_P1_isClosed_of_ne_generic
    intro hp
    apply hU
    change a3n_p X x ∈ Set.range (a3m_Pnκ 1 0)
    rw [hp, a3n_genericPoint_P1]
    exact ⟨a3n_bot 0, rfl⟩
#print axioms IntersectionProductScaf_height_of_family_boundary
end ClosedParameterHeight

section FamilyBoundaryParameter
open CategoryTheory.Limits
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {σ : Type} [Fintype σ] [DecidableEq σ]
/-- The family parameter as a morphism to the integral affine chart. -/
def IntersectionProductScaf_familyIntegralParameterChart
    (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) :
    (IntersectionProductScaf_familyOpen Y M).left ⟶ Spec (.of a3m_Away1) :=
  pullback.snd Y.hom (IntersectionProductScaf_parameterOver M).hom ≫
    IntersectionProductScaf_parameterChart M ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := ℤ) (A := ℂ) (B := a3m_Away1)).toRingHom)

/-- The integral parameter chart represents the translation parameter of the family inclusion. -/
theorem IntersectionProductScaf_familyIntegralParameterChart_inclusion
    (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) :
    IntersectionProductScaf_familyIntegralParameterChart Y M ≫ g3c_chartι 1 0 =
      (IntersectionProductScaf_familyInclusion Y M).left ≫ a3n_h Y := by
  change _ = (IntersectionProductScaf_familyInclusion Y M).left ≫ a3n_p Y ≫ a3n_π
  rw [← Category.assoc, IntersectionProductScaf_familyInclusion_parameter]
  simp only [IntersectionProductScaf_familyIntegralParameterChart, Category.assoc,
    IntersectionProductScaf_parameterOverInclusion, Over.homMk_left,
    IntersectionProductScaf_parameterInclusion, a3m_Pnκ, a3m_prodChart_snd]
#print axioms IntersectionProductScaf_familyIntegralParameterChart_inclusion
#print axioms IntersectionProductScaf_familyIntegralParameterChart

/-- Scalar sections commute with morphisms of complex schemes. -/
theorem IntersectionProductScaf_complexScalars_map
    {Y Z : Over (Spec ↧ℂ)} (f : Z ⟶ Y) (c : ℂ) :
    f.left.appTop (IntersectionProductScaf_complexScalars Y c) =
      IntersectionProductScaf_complexScalars Z c := by
  simp only [IntersectionProductScaf_complexScalars, RingHom.comp_apply]
  rw [← a3m_appTop_comp_apply, Over.w f]
#print axioms IntersectionProductScaf_complexScalars_map
/-- The family matrix is the scalar pencil evaluated in its parameter section. -/
theorem IntersectionProductScaf_familyMatrix_pencil
    (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) :
    IntersectionProductScaf_familyMatrix Y M =
      (1 - IntersectionProductScaf_familyParameterSections Y M Polynomial.X) • 1 +
      IntersectionProductScaf_familyParameterSections Y M Polynomial.X •
        (IntersectionProductScaf_complexScalars (IntersectionProductScaf_familyOpen Y M)).mapMatrix
          (a3r_mat M) := by
  ext i j
  change IntersectionProductScaf_familyParameterSections Y M
    (IntersectionProductScaf_lineMatrix M i j) = _
  simp only [IntersectionProductScaf_lineMatrix, map_add, map_mul, map_sub, map_one,
    IntersectionProductScaf_familyParameterSections_C]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij, a3r_mat, IntersectionProductScaf_complexScalars, CommRingCat.Hom.hom]
#print axioms IntersectionProductScaf_familyMatrix_pencil

/-- The integral affine parameter chart reads the family polynomial parameter. -/
theorem IntersectionProductScaf_familyParameterSections_chart
    (Y : Over (Spec ↧ℂ)) (M : σ × σ → ℂ) :
    (pullback.snd Y.hom (IntersectionProductScaf_parameterOver M).hom ≫
      IntersectionProductScaf_parameterChart M ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := ℤ) (A := ℂ) (B := a3m_Away1)).toRingHom)).appTop
      ((Scheme.ΓSpecIso _).inv a3m_t₁) =
        IntersectionProductScaf_familyParameterSections Y M Polynomial.X := by
  simp only [a3m_appTop_comp_apply, g3c_SpecMap_appTop_ΓSpecIso_inv,
    IntersectionProductScaf_parameterChart, IntersectionProductScaf_familyParameterSections,
    RingHom.comp_apply]
  apply congrArg (fun s => (pullback.snd Y.hom
    (IntersectionProductScaf_parameterOver M).hom).appTop s)
  erw [g3c_SpecMap_appTop_ΓSpecIso_inv, g3c_SpecMap_appTop_ΓSpecIso_inv]
  apply congrArg (fun c => (Scheme.ΓSpecIso (.of (IntersectionProductScaf_lineRing M))).inv
    (algebraMap (Polynomial ℂ) (IntersectionProductScaf_lineRing M) c))
  apply (a3n_chartEquiv 0).injective
  change (a3n_chartEquiv 0) ((a3n_chartEquiv 0).symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  simp [a3n_chartEquiv, polyEquivTensor_apply, a3n_awayEquiv, a3n_ev, a3m_t₁]
#print axioms IntersectionProductScaf_familyParameterSections_chart

end FamilyBoundaryParameter

end HodgeLean.Adapters
