module

public import HodgeLean.Adapters.IntersectionProductScafPart05

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart06.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A


section FaceInclusion
open scoped MonoidalCategory
open CartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Over (Spec ↧ℂ)) {n : ℕ}
  (M : Fin (n + 1) × Fin (n + 1) → ℂ)

/-- The reordered section is the product of the original section with the open parameter. -/
theorem IntersectionProductScaf_originalFace_tensor (c : ℂ) :
    IntersectionProductScaf_originalFace X M c =
      ((a3k_σO X c) ▷ IntersectionProductScaf_parameterOver M).left := by
  have h : a3k_σO (IntersectionProductScaf_familyOpen X M) c =
      (a3k_σO X c ▷ IntersectionProductScaf_parameterOver M) ≫
        (IntersectionProductScaf_originalProductIso X M).hom := by
    apply hom_ext
    · change a3k_σO (IntersectionProductScaf_familyOpen X M) c ≫
        a3n_q (IntersectionProductScaf_familyOpen X M) = _
      rw [a3k_σO_q]
      change 𝟙 _ = (a3k_σO X c ▷ IntersectionProductScaf_parameterOver M) ≫
        (lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)) ≫ fst _ _
      rw [lift_fst, comp_lift, whiskerRight_fst_assoc, whiskerRight_snd]
      change 𝟙 _ = lift (fst _ _ ≫ a3k_σO X c ≫ a3n_q X) (snd _ _)
      rw [a3k_σO_q, Category.comp_id, lift_fst_snd]
    · apply Over.OverMorphism.ext
      change a3n_σ (IntersectionProductScaf_familyOpen X M) c ≫
        a3n_p (IntersectionProductScaf_familyOpen X M) = _
      rw [a3n_σ_p]
      change _ = ((a3k_σO X c ▷ IntersectionProductScaf_parameterOver M) ≫
        (lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)) ≫ snd _ _).left
      rw [lift_snd, whiskerRight_fst_assoc]
      change _ = (CategoryTheory.Limits.pullback.fst X.hom
        (IntersectionProductScaf_parameterOver M).hom ≫ a3n_σ X c) ≫ a3n_p X
      rw [Category.assoc, a3n_σ_p, ← Category.assoc]
      rfl
  have hh := congrArg Over.Hom.left h
  change (a3k_σO (IntersectionProductScaf_familyOpen X M) c).left ≫
    (IntersectionProductScaf_originalProductIso X M).inv.left = _
  rw [hh]
  change ((a3k_σO X c ▷ IntersectionProductScaf_parameterOver M) ≫
    (IntersectionProductScaf_originalProductIso X M).hom ≫
    (IntersectionProductScaf_originalProductIso X M).inv).left = _
  rw [Iso.hom_inv_id, Category.comp_id]

/-- The open original face embeds as the corresponding face of the projective square. -/
theorem IntersectionProductScaf_originalFace_inclusion (c : ℂ) :
    IntersectionProductScaf_originalFace X M c ≫
      (IntersectionProductScaf_familyInclusion (a3n_T X) M).left =
        (IntersectionProductScaf_familyInclusion X M).left ≫ a3k_ι X c := by
  rw [IntersectionProductScaf_originalFace_tensor]
  change ((a3k_σO X c ▷ IntersectionProductScaf_parameterOver M) ≫
      (𝟙 (a3n_T X) ⊗ₘ IntersectionProductScaf_parameterOverInclusion M)).left =
    ((𝟙 X ⊗ₘ IntersectionProductScaf_parameterOverInclusion M) ≫
      (a3k_σO X c ▷ a3n_P1)).left
  simp only [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp]

#print axioms IntersectionProductScaf_originalFace_tensor
#print axioms IntersectionProductScaf_originalFace_inclusion

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original open face is the base change of the original section along the parameter projection. -/
theorem IntersectionProductScaf_originalFace_base_isPullback
    (X : Over (Spec ↧ℂ)) {n : ℕ} (M : Fin (n + 1) × Fin (n + 1) → ℂ) (c : ℂ) :
    IsPullback (IntersectionProductScaf_originalFace X M c)
      (IntersectionProductScaf_familyBase X M).left
      (IntersectionProductScaf_familyBase (a3n_T X) M).left (a3n_σ X c) := by
  have hf : IntersectionProductScaf_originalFace X M c ≫
      (IntersectionProductScaf_familyBase (a3n_T X) M).left =
      (IntersectionProductScaf_familyBase X M).left ≫ a3n_σ X c := by
    rw [IntersectionProductScaf_originalFace_tensor]
    simp [Over.whiskerRight_left, IntersectionProductScaf_familyBase, a3k_σO]
  have hs : IntersectionProductScaf_originalFace X M c ≫
      CategoryTheory.Limits.pullback.snd (a3n_T X).hom (IntersectionProductScaf_parameterOver M).hom =
      CategoryTheory.Limits.pullback.snd X.hom (IntersectionProductScaf_parameterOver M).hom := by
    rw [IntersectionProductScaf_originalFace_tensor]
    simp [Over.whiskerRight_left]
  refine IsPullback.of_right
    (h₁₂ := CategoryTheory.Limits.pullback.snd (a3n_T X).hom (IntersectionProductScaf_parameterOver M).hom)
    (h₂₂ := (a3n_T X).hom) (v₁₃ := (IntersectionProductScaf_parameterOver M).hom)
    ?_ hf (IsPullback.of_hasPullback _ _).flip
  rw [hs, show a3n_σ X c ≫ (a3n_T X).hom = X.hom from (a3k_σO X c).w]
  exact (IsPullback.of_hasPullback _ _).flip
#print axioms IntersectionProductScaf_originalFace_base_isPullback


end FaceInclusion

section FamilyDomination
open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)

/-- The open family inclusion preserves its projection to the original family. -/
theorem IntersectionProductScaf_familyInclusion_base :
    (IntersectionProductScaf_familyInclusion (a3n_T X) M).left ≫
      (a3n_q (a3n_T X)).left =
        (IntersectionProductScaf_familyBase (a3n_T X) M).left := by
  change pullback.map _ _ _ _ (𝟙 (a3n_T X).left)
    (IntersectionProductScaf_parameterInclusion M) (𝟙 (Spec ↧ℂ))
    (by simp only [Category.comp_id, Category.id_comp]) (by exact Category.comp_id _) ≫
      pullback.fst _ _ = pullback.fst _ _
  rw [pullback.map, pullback.lift_fst, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The endpoint ideal on the determinant-open square is the restriction of its ambient section ideal. -/
theorem IntersectionProductScaf_originalFace_restrict_ker
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    (M : Fin (n + 1) × Fin (n + 1) → ℂ) (c : ℂ) :
    (a3k_ι X c).ker.comap (IntersectionProductScaf_familyInclusion (a3n_T X) M).left =
      (IntersectionProductScaf_originalFace X M c).ker := by
  have : IsClosedImmersion (a3n_σ X c ≫ (a3n_q X).left) := by
    rw [a3n_σ_q]
    infer_instance
  have : IsClosedImmersion (a3n_σ X c) := IsClosedImmersion.of_comp _ (a3n_q X).left
  have h := a3k_isPullback X c
  have ho := IntersectionProductScaf_originalFace_base_isPullback X M c
  rw [← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← Scheme.IdealSheafData.comap_comp,
    IntersectionProductScaf_familyInclusion_base X M]
  rw [← ho.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
#print axioms IntersectionProductScaf_originalFace_restrict_ker

/-- The original parameter of a family member specializes that of its input. -/
theorem IntersectionProductScaf_theta₁_parameter_specializes
    (y : (a3n_T X).left) (w : (a3n_T (a3n_T X)).left)
    (hw : IntersectionProductScaf_theta₁ X hfin M
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1)) w ≠ 0) :
    a3n_h X y ⤳ a3n_h X ((a3n_q (a3n_T X)).left w) := by
  obtain ⟨u, hu, hfu⟩ := IntersectionProductScaf_openFamilyCycle_push_single_specializes
    (IntersectionProductScaf_familyInclusion (a3n_T X) M)
    (IntersectionProductScaf_familyMap₁ X hfin M)
    (a3h_G (a3h_πO X hfin)) y w hw
  have hh := hfu.map (a3n_h (a3h_PnO n)).continuous
  rw [a3h_G_h_apply] at hh
  have hp := congrArg (fun f : (IntersectionProductScaf_familyOpen (a3n_T X) M).left ⟶
      a3n_P1.left => f u) (IntersectionProductScaf_familyMap₁_parameter X hfin M)
  change a3n_p (a3h_PnO n) ((IntersectionProductScaf_familyMap₁ X hfin M).left u) =
    a3n_p X ((IntersectionProductScaf_familyBase (a3n_T X) M).left u) at hp
  have hh' := congrArg a3n_π hp
  change a3n_h (a3h_PnO n) ((IntersectionProductScaf_familyMap₁ X hfin M).left u) =
    a3n_h X ((IntersectionProductScaf_familyBase (a3n_T X) M).left u) at hh'
  rw [hh'] at hh
  rw [← hu]
  change a3n_h X y ⤳ a3n_h X
    (((IntersectionProductScaf_familyInclusion (a3n_T X) M).left ≫
      (a3n_q (a3n_T X)).left) u)
  rw [IntersectionProductScaf_familyInclusion_base]
  exact hh

#print axioms IntersectionProductScaf_theta₁_parameter_specializes

/-- A vertical input has no family member dominating the original parameter. -/
theorem IntersectionProductScaf_theta₁_not_dom_t
    (y : (a3n_T X).left) (hy : a3n_h X y ≠ genericPoint (g3c_P 1))
    (w : (a3n_T (a3n_T X)).left)
    (hw : IntersectionProductScaf_theta₁ X hfin M
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1)) w ≠ 0) :
    a3n_h X ((a3n_q (a3n_T X)).left w) ≠ genericPoint (g3c_P 1) := by
  intro hdom
  have h := IntersectionProductScaf_theta₁_parameter_specializes X hfin M y w hw
  rw [hdom] at h
  exact hy ((h.antisymm (genericPoint_specializes _)).eq)

#print axioms IntersectionProductScaf_theta₁_not_dom_t

/-- Lifting generalizations along the square-family map gives domination of the original
parameter for each member over a dominating input prime. -/
theorem IntersectionProductScaf_theta₁_dom_t_of_generalizing
    (hf : GeneralizingMap (IntersectionProductScaf_familyMap₁ X hfin M).left)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (w : (a3n_T (a3n_T X)).left)
    (hw : IntersectionProductScaf_theta₁ X hfin M
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1)) w ≠ 0) :
    a3n_h X ((a3n_q (a3n_T X)).left w) = genericPoint (g3c_P 1) := by
  obtain ⟨u, hu, hfu⟩ := IntersectionProductScaf_openFamilyCycle_push_single_image
    (IntersectionProductScaf_familyInclusion (a3n_T X) M)
    (IntersectionProductScaf_familyMap₁ X hfin M) hf
    (a3h_G (a3h_πO X hfin)) y w hw
  have hq : (a3n_q (a3n_T X)).left
      ((IntersectionProductScaf_familyInclusion (a3n_T X) M).left u) =
        (IntersectionProductScaf_familyBase (a3n_T X) M).left u := by
    change ((IntersectionProductScaf_familyInclusion (a3n_T X) M).left ≫
      (a3n_q (a3n_T X)).left) u = _
    rw [IntersectionProductScaf_familyInclusion_base]
  have hp := congrArg (fun f : (IntersectionProductScaf_familyOpen (a3n_T X) M).left ⟶
      a3n_P1.left => f u) (IntersectionProductScaf_familyMap₁_parameter X hfin M)
  change a3n_p (a3h_PnO n) ((IntersectionProductScaf_familyMap₁ X hfin M).left u) =
    a3n_p X ((IntersectionProductScaf_familyBase (a3n_T X) M).left u) at hp
  have hh : a3n_h (a3h_PnO n) ((IntersectionProductScaf_familyMap₁ X hfin M).left u) =
      a3n_h X ((IntersectionProductScaf_familyBase (a3n_T X) M).left u) :=
    congrArg a3n_π hp
  rw [← hu, hq, ← hh, hfu, a3h_G_h_apply, hy]

#print axioms IntersectionProductScaf_familyInclusion_base
#print axioms IntersectionProductScaf_theta₁_dom_t_of_generalizing

/-- A generalizing square-family map supplies original-parameter domination in square position. -/
theorem IntersectionProductScaf_squarePos_of_generalizing
    [Smooth X.hom]
    (hf : GeneralizingMap (IntersectionProductScaf_familyMap₁ X hfin M).left)
    (y : (a3n_T X).left) (hy : a3n_h X y = genericPoint (g3c_P 1))
    (w : (a3n_T (a3n_T X)).left)
    (hw : IntersectionProductScaf_theta₁ X hfin M
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1)) w ≠ 0)
    (hdoms : a3n_h (a3n_T X) w = genericPoint (g3c_P 1))
    (hfaces : ∀ d, a3o_cyc (a3n_T X) w hdoms d ≠ 0 →
      a3n_h X ((a3n_q (a3n_T X)).left d) = genericPoint (g3c_P 1))
    (hfacet : ∀ c : ℂ, (c = 0 ∨ c = 1) → ∀ z ∈ a3y_comps w (a3k_E X c),
      a3n_h (a3n_T X) z ∉ a3m_Z0 ∧ a3n_h (a3n_T X) z ∉ a3m_Zinf) :
    a3k_SquarePos X w where
  dom_s := hdoms
  dom_t := IntersectionProductScaf_theta₁_dom_t_of_generalizing
    X hfin M hf y hy w hw
  face_s := hfaces
  face_t := hfacet

#print axioms IntersectionProductScaf_squarePos_of_generalizing

end FamilyDomination

section BoundarySpecializations

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Every term of a prime boundary lies under a specialization of the input prime. -/
theorem IntersectionProductScaf_piece_specializes
    (y : (a3n_T X).left) (x : X.left) (hx : a3k_piece X y x ≠ 0) :
    (a3n_q X).left y ⤳ x := by
  by_cases hy : a3n_h X y = genericPoint (g3c_P 1)
  · rw [a3k_piece_of_dom X y hy,
      a3o_pushforward_apply X _ (a3o_cyc_supp X y hy)] at hx
    have hs (c : ℂ) (hc : a3o_cyc X y hy (a3n_σ X c x) ≠ 0) :
        (a3n_q X).left y ⤳ x := by
      obtain ⟨D, hD, _, _⟩ := a3z_principalCycle_ne_zero (a3n_T X).left y
        (a3o_φ X y hy) (a3o_φ_ne_zero X y hy) _ hc
      have h := a3z_specializes_pt y D
      rw [hD] at h
      have hq := h.map (a3n_q X).left.continuous
      rwa [a3n_q_σ_apply] at hq
    by_cases h0 : a3o_cyc X y hy (a3n_σ X 0 x) = 0
    · rw [h0, zero_add] at hx
      exact hs 1 hx
    · exact hs 0 h0
  · rw [a3k_piece, dite_eq_right hy] at hx
    exact (hx rfl).elim

#print axioms IntersectionProductScaf_piece_specializes

/-- Every boundary coefficient comes from a specialization of a member of the chain. -/
theorem IntersectionProductScaf_boundary_specializes
    (c : AlgebraicCycle (a3n_T X).left ℚ) (x : X.left)
    (hx : a3k_bd X c x ≠ 0) :
    ∃ y, c y ≠ 0 ∧ (a3n_q X).left y ⤳ x := by
  rw [a3k_bd] at hx
  obtain ⟨y, hy, hxy⟩ := a3m_exists_of_sum_apply_ne_zero _ _ x hx
  rw [a3m_smul_apply] at hxy
  exact ⟨y, (mul_ne_zero_iff.mp hxy).1,
    IntersectionProductScaf_piece_specializes X y x (mul_ne_zero_iff.mp hxy).2⟩

#print axioms IntersectionProductScaf_boundary_specializes

/-- A boundary member retains the specialization relation in the original parameter. -/
theorem IntersectionProductScaf_theta₁_boundary_parameter_specializes
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (y y' : (a3n_T X).left)
    (hy' : a3k_bd (a3n_T X) (IntersectionProductScaf_theta₁ X hfin M
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))) y' ≠ 0) :
    a3n_h X y ⤳ a3n_h X y' := by
  obtain ⟨w, hw, hwy⟩ :=
    IntersectionProductScaf_boundary_specializes (a3n_T X) _ y' hy'
  exact (IntersectionProductScaf_theta₁_parameter_specializes X hfin M y w hw).trans
    (hwy.map (a3n_h X).continuous)

#print axioms IntersectionProductScaf_theta₁_boundary_parameter_specializes

/-- A vertical input and its translated boundary both vanish at every dominating point. -/
theorem IntersectionProductScaf_theta₁_vertical_difference
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ)
    (y y' : (a3n_T X).left)
    (hy : a3n_h X y ≠ genericPoint (g3c_P 1))
    (hy' : a3n_h X y' = genericPoint (g3c_P 1)) :
    ((Function.locallyFinsuppWithin.single y 1 : AlgebraicCycle (a3n_T X).left ℚ) -
      a3k_bd (a3n_T X) (IntersectionProductScaf_theta₁ X hfin M
        (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
          (Function.locallyFinsuppWithin.single y 1)))) y' = 0 := by
  have hne : y' ≠ y := by
    intro h
    exact hy (h ▸ hy')
  have hb : a3k_bd (a3n_T X) (IntersectionProductScaf_theta₁ X hfin M
      (a1p_pushforward (a3h_G (a3h_πO X hfin)).left
        (Function.locallyFinsuppWithin.single y 1))) y' = 0 := by
    by_contra h
    have hs := IntersectionProductScaf_theta₁_boundary_parameter_specializes X hfin M y y' h
    rw [hy'] at hs
    exact hy ((hs.antisymm (genericPoint_specializes _)).eq)
  simp only [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply,
    Function.locallyFinsuppWithin.single_apply, ite_eq_right hne, hb, sub_self]

#print axioms IntersectionProductScaf_theta₁_vertical_difference

end BoundarySpecializations

section DimensionWitness

/-- The cone map for the point `[1:0]` in the projective line. -/
def IntersectionProductScaf_pointConeMap :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun i => if i = 0 then Polynomial.X else 0

/-- The cone map of a point into the projective line is surjective. -/
theorem IntersectionProductScaf_pointConeMap_surjective :
    Function.Surjective IntersectionProductScaf_pointConeMap := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨f + g, by rw [map_add, hf, hg]⟩
  | monomial n c =>
    refine ⟨MvPolynomial.C c * MvPolynomial.X 0 ^ n, ?_⟩
    simp [IntersectionProductScaf_pointConeMap, Polynomial.C_mul_X_pow_eq_monomial]

/-- Finiteness of the cone map does not force equality of projective dimensions. -/
theorem IntersectionProductScaf_pointConeMap_finite :
    IntersectionProductScaf_pointConeMap.toRingHom.Finite :=
  RingHom.Finite.of_surjective _ IntersectionProductScaf_pointConeMap_surjective

/-- For a nonzero lower-left matrix entry, the inverse image of `[1:0]` along
its own translation line has the equation `s = 0`, even after determinant contraction. -/
theorem IntersectionProductScaf_pointFamily_vertical
    (M : Fin 2 × Fin 2 → ℂ) (hm : M (1, 0) ≠ 0) :
    IntersectionProductScaf_contractAway (IntersectionProductScaf_lineDet M)
      (Ideal.span {Polynomial.C (M (1, 0)) * Polynomial.X}) =
        RingHom.ker (Polynomial.evalRingHom (0 : ℂ)) := by
  have hspan : Ideal.span {Polynomial.C (M (1, 0)) * Polynomial.X} =
      RingHom.ker (Polynomial.evalRingHom (0 : ℂ)) := by
    rw [Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr hm).map Polynomial.C),
      Polynomial.ker_evalRingHom]
    simp only [map_zero, sub_zero]
  rw [hspan]
  have : (RingHom.ker (Polynomial.evalRingHom (0 : ℂ))).IsPrime :=
    RingHom.ker_isPrime _
  apply le_antisymm
  · apply (IntersectionProductScaf_contractAway_le_prime_iff _ _ _ ?_).mpr le_rfl
    intro hd
    have hzero := RingHom.mem_ker.mp hd
    change (IntersectionProductScaf_lineDet M).eval 0 = 0 at hzero
    rw [IntersectionProductScaf_lineDet_zero] at hzero
    exact one_ne_zero hzero
  · exact IntersectionProductScaf_le_contractAway _ _

#print axioms IntersectionProductScaf_pointConeMap_surjective
#print axioms IntersectionProductScaf_pointConeMap_finite
#print axioms IntersectionProductScaf_pointFamily_vertical

end DimensionWitness

section ProjectionGeneralizations
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A finite map from a polynomial ring to a prime quotient of the same dimension
has zero kernel. -/
theorem IntersectionProductScaf_cone_injective
    {ρ σ : Type} [Fintype ρ] [Fintype σ]
    (I : Ideal (MvPolynomial σ ℂ)) [I.IsPrime] (a : ρ × σ → ℂ)
    (hfin : ((Ideal.Quotient.mk I).comp (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hdim : ringKrullDim (MvPolynomial σ ℂ ⧸ I) = Fintype.card ρ) :
    Function.Injective ((Ideal.Quotient.mk I).comp
      (a3r_lin (a3r_mat a)).toRingHom) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  have hker : I.comap (a3r_lin (a3r_mat a)) = ⊥ := by
    by_contra hne
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hd := a3r_dim_eq_of_finite I (a3r_mat a) hfin I le_rfl
    have hR : ringKrullDim (MvPolynomial ρ ℂ) = Fintype.card ρ := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        ENat.card_eq_coe_fintype_card, zero_add]
      rfl
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (R := MvPolynomial ρ ℂ) (mem_nonZeroDivisors_of_ne_zero hr0)
    have h2 : ringKrullDim (MvPolynomial ρ ℂ ⧸ I.comap (a3r_lin (a3r_mat a))) ≤
        ringKrullDim (MvPolynomial ρ ℂ ⧸ Ideal.span {r}) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor (Ideal.span_le.2
        (Set.singleton_subset_iff.2 hr))) (Ideal.Quotient.factor_surjective _)
    have h3 : ringKrullDim (MvPolynomial ρ ℂ ⧸ I.comap (a3r_lin (a3r_mat a))) + 1 ≤
        ringKrullDim (MvPolynomial ρ ℂ) := le_trans (by gcongr) h1
    rw [← hd, hdim, hR] at h3
    exact absurd h3 (by norm_cast; omega)
  ext r
  change Ideal.Quotient.mk I (a3r_lin (a3r_mat a) r) = 0 ↔ r = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change r ∈ I.comap (a3r_lin (a3r_mat a)) ↔ r = 0
  rw [hker, Ideal.mem_bot]

#print axioms IntersectionProductScaf_cone_injective

/-- Injective finite maps out of normal domains lift generalizations on spectra. -/
theorem IntersectionProductScaf_finite_generalizing
    {R S : Type} [CommRing R] [CommRing S] [IsDomain S] [IsIntegrallyClosed R]
    (f : R →+* S) (hf : f.Finite) (hi : Function.Injective f) :
    GeneralizingMap (PrimeSpectrum.comap f) := by
  letI := f.toAlgebra
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hi
  have : Algebra.IsIntegral R S := ⟨hf.to_isIntegral⟩
  exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance

attribute [local instance] Polynomial.algebra in
/-- Adjoining a parameter preserves going-down for an injective finite map from a normal domain. -/
theorem IntersectionProductScaf_polynomial_generalizing
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsIntegrallyClosed R] (f : R →+* S) (hf : f.Finite)
    (hi : Function.Injective f) :
    GeneralizingMap (PrimeSpectrum.comap (Polynomial.mapRingHom f)) := by
  let := f.toAlgebra
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hi
  have : Algebra.IsIntegral R S := ⟨hf.to_isIntegral⟩
  have : FaithfulSMul (Polynomial R) (Polynomial S) := (faithfulSMul_iff_algebraMap_injective (Polynomial R) (Polynomial S)).mpr
    (Polynomial.map_injective f hi)
  have : Algebra.IsIntegral (Polynomial R) (Polynomial S) := ⟨fun p =>
    Polynomial.isIntegral_iff_isIntegral_coeff.mpr fun i => Algebra.IsIntegral.isIntegral (p.coeff i)⟩
  exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance

#print axioms IntersectionProductScaf_polynomial_generalizing

/-- A generalizing map remains generalizing on corresponding subspaces. -/
theorem IntersectionProductScaf_generalizing_square
    {A B A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B']
    (f : A → B) (g : A' → B') (i : A' → A) (j : B' → B)
    (hf : GeneralizingMap f) (hi : Topology.IsEmbedding i)
    (hj : Topology.IsEmbedding j) (hcomm : f ∘ i = j ∘ g)
    (hrange : Set.range i = f ⁻¹' Set.range j) : GeneralizingMap g := by
  intro x y hy
  have h : j y ⤳ f (i x) := by
    rw [show f (i x) = j (g x) from congrFun hcomm x]
    exact hy.map hj.continuous
  obtain ⟨z, hzx, hz⟩ := hf h
  have hzi : z ∈ Set.range i := by
    rw [hrange]
    exact ⟨y, hz.symm⟩
  obtain ⟨z', rfl⟩ := hzi
  refine ⟨z', hi.isInducing.specializes_iff.mp hzx, hj.injective ?_⟩
  exact (congrFun hcomm z').symm.trans hz

/-- Restricting a ring map to a principal open preserves lifting of generalizations. -/
theorem IntersectionProductScaf_away_generalizing
    {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : GeneralizingMap (PrimeSpectrum.comap f)) (d : R) :
    GeneralizingMap (PrimeSpectrum.comap
      (IsLocalization.Away.map (Localization.Away d) (Localization.Away (f d)) f d)) := by
  apply IntersectionProductScaf_generalizing_square (PrimeSpectrum.comap f) _
    (PrimeSpectrum.comap (algebraMap S (Localization.Away (f d))))
    (PrimeSpectrum.comap (algebraMap R (Localization.Away d))) hf
    (PrimeSpectrum.localization_comap_isEmbedding _ (Submonoid.powers (f d)))
    (PrimeSpectrum.localization_comap_isEmbedding _ (Submonoid.powers d))
  · funext p
    apply PrimeSpectrum.ext
    ext r
    change algebraMap S (Localization.Away (f d)) (f r) ∈ p.asIdeal ↔
      IsLocalization.Away.map (Localization.Away d) (Localization.Away (f d)) f d
        (algebraMap R (Localization.Away d) r) ∈ p.asIdeal
    rw [IsLocalization.Away.map, IsLocalization.map_eq]
  · rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (f d)) (f d),
      PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
    rfl

/-- Every minimal prime of an extended prime ideal contracts to that prime under going-down. -/
theorem IntersectionProductScaf_minimalPrime_comap
    {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : GeneralizingMap (PrimeSpectrum.comap f))
    (P : Ideal R) [P.IsPrime] (Q : Ideal S) (hQ : Q ∈ (P.map f).minimalPrimes) :
    Q.comap f = P := by
  let q : PrimeSpectrum S := ⟨Q, hQ.1.1⟩
  let p : PrimeSpectrum R := ⟨P, inferInstance⟩
  have hpq : p ⤳ PrimeSpectrum.comap f q :=
    (PrimeSpectrum.le_iff_specializes _ _).mp ((Ideal.map_le_iff_le_comap).mp hQ.1.2)
  obtain ⟨q', hq', he⟩ := hf hpq
  have hqp : q'.asIdeal.comap f = P := congrArg PrimeSpectrum.asIdeal he
  have hle : q'.asIdeal ≤ Q := (PrimeSpectrum.le_iff_specializes _ _).mpr hq'
  have hge : Q ≤ q'.asIdeal := hQ.2 ⟨q'.isPrime,
    (Ideal.map_le_iff_le_comap).mpr hqp.ge⟩ hle
  exact (congrArg (Ideal.comap f) (le_antisymm hge hle)).trans hqp

#print axioms IntersectionProductScaf_generalizing_square
#print axioms IntersectionProductScaf_away_generalizing
#print axioms IntersectionProductScaf_minimalPrime_comap

/-- The finite cone projection remains generalizing after adjoining the original parameter. -/
theorem IntersectionProductScaf_relativeCone_generalizing
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : Order.height (genericPoint X.left) = n) :
    GeneralizingMap (PrimeSpectrum.comap ((Ideal.Quotient.mk (a3h_IXr (a3s_IX X))).comp
      (a3r_lin (a3h_block a)).toRingHom)) := by
  have hprime : (a3h_IXr (a3s_IX X)).IsPrime := (a3h_IXr_isPrime_dim (a3s_IX X)).1
  have hfinite := a3h_finite_rel (a3s_IX X) a hfin
  apply IntersectionProductScaf_finite_generalizing _ hfinite
  apply IntersectionProductScaf_cone_injective (a3h_IXr (a3s_IX X))
    (fun ij => a3h_block a ij.1 ij.2) hfinite
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Nat.add_assoc] using a3h_dim_IXr X n hn

#print axioms IntersectionProductScaf_finite_generalizing
#print axioms IntersectionProductScaf_relativeCone_generalizing

/-- Changing coordinates in the target preserves lifting of generalizations. -/
theorem IntersectionProductScaf_generalizing_comp_equiv {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : GeneralizingMap (PrimeSpectrum.comap f)) (e : R ≃+* R) :
    GeneralizingMap (PrimeSpectrum.comap (f.comp e.toRingHom)) := by
  have he : GeneralizingMap (PrimeSpectrum.comap e.toRingHom) :=
    (PrimeSpectrum.homeomorphOfRingEquiv e.symm).isOpenEmbedding.generalizingMap
  exact hf.comp he

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The relative cone projection lifts generalizations after adjoining and localizing the translation parameter. -/
theorem IntersectionProductScaf_relativeCone_line_generalizing
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : Order.height (genericPoint X.left) = n)
    (d : Polynomial (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) :
    let f := (Ideal.Quotient.mk (a3h_IXr (a3s_IX X))).comp
      (a3r_lin (a3h_block a)).toRingHom
    GeneralizingMap (PrimeSpectrum.comap
      (IsLocalization.Away.map (Localization.Away d)
        (Localization.Away ((Polynomial.mapRingHom f) d)) (Polynomial.mapRingHom f) d)) := by
  dsimp only
  apply IntersectionProductScaf_away_generalizing
  have hprime : (a3h_IXr (a3s_IX X)).IsPrime := (a3h_IXr_isPrime_dim (a3s_IX X)).1
  have hfinite := a3h_finite_rel (a3s_IX X) a hfin
  have : IsIntegrallyClosed (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  apply IntersectionProductScaf_polynomial_generalizing _ hfinite
  apply IntersectionProductScaf_cone_injective (a3h_IXr (a3s_IX X))
    (fun ij => a3h_block a ij.1 ij.2) hfinite
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Nat.add_assoc] using a3h_dim_IXr X n hn
/-- The finite relative cone projection composed with inverse translation on the invertible locus. -/
def IntersectionProductScaf_translatedConeMap
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    (a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ) :
    let f := (Ideal.Quotient.mk (a3h_IXr (a3s_IX X))).comp
      (a3r_lin (a3h_block a)).toRingHom
    let d := (IntersectionProductScaf_lineDet M).map
      (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)
    Polynomial (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ) →+*
      Localization.Away ((Polynomial.mapRingHom f) d) := by
  dsimp only
  let f := (Ideal.Quotient.mk (a3h_IXr (a3s_IX X))).comp
    (a3r_lin (a3h_block a)).toRingHom
  let d := (IntersectionProductScaf_lineDet M).map
    (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)
  exact (IsLocalization.Away.map (Localization.Away d)
    (Localization.Away ((Polynomial.mapRingHom f) d)) (Polynomial.mapRingHom f) d).comp
    ((IntersectionProductScaf_localizedTranslation (τ := Unit) M).toRingHom.comp
      (algebraMap (Polynomial (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) (Localization.Away d)))

/-- The translated finite relative cone projection lifts generalizations. -/
theorem IntersectionProductScaf_translatedCone_generalizing
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : Order.height (genericPoint X.left) = n)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ) :
    GeneralizingMap (PrimeSpectrum.comap (IntersectionProductScaf_translatedConeMap X a M)) := by
  let d := (IntersectionProductScaf_lineDet M).map
    (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)
  have h := IntersectionProductScaf_generalizing_comp_equiv _
    (IntersectionProductScaf_relativeCone_line_generalizing X hfin hn d)
    (IntersectionProductScaf_localizedTranslation (τ := Unit) M)
  exact h.comp (PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away d) d).generalizingMap

#print axioms IntersectionProductScaf_translatedConeMap
#print axioms IntersectionProductScaf_translatedCone_generalizing

/-- A component of an inverse-image cylinder contains no monic parameter equation. -/
theorem IntersectionProductScaf_component_monic_not_mem
    {R S : Type} [CommRing R] [CommRing S]
    (f : Polynomial R →+* S) (hf : GeneralizingMap (PrimeSpectrum.comap f))
    (I : Ideal R) [I.IsPrime] (Q : Ideal S)
    (hQ : Q ∈ ((I.map Polynomial.C).map f).minimalPrimes)
    (p : Polynomial R) (hp : p.Monic) : f p ∉ Q := by
  intro hpQ
  have hcon := IntersectionProductScaf_minimalPrime_comap f hf (I.map Polynomial.C) Q hQ
  have hpI : p ∈ I.map Polynomial.C := hcon ▸ hpQ
  have hc := (Ideal.mem_map_C_iff.mp hpI) p.natDegree
  rw [← Polynomial.leadingCoeff, hp] at hc
  exact (inferInstance : I.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem _ hc isUnit_one)
/-- A component of an inverse-image cylinder over the complex numbers contains no nonzero parameter equation. -/
theorem IntersectionProductScaf_component_parameter_not_mem
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R]
    (f : Polynomial R →+* S) (hf : GeneralizingMap (PrimeSpectrum.comap f))
    (I : Ideal R) [I.IsPrime] (Q : Ideal S)
    (hQ : Q ∈ ((I.map Polynomial.C).map f).minimalPrimes)
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    f (p.map (algebraMap ℂ R)) ∉ Q := by
  intro hpQ
  have hcon := IntersectionProductScaf_minimalPrime_comap f hf (I.map Polynomial.C) Q hQ
  have hpI : p.map (algebraMap ℂ R) ∈ I.map Polynomial.C := hcon ▸ hpQ
  have hc := (Ideal.mem_map_C_iff.mp hpI) p.natDegree
  rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hc
  have hu : IsUnit (algebraMap ℂ R p.leadingCoeff) :=
    (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)).map _
  exact (inferInstance : I.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem _ hc hu)

/-- Parameter exclusion on minimal components gives regularity when no embedded associated
primes occur in the extended cylinder quotient. -/
theorem IntersectionProductScaf_component_parameter_regular
    {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing S] [Algebra ℂ R]
    (f : Polynomial R →+* S) (hf : GeneralizingMap (PrimeSpectrum.comap f))
    (I : Ideal R) [I.IsPrime] (p : Polynomial ℂ) (hp : p ≠ 0)
    (hAssoc : ∀ P ∈ associatedPrimes S (S ⧸ (I.map Polynomial.C).map f),
      P ∈ ((I.map Polynomial.C).map f).minimalPrimes) :
    IsSMulRegular (S ⧸ (I.map Polynomial.C).map f)
      (f (p.map (algebraMap ℂ R))) := by
  apply IntersectionProductScaf_regular_of_not_mem_associatedPrimes _ _
  intro P hP
  exact IntersectionProductScaf_component_parameter_not_mem f hf I P
    (hAssoc P hP) p hp

/-- Flatness of an extended cylinder quotient transports parameter regularity to its target. -/
theorem IntersectionProductScaf_component_parameter_regular_of_flat
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R]
    (f : Polynomial R →+* S) (I : Ideal R) [Nontrivial (R ⧸ I)]
    (p : Polynomial ℂ) (hp : p ≠ 0)
    (hflat : let q := Ideal.quotientMap ((I.map Polynomial.C).map f) f Ideal.le_comap_map
      letI : Algebra (Polynomial R ⧸ I.map Polynomial.C)
          (S ⧸ (I.map Polynomial.C).map f) := q.toAlgebra
      Module.Flat (Polynomial R ⧸ I.map Polynomial.C)
        (S ⧸ (I.map Polynomial.C).map f)) :
    IsSMulRegular (S ⧸ (I.map Polynomial.C).map f)
      (f (p.map (algebraMap ℂ R))) := by
  let q := Ideal.quotientMap ((I.map Polynomial.C).map f) f Ideal.le_comap_map
  letI : Algebra (Polynomial R ⧸ I.map Polynomial.C)
      (S ⧸ (I.map Polynomial.C).map f) := q.toAlgebra
  letI : Module.Flat (Polynomial R ⧸ I.map Polynomial.C)
      (S ⧸ (I.map Polynomial.C).map f) := hflat
  have hreg := (IntersectionProductScaf_complexPolynomial_regular_quotientCylinder I p hp).of_flat
    (S := S ⧸ (I.map Polynomial.C).map f)
  intro x y hxy
  apply hreg
  change Ideal.Quotient.mk ((I.map Polynomial.C).map f)
      (f (p.map (algebraMap ℂ R))) * x =
    Ideal.Quotient.mk ((I.map Polynomial.C).map f)
      (f (p.map (algebraMap ℂ R))) * y at hxy ⊢
  exact hxy

#print axioms IntersectionProductScaf_generalizing_comp_equiv
#print axioms IntersectionProductScaf_relativeCone_line_generalizing
#print axioms IntersectionProductScaf_component_monic_not_mem
#print axioms IntersectionProductScaf_component_parameter_not_mem
#print axioms IntersectionProductScaf_component_parameter_regular
#print axioms IntersectionProductScaf_component_parameter_regular_of_flat

section TranslatedConeComponents

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
  {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
  (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
    (a3r_lin (a3r_mat a)).toRingHom).Finite)
  (hn : Order.height (genericPoint X.left) = n)
  (M : Fin (n + 1) × Fin (n + 1) → ℂ)
/-- The translated cone map evaluates a defining equation by explicit inverse substitution and projection. -/
theorem IntersectionProductScaf_translatedConeMap_C
    (F : MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ) :
    IntersectionProductScaf_translatedConeMap X a M (Polynomial.C F) =
      algebraMap _ _ ((a3h_substLine M F).map
        ((Ideal.Quotient.mk (a3h_IXr (a3s_IX X))).comp
          (a3r_lin (a3h_block a)).toRingHom)) := by
  let f := (Ideal.Quotient.mk (a3h_IXr (a3s_IX X))).comp
    (a3r_lin (a3h_block a)).toRingHom
  let d := (IntersectionProductScaf_lineDet M).map
    (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)
  change (IsLocalization.Away.map (Localization.Away d)
    (Localization.Away ((Polynomial.mapRingHom f) d)) (Polynomial.mapRingHom f) d)
      ((IntersectionProductScaf_localizedTranslation (τ := Unit) M)
        (algebraMap _ _ (Polynomial.C F))) = _
  rw [IntersectionProductScaf_localizedTranslation_C,
    IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

/-- The extended cylinder ideal equals the localized ideal of the explicit translated equations. -/
theorem IntersectionProductScaf_translatedCone_ideal
    (I : Ideal (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) :
    (I.map Polynomial.C).map (IntersectionProductScaf_translatedConeMap X a M) =
      (I.map (a3h_substLine M).toRingHom).map ((algebraMap _ _).comp
        (Polynomial.mapRingHom ((Ideal.Quotient.mk (a3h_IXr (a3s_IX X))).comp
          (a3r_lin (a3h_block a)).toRingHom))) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro F
  exact IntersectionProductScaf_translatedConeMap_C X M F

include hfin hn in
/-- Every component of the translated cone contracts to the input cylinder prime. -/
theorem IntersectionProductScaf_translatedCone_component_comap
    (I : Ideal (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) [I.IsPrime]
    (Q : _root_.Ideal _) (hQ : Q ∈ ((I.map Polynomial.C).map
      (IntersectionProductScaf_translatedConeMap X a M)).minimalPrimes) :
    Q.comap (IntersectionProductScaf_translatedConeMap X a M) = I.map Polynomial.C :=
  IntersectionProductScaf_minimalPrime_comap _
    (IntersectionProductScaf_translatedCone_generalizing X hfin hn M) _ Q hQ

include hfin hn in
/-- No translated cone component contains a nonzero polynomial in the translation parameter. -/
theorem IntersectionProductScaf_translatedCone_component_parameter
    (I : Ideal (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) [I.IsPrime]
    (Q : _root_.Ideal _) (hQ : Q ∈ ((I.map Polynomial.C).map
      (IntersectionProductScaf_translatedConeMap X a M)).minimalPrimes)
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    IntersectionProductScaf_translatedConeMap X a M
      (p.map (algebraMap ℂ (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ))) ∉ Q :=
  IntersectionProductScaf_component_parameter_not_mem _
    (IntersectionProductScaf_translatedCone_generalizing X hfin hn M) I Q hQ p hp

include hfin hn in
/-- Every translated cone component lies over the generic point of the affine translation
parameter. -/
theorem IntersectionProductScaf_translatedCone_component_parameter_generic
    (I : Ideal (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) [I.IsPrime]
    (Q : PrimeSpectrum _) (hQ : Q.asIdeal ∈ ((I.map Polynomial.C).map
      (IntersectionProductScaf_translatedConeMap X a M)).minimalPrimes) :
    let g : Polynomial ℂ →+* _ :=
      (IntersectionProductScaf_translatedConeMap X a M).comp
        (Polynomial.mapRingHom
          (algebraMap ℂ (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)))
    (Spec.map (CommRingCat.ofHom g)) Q =
      genericPoint (Spec (.of (Polynomial ℂ))) := by
  dsimp only
  apply IntersectionProductScaf_parameter_spec_generic
  intro p hp
  exact IntersectionProductScaf_translatedCone_component_parameter X hfin hn M I
    Q.asIdeal hQ p hp
include hfin hn in
/-- Equations outside the input prime remain outside every translated cone component. -/
theorem IntersectionProductScaf_translatedCone_component_constant
    (I : Ideal (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) [I.IsPrime]
    (Q : _root_.Ideal _) (hQ : Q ∈ ((I.map Polynomial.C).map
      (IntersectionProductScaf_translatedConeMap X a M)).minimalPrimes)
    (F : MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ) (hF : F ∉ I) :
    IntersectionProductScaf_translatedConeMap X a M (Polynomial.C F) ∉ Q := by
  intro h
  have hc := IntersectionProductScaf_translatedCone_component_comap X hfin hn M I Q hQ
  have hm : Polynomial.C F ∈ I.map Polynomial.C := hc ▸ h
  exact hF (by simpa only [Polynomial.coeff_C_zero] using (Ideal.mem_map_C_iff.mp hm) 0)

include hfin hn in
/-- A parameter avoided by the input prime remains generic on every translated cone component. -/
theorem IntersectionProductScaf_translatedCone_component_inputParameter_generic
    (I : Ideal (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) [I.IsPrime]
    (Q : PrimeSpectrum _) (hQ : Q.asIdeal ∈ ((I.map Polynomial.C).map
      (IntersectionProductScaf_translatedConeMap X a M)).minimalPrimes)
    (u : Polynomial ℂ →+* MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)
    (hu : ∀ p : Polynomial ℂ, p ≠ 0 → u p ∉ I) :
    let g : Polynomial ℂ →+* _ :=
      (IntersectionProductScaf_translatedConeMap X a M).comp
        ((Polynomial.C : MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ →+*
          Polynomial (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)).comp u)
    (Spec.map (CommRingCat.ofHom g)) Q =
      genericPoint (Spec (.of (Polynomial ℂ))) := by
  dsimp only
  apply IntersectionProductScaf_parameter_spec_generic
  intro p hp
  exact IntersectionProductScaf_translatedCone_component_constant X hfin hn M I
    Q.asIdeal hQ (u p) (hu p hp)

include hfin hn in
/-- Trivial contraction of an input parameter gives genericity of that parameter on every
translated cone component. -/
theorem IntersectionProductScaf_translatedCone_component_inputParameter_generic_of_comap
    (I : Ideal (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) [I.IsPrime]
    (Q : PrimeSpectrum _) (hQ : Q.asIdeal ∈ ((I.map Polynomial.C).map
      (IntersectionProductScaf_translatedConeMap X a M)).minimalPrimes)
    (u : Polynomial ℂ →+* MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)
    (hu : I.comap u = ⊥) :
    let g : Polynomial ℂ →+* _ :=
      (IntersectionProductScaf_translatedConeMap X a M).comp
        ((Polynomial.C : MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ →+*
          Polynomial (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)).comp u)
    (Spec.map (CommRingCat.ofHom g)) Q =
      genericPoint (Spec (.of (Polynomial ℂ))) := by
  apply IntersectionProductScaf_translatedCone_component_inputParameter_generic
    X hfin hn M I Q hQ u
  intro p hp hmem
  have : p ∈ I.comap u := hmem
  rw [hu, Ideal.mem_bot] at this
  exact hp this

include hfin hn in
/-- Every component prime of a translated cone contracts trivially along the translation
parameter polynomial map. -/
theorem IntersectionProductScaf_translatedCone_component_parameter_comap
    (I : Ideal (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) [I.IsPrime]
    (Q : PrimeSpectrum _) (hQ : Q.asIdeal ∈ ((I.map Polynomial.C).map
      (IntersectionProductScaf_translatedConeMap X a M)).minimalPrimes) :
    Q.asIdeal.comap
      ((IntersectionProductScaf_translatedConeMap X a M).comp
        (Polynomial.mapRingHom
          (algebraMap ℂ (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)))) = ⊥ := by
  apply IntersectionProductScaf_parameter_comap_eq_bot
  intro p hp
  exact IntersectionProductScaf_translatedCone_component_parameter X hfin hn M I Q hQ p hp

include hfin hn in
/-- The translation parameter acts regularly on the translated cone quotient when its
associated primes are all component primes. -/
theorem IntersectionProductScaf_translatedCone_parameter_regular
    (I : Ideal (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)) [I.IsPrime]
    (p : Polynomial ℂ) (hp : p ≠ 0)
    (hAssoc : ∀ P ∈ associatedPrimes _
      (_ ⧸ (I.map Polynomial.C).map
        (IntersectionProductScaf_translatedConeMap X a M)),
      P ∈ ((I.map Polynomial.C).map
        (IntersectionProductScaf_translatedConeMap X a M)).minimalPrimes) :
    IsSMulRegular
      (_ ⧸ (I.map Polynomial.C).map
        (IntersectionProductScaf_translatedConeMap X a M))
      (IntersectionProductScaf_translatedConeMap X a M
        (p.map (algebraMap ℂ (MvPolynomial (Fin (n + 1) ⊕ Unit) ℂ)))) := by
  exact IntersectionProductScaf_component_parameter_regular _
    (IntersectionProductScaf_translatedCone_generalizing X hfin hn M) I p hp hAssoc

#print axioms IntersectionProductScaf_translatedConeMap_C
#print axioms IntersectionProductScaf_translatedCone_ideal
#print axioms IntersectionProductScaf_translatedCone_component_comap
#print axioms IntersectionProductScaf_translatedCone_component_parameter
#print axioms IntersectionProductScaf_translatedCone_component_parameter_generic
#print axioms IntersectionProductScaf_translatedCone_component_constant
#print axioms IntersectionProductScaf_translatedCone_component_inputParameter_generic
#print axioms IntersectionProductScaf_translatedCone_component_inputParameter_generic_of_comap
#print axioms IntersectionProductScaf_translatedCone_component_parameter_comap
#print axioms IntersectionProductScaf_translatedCone_parameter_regular

end TranslatedConeComponents

/-- Finite projection to the dimension of `X` lifts generalizations of scheme points. -/
theorem IntersectionProductScaf_projection_generalizing
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : Order.height (genericPoint X.left) = n) :
    GeneralizingMap (a3h_π X hfin) := by
  let alg : Algebra (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial (Fin (a3s_N X + 1)) ℂ ⧸ a3s_IX X) :=
    ((Ideal.Quotient.mk (a3s_IX X)).comp (a3r_lin (a3r_mat a)).toRingHom).toAlgebra
  letI : SMul (MvPolynomial (Fin (n + 1)) ℂ)
      (MvPolynomial (Fin (a3s_N X + 1)) ℂ ⧸ a3s_IX X) := alg.toSMul
  letI : Module (MvPolynomial (Fin (n + 1)) ℂ)
      (MvPolynomial (Fin (a3s_N X + 1)) ℂ ⧸ a3s_IX X) := @Algebra.toModule _ _ _ _ alg
  have hdim := a3h_dim_cone X n hn
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial (Fin (a3s_N X + 1)) ℂ ⧸ a3s_IX X)) := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    ext r
    change Ideal.Quotient.mk (a3s_IX X) (a3r_lin (a3r_mat a) r) = 0 ↔ r = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change r ∈ (a3s_IX X).comap (a3r_lin (a3r_mat a)) ↔ r = 0
    rw [a3h_comap_IX X hfin hdim, Ideal.mem_bot]
  have : FaithfulSMul (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial (Fin (a3s_N X + 1)) ℂ ⧸ a3s_IX X) := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial (Fin (a3s_N X + 1)) ℂ ⧸ a3s_IX X)).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial (Fin (a3s_N X + 1)) ℂ ⧸ a3s_IX X) := ⟨hfin.to_isIntegral⟩
  have hgd : GeneralizingMap (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial (Fin (a3s_N X + 1)) ℂ ⧸ a3s_IX X))) :=
    Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance
  intro x y hy
  let Q : PrimeSpectrum (MvPolynomial (Fin (n + 1)) ℂ) := ⟨(a3m_projCharts n).prime y, inferInstance⟩
  have hQ : Q ⤳ PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (MvPolynomial (Fin (a3s_N X + 1)) ℂ ⧸ a3s_IX X)) (a3h_ptS X x) := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    change (a3m_projCharts n).prime y ≤
      ((a3h_ptS X x).asIdeal).comap
        ((Ideal.Quotient.mk (a3s_IX X)).comp (a3r_lin (a3r_mat a)).toRingHom)
    rw [← Ideal.comap_comap, a3h_comap_ptS]
    change (a3m_projCharts n).prime y ≤
      ((a3s_CX X).prime x).comap (a3r_lin (a3r_mat a))
    rw [← a3h_prime_π X hfin]
    exact (a3m_projCharts n).prime_mono hy
  obtain ⟨P', hP'x, hP'Q⟩ := hgd hQ
  have hP'le := (PrimeSpectrum.le_iff_specializes _ _).mpr hP'x
  set P := P'.asIdeal.comap (Ideal.Quotient.mk (a3s_IX X))
  have hPprime : P.IsPrime := Ideal.comap_isPrime _ _
  have hIXP : a3s_IX X ≤ P := by
    intro F hF
    change Ideal.Quotient.mk _ F ∈ P'.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hF]
    exact zero_mem _
  have hPQ : P.comap (a3r_lin (a3r_mat a)) = Q.asIdeal :=
    congrArg PrimeSpectrum.asIdeal hP'Q
  have hPx : P ≤ (a3s_CX X).prime x := by
    rw [← a3h_comap_ptS X x]
    exact Ideal.comap_mono hP'le
  set P₀ := (P.homogeneousCore (homogeneousSubmodule (Fin (a3s_N X + 1)) ℂ)).toIdeal
  have hP₀prime : P₀.IsPrime := hPprime.homogeneousCore
  have hP₀h : P₀.IsHomogeneous (homogeneousSubmodule (Fin (a3s_N X + 1)) ℂ) :=
    (P.homogeneousCore _).isHomogeneous
  have hP₀le : P₀ ≤ P := Ideal.toIdeal_homogeneousCore_le _ _
  have hIXP₀ : a3s_IX X ≤ P₀ := by
    intro F hF
    rw [← sum_homogeneousComponent F]
    exact Ideal.sum_mem _ fun e _ => Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨e, (mem_homogeneousSubmodule _ _).mpr (homogeneousComponent_isHomogeneous e F)⟩
      (hIXP (homogeneousComponent_mem_of_mem (a3s_IX_isHomogeneous X) hF e))
  have hQh : Q.asIdeal.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    (a3m_projCharts n).isHomogeneous_prime y
  have hcomap : P₀.comap (a3r_lin (a3r_mat a)) = Q.asIdeal := by
    refine le_antisymm (hPQ ▸ Ideal.comap_mono hP₀le) fun G hG => ?_
    rw [Ideal.mem_comap, ← sum_homogeneousComponent G, map_sum]
    refine Ideal.sum_mem _ fun e _ => Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨e, (mem_homogeneousSubmodule _ _).mpr
        (a3h_lin_isHomogeneous (a3r_mat a) (homogeneousComponent_isHomogeneous e G))⟩ ?_
    rw [← Ideal.mem_comap, hPQ]
    exact homogeneousComponent_mem_of_mem hQh hG e
  obtain ⟨j, hj⟩ := (a3s_CX X).cover x
  have hjP : MvPolynomial.X j ∉ P₀ := by
    intro h
    exact (((a3s_CX X).X_mem_prime_iff x j).mp (hPx (hP₀le h))) hj
  obtain ⟨x', hx'⟩ := a3s_exists_point X P₀ hP₀h j hjP hIXP₀
  refine ⟨x', (a3s_CX X).prime_le_iff.mp ?_, (a3m_projCharts n).prime_injective ?_⟩
  · rw [hx']
    exact hP₀le.trans hPx
  · rw [a3h_prime_π X hfin x', hx', hcomap]

#print axioms IntersectionProductScaf_projection_generalizing

/-- A finite projection to the dimension of `X` is an open map. -/
theorem IntersectionProductScaf_projection_open
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : Order.height (genericPoint X.left) = n) :
    IsOpenMap (a3h_π X hfin) := by
  exact isOpenMap_of_generalizingMap _
    (IntersectionProductScaf_projection_generalizing X hfin hn)

#print axioms IntersectionProductScaf_projection_open

/-- Comparable points in a quasi-finite fibre are equal. -/
theorem IntersectionProductScaf_fibre_specializes_eq {U Z : Scheme}
    (f : U ⟶ Z) [LocallyQuasiFinite f] {u v : U}
    (huv : u ⤳ v) (he : f u = f v) : u = v := by
  let z := f v
  let u' : f ⁻¹' {z} := ⟨u, he⟩
  let v' : f ⁻¹' {z} := ⟨v, rfl⟩
  have : DiscreteTopology (f ⁻¹' {z}) :=
    isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton z)
  have h : u' ⤳ v' := Topology.IsInducing.subtypeVal.specializes_iff.mp huv
  exact congrArg Subtype.val h.eq

#print axioms IntersectionProductScaf_fibre_specializes_eq
/-- A point above the input generic point is a component of its inverse image under a
quasi-finite map. -/
theorem IntersectionProductScaf_inverseIdeal_component_of_image {U Z : Scheme}
    (f : U ⟶ Z) [LocallyQuasiFinite f] (z : Z)
    (u : (ccm3_inverseIdeal f z).subscheme)
    (hu : f ((ccm3_inverseIdeal f z).subschemeι u) = z) :
    closure ({u} : Set (ccm3_inverseIdeal f z).subscheme) ∈
      irreducibleComponents (ccm3_inverseIdeal f z).subscheme := by
  let I := ccm3_inverseIdeal f z
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({u} : Set I.subscheme)) isIrreducible_singleton.closure
  let v := hC.1.genericPoint
  have hv : closure ({v} : Set I.subscheme) = C :=
    hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
  have hvu : v ⤳ u := by
    apply specializes_iff_mem_closure.mpr
    rw [hv]
    exact hsub (subset_closure (Set.mem_singleton u))
  have hzv : z ⤳ f (I.subschemeι v) := specializes_iff_mem_closure.mpr
    (IntersectionProductScaf_inverseIdeal_image f z v)
  have hvz : f (I.subschemeι v) ⤳ z := by
    rw [← hu]
    exact (hvu.map I.subschemeι.continuous).map f.continuous
  have he : f (I.subschemeι v) = f (I.subschemeι u) :=
    (hvz.antisymm hzv).eq.trans hu.symm
  have he' : v = u := I.subschemeι.isClosedEmbedding.injective
    (IntersectionProductScaf_fibre_specializes_eq f (hvu.map I.subschemeι.continuous) he)
  rw [← he', hv]
  exact hC

#print axioms IntersectionProductScaf_inverseIdeal_component_of_image
/-- For a generalizing quasi-finite map, the prime pullback has exactly the points of the
fibre as its nonzero coefficients. -/
theorem IntersectionProductScaf_pullbackPrime_support_iff
    {U Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : U ⟶ Z) [LocallyQuasiFinite f.left] (hf : GeneralizingMap f.left)
    (z : Z.left) (u : U.left) :
    ccm3_flatPullbackPrime f.left z u ≠ 0 ↔ f.left u = z := by
  constructor
  · intro hu
    obtain ⟨v, hv, hc⟩ := (ccm3_flatPullbackPrime_support f z u).mp hu
    rw [← hv]
    exact IntersectionProductScaf_inverseIdeal_component_image f.left hf z v hc
  · intro hu
    let I := ccm3_inverseIdeal f.left z
    have huI : u ∈ I.support := by
      change u ∈ ((ccm3_primeIdeal Z.left z).comap f.left).support
      rw [Scheme.IdealSheafData.support_comap]
      change f.left u ∈ ((Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({z} : Set Z.left), isClosed_closure⟩).support : Set Z.left)
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, hu]
      exact subset_closure (Set.mem_singleton z)
    obtain ⟨v, hv⟩ := Set.mem_range.mp (I.range_subschemeι.symm.subset huI)
    exact (ccm3_flatPullbackPrime_support f z u).mpr
      ⟨v, hv, IntersectionProductScaf_inverseIdeal_component_of_image f.left z v
        (by rw [hv]; exact hu)⟩

#print axioms IntersectionProductScaf_pullbackPrime_support_iff
/-- Prime inverse images under the finite projection have exactly its fibre points as
nonzero coefficients. -/
theorem IntersectionProductScaf_projection_pullback_support
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
    {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : Order.height (genericPoint X.left) = n)
    (z : (a3h_PnO n).left) (x : X.left) :
    ccm3_flatPullbackPrime (a3h_π X hfin) z x ≠ 0 ↔ a3h_π X hfin x = z := by
  exact IntersectionProductScaf_pullbackPrime_support_iff (a3h_πO X hfin)
    (IntersectionProductScaf_projection_generalizing X hfin hn) z x

#print axioms IntersectionProductScaf_projection_pullback_support
end ProjectionGeneralizations

end HodgeLean.Adapters
