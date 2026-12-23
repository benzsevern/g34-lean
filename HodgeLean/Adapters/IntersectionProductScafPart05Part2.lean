module

public import HodgeLean.Adapters.IntersectionProductScafPart05Part1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart05Part2.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A


section ParameterCompatibility

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory.Limits

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
  {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
  (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp (a3r_lin (a3r_mat a)).toRingHom).Finite)
  (M : Fin (n + 1) × Fin (n + 1) → ℂ)

/-- Forget the original parameter while retaining the translation parameter. -/
def IntersectionProductScaf_forgetOriginal :
    IntersectionProductScaf_familyOpen (a3n_T X) M ⟶ IntersectionProductScaf_familyOpen X M :=
  Over.homMk
    (pullback.lift ((IntersectionProductScaf_familyBase (a3n_T X) M ≫ a3n_q X).left)
      (pullback.snd (a3n_T X).hom (IntersectionProductScaf_parameterOver M).hom)
      ((IntersectionProductScaf_familyBase (a3n_T X) M ≫ a3n_q X).w.trans pullback.condition))
    ((pullback.lift_fst_assoc _ _ _ _).trans
      (IntersectionProductScaf_familyBase (a3n_T X) M ≫ a3n_q X).w)

/-- Forgetting the original parameter preserves the coordinates on `X`. -/
theorem IntersectionProductScaf_forgetOriginal_base :
    (IntersectionProductScaf_forgetOriginal X M).left ≫
        (IntersectionProductScaf_familyBase X M).left =
      (IntersectionProductScaf_familyBase (a3n_T X) M).left ≫ (a3n_q X).left :=
  pullback.lift_fst _ _ _

/-- The translation matrix is independent of the original parameter. -/
theorem IntersectionProductScaf_forgetOriginal_matrix :
    (IntersectionProductScaf_forgetOriginal X M).left.appTop.hom.mapMatrix
        (IntersectionProductScaf_familyMatrix X M) =
      IntersectionProductScaf_familyMatrix (a3n_T X) M := by
  ext i j
  change (IntersectionProductScaf_forgetOriginal X M).left.appTop
    ((pullback.snd X.hom (IntersectionProductScaf_parameterOver M).hom).appTop
      ((Scheme.ΓSpecIso (.of (IntersectionProductScaf_lineRing M))).inv
        (IntersectionProductScaf_localLineMatrix M i j))) = _
  erw [← a3m_appTop_comp_apply]
  have hp : (IntersectionProductScaf_forgetOriginal X M).left ≫
      pullback.snd X.hom (IntersectionProductScaf_parameterOver M).hom =
        pullback.snd (a3n_T X).hom (IntersectionProductScaf_parameterOver M).hom :=
    pullback.lift_snd _ _ _
  rw [hp]
  rfl

/-- The projective part of the square family is the one-parameter translation after
forgetting the original parameter. -/
theorem IntersectionProductScaf_squareMapToProjective_eq :
    IntersectionProductScaf_squareMapToProjective X hfin M =
      IntersectionProductScaf_forgetOriginal X M ≫ IntersectionProductScaf_familyMap₀ X hfin M := by
  let g := IntersectionProductScaf_forgetOriginal X M
  have hB : IsUnit (g.left.appTop.hom.mapMatrix (IntersectionProductScaf_familyMatrix X M)).det := by
    rw [IntersectionProductScaf_forgetOriginal_matrix]
    exact IntersectionProductScaf_familyMatrix_det (a3n_T X) M
  have h := IntersectionProductScaf_translatedProjection₀_natural X hfin
    (IntersectionProductScaf_familyOpen X M) (IntersectionProductScaf_familyOpen (a3n_T X) M)
    (IntersectionProductScaf_familyBase X M).left g.left
    (IntersectionProductScaf_familyMatrix X M) (IntersectionProductScaf_familyMatrix_det X M) hB
  dsimp only [g] at h
  simp only [IntersectionProductScaf_forgetOriginal_base,
    IntersectionProductScaf_forgetOriginal_matrix] at h
  apply Over.OverMorphism.ext
  change (IntersectionProductScaf_squareMapToProjective X hfin M).left =
    g.left ≫ (IntersectionProductScaf_familyMap₀ X hfin M).left
  apply pullback.hom_ext
  · change (IntersectionProductScaf_squareMapToProjective X hfin M).left ≫
        (a3h_PnO n).hom =
      (g.left ≫ (IntersectionProductScaf_familyMap₀ X hfin M).left) ≫ (a3h_PnO n).hom
    rw [Category.assoc, (IntersectionProductScaf_familyMap₀ X hfin M).w, g.w]
    exact (IntersectionProductScaf_squareMapToProjective X hfin M).w
  · change (pullback.lift _ _ _) ≫ pullback.snd _ _ =
      (g.left ≫ pullback.lift _ _ _) ≫ pullback.snd _ _
    rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
    exact h.symm

/-- The original parameter is retained by the square-family map. -/
theorem IntersectionProductScaf_familyMap₁_parameter :
    (IntersectionProductScaf_familyMap₁ X hfin M).left ≫ a3n_p (a3h_PnO n) =
      (IntersectionProductScaf_originalParameter X M).left :=
  pullback.lift_snd _ _ _


#print axioms IntersectionProductScaf_forgetOriginal_base
#print axioms IntersectionProductScaf_forgetOriginal_matrix
#print axioms IntersectionProductScaf_squareMapToProjective_eq
#print axioms IntersectionProductScaf_familyMap₁_parameter

/-- Forgetting the original parameter commutes with every section of the open family. -/
theorem IntersectionProductScaf_familySection_forgetOriginal (c : ℂ)
    (hc : IsUnit ((IntersectionProductScaf_lineDet M).eval c)) :
    IntersectionProductScaf_familySection (a3n_T X) M c hc ≫
      (IntersectionProductScaf_forgetOriginal X M).left =
        (a3n_q X).left ≫ IntersectionProductScaf_familySection X M c hc := by
  apply pullback.hom_ext
  · change (_ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ =
      (_ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
    rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
    change IntersectionProductScaf_familySection (a3n_T X) M c hc ≫
      (IntersectionProductScaf_familyBase (a3n_T X) M).left ≫ (a3n_q X).left =
        (a3n_q X).left ≫ 𝟙 X.left
    rw [← Category.assoc]
    simp only [IntersectionProductScaf_familySection, IntersectionProductScaf_familyBase,
      Over.homMk_left, pullback.lift_fst, Category.id_comp, Category.comp_id]
  · change (_ ≫ pullback.lift _ _ _) ≫ pullback.snd _ _ =
      (_ ≫ pullback.lift _ _ _) ≫ pullback.snd _ _
    rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
    change (pullback.lift _ _ _) ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd, ← Category.assoc, (a3n_q X).w]

#print axioms IntersectionProductScaf_familySection_forgetOriginal

/-- At translation parameter zero the square map is the original product projection. -/
theorem IntersectionProductScaf_familyMap₁_zero :
    IntersectionProductScaf_familySection (a3n_T X) M 0 (by
      rw [IntersectionProductScaf_lineDet_zero]; exact isUnit_one) ≫
        (IntersectionProductScaf_familyMap₁ X hfin M).left =
          (a3h_G (a3h_πO X hfin)).left := by
  apply pullback.hom_ext
  · change (_ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
    rw [Category.assoc, pullback.lift_fst, IntersectionProductScaf_squareMapToProjective_eq]
    change IntersectionProductScaf_familySection (a3n_T X) M 0 _ ≫
      (IntersectionProductScaf_forgetOriginal X M).left ≫
      (IntersectionProductScaf_familyMap₀ X hfin M).left = _
    rw [← Category.assoc, IntersectionProductScaf_familySection_forgetOriginal,
      Category.assoc, IntersectionProductScaf_familyMap₀_zero]
    exact (a3h_G_q (a3h_πO X hfin)).symm
  · change (_ ≫ (IntersectionProductScaf_familyMap₁ X hfin M).left) ≫
      a3n_p (a3h_PnO n) = (a3h_G (a3h_πO X hfin)).left ≫ a3n_p (a3h_PnO n)
    rw [Category.assoc, IntersectionProductScaf_familyMap₁_parameter, a3h_G_p]
    change IntersectionProductScaf_familySection (a3n_T X) M 0 _ ≫
      (IntersectionProductScaf_familyBase (a3n_T X) M).left ≫ a3n_p X = a3n_p X
    rw [← Category.assoc]
    simp only [IntersectionProductScaf_familySection, IntersectionProductScaf_familyBase,
      Over.homMk_left, pullback.lift_fst, Category.id_comp]

#print axioms IntersectionProductScaf_familyMap₁_zero

/-- The extended square ideal restricts at zero to the inverse image under the product projection. -/
theorem IntersectionProductScaf_squareIdeal_zero
    (I : (a3n_T (a3h_PnO n)).left.IdealSheafData) :
    ((I.comap (IntersectionProductScaf_familyMap₁ X hfin M).left).map
      (IntersectionProductScaf_familyInclusion (a3n_T X) M).left).comap
        (a3n_σ (a3n_T X) 0) = I.comap (a3h_G (a3h_πO X hfin)).left := by
  rw [← IntersectionProductScaf_familySection_inclusion (a3n_T X) M 0 (by
    rw [IntersectionProductScaf_lineDet_zero]; exact isUnit_one),
    Scheme.IdealSheafData.comap_comp, IntersectionProductScaf_open_ideal_restrict,
    ← Scheme.IdealSheafData.comap_comp, IntersectionProductScaf_familyMap₁_zero]

#print axioms IntersectionProductScaf_squareIdeal_zero

/-- The square family's zero fibre has the inverse-image cycle of the product projection,
with all generic-length coefficients retained. -/
theorem IntersectionProductScaf_square_zero_fundCycle
    (z : (a3n_T (a3h_PnO n)).left) :
    a2g_fundCycle (((ccm3_inverseIdeal (IntersectionProductScaf_familyMap₁ X hfin M).left z).map
      (IntersectionProductScaf_familyInclusion (a3n_T X) M).left).comap
        (a3n_σ (a3n_T X) 0)).subschemeι =
          ccm3_flatPullbackPrime (a3h_G (a3h_πO X hfin)).left z := by
  change a2g_fundCycle ((((ccm3_primeIdeal _ z).comap
    (IntersectionProductScaf_familyMap₁ X hfin M).left).map
      (IntersectionProductScaf_familyInclusion (a3n_T X) M).left).comap
        (a3n_σ (a3n_T X) 0)).subschemeι = _
  rw [IntersectionProductScaf_squareIdeal_zero]
  rfl

#print axioms IntersectionProductScaf_square_zero_fundCycle

end ParameterCompatibility

section ParameterProduct
open scoped MonoidalCategory
open CartesianMonoidalCategory

/-- Reordering the two parameter factors identifies the open square with a projective family. -/
def IntersectionProductScaf_originalProductIso (X : Over (Spec ↧ℂ))
    {σ : Type} [Fintype σ] (M : σ × σ → ℂ) :
    IntersectionProductScaf_familyOpen (a3n_T X) M ≅
      a3n_T (IntersectionProductScaf_familyOpen X M) where
  hom := lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  inv := lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  hom_inv_id := by
    apply hom_ext
    · apply hom_ext <;>
        simp only [Category.assoc, lift_fst_assoc, lift_fst, lift_snd,
          Category.id_comp]
    · simp only [Category.assoc, lift_fst_assoc, lift_snd,
        Category.id_comp]
  inv_hom_id := by
    apply hom_ext
    · apply hom_ext <;>
        simp only [Category.assoc, lift_fst_assoc, lift_fst, lift_snd,
          Category.id_comp]
    · simp only [Category.assoc, lift_fst_assoc, lift_snd,
        Category.id_comp]

#print axioms IntersectionProductScaf_originalProductIso

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
  {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
  (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp (a3r_lin (a3r_mat a)).toRingHom).Finite)
  (M : Fin (n + 1) × Fin (n + 1) → ℂ)

omit [IsIntegral X.left] [IsProjective X.hom] in
/-- The product identification has the prescribed projection to the one-parameter family. -/
theorem IntersectionProductScaf_originalProductIso_base :
    (IntersectionProductScaf_originalProductIso X M).hom ≫
      a3n_q (IntersectionProductScaf_familyOpen X M) =
        IntersectionProductScaf_forgetOriginal X M := by
  change lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫ fst _ _ = _
  rw [lift_fst]
  rfl

omit [IsIntegral X.left] [IsProjective X.hom] in
/-- The product identification retains the original projective parameter. -/
theorem IntersectionProductScaf_originalProductIso_parameter :
    (IntersectionProductScaf_originalProductIso X M).hom.left ≫
      a3n_p (IntersectionProductScaf_familyOpen X M) =
        (IntersectionProductScaf_originalParameter X M).left := by
  change ((IntersectionProductScaf_originalProductIso X M).hom ≫
    snd (IntersectionProductScaf_familyOpen X M) a3n_P1).left = _
  exact congrArg Over.Hom.left (lift_snd _ _)

/-- Under the product identification the square map is the product of the translation map
with the identity of the original parameter. -/
theorem IntersectionProductScaf_familyMap₁_product :
    IntersectionProductScaf_familyMap₁ X hfin M =
      (IntersectionProductScaf_originalProductIso X M).hom ≫
        a3h_G (IntersectionProductScaf_familyMap₀ X hfin M) := by
  apply Over.OverMorphism.ext
  apply CategoryTheory.Limits.pullback.hom_ext
  · change (CategoryTheory.Limits.pullback.lift _ _ _) ≫
      CategoryTheory.Limits.pullback.fst _ _ = _
    rw [CategoryTheory.Limits.pullback.lift_fst]
    have h := congrArg Over.Hom.left
      (IntersectionProductScaf_squareMapToProjective_eq X hfin M)
    rw [h]
    change _ = ((IntersectionProductScaf_originalProductIso X M).hom ≫
      (IntersectionProductScaf_familyMap₀ X hfin M ▷ a3n_P1) ≫ fst _ _).left
    rw [whiskerRight_fst, ← Category.assoc]
    change _ = ((IntersectionProductScaf_originalProductIso X M).hom ≫
      a3n_q (IntersectionProductScaf_familyOpen X M) ≫ _).left
    rw [← Category.assoc, IntersectionProductScaf_originalProductIso_base]
  · rw [IntersectionProductScaf_familyMap₁_parameter]
    change _ = ((IntersectionProductScaf_originalProductIso X M).hom ≫
      (IntersectionProductScaf_familyMap₀ X hfin M ▷ a3n_P1) ≫ snd _ _).left
    rw [whiskerRight_snd]
    exact (IntersectionProductScaf_originalProductIso_parameter X M).symm

/-- Generalization lifting for the product family passes through the parameter reordering. -/
theorem IntersectionProductScaf_familyMap₁_generalizing_of_product
    (h : GeneralizingMap (a3h_G
      (IntersectionProductScaf_familyMap₀ X hfin M)).left) :
    GeneralizingMap (IntersectionProductScaf_familyMap₁ X hfin M).left := by
  have hc :=
    (IntersectionProductScaf_originalProductIso X M).hom.left.isOpenEmbedding.generalizingMap.comp h
  rw [congrArg Over.Hom.left (IntersectionProductScaf_familyMap₁_product X hfin M)]
  change GeneralizingMap (fun x => (a3h_G
    (IntersectionProductScaf_familyMap₀ X hfin M)).left
      ((IntersectionProductScaf_originalProductIso X M).hom.left x))
  exact hc

#print axioms IntersectionProductScaf_originalProductIso_base
#print axioms IntersectionProductScaf_originalProductIso_parameter
#print axioms IntersectionProductScaf_familyMap₁_product
#print axioms IntersectionProductScaf_familyMap₁_generalizing_of_product

end ParameterProduct

section ParameterFaces
open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A product map carries a parameter section to the same parameter section. -/
theorem IntersectionProductScaf_product_section {U V : Over (Spec ↧ℂ)}
    (f : U ⟶ V) (c : ℂ) :
    a3n_σ U c ≫ (a3h_G f).left = f.left ≫ a3n_σ V c := by
  apply pullback.hom_ext
  · change (a3n_σ U c ≫ (a3h_G f).left) ≫ (a3n_q V).left =
      (f.left ≫ a3n_σ V c) ≫ (a3n_q V).left
    rw [Category.assoc, a3h_G_q, ← Category.assoc, a3n_σ_q,
      Category.id_comp, Category.assoc, a3n_σ_q, Category.comp_id]
  · change (a3n_σ U c ≫ (a3h_G f).left) ≫ a3n_p V =
      (f.left ≫ a3n_σ V c) ≫ a3n_p V
    rw [Category.assoc, a3h_G_p, a3n_σ_p, Category.assoc, a3n_σ_p,
      ← Category.assoc, f.w]

/-- Restriction of a product map to any parameter section is a pullback square. -/
theorem IntersectionProductScaf_product_section_isPullback {U V : Over (Spec ↧ℂ)}
    (f : U ⟶ V) (c : ℂ) :
    IsPullback (a3n_σ U c) f.left (a3h_G f).left (a3n_σ V c) := by
  apply IsPullback.of_bot (v₂₁ := V.hom) (v₂₂ := a3n_p V)
  · rw [f.w, a3h_G_p]
    exact a3n_isPullback U c
  · exact IntersectionProductScaf_product_section f c
  · exact a3n_isPullback V c

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom] {n : ℕ}
  {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
  (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp (a3r_lin (a3r_mat a)).toRingHom).Finite)
  (M : Fin (n + 1) × Fin (n + 1) → ℂ)

/-- The original parameter section on the open translation square. -/
def IntersectionProductScaf_originalFace (c : ℂ) :
    (IntersectionProductScaf_familyOpen X M).left ⟶
      (IntersectionProductScaf_familyOpen (a3n_T X) M).left :=
  a3n_σ (IntersectionProductScaf_familyOpen X M) c ≫
    (IntersectionProductScaf_originalProductIso X M).inv.left

/-- The inverse-translation map restricts to its one-parameter version on each original face. -/
theorem IntersectionProductScaf_originalFace_map (c : ℂ) :
    IntersectionProductScaf_originalFace X M c ≫
      (IntersectionProductScaf_familyMap₁ X hfin M).left =
        (IntersectionProductScaf_familyMap₀ X hfin M).left ≫ a3n_σ (a3h_PnO n) c := by
  rw [IntersectionProductScaf_familyMap₁_product]
  change (a3n_σ _ c ≫ (IntersectionProductScaf_originalProductIso X M).inv.left) ≫
    (IntersectionProductScaf_originalProductIso X M).hom.left ≫ _ = _
  have he : (IntersectionProductScaf_originalProductIso X M).inv.left ≫
      (IntersectionProductScaf_originalProductIso X M).hom.left = 𝟙 _ :=
    congrArg Over.Hom.left (IntersectionProductScaf_originalProductIso X M).inv_hom_id
  rw [Category.assoc, ← Category.assoc (IntersectionProductScaf_originalProductIso X M).inv.left,
    he, Category.id_comp]
  exact IntersectionProductScaf_product_section _ c

/-- Each original face of the translation map is its scheme-theoretic base change. -/
theorem IntersectionProductScaf_originalFace_isPullback (c : ℂ) :
    IsPullback (IntersectionProductScaf_originalFace X M c)
      (IntersectionProductScaf_familyMap₀ X hfin M).left
      (IntersectionProductScaf_familyMap₁ X hfin M).left (a3n_σ (a3h_PnO n) c) := by
  let e := (Over.forget (Spec ↧ℂ)).mapIso (IntersectionProductScaf_originalProductIso X M)
  refine (IntersectionProductScaf_product_section_isPullback
    (IntersectionProductScaf_familyMap₀ X hfin M) c).of_iso'
      (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change 𝟙 _ ≫ a3n_σ _ c = (a3n_σ _ c ≫
      (IntersectionProductScaf_originalProductIso X M).inv.left) ≫
        (IntersectionProductScaf_originalProductIso X M).hom.left
    rw [Category.id_comp, Category.assoc, ← Over.comp_left, Iso.inv_hom_id,
      Over.id_left, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.comp_id]
    exact (congrArg Over.Hom.left (IntersectionProductScaf_familyMap₁_product X hfin M)).symm
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]


#print axioms IntersectionProductScaf_product_section
#print axioms IntersectionProductScaf_product_section_isPullback
#print axioms IntersectionProductScaf_originalFace
#print axioms IntersectionProductScaf_originalFace_map
#print axioms IntersectionProductScaf_originalFace_isPullback

/-- The original face ideal is the pullback of the target parameter-section ideal. -/
theorem IntersectionProductScaf_originalFace_ker
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (M : Fin (n + 1) × Fin (n + 1) → ℂ) (c : ℂ) :
    (IntersectionProductScaf_originalFace X M c).ker =
      (a3n_σ (a3h_PnO n) c).ker.comap (IntersectionProductScaf_familyMap₁ X hfin M).left := by
  have : IsClosedImmersion (a3n_σ (a3h_PnO n) c ≫ (a3n_q (a3h_PnO n)).left) := by
    rw [a3n_σ_q]
    infer_instance
  have : IsClosedImmersion (a3n_σ (a3h_PnO n) c) :=
    IsClosedImmersion.of_comp _ (a3n_q (a3h_PnO n)).left
  have h := IntersectionProductScaf_originalFace_isPullback X hfin M c
  rw [← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
#print axioms IntersectionProductScaf_originalFace_ker

/-- Restricting an inverse-image ideal to an original face commutes with inverse translation. -/
theorem IntersectionProductScaf_originalFace_ideal (c : ℂ)
    (I : (a3n_T (a3h_PnO n)).left.IdealSheafData) :
    (I.comap (IntersectionProductScaf_familyMap₁ X hfin M).left).comap
      (IntersectionProductScaf_originalFace X M c) =
    (I.comap (a3n_σ (a3h_PnO n) c)).comap
      (IntersectionProductScaf_familyMap₀ X hfin M).left := by
  rw [← Scheme.IdealSheafData.comap_comp, IntersectionProductScaf_originalFace_map,
    Scheme.IdealSheafData.comap_comp]

/-- The fundamental cycle of a restricted square inverse-image ideal is the fundamental
cycle of the corresponding line-family inverse-image ideal. -/
theorem IntersectionProductScaf_originalFace_fundCycle (c : ℂ)
    (I : (a3n_T (a3h_PnO n)).left.IdealSheafData) :
    a2g_fundCycle (((I.comap
      (IntersectionProductScaf_familyMap₁ X hfin M).left).comap
        (IntersectionProductScaf_originalFace X M c)).subschemeι) =
      a2g_fundCycle (((I.comap (a3n_σ (a3h_PnO n) c)).comap
        (IntersectionProductScaf_familyMap₀ X hfin M).left).subschemeι) := by
  rw [IntersectionProductScaf_originalFace_ideal]

#print axioms IntersectionProductScaf_originalFace_fundCycle

/-- Restricting an actual prime square family to an original face gives the fundamental
cycle of the line-family inverse image of the restricted prime ideal. -/
theorem IntersectionProductScaf_originalFace_prime_fundCycle (c : ℂ)
    (z : (a3n_T (a3h_PnO n)).left) :
    a2g_fundCycle ((((ccm3_primeIdeal _ z).comap
      (IntersectionProductScaf_familyMap₁ X hfin M).left).comap
        (IntersectionProductScaf_originalFace X M c)).subschemeι) =
      a2g_fundCycle (((((ccm3_primeIdeal _ z).comap
        (a3n_σ (a3h_PnO n) c)).comap
          (IntersectionProductScaf_familyMap₀ X hfin M).left).subschemeι)) := by
  exact IntersectionProductScaf_originalFace_fundCycle X hfin M c (ccm3_primeIdeal _ z)

#print axioms IntersectionProductScaf_originalFace_prime_fundCycle

/-- The inverse image of a parameter face is exactly the corresponding face of the open square. -/
theorem IntersectionProductScaf_originalFace_range (c : ℂ) :
    Set.range (IntersectionProductScaf_originalFace X M c) =
      (IntersectionProductScaf_familyMap₁ X hfin M).left ⁻¹'
        Set.range (a3n_σ (a3h_PnO n) c) := by
  have h := IntersectionProductScaf_originalFace_isPullback X hfin M c
  have he : IntersectionProductScaf_originalFace X M c = h.isoPullback.hom ≫
      pullback.fst (IntersectionProductScaf_familyMap₁ X hfin M).left
        (a3n_σ (a3h_PnO n) c) := h.isoPullback_hom_fst.symm
  rw [he, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.2 h.isoPullback.hom.surjective,
    Set.image_univ, Scheme.Pullback.range_fst]

#print axioms IntersectionProductScaf_originalFace_ideal
#print axioms IntersectionProductScaf_originalFace_range

end ParameterFaces

end HodgeLean.Adapters
