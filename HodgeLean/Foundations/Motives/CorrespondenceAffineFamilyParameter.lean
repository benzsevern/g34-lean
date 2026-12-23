module

public import HodgeLean.Foundations.Motives.CorrespondenceComplexFamilyFlatness
public import HodgeLean.Adapters.NormalConeB2Defs

@[expose] public section

/-! # Affine complex parameter charts for principal families
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Restrict a complex projective-line family to its standard affine chart
and express its parameter in the polynomial affine line. -/
def affineComplexFamilyParameter
    {K : Scheme.{0}} (f : K ⟶ a3m_Pn 1) :
    pullback f (a3m_Pnκ 1 0) ⟶ a3b2_line ℂ :=
  pullback.snd f (a3m_Pnκ 1 0) ≫
    Spec.map (CommRingCat.ofHom (a3n_chartEquiv 0).toRingHom)

/-- Restriction to the standard affine parameter chart preserves flatness. -/
theorem affineComplexFamilyParameter_flat
    {K : Scheme.{0}} (f : K ⟶ a3m_Pn 1) [Flat f] :
    Flat (affineComplexFamilyParameter f) := by
  letI : IsIso (CommRingCat.ofHom (a3n_chartEquiv 0).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (a3n_chartEquiv 0).bijective
  unfold affineComplexFamilyParameter
  infer_instance

/-- The chart equivalence sends evaluation at a complex parameter to the
same parameter point in the polynomial affine line. -/
theorem affine_parameter_evaluation_point (c : ℂ) :
    Spec.map (CommRingCat.ofHom (a3n_evc c)) ≫
      Spec.map (CommRingCat.ofHom (a3n_chartEquiv 0).toRingHom) = a3b2_point ℂ c := by
  unfold a3b2_point
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro P
  change a3n_evc c (a3n_chartEquiv 0 P) = Polynomial.eval c P
  simp [a3n_evc]

/-- The polynomial affine line included as the standard chart of the complex
projective parameter line. -/
def complexAffineLineInclusion : a3b2_line ℂ ⟶ a3m_Pn 1 :=
  Spec.map (CommRingCat.ofHom (a3n_chartEquiv 0).symm.toRingHom) ≫ a3m_Pnκ 1 0

/-- The affine-line inclusion preserves the specified complex parameter points. -/
theorem complexAffineLineInclusion_point (c : ℂ) :
    a3b2_point ℂ c ≫ complexAffineLineInclusion = a3n_pt c := by
  unfold complexAffineLineInclusion a3b2_point a3n_pt a3n_evc
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- The affine family parameter recovers the original complex projective
parameter after the standard chart inclusion. -/
theorem affineComplexFamilyParameter_commutes
    {K : Scheme.{0}} (f : K ⟶ a3m_Pn 1) :
    affineComplexFamilyParameter f ≫ complexAffineLineInclusion =
      pullback.fst f (a3m_Pnκ 1 0) ≫ f := by
  have hring : CommRingCat.ofHom (a3n_chartEquiv 0).symm.toRingHom ≫
      CommRingCat.ofHom (a3n_chartEquiv 0).toRingHom = 𝟙 (a3m_PnT 1 0) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro P
    exact (a3n_chartEquiv 0).apply_symm_apply P
  have hc : Spec.map (CommRingCat.ofHom (a3n_chartEquiv 0).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (a3n_chartEquiv 0).symm.toRingHom) =
      𝟙 (Spec (a3m_PnT 1 0)) := by
    rw [← Spec.map_comp, hring, Spec.map_id]
  unfold affineComplexFamilyParameter complexAffineLineInclusion
  simp only [Category.assoc]
  rw [← Category.assoc (Spec.map (CommRingCat.ofHom (a3n_chartEquiv 0).toRingHom))
    (Spec.map (CommRingCat.ofHom (a3n_chartEquiv 0).symm.toRingHom)), hc, Category.id_comp]
  exact (pullback.condition (f := f) (g := a3m_Pnκ 1 0)).symm

/-- The affine parameter construction is the actual base change of the
original family along the standard affine-line inclusion. -/
theorem affineComplexFamilyParameter_isPullback
    {K : Scheme.{0}} (f : K ⟶ a3m_Pn 1) :
    IsPullback (pullback.fst f (a3m_Pnκ 1 0))
      (affineComplexFamilyParameter f) f complexAffineLineInclusion := by
  let e := Spec.map (CommRingCat.ofHom (a3n_chartEquiv 0).symm.toRingHom)
  letI : IsIso (CommRingCat.ofHom (a3n_chartEquiv 0).symm.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (a3n_chartEquiv 0).symm.bijective
  have he : IsPullback (𝟙 (pullback f (a3m_Pnκ 1 0)))
      (affineComplexFamilyParameter f) (pullback.snd f (a3m_Pnκ 1 0)) e := by
    apply IsPullback.of_horiz_isIso
    constructor
    apply (cancel_mono (a3m_Pnκ 1 0)).mp
    simpa only [Category.id_comp, Category.assoc, e, complexAffineLineInclusion]
      using (pullback.condition (f := f) (g := a3m_Pnκ 1 0)).symm.trans
        (affineComplexFamilyParameter_commutes f).symm
  simpa only [Category.id_comp, e, complexAffineLineInclusion] using
    he.paste_horiz (IsPullback.of_hasPullback f (a3m_Pnκ 1 0))

/-- A fibre of the affine parameter chart is also a pullback fibre of the
original projective parameter, with its scheme structure unchanged. -/
theorem affineComplexFamilyParameter_fibre_isPullback
    {K : Scheme.{0}} (f : K ⟶ a3m_Pn 1) (c : ℂ) :
    IsPullback
      (pullback.fst (affineComplexFamilyParameter f) (a3b2_point ℂ c) ≫
        pullback.fst f (a3m_Pnκ 1 0))
      (pullback.snd (affineComplexFamilyParameter f) (a3b2_point ℂ c)) f (a3n_pt c) := by
  have h := ((IsPullback.of_hasPullback (affineComplexFamilyParameter f)
    (a3b2_point ℂ c)).flip.paste_vert
      (affineComplexFamilyParameter_isPullback f).flip).flip
  rwa [complexAffineLineInclusion_point] at h

/-- The scheme isomorphism from an affine-chart fibre to the original
projective-parameter fibre. -/
def affineComplexFamilyFibreIso
    {K : Scheme.{0}} (f : K ⟶ a3m_Pn 1) (c : ℂ) :
    pullback (affineComplexFamilyParameter f) (a3b2_point ℂ c) ≅
      pullback f (a3n_pt c) :=
  (affineComplexFamilyParameter_fibre_isPullback f c).isoIsPullback _ _
    (IsPullback.of_hasPullback f (a3n_pt c))

/-- The endpoint fibre isomorphism preserves its map to the original family. -/
theorem affineComplexFamilyFibreIso_fst
    {K : Scheme.{0}} (f : K ⟶ a3m_Pn 1) (c : ℂ) :
    (affineComplexFamilyFibreIso f c).hom ≫ pullback.fst f (a3n_pt c) =
      pullback.fst (affineComplexFamilyParameter f) (a3b2_point ℂ c) ≫
        pullback.fst f (a3m_Pnκ 1 0) := by
  exact (affineComplexFamilyParameter_fibre_isPullback f c).isoIsPullback_hom_fst _ _ _

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The polynomial affine parameter chart preserves its complex structure map. -/
theorem complexAffineLineInclusion_toBase :
    complexAffineLineInclusion ≫ a3n_P1.hom = a3b2_lineToBase ℂ := by
  unfold complexAffineLineInclusion
  rw [Category.assoc]
  change Spec.map (CommRingCat.ofHom (a3n_chartEquiv 0).symm.toRingHom) ≫
    a3m_Pnκ 1 0 ≫ ProjectiveSpace.toBase (Fin 2) (Spec ↧ℂ) = _
  rw [a3n_chart_toBase, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (a3n_chartEquiv 0).symm
    (Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (A := ℂ) (B := a3n_A 0) a) =
      Polynomial.C a
  apply (a3n_chartEquiv 0).injective
  rw [(a3n_chartEquiv 0).apply_symm_apply]
  simp [a3n_chartEquiv]

/-- The affine chart of the ambient projective-line product is the actual
product of the original variety with the polynomial affine line. -/
theorem affine_product_parameter_isPullback (X : Over (Spec ↧ℂ)) :
    IsPullback
      (pullback.fst (a3n_p X) (a3m_Pnκ 1 0) ≫ (a3n_q X).left)
      (affineComplexFamilyParameter (a3n_p X)) X.hom (a3b2_lineToBase ℂ) := by
  have h := ((affineComplexFamilyParameter_isPullback (a3n_p X)).flip.paste_vert
    (IsPullback.of_hasPullback X.hom a3n_P1.hom).flip).flip
  rwa [complexAffineLineInclusion_toBase] at h

/-- Each fibre of the ambient affine product chart maps isomorphically to
the original variety, through its actual projection map. -/
theorem affine_product_fibre_projection_isIso (X : Over (Spec ↧ℂ)) (c : ℂ) :
    IsIso (pullback.fst (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c) ≫
      pullback.fst (a3n_p X) (a3m_Pnκ 1 0) ≫ (a3n_q X).left) := by
  have hp : a3b2_point ℂ c ≫ a3b2_lineToBase ℂ = 𝟙 _ := by
    rw [← complexAffineLineInclusion_toBase, ← Category.assoc,
      complexAffineLineInclusion_point]
    exact a3n_pt_toBase c
  have h := ((IsPullback.of_hasPullback
    (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c)).flip.paste_vert
      (affine_product_parameter_isPullback X).flip).flip
  rw [hp] at h
  simpa only [Category.assoc] using h.isIso_fst_of_isIso

end HodgeLean.Foundations.Motives
