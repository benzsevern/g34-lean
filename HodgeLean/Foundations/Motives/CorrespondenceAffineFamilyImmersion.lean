module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineFamilyParameter
public import HodgeLean.Adapters.NormalConeB2Spec
public import HodgeLean.Adapters.NormalConeB4aGysinSupport

@[expose] public section

/-! # Component immersions on affine parameter charts
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Restrict a morphism of projective-parameter families to the standard chart. -/
def affineFamilyImmersion {K Z : Scheme.{0}} (i : K ⟶ Z) (h : Z ⟶ a3m_Pn 1) :
    pullback (i ≫ h) (a3m_Pnκ 1 0) ⟶ pullback h (a3m_Pnκ 1 0) :=
  pullback.lift (pullback.fst (i ≫ h) (a3m_Pnκ 1 0) ≫ i)
    (pullback.snd (i ≫ h) (a3m_Pnκ 1 0))
    (by rw [Category.assoc, pullback.condition])

/-- The restricted family morphism is obtained by base change along the
open chart of the ambient family. -/
theorem affineFamilyImmersion_isPullback
    {K Z : Scheme.{0}} (i : K ⟶ Z) (h : Z ⟶ a3m_Pn 1) :
    IsPullback (affineFamilyImmersion i h)
      (pullback.fst (i ≫ h) (a3m_Pnκ 1 0))
      (pullback.fst h (a3m_Pnκ 1 0)) i := by
  have hbig : IsPullback
      (affineFamilyImmersion i h ≫ pullback.snd h (a3m_Pnκ 1 0))
      (pullback.fst (i ≫ h) (a3m_Pnκ 1 0)) (a3m_Pnκ 1 0) (i ≫ h) := by
    simpa only [affineFamilyImmersion, pullback.lift_snd] using
      (IsPullback.of_hasPullback (i ≫ h) (a3m_Pnκ 1 0)).flip
  apply IsPullback.of_right hbig
  · simp only [affineFamilyImmersion, pullback.lift_fst]
  · exact (IsPullback.of_hasPullback h (a3m_Pnκ 1 0)).flip

/-- A component immersion remains a closed immersion on the affine parameter chart. -/
theorem affineFamilyImmersion_closed
    {K Z : Scheme.{0}} (i : K ⟶ Z) [IsClosedImmersion i] (h : Z ⟶ a3m_Pn 1) :
    IsClosedImmersion (affineFamilyImmersion i h) := by
  exact (a3b2_ker_of_isPullback (affineFamilyImmersion_isPullback i h)).2

/-- The affine restriction preserves the polynomial family parameter. -/
theorem affineFamilyImmersion_parameter
    {K Z : Scheme.{0}} (i : K ⟶ Z) (h : Z ⟶ a3m_Pn 1) :
    affineFamilyImmersion i h ≫ affineComplexFamilyParameter h =
      affineComplexFamilyParameter (i ≫ h) := by
  unfold affineComplexFamilyParameter
  rw [← Category.assoc]
  simp only [affineFamilyImmersion, pullback.lift_snd]

/-- The induced affine fibre map preserves its literal projection to the
original component and ambient scheme. -/
theorem affineFamilyImmersion_fibre_projection
    {K Z : Scheme.{0}} (i : K ⟶ Z) (h : Z ⟶ a3m_Pn 1) (c : ℂ) :
    a3b4a_fibreMap (affineFamilyImmersion i h)
        (affineComplexFamilyParameter h) (affineComplexFamilyParameter (i ≫ h))
        (affineFamilyImmersion_parameter i h) c ≫
      pullback.fst (affineComplexFamilyParameter h) (a3b2_point ℂ c) ≫
        pullback.fst h (a3m_Pnκ 1 0) =
    pullback.fst (affineComplexFamilyParameter (i ≫ h)) (a3b2_point ℂ c) ≫
      pullback.fst (i ≫ h) (a3m_Pnκ 1 0) ≫ i := by
  unfold a3b4a_fibreMap
  simp only [pullback.map, ← Category.assoc, pullback.lift_fst]
  rw [Category.assoc]
  simp only [affineFamilyImmersion, pullback.lift_fst]
  rw [Category.assoc]


end HodgeLean.Foundations.Motives
