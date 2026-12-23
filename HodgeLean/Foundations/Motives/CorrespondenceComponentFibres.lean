module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineFamilyParameter
public import HodgeLean.Foundations.Motives.CorrespondenceFamilyCodimension
public import HodgeLean.Foundations.Motives.CorrespondenceFundamentalCycleModels
public import HodgeLean.Adapters.NormalConeB2Spec

@[expose] public section

/-! # Fibre maps of integral family components
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The fibre of an integral family component mapped to the original variety. -/
def componentFibreToBase
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left) (c : ℂ) :
    pullback (cycleComponentι (a3n_T X).left y ≫ a3n_p X) (a3n_pt c) ⟶ X.left :=
  pullback.fst _ _ ≫ cycleComponentι (a3n_T X).left y ≫ (a3n_q X).left

/-- The component fibre map preserves the complex structure map. -/
theorem componentFibreToBase_structure
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left) (c : ℂ) :
    componentFibreToBase X y c ≫ X.hom =
      pullback.snd (cycleComponentι (a3n_T X).left y ≫ a3n_p X) (a3n_pt c) := by
  let i := cycleComponentι (a3n_T X).left y
  let f := i ≫ a3n_p X
  have hp : (a3n_q X).left ≫ X.hom = a3n_p X ≫ a3n_P1.hom := pullback.condition
  change (pullback.fst f (a3n_pt c) ≫ i ≫ (a3n_q X).left) ≫ X.hom =
    pullback.snd f (a3n_pt c)
  calc
    _ = pullback.fst f (a3n_pt c) ≫ f ≫ a3n_P1.hom := by
      dsimp only [f]
      simp only [Category.assoc]
      rw [hp]
    _ = pullback.snd f (a3n_pt c) ≫ a3n_pt c ≫ a3n_P1.hom := by
      rw [← Category.assoc, pullback.condition, Category.assoc]
    _ = pullback.snd f (a3n_pt c) := by
      rw [show a3n_pt c ≫ a3n_P1.hom = 𝟙 _ from a3n_pt_toBase c, Category.comp_id]

/-- A component fibre lies on the parameter section of the product family. -/
theorem componentFibreToBase_section
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left) (c : ℂ) :
    componentFibreToBase X y c ≫ a3n_σ X c =
      pullback.fst (cycleComponentι (a3n_T X).left y ≫ a3n_p X) (a3n_pt c) ≫
        cycleComponentι (a3n_T X).left y := by
  apply pullback.hom_ext
  · change (componentFibreToBase X y c ≫ a3n_σ X c) ≫ (a3n_q X).left = _
    rw [Category.assoc, a3n_σ_q, Category.comp_id]
    rfl
  · change (componentFibreToBase X y c ≫ a3n_σ X c) ≫ a3n_p X = _
    rw [Category.assoc, a3n_σ_p, ← Category.assoc, componentFibreToBase_structure]
    simpa only [Category.assoc] using
      (pullback.condition (f := cycleComponentι (a3n_T X).left y ≫ a3n_p X)
        (g := a3n_pt c)).symm

/-- A component fibre over the original variety is the scheme-theoretic
pullback of the component immersion along the parameter section. -/
theorem component_fibre_isPullback
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left) (c : ℂ) :
    IsPullback (componentFibreToBase X y c)
      (pullback.fst (cycleComponentι (a3n_T X).left y ≫ a3n_p X) (a3n_pt c))
      (a3n_σ X c) (cycleComponentι (a3n_T X).left y) := by
  have hbig : IsPullback (componentFibreToBase X y c ≫ X.hom)
      (pullback.fst (cycleComponentι (a3n_T X).left y ≫ a3n_p X) (a3n_pt c))
      (a3n_pt c) (cycleComponentι (a3n_T X).left y ≫ a3n_p X) := by
    rw [componentFibreToBase_structure]
    exact (IsPullback.of_hasPullback _ _).flip
  exact IsPullback.of_right hbig (componentFibreToBase_section X y c)
    (a3n_isPullback X c).flip

/-- The component fibre is a closed subscheme cut out by the inverse image
of the component's prime ideal along the parameter section. -/
theorem componentFibreToBase_closed_kernel
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left) (c : ℂ) :
    IsClosedImmersion (componentFibreToBase X y c) ∧
      (componentFibreToBase X y c).ker =
        (ccm3_primeIdeal (a3n_T X).left y).comap (a3n_σ X c) := by
  have h := a3b2_ker_of_isPullback (component_fibre_isPullback X y c)
  refine ⟨h.2, ?_⟩
  rw [a2g_ker_eq_primeIdeal (cycleComponentι (a3n_T X).left y),
    a3m_cycleComponentι_genericPoint] at h
  exact h.1

/-- Every point of a complex-dominant component fibre retains at least the
component's codimension when mapped to the original variety. -/
theorem component_fibre_codim_bound
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_p X y = genericPoint (a3m_Pn 1)) (c : ℂ)
    (u : (pullback (cycleComponentι (a3n_T X).left y ≫ a3n_p X) (a3n_pt c) : Scheme.{0})) :
    Order.coheight y ≤ Order.coheight (componentFibreToBase X y c u) := by
  apply component_codim_le_of_specializes_to_section X y hy c
    (componentFibreToBase X y c u)
  have heq := congrArg (fun f => f u) (componentFibreToBase_section X y c)
  simp only [Scheme.Hom.comp_apply] at heq
  rw [heq]
  exact a3z_specializes_pt y
    (pullback.fst (cycleComponentι (a3n_T X).left y ≫ a3n_p X) (a3n_pt c) u)

/-- Every nonzero coefficient of the fibre image cycle has at least the
original component's codimension. -/
theorem component_fibre_imageCycle_codim_bound
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_p X y = genericPoint (a3m_Pn 1))
    (c : ℂ) (hX : IsNoetherian X.left) :
    ∀ x ∈ (a3b3_imageCycle (componentFibreToBase X y c) hX).support,
      Order.coheight y ≤ Order.coheight x := by
  letI := (componentFibreToBase_closed_kernel X y c).1
  intro x hx
  change a3b3_imageCycle (componentFibreToBase X y c) hX x ≠ 0 at hx
  have hr : x ∈ Set.range (componentFibreToBase X y c) := by
    by_contra hn
    exact hx (a3b3_imageCycle_eq_zero (componentFibreToBase X y c) hX x hn)
  obtain ⟨u, rfl⟩ := hr
  exact component_fibre_codim_bound X y hy c u

/-- The image cycle of a component fibre retains the scheme-theoretic
inverse-image ideal, including its generic multiplicities. -/
theorem component_fibre_imageCycle_eq_inverseIdealCycle
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left) (c : ℂ)
    (hX : IsNoetherian X.left) :
    a3b3_imageCycle (componentFibreToBase X y c) hX =
      a2g_fundCycle (((ccm3_primeIdeal (a3n_T X).left y).comap
        (a3n_σ X c)).subschemeι) := by
  letI := (componentFibreToBase_closed_kernel X y c).1
  have hker := a2g_fundCycle_ker (componentFibreToBase X y c)
  rw [(componentFibreToBase_closed_kernel X y c).2] at hker
  exact (imageCycle_eq_fundCycle (componentFibreToBase X y c) hX).trans hker.symm

/-- Passing to the polynomial affine parameter preserves the literal
component fibre image cycle on the original variety. -/
theorem component_affine_fibre_imageCycle
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left) (c : ℂ)
    (hX : IsNoetherian X.left) :
    let f := cycleComponentι (a3n_T X).left y ≫ a3n_p X
    a3b3_imageCycle
      (pullback.fst (affineComplexFamilyParameter f) (a3b2_point ℂ c) ≫
        pullback.fst f (a3m_Pnκ 1 0) ≫
          cycleComponentι (a3n_T X).left y ≫ (a3n_q X).left) hX =
      a3b3_imageCycle (componentFibreToBase X y c) hX := by
  intro f
  have he : (affineComplexFamilyFibreIso f c).hom ≫ componentFibreToBase X y c =
      pullback.fst (affineComplexFamilyParameter f) (a3b2_point ℂ c) ≫
        pullback.fst f (a3m_Pnκ 1 0) ≫
          cycleComponentι (a3n_T X).left y ≫ (a3n_q X).left := by
    unfold componentFibreToBase
    rw [← Category.assoc, affineComplexFamilyFibreIso_fst, Category.assoc]
  rw [← he]
  letI := (componentFibreToBase_closed_kernel X y c).1
  exact imageCycle_precompose_iso (affineComplexFamilyFibreIso f c) _ hX

end HodgeLean.Foundations.Motives
