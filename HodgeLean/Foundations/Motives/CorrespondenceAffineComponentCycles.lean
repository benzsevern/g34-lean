module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineFamilyImmersion
public import HodgeLean.Foundations.Motives.CorrespondenceComponentFibres

@[expose] public section

/-! # Image cycles of restricted component families
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The fibre image cycle produced by the supported-family construction,
transported by its ambient projection, is the original component fibre cycle. -/
theorem affine_component_family_fibre_imageCycle
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left) (c : ℂ)
    (hX : IsNoetherian X.left) :
    let i := cycleComponentι (a3n_T X).left y
    let h := a3n_p X
    a3b3_imageCycle
      (a3b4a_fibreMap (affineFamilyImmersion i h)
          (affineComplexFamilyParameter h) (affineComplexFamilyParameter (i ≫ h))
          (affineFamilyImmersion_parameter i h) c ≫
        pullback.fst (affineComplexFamilyParameter h) (a3b2_point ℂ c) ≫
          pullback.fst h (a3m_Pnκ 1 0) ≫ (a3n_q X).left) hX =
      a3b3_imageCycle (componentFibreToBase X y c) hX := by
  intro i h
  have he := congrArg (fun m => m ≫ (a3n_q X).left)
    (affineFamilyImmersion_fibre_projection i h c)
  simp only [Category.assoc] at he
  rw [he]
  exact component_affine_fibre_imageCycle X y c hX

/-- The affine restriction of a component has no image-cycle coefficient
below the codimension of the original component. -/
theorem affine_component_imageCycle_codim_bound
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left)
    (hZ : IsNoetherian (pullback (a3n_p X) (a3m_Pnκ 1 0) : Scheme.{0})) :
    ∀ x ∈ (a3b3_imageCycle
      (affineFamilyImmersion (cycleComponentι (a3n_T X).left y) (a3n_p X)) hZ).support,
      Order.coheight y ≤ Order.coheight x := by
  let i := cycleComponentι (a3n_T X).left y
  let j := affineFamilyImmersion i (a3n_p X)
  letI : IsClosedImmersion j := affineFamilyImmersion_closed i (a3n_p X)
  intro x hx
  change a3b3_imageCycle j hZ x ≠ 0 at hx
  have hr : x ∈ Set.range j := by
    by_contra hn
    exact hx (a3b3_imageCycle_eq_zero j hZ x hn)
  obtain ⟨u, rfl⟩ := hr
  rw [← coheight_eq_of_isOpenImmersion (x := j u)
    (pullback.fst (a3n_p X) (a3m_Pnκ 1 0))]
  apply Order.coheight_anti
  apply Scheme.le_iff_specializes.mpr
  change y ⤳ (j ≫ pullback.fst (a3n_p X) (a3m_Pnκ 1 0)) u
  simp only [j, affineFamilyImmersion, pullback.lift_fst, Scheme.Hom.comp_apply]
  exact a3z_specializes_pt y (pullback.fst (i ≫ a3n_p X) (a3m_Pnκ 1 0) u)

/-- The supported-family fibre projection agrees with the original component
fibre map after the canonical endpoint isomorphism. -/
theorem affine_component_family_fibre_projection
    (X : Over (Spec ↧ℂ)) (y : (a3n_T X).left) (c : ℂ) :
    let i := cycleComponentι (a3n_T X).left y
    let h := a3n_p X
    a3b4a_fibreMap (affineFamilyImmersion i h)
        (affineComplexFamilyParameter h) (affineComplexFamilyParameter (i ≫ h))
        (affineFamilyImmersion_parameter i h) c ≫
      pullback.fst (affineComplexFamilyParameter h) (a3b2_point ℂ c) ≫
        pullback.fst h (a3m_Pnκ 1 0) ≫ (a3n_q X).left =
    (affineComplexFamilyFibreIso (i ≫ h) c).hom ≫ componentFibreToBase X y c := by
  intro i h
  have he := congrArg (fun m => m ≫ (a3n_q X).left)
    (affineFamilyImmersion_fibre_projection i h c)
  simp only [Category.assoc] at he
  rw [he]
  have hi := congrArg (fun m => m ≫ i ≫ (a3n_q X).left)
    (affineComplexFamilyFibreIso_fst (i ≫ h) c)
  simpa only [componentFibreToBase, Category.assoc, i, h] using hi.symm

/-- The fibre cycle used by normalized supported-family restriction retains
at least the original component's codimension in its actual ambient fibre. -/
theorem affine_component_fibre_imageCycle_codim_bound
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (hy : a3n_p X y = genericPoint (a3m_Pn 1)) (c : ℂ)
    (hS : IsNoetherian (pullback (affineComplexFamilyParameter (a3n_p X))
      (a3b2_point ℂ c) : Scheme.{0})) :
    let i := cycleComponentι (a3n_T X).left y
    let h := a3n_p X
    let g := a3b4a_fibreMap (affineFamilyImmersion i h)
      (affineComplexFamilyParameter h) (affineComplexFamilyParameter (i ≫ h))
      (affineFamilyImmersion_parameter i h) c
    ∀ x ∈ (a3b3_imageCycle g hS).support, Order.coheight y ≤ Order.coheight x := by
  intro i h g
  letI : IsClosedImmersion (affineFamilyImmersion i h) := affineFamilyImmersion_closed i h
  letI : IsClosedImmersion g := a3b4a_gysin_fibreMap_isClosedImmersion _ _ _ _ _
  let r := pullback.fst (affineComplexFamilyParameter h) (a3b2_point ℂ c) ≫
    pullback.fst h (a3m_Pnκ 1 0) ≫ (a3n_q X).left
  letI : IsIso r := affine_product_fibre_projection_isIso X c
  intro x hx
  change a3b3_imageCycle g hS x ≠ 0 at hx
  have hr : x ∈ Set.range g := by
    by_contra hn
    exact hx (a3b3_imageCycle_eq_zero g hS x hn)
  obtain ⟨u, rfl⟩ := hr
  rw [← coheight_eq_of_isOpenImmersion (x := g u) r]
  have he := congrArg (fun m => m u) (affine_component_family_fibre_projection X y c)
  change Order.coheight y ≤ Order.coheight ((g ≫ r) u)
  rw [he]
  exact component_fibre_codim_bound X y hy c
    ((affineComplexFamilyFibreIso (i ≫ h) c).hom u)

end HodgeLean.Foundations.Motives
