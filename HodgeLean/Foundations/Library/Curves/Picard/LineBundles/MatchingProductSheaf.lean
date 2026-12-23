module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingProductFrames
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingContraction

@[expose] public section

/-! # Tensor products of matching sheaves

Coordinate multiplication induces an isomorphism after sheafification.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
namespace Matching
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme}

/-- Multiplication on the sectionwise tensor presheaf of two matching lines. -/
def productPresheaf (c d : Cocycle X) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (presheaf c) (presheaf d) ⟶
      presheaf (c.product d) := by
  refine PresheafOfModulesOfCommRing.homMk (fun V => ?_) ?_
  · change ModuleCat.of Γ(X, V.unop)
      (Matching c V.unop ⊗[Γ(X, V.unop)] Matching d V.unop) ⟶
        ModuleCat.of Γ(X, V.unop) (Matching (c.product d) V.unop)
    exact ModuleCat.ofHom (TensorProduct.lift (productLinear c d V.unop))
  · intro V W f
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro s t
    exact product_restrict f.unop.le s t

/-- Multiplication on the actual sheafified tensor product. -/
def productHom (c d : Cocycle X) : tensor (sheaf c) (sheaf d) ⟶ sheaf (c.product d) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
    (productPresheaf c d)

/-- Multiplication of tensor coordinates is bijective in a common chart. -/
theorem productPresheaf_app_bijective (c d : Cocycle X) (V : X.Opens)
    (i : c.I) (j : d.I) (h : V ≤ c.opens i ⊓ d.opens j) :
    Function.Bijective ((productPresheaf c d).app (Opposite.op V)) := by
  change Function.Bijective (TensorProduct.lift (productLinear c d V))
  exact lift_product_bijective i j h

/-- Sectionwise multiplication of tensor coordinates is locally injective. -/
theorem product_locallyInjective (c d : Cocycle X) :
    PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology X)
      (productPresheaf c d) := by
  let φ := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (productPresheaf c d)
  constructor
  intro V s t h x hx
  obtain ⟨i, hi⟩ := c.covers x
  obtain ⟨j, hj⟩ := d.covers x
  let W := V.unop ⊓ (c.opens i ⊓ d.opens j)
  let g : W ⟶ V.unop := homOfLE inf_le_left
  refine ⟨W, g, ?_, ⟨hx, hi, hj⟩⟩
  apply (productPresheaf_app_bijective c d W i j inf_le_right).injective
  exact (NatTrans.naturality_apply φ g.op s).trans
    ((congrArg (fun a => (presheaf (c.product d)).presheaf.map g.op a) h).trans
      (NatTrans.naturality_apply φ g.op t).symm)

/-- Sectionwise multiplication of tensor coordinates is locally surjective. -/
theorem product_locallySurjective (c d : Cocycle X) :
    PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X)
      (productPresheaf c d) := by
  constructor
  intro V s x hx
  obtain ⟨i, hi⟩ := c.covers x
  obtain ⟨j, hj⟩ := d.covers x
  let W := V ⊓ (c.opens i ⊓ d.opens j)
  let g : W ⟶ V := homOfLE inf_le_left
  refine ⟨W, g, ?_, ⟨hx, hi, hj⟩⟩
  exact (productPresheaf_app_bijective c d W i j inf_le_right).surjective
    ((presheaf (c.product d)).presheaf.map g.op s)

/-- Coordinate multiplication becomes invertible after sheafification. -/
theorem productHom_isIso (c d : Cocycle X) : IsIso (productHom c d) := by
  exact @sheafificationLift_isIso X _ (sheaf (c.product d)) (productPresheaf c d)
    (product_locallyInjective c d) (product_locallySurjective c d)

/-- The actual tensor comparison for two matching-coordinate lines. -/
def productIso (c d : Cocycle X) :
    tensor (sheaf c) (sheaf d) ≅ sheaf (c.product d) :=
  letI := productHom_isIso c d
  asIso (productHom c d)

end Matching
end HodgeLean.Foundations.Curves.Picard.LineBundles
