module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingProduct

@[expose] public section

/-! # Product coordinates on a common chart

The product section map is the usual rank-one tensor equivalence in each frame.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
namespace Matching
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme} {c d : Cocycle X} {V : X.Opens}

private theorem res_res {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : Γ(X, W)) :
    X.presheaf.map (homOfLE hUV).op (X.presheaf.map (homOfLE hVW).op s) =
      X.presheaf.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- In a common chart, coordinate multiplication is ordinary multiplication. -/
theorem product_coordinate (i : c.I) (j : d.I) (h : V ≤ c.opens i ⊓ d.opens j)
    (s : Matching c V) (t : Matching d V) :
    coordinate (i, j) h (product s t) =
      coordinate i (h.trans inf_le_left) s * coordinate j (h.trans inf_le_right) t := by
  simp only [coordinate, product, map_mul, res_res]

/-- The rank-one tensor equivalence in a common chart. -/
def productChartEquiv (i : c.I) (j : d.I) (h : V ≤ c.opens i ⊓ d.opens j) :
    Matching c V ⊗[Γ(X, V)] Matching d V ≃ₗ[Γ(X, V)] Matching (c.product d) V :=
  TensorProduct.congr (coordinateEquiv i (h.trans inf_le_left))
      (coordinateEquiv j (h.trans inf_le_right)) ≪≫ₗ
    TensorProduct.lid Γ(X, V) Γ(X, V) ≪≫ₗ (coordinateEquiv (i, j) h).symm

/-- Tensor coordinates on a pure tensor in a common chart. -/
theorem productChartEquiv_tmul (i : c.I) (j : d.I) (h : V ≤ c.opens i ⊓ d.opens j)
    (s : Matching c V) (t : Matching d V) :
    productChartEquiv i j h (s ⊗ₜ[Γ(X, V)] t) =
      (coordinateEquiv (c := c.product d) (i, j) h).symm
        (coordinate i (h.trans inf_le_left) s * coordinate j (h.trans inf_le_right) t) := by
  simp only [productChartEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.lid_tmul, smul_eq_mul]
  rfl

/-- The lifted product is the common-chart tensor equivalence. -/
theorem lift_product_eq (i : c.I) (j : d.I) (h : V ≤ c.opens i ⊓ d.opens j) :
    TensorProduct.lift (productLinear c d V) = (productChartEquiv i j h).toLinearMap := by
  apply TensorProduct.ext'
  intro s t
  rw [TensorProduct.lift.tmul]
  change product s t = productChartEquiv i j h (s ⊗ₜ[Γ(X, V)] t)
  rw [productChartEquiv_tmul]
  apply (coordinateEquiv (c := c.product d) (i, j) h).injective
  rw [LinearEquiv.apply_symm_apply]
  exact product_coordinate i j h s t

/-- The lifted product is bijective on each common chart. -/
theorem lift_product_bijective (i : c.I) (j : d.I) (h : V ≤ c.opens i ⊓ d.opens j) :
    Function.Bijective (TensorProduct.lift (productLinear c d V)) := by
  rw [lift_product_eq i j h]
  exact (productChartEquiv i j h).bijective

end Matching
end HodgeLean.Foundations.Curves.Picard.LineBundles
