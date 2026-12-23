module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.CocycleProduct

@[expose] public section

/-! # Multiplication of matching coordinates

Products are read on the actual intersection refinement of the two covers.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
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

/-- Coordinate multiplication with its actual product transition functions. -/
def product (s : Matching c V) (t : Matching d V) : Matching (c.product d) V where
  value i :=
    X.presheaf.map (homOfLE (le_inf inf_le_left (inf_le_right.trans inf_le_left))).op
      (s.value i.1) *
    X.presheaf.map (homOfLE (le_inf inf_le_left (inf_le_right.trans inf_le_right))).op
      (t.value i.2)
  compatible i j := by
    let W := V ⊓ (c.opens i.1 ⊓ d.opens i.2) ⊓ (c.opens j.1 ⊓ d.opens j.2)
    have hV : W ≤ V := inf_le_left.trans inf_le_left
    have hi : W ≤ c.opens i.1 := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hj : W ≤ c.opens j.1 := inf_le_right.trans inf_le_left
    have hi' : W ≤ d.opens i.2 := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hj' : W ≤ d.opens j.2 := inf_le_right.trans inf_le_right
    have hs := compatible_on s i.1 j.1 W hV hi hj
    have ht := compatible_on t i.2 j.2 W hV hi' hj'
    simp only [map_mul, res_res, Units.val_mul]
    rw [hs, ht]
    ring

/-- Coordinate multiplication is additive in the first argument. -/
theorem product_add_left (s u : Matching c V) (t : Matching d V) :
    product (s + u) t = product s t + product u t := by
  ext i
  simp only [product, add_value, map_add, add_mul]

/-- Coordinate multiplication is additive in the second argument. -/
theorem product_add_right (s : Matching c V) (t u : Matching d V) :
    product s (t + u) = product s t + product s u := by
  ext i
  simp only [product, add_value, map_add, mul_add]

/-- Coordinate multiplication is linear in the first argument. -/
theorem product_smul_left (a : Γ(X, V)) (s : Matching c V) (t : Matching d V) :
    product (a • s) t = a • product s t := by
  ext i
  simp only [product, smul_value, map_mul, res_res]
  ring

/-- Coordinate multiplication is linear in the second argument. -/
theorem product_smul_right (a : Γ(X, V)) (s : Matching c V) (t : Matching d V) :
    product s (a • t) = a • product s t := by
  ext i
  simp only [product, smul_value, map_mul, res_res]
  ring

/-- Coordinate multiplication commutes with restriction. -/
theorem product_restrict {W : X.Opens} (h : W ≤ V)
    (s : Matching c V) (t : Matching d V) :
    product (restrict h s) (restrict h t) = restrict h (product s t) := by
  ext i
  simp only [product, restrict_value, map_mul, res_res]

/-- The bilinear map multiplying actual matching sections. -/
def productLinear (c d : Cocycle X) (V : X.Opens) :
    Matching c V →ₗ[Γ(X, V)] Matching d V →ₗ[Γ(X, V)] Matching (c.product d) V where
  toFun s := {
    toFun := product s
    map_add' := product_add_right s
    map_smul' := fun a t => product_smul_right a s t }
  map_add' s u := by
    apply LinearMap.ext
    intro t
    exact product_add_left s u t
  map_smul' a s := by
    apply LinearMap.ext
    intro t
    exact product_smul_left a s t

end Matching
end HodgeLean.Foundations.Curves.Picard.LineBundles
