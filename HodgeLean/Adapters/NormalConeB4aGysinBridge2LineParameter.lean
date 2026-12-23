module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2FibreStalk
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2DifferentialComparison
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

@[expose] public section

/-! # Reformulated bridge of A3-B4a: the family parameter

The pullback of `t − s` along `h : Z ⟶ 𝔸¹` evaluates at a complex point `z` to the line coordinate
of `h z` minus `s`, and for a flat morphism to the line its germ at every point is a nonzerodivisor
of the local ring. Source: Hartshorne, *Algebraic Geometry*, Proposition III.9.7 (flat families
over a regular curve); Matsumura, *Commutative Ring Theory*, Theorem 7.4. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

/-- The section `t − s` of the line is the coordinate minus the constant `s`. -/
theorem a3b4g_lineParameter_eq (s : ℂ) :
    a3b4g_lineParameter s =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv.hom Polynomial.X -
        a3b4a_gysin_sectionConst (a3b2_lineToBase ℂ) ⊤ s := by
  rw [a3b4g_lineParameter, map_sub]
  congr 1
  have happ : (a3b2_lineToBase ℂ).appLE ⊤ ⊤ le_top = (a3b2_lineToBase ℂ).appTop :=
    Scheme.Hom.appLE_eq_app _
  change _ = ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (a3b2_lineToBase ℂ).appLE ⊤ ⊤ le_top).hom s
  rw [happ, a3b2_lineToBase, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- The pullback of `t − s` to an open `U` evaluates to the line coordinate minus `s`. -/
theorem a3b4g_evaluate_lineSection {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    (h : Z ⟶ a3b2_line ℂ) (hq : h ≫ a3b2_lineToBase ℂ = q) (s : ℂ) (U : Z.Opens)
    (z : ComplexPoint (Over.mk q)) (hz : z ∈ Point.overOpen (X := Over.mk q) U) :
    Point.evaluate (X := Over.mk q) U (h.appLE ⊤ U le_top (a3b4g_lineParameter s)) z =
      a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) h hq z) - s := by
  let H : Over.mk q ⟶ Over.mk (a3b2_lineToBase ℂ) := Over.homMk h hq
  have h1 : h.appLE ⊤ U le_top (a3b4g_lineParameter s) =
      Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (h.appTop (a3b4g_lineParameter s)) := rfl
  have h3 := Point.evaluate_res (X := Over.mk q) (le_top : U ≤ ⊤) (h.appTop (a3b4g_lineParameter s))
    z hz
  rw [h1]
  refine h3.symm.trans ?_
  have h2 := Point.evaluate_map (X := Over.mk q) H ⊤ (a3b4g_lineParameter s) z
  change Point.evaluate (H.left ⁻¹ᵁ ⊤) (H.left.app ⊤ (a3b4g_lineParameter s)) z = _
  rw [← h2, a3b4g_lineParameter_eq, a3b4g_evaluate_sub,
    a3b4a_gysin_evaluate_sectionConst (a3b2_lineToBase ℂ) ⊤ _ trivial]
  rfl

/-- The germ of `t − s` along a flat morphism to the line is a nonzerodivisor. -/
theorem a3b4g_lineParameter_isSMulRegular {K : Scheme.{0}} (hK : K ⟶ a3b2_line ℂ) [Flat hK]
    (s : ℂ) (w : K) :
    IsSMulRegular (K.presheaf.stalk w)
      (K.presheaf.germ ⊤ w trivial (hK.appTop (a3b4g_lineParameter s))) := by
  let R := (a3b2_line ℂ).presheaf.stalk (hK w)
  let t0 : R := (a3b2_line ℂ).presheaf.germ ⊤ (hK w) trivial (a3b4g_lineParameter s)
  have hne : a3b4g_lineParameter s ≠ 0 := by
    rw [a3b4g_lineParameter]
    intro h0
    have h1 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).hom.hom h0
    simp only [map_zero] at h1
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply] at h1
    exact Polynomial.X_sub_C_ne_zero s h1
  have ht0 : t0 ≠ 0 := by
    intro h0
    apply hne
    apply germ_injective_of_isIntegral (a3b2_line ℂ) (U := ⊤) (hK w) trivial
    rw [map_zero]
    exact h0
  have hreg : IsSMulRegular R t0 := fun a b hab => mul_left_cancel₀ ht0 hab
  letI : Algebra R (K.presheaf.stalk w) := (hK.stalkMap w).hom.toAlgebra
  haveI : Module.Flat R (K.presheaf.stalk w) := Flat.stalkMap hK w
  have h := hreg.of_flat (S := K.presheaf.stalk w)
  have heq : algebraMap R (K.presheaf.stalk w) t0 =
      K.presheaf.germ ⊤ w trivial (hK.appTop (a3b4g_lineParameter s)) :=
    Scheme.Hom.germ_stalkMap_apply hK ⊤ w trivial _
  rwa [heq] at h

end HodgeLean.Adapters
