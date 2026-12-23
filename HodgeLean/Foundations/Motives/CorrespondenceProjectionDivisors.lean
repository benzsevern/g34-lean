module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatStalks

@[expose] public section

/-! # Principal-divisor coefficients under projection
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Curves
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- A surjective scheme morphism sends the generic point to the generic point. -/
theorem genericPoint_map_of_surjective {X Y : Scheme}
    [IrreducibleSpace X] [IrreducibleSpace Y] (p : X ⟶ Y) (hp : Function.Surjective p) :
    p (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  simpa only [Set.image_univ_of_surjective hp, closure_univ] using
    (genericPoint_spec X).image p.continuous

/-- Projection preserves the coefficient of a principal divisor at the generic
inverse image of a codimension-one prime, including a singular integral base.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem projection_principalDivisor_coeff
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom] [IsProjective Y.hom]
    (w : Y.left) (hw : Order.coheight w = 1) (φ : Y.left.functionField) :
    (principalDivisor (gagam_product Y X).left
      (a2r_ffHom (a2g_fst Y X)
        (genericPoint_map_of_surjective (a2g_fst Y X) a2g_fst_surjective) φ) :
        AlgebraicCycle (gagam_product Y X).left ℤ) (a2g_genPt (a2g_fst Y X) w) =
      (principalDivisor Y.left φ : AlgebraicCycle Y.left ℤ) w := by
  classical
  let P := gagam_product Y X
  let F : P ⟶ Y := CartesianMonoidalCategory.fst Y X
  letI : IsIntegral P.left := inferInstanceAs (IsIntegral (gagam_product Y X).left)
  letI : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  letI : IsNoetherian Y.left := ⟨⟩
  letI : CompactSpace P.left := QuasiCompact.compactSpace_of_compactSpace P.hom
  letI : IsNoetherian P.left := ⟨⟩
  letI : Flat F.left := by
    change Flat (Limits.pullback.fst Y.hom X.hom)
    infer_instance
  letI (y : Y.left) : IsIntegral (ccm3_inverseIdeal F.left y).subscheme := by
    change IsIntegral (ccm3_inverseIdeal (a2g_fst Y X) y).subscheme
    infer_instance
  have hnonzero : ccm3_flatPullbackPrime F.left w (a2g_genPt F.left w) ≠ 0 := by
    change a2g_fundCycle (ccm3_inverseIdeal F.left w).subschemeι
      (a2g_genPt F.left w) ≠ 0
    rw [a2g_fundCycle_of_isIntegral]
    simp only [a2g_genPt, Function.locallyFinsuppWithin.single_apply, ↓reduceIte, ne_eq,
      one_ne_zero, not_false_eq_true]
  have hx := ccm3_flatPullbackPrime_codimension F 1 w hw _ hnonzero
  have hy : Order.coheight (F.left (a2g_genPt F.left w)) = 1 := by
    rw [a2g_genPt_spec F.left a2g_fst_surjective w]
    exact hw
  rw [a2r_principalDivisor_apply, a2r_principalDivisor_apply]
  have h := generic_inverse_scheme_ord F.left a2g_fst_surjective
    (genericPoint_map_of_surjective F.left a2g_fst_surjective) w hx hy φ
  rw [a2g_genPt_spec F.left a2g_fst_surjective w] at h
  simpa only [F, P, a2g_fst] using h

/-- A rational function represented by a target stalk unit pulls back with order zero. -/
theorem scheme_ord_ffHom_unit {X Y : Scheme}
    [IsIntegral X] [IsNoetherian X] [IsIntegral Y]
    (p : X ⟶ Y) (hdom : p (genericPoint X) = genericPoint Y)
    (x : X) (a : Y.presheaf.stalk (p x)) (ha : IsUnit a) :
    X.ord (a2r_ffHom p hdom (algebraMap (Y.presheaf.stalk (p x)) Y.functionField a)) x = 0 := by
  by_cases hx : Order.coheight x = 1
  · have hc := congrArg (fun F : Y.presheaf.stalk (p x) →+* X.functionField => F a)
      (a2r_stalkHom_comp p hdom x)
    change algebraMap (X.presheaf.stalk x) X.functionField ((p.stalkMap x).hom a) =
      a2r_ffHom p hdom (algebraMap (Y.presheaf.stalk (p x)) Y.functionField a) at hc
    have hu := ha.map (p.stalkMap x).hom
    rw [← hc, a3y_ord_algebraMap x hx _ hu.ne_zero, Ring.ord_of_isUnit hu]
    rfl
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _

/-- A pulled rational function has order zero at every point above the target generic point. -/
theorem scheme_ord_ffHom_over_generic {X Y : Scheme}
    [IsIntegral X] [IsNoetherian X] [IsIntegral Y]
    (p : X ⟶ Y) (hdom : p (genericPoint X) = genericPoint Y)
    (x : X) (hx : p x = genericPoint Y) (φ : Y.functionField) :
    X.ord (a2r_ffHom p hdom φ) x = 0 := by
  by_cases hφ : φ = 0
  · rw [hφ, map_zero, Scheme.ord_zero]
    rfl
  have hsurj : Function.Surjective (algebraMap (Y.presheaf.stalk (p x)) Y.functionField) := by
    rw [hx]
    change Function.Surjective
      (Y.presheaf.stalkSpecializes (specializes_refl (genericPoint Y))).hom
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact Function.surjective_id
  obtain ⟨a, ha⟩ := hsurj φ
  have ha0 : a ≠ 0 := by
    intro hz
    apply hφ
    rw [← ha, hz, map_zero]
  have hf : IsField (Y.presheaf.stalk (p x)) := by
    rw [hx]
    exact Field.toIsField Y.functionField
  have hu : IsUnit a := by
    letI := hf.toField
    exact isUnit_iff_ne_zero.mpr ha0
  rw [← ha]
  exact scheme_ord_ffHom_unit p hdom x a hu

end HodgeLean.Foundations.Motives
