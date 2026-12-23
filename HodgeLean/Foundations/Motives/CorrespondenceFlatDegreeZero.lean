module

public import HodgeLean.Foundations.Motives.CorrespondenceFunctoriality
public import HodgeLean.Foundations.Motives.CorrespondenceDegreeZero
public import HodgeLean.Adapters.AbelianHomPullback

@[expose] public section

/-! # Flat realization in degree zero
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- A codimension-zero cycle on an integral scheme is supported at its generic point.
Source: Fulton, Intersection Theory, second edition, §1.3. -/
theorem codim_zero_cycle_eq_single (X : Scheme) [IsIntegral X]
    (c : AlgebraicCycle X ℚ) (hc : c ∈ a3i_codimCycles X ℚ 0) :
    c = (by classical exact Function.locallyFinsuppWithin.single (genericPoint X) (c (genericPoint X))) := by
  classical
  ext x
  by_cases hx : x = genericPoint X
  · subst x
    simp only [Function.locallyFinsuppWithin.single_apply, ite_true]
  · have hz : c x = 0 := by
      by_contra hn
      exact hx (eq_genericPoint_of_coheight_zero x (hc x hn))
    simp only [Function.locallyFinsuppWithin.single_apply, hx, Ne.symm hx, ite_false, hz]

/-- Flat inverse image preserves the generic fundamental cycle of integral varieties.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem flatPullback_generic_single {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] :
    ccm3_flatPullback f.left
        (by classical exact Function.locallyFinsuppWithin.single (genericPoint Y.left) (1 : ℚ)) =
      (by classical exact Function.locallyFinsuppWithin.single (genericPoint X.left) (1 : ℚ)) := by
  classical
  have hI : (ccm3_primeIdeal Y.left (genericPoint Y.left)).comap f.left =
      ccm3_primeIdeal X.left (genericPoint X.left) := by
    rw [a2g_primeIdeal_genericPoint_eq_bot Y.left, Scheme.IdealSheafData.comap_bot,
      a2g_primeIdeal_genericPoint_eq_bot X.left]
  have h := IntersectionProductScaf_flatPullback_fundCycle f
    (ccm3_primeIdeal Y.left (genericPoint Y.left))
  rw [hI] at h
  simpa only [a2g_fundCycle_of_isIntegral, a2g_primeIdeal_genericPoint] using h

/-- A scalar multiple of the generic fundamental cycle realizes as the same scalar multiple of the cohomological unit.
Source: Fulton, Intersection Theory, second edition, §19.1. -/
theorem cycleClass_generic_smul (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (r : ℚ) :
    ccm3_cycleClass X 0
        (a3m_smul r (by classical exact Function.locallyFinsuppWithin.single (genericPoint X.left) 1)) =
      r • cupUnit X := by
  classical
  rw [← a3i_single_eq_smul (genericPoint X.left) r]
  rw [cycleClass_single X 0 (genericPoint X.left) (coheight_genericPoint X.left) r]
  rw [cycleComponentSheafClass_generic]
  rfl

/-- Flat inverse image realizes as cohomological pullback in degree zero.
Source: Fulton, Intersection Theory, second edition, §19.1. -/
theorem flat_realize_degree_zero {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (a : a3i_ChowTotal Y.left)
    (ha : a ∈ chowPiece Y.left (0 : ℤ)) :
    realize X 0 (flat X Y f a) = homPullback f 0 (realize Y 0 a) := by
  classical
  simp only [chowPiece, le_refl, ↓reduceIte, Int.toNat_zero] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [flat_cycleQuotient f c,
    realize_representative_degree_zero X (dim X.left) rfl,
    realize_representative_degree_zero Y (dim Y.left) rfl]
  let r := c (genericPoint Y.left)
  have hceq : c = a3m_smul r
      (Function.locallyFinsuppWithin.single (genericPoint Y.left) (1 : ℚ)) :=
    (codim_zero_cycle_eq_single Y.left c hc).trans (a3i_single_eq_smul _ r)
  rw [hceq, IntersectionProductTrans_flatPullback_smul f r,
    flatPullback_generic_single f, cycleClass_generic_smul X r,
    cycleClass_generic_smul Y r, map_smul, spec_homPullback_unit]

end HodgeLean.Foundations.Motives
