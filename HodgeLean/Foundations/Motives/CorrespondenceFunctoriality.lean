module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegerGrading

@[expose] public section

/-! # Functoriality of the total Chow operations
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Proper pushforward on the total Chow quotient preserves composition.
Source: Fulton, Intersection Theory, second edition, Theorem 1.4. -/
theorem push_comp {X Y Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f.left] [IsProper g.left]
    (a : a3i_ChowTotal X.left) :
    push X Z (f ≫ g) a = push Y Z g (push X Y f a) := by
  change cycleQuotient Z.left (a1p_pushforward (f.left ≫ g.left) a.out) = _
  rw [a1p_pushforward_comp]
  exact (push_cycleQuotient g (a1p_pushforward f.left a.out)).symm

/-- Flat inverse image along the identity is the identity on the total Chow quotient.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem flat_id (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (a : a3i_ChowTotal X.left) : flat X X (𝟙 X) a = a := by
  change cycleQuotient X.left (ccm3_flatPullback (𝟙 X.left) a.out) = a
  rw [ccm3_flatPullback_id]
  exact Quotient.out_eq a

/-- Flat inverse images of subscheme fundamental cycles preserve composition.
Source: Fulton, Intersection Theory, second edition, §1.7; Mathlib, IdealSheafData.comap_comp. -/
theorem flatPullback_comp_fundCycle
    {X Y Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f.left] [Flat g.left]
    (I : Z.left.IdealSheafData) :
    ccm3_flatPullback (f ≫ g).left (a2g_fundCycle I.subschemeι) =
      ccm3_flatPullback f.left (ccm3_flatPullback g.left (a2g_fundCycle I.subschemeι)) := by
  haveI : Flat (f ≫ g).left := inferInstanceAs (Flat (f.left ≫ g.left))
  rw [IntersectionProductScaf_flatPullback_fundCycle (f ≫ g) I,
    IntersectionProductScaf_flatPullback_fundCycle g I,
    IntersectionProductScaf_flatPullback_fundCycle f (I.comap g.left)]
  change a2g_fundCycle (I.comap (f.left ≫ g.left)).subschemeι = _
  rw [Scheme.IdealSheafData.comap_comp]

/-- Flat inverse image of rational cycles preserves composition.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem flatPullback_comp
    {X Y Z : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f.left] [Flat g.left]
    (c : AlgebraicCycle Z.left ℚ) :
    ccm3_flatPullback (f ≫ g).left c =
      ccm3_flatPullback f.left (ccm3_flatPullback g.left c) := by
  classical
  let L := IntersectionProductTrans_flatPullbackHom (f ≫ g)
  let R := (IntersectionProductTrans_flatPullbackHom f).comp
    (IntersectionProductTrans_flatPullbackHom g)
  have hpoint (z : Z.left) : L (Function.locallyFinsuppWithin.single z (1 : ℚ)) =
      R (Function.locallyFinsuppWithin.single z (1 : ℚ)) := by
    change ccm3_flatPullback (f ≫ g).left (Function.locallyFinsuppWithin.single z (1 : ℚ)) =
      ccm3_flatPullback f.left (ccm3_flatPullback g.left (Function.locallyFinsuppWithin.single z (1 : ℚ)))
    have h := flatPullback_comp_fundCycle f g (ccm3_primeIdeal Z.left z)
    simpa only [a2g_fundCycle_of_isIntegral, a2g_primeIdeal_genericPoint] using h
  let s := c.finite_support.toFinset
  have hs : ∀ z ∉ s, c z = 0 := by
    intro z hz
    by_contra hn
    exact hz (c.finite_support.mem_toFinset.mpr hn)
  have hd := a3m_eq_sum_single c s hs
  have hl : L c = ∑ z ∈ s, L (a3m_smul (c z) (Function.locallyFinsuppWithin.single z 1)) :=
    (congrArg L hd).trans (map_sum L _ _)
  have hr : R c = ∑ z ∈ s, R (a3m_smul (c z) (Function.locallyFinsuppWithin.single z 1)) :=
    (congrArg R hd).trans (map_sum R _ _)
  change L c = R c
  rw [hl, hr]
  apply Finset.sum_congr rfl
  intro z hz
  change ccm3_flatPullback (f ≫ g).left (a3m_smul (c z) (Function.locallyFinsuppWithin.single z 1)) =
    ccm3_flatPullback f.left
      (ccm3_flatPullback g.left (a3m_smul (c z) (Function.locallyFinsuppWithin.single z 1)))
  rw [IntersectionProductTrans_flatPullback_smul, IntersectionProductTrans_flatPullback_smul,
    IntersectionProductTrans_flatPullback_smul]
  exact congrArg (a3m_smul (c z)) (hpoint z)

/-- Flat inverse image on the total Chow quotient preserves composition.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem flat_comp {X Y Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f.left] [Flat g.left]
    (a : a3i_ChowTotal Z.left) :
    flat X Z (f ≫ g) a = flat X Y f (flat Y Z g a) := by
  change cycleQuotient X.left (ccm3_flatPullback (f ≫ g).left a.out) = _
  rw [flatPullback_comp f g]
  exact (flat_cycleQuotient f (ccm3_flatPullback g.left a.out)).symm

end HodgeLean.Foundations.Motives
