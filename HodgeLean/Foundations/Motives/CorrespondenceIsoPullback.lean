module

public import HodgeLean.Foundations.Motives.CorrespondenceFlatDescent

@[expose] public section

/-! # Scheme inverse images along isomorphisms
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Pulling an ideal back along an isomorphism is its image along the inverse. -/
theorem ideal_comap_iso {X Y : Scheme} (e : X ≅ Y) (I : Y.IdealSheafData) :
    I.comap e.hom = I.map e.inv := by
  have hc (J : X.IdealSheafData) : (J.comap e.inv).comap e.hom = J := by
    rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]
  have hc' (J : Y.IdealSheafData) : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  apply le_antisymm
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, hc']
  · have h : ((I.map e.inv).comap e.inv).comap e.hom ≤ I.comap e.hom :=
      Scheme.IdealSheafData.comap_mono e.hom
      (Scheme.IdealSheafData.comap_map_le (f := e.inv) (I := I))
    rwa [hc] at h

/-- An inverse-image prime subscheme along an isomorphism is the prime at the inverse point. -/
theorem inverseIdeal_iso {X Y : Scheme} (e : X ≅ Y) (y : Y) :
    ccm3_inverseIdeal e.hom y = ccm3_primeIdeal X (e.inv y) := by
  rw [ccm3_inverseIdeal, ideal_comap_iso, a2g_map_primeIdeal]

/-- The inverse-image cycle of an isomorphism is proper pushforward along its inverse.
Source: Fulton, Intersection Theory, second edition, §§1.4 and 1.7. -/
theorem flatPullback_iso {X Y : Scheme} [IsNoetherian Y]
    (e : X ≅ Y) (a : AlgebraicCycle Y ℚ) :
    ccm3_flatPullback e.hom a = a1p_pushforward e.inv a := by
  classical
  letI (y : Y) : IsIntegral (ccm3_inverseIdeal e.hom y).subscheme := by
    rw [inverseIdeal_iso e y]
    infer_instance
  rw [a2g_flatPullback_eq, a2g_pushforward_eq_finsum _ a a.finite_support]
  apply finsum_congr
  intro y
  have hgen : a2g_genPt e.hom y = e.inv y := by
    apply a2g_genericPoint_eq (ccm3_inverseIdeal e.hom y) (e.inv y)
    rw [inverseIdeal_iso e y]
    simp only [ccm3_primeIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [hgen, (a2g_degree_eq_one_of_retraction e.inv e.hom e.inv_hom_id y).1]
  simp only [Nat.cast_one, mul_one]

/-- Along an isomorphism, the selected inverse image equals the selected inverse pushforward. -/
theorem flat_iso {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) (a : a3i_ChowTotal Y.left) :
    flat X Y e.hom a = push Y X e.inv a := by
  letI : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  letI : IsNoetherian Y.left := ⟨⟩
  exact congrArg (cycleQuotient X.left)
    (flatPullback_iso (X := X.left) (Y := Y.left)
      ((Over.forget (Spec ↧ℂ)).mapIso e) a.out)

/-- Inverse image along an isomorphism is independent of the chosen Chow representative. -/
theorem flat_iso_cycleQuotient {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) (a : AlgebraicCycle Y.left ℚ) :
    flat X Y e.hom (cycleQuotient Y.left a) =
      cycleQuotient X.left (ccm3_flatPullback e.hom.left a) := by
  rw [flat_iso e, push_cycleQuotient e.inv]
  letI : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  letI : IsNoetherian Y.left := ⟨⟩
  exact congrArg (cycleQuotient X.left)
    (flatPullback_iso (X := X.left) (Y := Y.left)
      ((Over.forget (Spec ↧ℂ)).mapIso e) a).symm

/-- Inverse image along an isomorphism preserves total rational equivalence. -/
theorem flat_iso_ratAll {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : X ≅ Y) (a : AlgebraicCycle Y.left ℚ) (ha : a ∈ a3i_ratAll Y.left) :
    ccm3_flatPullback e.hom.left a ∈ a3i_ratAll X.left :=
  (flat_cycleQuotient_iff_ratAll e.hom).mp (flat_iso_cycleQuotient e) a ha

end HodgeLean.Foundations.Motives
