module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigidDefs
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigid

open WeilModuliSmallLiftStructure

-- The unit-surjectivity clause needs a square-zero closed immersion. The doubled
-- affine line and the empty subscheme of the frame torsor show why.
open WeilModuliSmallLiftLineObstruction in
theorem squareZero_lineIso_obstruction_aux
    {X X₀ : Scheme.{u}} (r : X₀ ⟶ X) [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥)
    (M N : X.Modules) (hM : M.IsInvertible) (hN : N.IsInvertible)
    (ered : (Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N) :
    ∃ (I : Type u) (U : I → X.Opens) (z : OneCochain U),
      iSup U = ⊤ ∧ IsIdealCocycle r U z ∧
      (IsIdealCoboundary r U z ↔ ∃ j : M ≅ N, (Scheme.Modules.pullback r).mapIso j = ered) ∧
      ∀ {Y Y₀ : Scheme.{u}} (s : Y₀ ⟶ Y) (a : Y ⟶ X) (a₀ : Y₀ ⟶ X₀)
          (h : s ≫ a = a₀ ≫ r),
        IsIdealCocycle s (fun i => a ⁻¹ᵁ U i) (pullbackOneCochain a z) ∧
        (∀ [IsClosedImmersion s], s.ker ^ 2 = ⊥ →
          Function.Surjective (Units.map s.appTop.hom.toMonoidHom) →
          Nonempty ((Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback a).obj N) →
          IsIdealCoboundary s (fun i => a ⁻¹ᵁ U i) (pullbackOneCochain a z)) ∧
        (∀ [IsClosedImmersion s], s.ker ^ 2 = ⊥ →
          (IsIdealCoboundary s (fun i => a ⁻¹ᵁ U i) (pullbackOneCochain a z) ↔
            ∃ j : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback a).obj N,
              (Scheme.Modules.pullback s).mapIso j = pullbackReducedLineIso h ered)) := by
  obtain ⟨U, m, n, hU, hm, hn, he⟩ := exists_affineCover_matchingFrames r hr M N hM hN ered
  obtain ⟨cM, htM⟩ := exists_frameUnitCocycle m hm
  obtain ⟨cN, htN⟩ := exists_frameUnitCocycle n hn
  obtain ⟨c, hRatio⟩ := exists_ratioUnitCocycle cM cN
  have hc (i j : X) : (r.app (U i ⊓ U j)).hom (c.u i j) = 1 := by
    let p := (r.app (U i ⊓ U j)).hom
    have h := congrArg p (hRatio i j)
    rw [map_mul] at h
    have hred : p (cM.u i j) = p (cN.u i j) := app_eq_of_matchingFrames r hn htM htN ered he i j
    exact ((cN.isUnit i j).map p).mul_right_cancel (h.trans (hred.trans (one_mul _).symm))
  have hz := isIdealCocycle_sub_one r hr c hc
  refine ⟨X, U, fun i j => c.u i j - 1, hU, hz,
    isIdealCoboundary_iff_lift_of_matchingFrames r hr hU hm hn htM htN hRatio hc ered he, ?_⟩
  intro Y Y₀ s a a₀ h
  let V (i : X) := a ⁻¹ᵁ U i
  let m' (i : X) := pullbackSection a (m i)
  let n' (i : X) := pullbackSection a (n i)
  let c' := c.comap a
  have hV : iSup V = ⊤ := a.iSup_preimage_eq_top hU
  have hm' (i : X) : Scheme.Modules.IsFrameOn (m' i) (V i) := isFrameOn_pullbackSection a (hm i)
  have hn' (i : X) : Scheme.Modules.IsFrameOn (n' i) (V i) := isFrameOn_pullbackSection a (hn i)
  have htM' : FrameTransitions m' (cM.comap a) := pullback_frameTransitions a htM
  have htN' : FrameTransitions n' (cN.comap a) := pullback_frameTransitions a htN
  have hRatio' (i j : X) : c'.u i j * (cN.comap a).u i j = (cM.comap a).u i j := by
    change (a.app (U i ⊓ U j)).hom (c.u i j) * (a.app (U i ⊓ U j)).hom (cN.u i j) =
      (a.app (U i ⊓ U j)).hom (cM.u i j)
    rw [← map_mul, hRatio]
  have hz' : IsIdealCocycle s V (pullbackOneCochain a (fun i j => c.u i j - 1)) :=
    isIdealCocycle_pullback h hz
  have hform : (show OneCochain V from fun i j => c'.u i j - 1) =
      pullbackOneCochain a (fun i j => c.u i j - 1) := by
    funext i j
    change (a.app (U i ⊓ U j)).hom (c.u i j) - 1 = (a.app (U i ⊓ U j)).hom (c.u i j - 1)
    rw [map_sub, map_one]
  have hc' (i j : X) : (s.app (V i ⊓ V j)).hom (c'.u i j) = 1 := by
    rw [← hform] at hz'
    have hzero : (s.app (V i ⊓ V j)).hom (c'.u i j - 1) = 0 := hz'.1 i j
    simpa only [map_sub, map_one, sub_eq_zero] using hzero
  refine ⟨hz', ?_, ?_⟩
  · intro _ hs hsurj ⟨j⟩
    rw [← hform]
    exact isIdealCoboundary_of_unitSurj_of_frameTransitions s hs hV hm' hn'
      htM' htN' hRatio' hc' hsurj j
  · intro _ hs
    rw [← hform]
    exact isIdealCoboundary_iff_lift_of_matchingFrames s hs hV hm' hn'
      htM' htN' hRatio' hc' (pullbackReducedLineIso h ered)
      (fun i => pullbackReducedLineIso_app_pullbackSection h ered (he i))

theorem injective_h1_identityAxis_restrictions_aux
    {B B₀ A A₀ : Scheme.{0}} (σ : B₀ ⟶ B) [IsClosedImmersion σ] (hσ : σ.ker ^ 2 = ⊥)
    (f : A ⟶ B) [Smooth f] [IsProper f] [GeometricallyConnected f]
    [GrpObj (Over.mk f)] [IsCommMonObj (Over.mk f)] (e : B ⟶ A)
    (he : e ≫ f = 𝟙 B) (he_one : e = (η[Over.mk f]).left)
    (f₀ : A₀ ⟶ B₀) (c : A₀ ⟶ A) (hc : IsPullback c f₀ f σ)
    (W : B.Opens) (hW : IsAffineOpen W)
    {I : Type} (U : I → ((pullback.fst f f ≫ f) ⁻¹ᵁ W).toScheme.Opens)
    (hU : iSup U = ⊤) (z : OneCochain U)
    (hz : IsIdealCocycle (restrictOver (productReduction hc) (productReduction_over hc) W) U z)
    (hi : IsIdealCoboundary (restrictOver c hc.w W)
      (fun a => restrictOver (identityLeftAxis f e he) (identityLeftAxis_over f e he) W ⁻¹ᵁ U a)
      (pullbackOneCochain (restrictOver (identityLeftAxis f e he) (identityLeftAxis_over f e he) W) z))
    (hj : IsIdealCoboundary (restrictOver c hc.w W)
      (fun a => restrictOver (identityRightAxis f e he) (identityRightAxis_over f e he) W ⁻¹ᵁ U a)
      (pullbackOneCochain (restrictOver (identityRightAxis f e he) (identityRightAxis_over f e he) W) z)) :
    IsIdealCoboundary (restrictOver (productReduction hc) (productReduction_over hc) W) U z := by
  let P := ((pullback.fst f f ≫ f) ⁻¹ᵁ W).toScheme
  let L := (f ⁻¹ᵁ W).toScheme
  obtain ⟨compare, hzero, hmap⟩ := WeilModuliSmallLiftAxisH1.structureCechH1_comparison.{0}
  let zz : WeilModuliSmallLiftAxisH1.structureCechCocycles U := ⟨z, hz.2⟩
  have axis_zero (a : L ⟶ P)
      (ha : WeilModuliSmallLiftAxisH1.IsStructureCechCoboundary
        (fun i => a ⁻¹ᵁ U i) (pullbackOneCochain a z)) :
      WeilModuliSmallLiftAxisH1.structureH1Pullback a (compare P I U hU zz) = 0 := by
    have hv : (⨆ i, a ⁻¹ᵁ U i) = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hU]; rfl
    let za := WeilModuliSmallLiftAxisH1.isStructureCechCocycle_of_coboundary ha
    rw [← hmap a I U hU hv zz za]
    exact (hzero L I _ hv ⟨pullbackOneCochain a z, za⟩).2 ha
  obtain ⟨si, _, hsi⟩ := hi
  obtain ⟨sj, _, hsj⟩ := hj
  have hz_zero : compare P I U hU zz = 0 := by
    apply WeilModuliSmallLiftAxisH1.structureH1_identityAxes_jointlyInjective f e he W hW
    rw [map_zero]
    exact Prod.ext (axis_zero _ ⟨si, hsi⟩) (axis_zero _ ⟨sj, hsj⟩)
  obtain ⟨s, hs⟩ := (hzero P I U hU zz).1 hz_zero
  haveI : Smooth f₀ := MorphismProperty.of_isPullback (P := @Smooth) hc inferInstance
  haveI : IsProper f₀ := MorphismProperty.of_isPullback (P := @IsProper) hc inferInstance
  haveI : GeometricallyConnected f₀ :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hc inferInstance
  haveI : GeometricallyConnected (pullback.fst f₀ f₀ ≫ f₀) :=
    GeometricallyConnected.comp (pullback.fst f₀ f₀) f₀
  exact WeilModuliSmallLiftAxisH1.isIdealCoboundary_of_section_differences _
    (WeilModuliSmallLiftAxisH1.appTop_surjective_restrictOver σ _ _ _
      (productReduction_over hc) W hW) U hU z hz.1 s hs

#print axioms squareZero_lineIso_obstruction_aux
#print axioms injective_h1_identityAxis_restrictions_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigid
