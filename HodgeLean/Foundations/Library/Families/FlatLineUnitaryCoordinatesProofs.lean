module

public import HodgeLean.Foundations.Library.Families.FlatLineCoordinatesProofs
import HodgeLean.Adapters.HolomorphicPeriodsOnX
import HodgeLean.Adapters.UniformizationBiholomorphic
import HodgeLean.Foundations.DivisorClassHodgeAnalysis
import HodgeLean.Foundations.DivisorClassHodgeFactor
import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleCover
import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOne

/-! # Unitary coordinates for lines of integral Chern class zero -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Filter Set TopologicalSpace
open HodgeLean.Foundations HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open HodgeLean.Adapters HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj Manifold ContDiff Topology

namespace HodgeLean.Foundations.Library.Families.FlatLineCoordinates

private theorem differentiable_exponential_lift
    {X : Over (Spec ↧ℂ)} [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    (F : C(b5_V (Fin u.rank → ℤ) u.filtration, Fin (dim X.left) → ℂ))
    (hF : ∀ z, (complexExponential X (dim X.left) (F z)).toMul = u.cover z) :
    Differentiable ℂ F := by
  intro z
  refine differentiableAt_pi.mpr fun i ↦ ?_
  obtain ⟨e, hz, he, hinv⟩ := spec_complexExponential_localBiholomorph X (dim X.left) (F z)
  let U : Opens (ComplexPoint X) := ⟨e.target, e.open_target⟩
  let g : ComplexPoint X → ℂ := fun x ↦ e.symm x i
  have hg : (f4_analytification X).IsHolFun (fun x : U ↦ g x) := by
    apply (f4_isHolFun_iff_contMDiffOn X (dim X.left) g e.open_target).mpr
    exact ((ContinuousLinearMap.proj i).contDiff.contMDiff).comp_contMDiffOn hinv
  obtain ⟨G, hG, hval⟩ := (u.holomorphic_iff U _).mp hg
  have hlocal : ∀ᶠ w in 𝓝 z, F w ∈ e.source :=
    (e.open_source.preimage F.continuous).mem_nhds hz
  have hzcover : u.cover z = e (F z) := (hF z).symm.trans (he hz)
  have hzU : u.cover z ∈ U := hzcover.symm ▸ (show e (F z) ∈ U from e.map_source hz)
  have hGz := hG.differentiableAt ((U.isOpen.preimage u.continuous_cover).mem_nhds hzU)
  refine hGz.congr_of_eventuallyEq ?_
  filter_upwards [hlocal] with w hw
  have hwcover : u.cover w = e (F w) := (hF w).symm.trans (he hw)
  have hwU : u.cover w ∈ U := hwcover.symm ▸ (show e (F w) ∈ U from e.map_source hw)
  have h := hval ⟨w, hwU⟩
  change g (u.cover w) = G w at h
  rwa [hwcover, show g (e (F w)) = F w i from congrFun (e.left_inv hw) i] at h

private theorem linearPart_exponential_lift
    {X : Over (Spec ↧ℂ)} [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    (F : C(b5_V (Fin u.rank → ℤ) u.filtration, Fin (dim X.left) → ℂ))
    (hF : ∀ z, (complexExponential X (dim X.left) (F z)).toMul = u.cover z) :
    ∃ c : b5_V (Fin u.rank → ℤ) u.filtration →L[ℂ] (Fin (dim X.left) → ℂ),
      ∀ z, F z = c z + F 0 := by
  let p := complexExponentialHom X (dim X.left)
  have hp : IsCoveringMap (fun v ↦ (p v).toMul) :=
    spec_isCoveringMap_complexExponential X (dim X.left)
  have hshift (l : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
      u.cover (z + b5_lattice _ u.filtration l) = u.cover z :=
    ((u.fibres z _).mpr ⟨l, rfl⟩).symm
  have hdeck (l : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
      F (z + b5_lattice _ u.filtration l) = F z + (F (b5_lattice _ u.filtration l) - F 0) := by
    let b := b5_lattice (Fin u.rank → ℤ) u.filtration l
    have hb : p (F b - F 0) = 0 := by
      rw [map_sub, sub_eq_zero]
      have h0 : u.cover b = u.cover 0 := by
        simpa only [zero_add] using hshift l 0
      exact congrArg Additive.ofMul ((hF b).trans (h0.trans (hF 0).symm))
    have h := hp.eq_of_comp_eq
      (F.continuous.comp (continuous_id.add continuous_const))
      (F.continuous.add continuous_const)
      (g₁ := fun w ↦ F (w + b)) (g₂ := fun w ↦ F w + (F b - F 0))
      (by
        funext w
        change (p (F (w + b))).toMul = (p (F w + (F b - F 0))).toMul
        rw [p.map_add (F w) (F b - F 0), hb, add_zero]
        exact (hF (w + b)).trans ((hshift l w).trans (hF w).symm))
      0 (by
        rw [zero_add]
        abel)
    exact congrFun h z
  have hd := differentiable_exponential_lift u F hF
  have hdiff (w z : b5_V (Fin u.rank → ℤ) u.filtration) :
      F (z + w) - F z = F w - F 0 := by
    funext i
    let g := fun x : b5_V (Fin u.rank → ℤ) u.filtration ↦ F (x + w) i - F x i
    have hg : Differentiable ℂ g :=
      (((differentiable_pi.mp hd) i).comp (differentiable_id.add_const w)).sub
        ((differentiable_pi.mp hd) i)
    have hper (l : u.lattice) (v : b5_V (Fin u.rank → ℤ) u.filtration) :
        g (v + l) = g v := by
      obtain ⟨k, hk⟩ := l.property
      change b5_lattice _ u.filtration k = l.val at hk
      dsimp only [g]
      rw [← hk, add_right_comm v, hdeck k (v + w), hdeck k v]
      simp only [Pi.add_apply, Pi.sub_apply, add_sub_add_right_eq_sub]
    simpa only [g, zero_add, Pi.sub_apply] using
      dca_periodic_entire_const u.lattice g hg hper z 0
  let c := fderiv ℂ F 0
  have hc (z : b5_V (Fin u.rank → ℤ) u.filtration) : fderiv ℂ F z = c := by
    have heq : (fun w ↦ F (w + z)) = fun w ↦ F w - F 0 + F z := by
      funext w
      rw [add_comm w z]
      exact sub_eq_iff_eq_add.mp (hdiff w z)
    have htranslate : HasFDerivAt (fun w ↦ w + z) (ContinuousLinearMap.id ℂ _) 0 :=
      (hasFDerivAt_id 0).add_const z
    have hdz : HasFDerivAt F (fderiv ℂ F z) (0 + z) := by
      simpa only [zero_add] using (hd z).hasFDerivAt
    have hl : HasFDerivAt (fun w ↦ F (w + z)) (fderiv ℂ F z) 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hdz.comp 0 htranslate
    rw [heq] at hl
    exact hl.unique (((hd 0).hasFDerivAt.sub_const (F 0)).add_const (F z))
  have hlinear : ∀ z, F z = c z + F 0 := congrFun (eq_of_fderiv_eq hd
    (c.differentiable.add_const (F 0))
    (fun z ↦ (hc z).trans (c.hasFDerivAt.add_const (F 0)).fderiv.symm)
    0 (by rw [c.map_zero, zero_add]))
  exact ⟨c, hlinear⟩

private theorem affine_exponential_lift
    {X : Over (Spec ↧ℂ)} [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    (F : C(b5_V (Fin u.rank → ℤ) u.filtration, Fin (dim X.left) → ℂ))
    (hF : ∀ z, (complexExponential X (dim X.left) (F z)).toMul = u.cover z) :
    ∃ c : b5_V (Fin u.rank → ℤ) u.filtration ≃L[ℂ] (Fin (dim X.left) → ℂ),
      ∀ z, F z = c z + F 0 := by
  obtain ⟨c, hlinear⟩ := linearPart_exponential_lift u F hF
  have hinj : c.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change c v = 0 at hv
    have hmem (t : ℂ) : t • v ∈ u.lattice := by
      have hconst : F (t • v) = F 0 := by
        rw [hlinear (t • v), c.map_smul t v, hv, smul_zero, zero_add]
      have he : u.cover (t • v) = u.cover 0 :=
        (hF _).symm.trans ((congrArg
          (fun w ↦ (complexExponential X (dim X.left) w).toMul) hconst).trans (hF 0))
      obtain ⟨l, hl⟩ := (u.fibres 0 (t • v)).mp he.symm
      exact ⟨l, (zero_add _).symm.trans hl.symm⟩
    have hcont : Continuous (fun t : ℂ ↦ (⟨t • v, hmem t⟩ : u.lattice)) :=
      (continuous_id.smul continuous_const).subtype_mk hmem
    simpa only [one_smul, zero_smul] using
      congrArg Subtype.val (hcont.isConst_of_preconnectedSpace (1 : ℂ) 0)
  have hsurj : c.range = ⊤ := by
    obtain ⟨e, hzero, he, -⟩ := spec_complexExponential_localBiholomorph X (dim X.left) (F 0)
    let B := F ⁻¹' e.source
    let U := u.cover '' B
    have hU : IsOpen U := u.isOpenMap_cover B (e.open_source.preimage F.continuous)
    have h' : ∀ y ∈ e.source ∩ e ⁻¹' U, y ∈ range F := by
      rintro y ⟨hy, x, hx, hxy⟩
      exact ⟨x, e.injOn hx hy ((he hx).symm.trans ((hF x).trans hxy))⟩
    let D := (fun y ↦ y + F 0) ⁻¹' (e.source ∩ e ⁻¹' U)
    have hD : IsOpen D := (e.isOpen_inter_preimage hU).preimage (continuous_id.add continuous_const)
    have h0 : (0 : Fin (dim X.left) → ℂ) ∈ D := by
      change 0 + F 0 ∈ e.source ∩ e ⁻¹' U
      rw [zero_add]
      exact ⟨hzero, 0, hzero, (hF 0).symm.trans (he hzero)⟩
    have hsub : D ⊆ c.range := by
      intro y hy
      obtain ⟨x, hx⟩ := h' _ hy
      refine ⟨x, ?_⟩
      exact add_right_cancel ((hlinear x).symm.trans hx)
    apply Submodule.eq_top_of_nonempty_interior'
    exact ⟨0, interior_maximal hsub hD h0⟩
  exact ⟨ContinuousLinearEquiv.ofBijective c hinj hsurj, hlinear⟩

private theorem markedCover_affine
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X) :
    ∃ (c : b5_V (Fin u.rank → ℤ) u.filtration ≃L[ℂ] (Fin (dim X.left) → ℂ))
      (a : Fin (dim X.left) → ℂ),
      (∀ z, u.cover z = (complexExponential X (dim X.left) (c z + a)).toMul) ∧
        ∀ l, c (b5_lattice _ u.filtration l) ∈ abelianPeriodLattice X := by
  obtain ⟨a, ha⟩ := surjective_complexExponential X (dim X.left) (Additive.ofMul (u.cover 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (spec_isCoveringMap_complexExponential X (dim X.left)).existsUnique_continuousMap_lifts
      ⟨u.cover, u.continuous_cover⟩ 0 a (congrArg Additive.toMul ha)
  have hcover (z : b5_V (Fin u.rank → ℤ) u.filtration) :
      (complexExponential X (dim X.left) (F z)).toMul = u.cover z := congrFun hF z
  obtain ⟨c, hc⟩ := affine_exponential_lift u F hcover
  refine ⟨c, F 0, fun z ↦ (hcover z).symm.trans
    (congrArg (fun v ↦ (complexExponential X (dim X.left) v).toMul) (hc z)), ?_⟩
  intro l
  let b := b5_lattice (Fin u.rank → ℤ) u.filtration l
  have hb : u.cover 0 = u.cover b := (u.fibres 0 b).mpr ⟨l, (zero_add b).symm⟩
  have h := congrArg Additive.ofMul ((hcover b).trans (hb.symm.trans (hcover 0).symm))
  change complexExponentialHom X (dim X.left) (F b) =
    complexExponentialHom X (dim X.left) (F 0) at h
  rw [hc b, map_add, add_eq_right] at h
  exact h

theorem exists_unitaryFlatCocycleCoordinates_of_integralChernClass_eq_zero_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left) (u : MarkedUniformization X)
    (hchern : integralChernClass X
      (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L))) = 0) :
    ∃ χ : AddChar (Fin u.rank → ℤ) ℂ,
      (∀ l, ‖χ l‖ = 1) ∧ Nonempty (HasCocycleCoordinates X L.module u (fun l _ ↦ χ l)) := by
  have hL : Scheme.Modules.IsInvertible L.module := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨U, hx, ⟨e⟩⟩ := L.trivial x
    exact ⟨U, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.module).symm ≪≫ e⟩⟩
  obtain ⟨e, he, he₀, ⟨coords⟩⟩ := ComplexRosatiCocycleCover.exists_hasCocycleCoordinates u hL
  have hcoc := ComplexRosatiCocycleFrames.factor_cocycle hL he coords
  have hlogs (l : Fin u.rank → ℤ) := dcf_exists_log (e l) (he l) (he₀ l)
  choose g hgd hexp using hlogs
  let k : ℂ := 2 * Real.pi * Complex.I
  have hk : k ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let f := fun l z ↦ g l z / k
  have hf (l) : Continuous (f l) := (hgd l).continuous.div_const k
  have hlog (l) (z) : e l z = Complex.exp (2 * Real.pi * Complex.I * f l z) := by
    change e l z = Complex.exp (k * (g l z / k))
    rw [mul_div_cancel₀ _ hk, hexp]
  obtain ⟨c, a, hcover, hperiod⟩ := markedCover_affine X u
  have hr : rationalChernClass X (framePicardMap X
      (analyticLineClass X (AnalyticPullback.analytifiedLine X L))) = 0 := by
    change Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).map
      (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2
      (integralChernClass X (framePicardMap X
        (analyticLineClass X (AnalyticPullback.analytifiedLine X L)))) = 0
    rw [hchern, map_zero]
  have halt (l m : Fin u.rank → ℤ) :
      f m (b5_lattice _ u.filtration l) + f l 0 -
        f l (b5_lattice _ u.filtration m) - f m 0 = 0 := by
    rw [logAlternation_eq_neg_integralChernPeriod_aux X L u c a hcover hperiod
      he coords f hlog hf l m, hr, map_zero, Rat.cast_zero, neg_zero]
  obtain ⟨χ₀, s, hs, hs₀, hχ₀⟩ := exists_character_coboundary_of_logForm_eq_zero
    _ u.filtration u.weightOne e he hcoc f hlog hf halt
  have ⟨charCoords⟩ : Nonempty (HasCocycleCoordinates X L.module u (fun l _ ↦ χ₀ l)) := by
    simpa only [hχ₀] using coords.nonempty_twist L.module u e s hs hs₀
  obtain ⟨χ, t, hχ, ht, ht₀, heq⟩ := u.exists_unitary_character_coboundary χ₀
  exact ⟨χ, hχ, by
    simpa only [heq] using charCoords.nonempty_twist L.module u (fun l _ ↦ χ₀ l) t ht ht₀⟩

#print axioms exists_unitaryFlatCocycleCoordinates_of_integralChernClass_eq_zero_aux

end HodgeLean.Foundations.Library.Families.FlatLineCoordinates
