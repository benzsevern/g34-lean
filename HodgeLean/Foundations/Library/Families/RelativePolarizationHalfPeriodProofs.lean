module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationFibreFactorsDefs
public import HodgeLean.Foundations.Library.Families.SymmetricFlatLineInversionDefs
import HodgeLean.Foundations.Library.Families.AbelianPeriodSteps
import HodgeLean.Foundations.Library.Families.RelativePolarizationContinuity
import HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
import HodgeLean.Foundations.Library.Families.SymmetricFlatLineInversionProofs
import HodgeLean.Foundations.Library.Families.FLTComplexAdaptersPointed
import HodgeLean.Foundations.Library.Families.FlatLineCoordinates
import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarAutomorphismPullback
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarActionSections
import HodgeLean.Foundations.Program.TorusAlgebraization
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace

/-! # Proof targets for the relative half-period comparison -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion (fixedLineAction)
open HodgeLean.Foundations.Library.Families.SymmetricFlatLine (fixedLineActionHasScalar)
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped BigOperators CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

open Scheme.Modules (pullbackId restrictFunctorIsoPullback)
open ModulesPullbackTriv (pc pc_assoc pc_naturality)

open HodgeLean.Foundations.LefschetzOneOne (rationalChernClass) in
open HodgeLean.Foundations.LefschetzOneOne.StageTwo (analyticLineClass framePicardMap) in
theorem chernPairing_of_characterFactorCoordinates
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) (u : MarkedUniformization X) (e : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
    (hloop : ∀ v (t : ℝ), u.cover ((t : ℂ) • b5_lattice _ u.filtration (e v)) =
      abelianLatticeLoop X v (t : UnitAddCircle))
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ)
    (hQ : b2_IsRiemannForm _ u.filtration Q)
    (coords : HasCharacterFactorCoordinates X L.module u Q χ 1)
    (w v : abelianPeriodLattice X) :
    bh4_periodPair X w v
        (rationalChernClass X
          (framePicardMap X (analyticLineClass X
            (HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback.analytifiedLine X L)))) =
      (Q (e w) (e v) : ℚ) := by
  letI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  obtain ⟨c, hcover, hperiod⟩ :=
    FLTComplexAdaptersPointed.exists_pointedCoverEquiv_of_latticeLoops X u e hloop
  let p := b5_lattice (Fin u.rank → ℤ) u.filtration
  have hc (j : Fin u.rank → ℤ) : c (p j) ∈ abelianPeriodLattice X := by
    rw [← e.apply_symm_apply j]
    exact (hperiod (e.symm j)).symm ▸ (e.symm j).property
  have hmarked (l : abelianPeriodLattice X) :
      (⟨c (p (e l)), hc (e l)⟩ : abelianPeriodLattice X) = l := Subtype.ext (hperiod l)
  let H (j : Fin u.rank → ℤ) : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] ℂ :=
    { toFun := b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q (p j)
      map_add' := b5_H_add_right _ _ _ _ _
      map_smul' := by
        intro a z
        simp only [b5_H, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let twist (j : Fin u.rank → ℤ) := χ j * (b5_chi _ Q j : ℂ)
  let f (j : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :=
    Complex.log (twist j) / (2 * Real.pi * Complex.I) +
      (H j z + H j (p j) / 2) * (-Complex.I / 2)
  have hlog (j : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
      u.characterFactor Q χ 1 j z = Complex.exp (2 * Real.pi * Complex.I * f j z) := by
    have hd : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * f j z =
        Complex.log (twist j) + ((Real.pi : ℂ) * H j z + ((Real.pi : ℂ) / 2) * H j (p j)) := by
      dsimp only [f]
      rw [mul_add, mul_div_cancel₀ _ hd]
      linear_combination -((Real.pi : ℂ) * (H j z + H j (p j) / 2)) * Complex.I_mul_I
    have htwist : twist j ≠ 0 :=
      mul_ne_zero (ComplexRosatiCocycleTools.addChar_ne_zero χ j) (b5_chi _ Q j).coe_ne_zero
    calc
      _ = twist j * Complex.exp ((Real.pi : ℂ) * H j z + ((Real.pi : ℂ) / 2) * H j (p j)) := by
        simp only [MarkedUniformization.characterFactor, one_smul, pow_one]
        change χ j * ((b5_chi _ Q j : ℂ) * Complex.exp
          ((Real.pi : ℂ) * H j z + ((Real.pi : ℂ) / 2) * H j (p j))) = _
        exact (mul_assoc _ _ _).symm
      _ = _ := by rw [hexp, Complex.exp_add (Complex.log (twist j)), Complex.exp_log htwist]
  have hf (j : Fin u.rank → ℤ) : Continuous (f j) :=
    continuous_const.add
      (((H j).toContinuousLinearMap.continuous.add continuous_const).mul continuous_const)
  have halt (j k : Fin u.rank → ℤ) :
      f k (p j) + f j 0 - f j (p k) - f k 0 = -(Q j k : ℂ) := by
    have hstar : H k (p j) = (starRingEnd ℂ) (H j (p k)) :=
      (b5_hermitian _ u.filtration u.weightOne Q hQ (p k) (p j)).symm
    have him : (H j (p k)).im = (Q j k : ℝ) :=
      b5_imaginary_lattice _ u.filtration u.weightOne Q hQ j k
    have hdiff : H j (p k) - H k (p j) = 2 * (Q j k : ℂ) * Complex.I := by
      rw [hstar, Complex.sub_conj, him, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_intCast]
    calc
      _ = (H k (p j) - H j (p k)) * (-Complex.I / 2) := by
        dsimp only [f]
        simp only [map_zero]
        ring
      _ = _ := by
        rw [← neg_sub, hdiff]
        linear_combination (Q j k : ℂ) * Complex.I_mul_I
  have hchern := FlatLineCoordinates.logAlternation_eq_neg_integralChernPeriod X L u c 0
    (fun z ↦ by rw [add_zero]; exact hcover z) hc
    (ComplexRosatiCocycleTools.characterFactor_differentiable u Q χ 1)
    (HasCharacterFactorCoordinates.equivCocycle L.module u Q χ 1 coords) f hlog hf (e w) (e v)
  rw [hmarked w, hmarked v, halt] at hchern
  exact_mod_cast (neg_inj.mp hchern).symm

#print axioms chernPairing_of_characterFactorCoordinates

-- Identifying the Chern class on the actual fibre reaches the default recursion depth.
open HodgeLean.Foundations.CupProductOfNatural (sheafPullbackLinear) in
open HodgeLean.RealDefs (HQ) in
set_option maxRecDepth 4096 in
theorem continuous_markedHermitianPairing_aux
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (mark : IntegralProductMarking A q X hP) :
    letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
    letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
      fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
    ∀ (u : ∀ b, MarkedUniformization (b1_complexFiber A (q b)).total)
      (ν : ∀ b, abelianPeriodLattice X ≃+ (Fin (u b).rank → ℤ)),
      (∀ b w (t : ℝ), (u b).cover ((t : ℂ) • b5_lattice _ (u b).filtration (ν b w)) =
        abelianLatticeLoop (b1_complexFiber A (q b)).total (mark.lattice b w)
          (t : UnitAddCircle)) →
      ∀ (Q : ∀ b, LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
        (χ : ∀ b, AddChar (Fin (u b).rank → ℤ) ℂ),
        (∀ b, b2_IsRiemannForm _ (u b).filtration (Q b)) →
        (∀ b l, ‖χ b l‖ = 1) →
        (∀ b, Nonempty (HasCharacterFactorCoordinates (b1_complexFiber A (q b)).total
          (fibreLine A L (q b)).module (u b) (Q b) (χ b) 1)) →
        ∀ w v, Continuous fun b ↦ b5_H _ (u b).filtration (u b).weightOne (Q b)
          (b5_lattice _ (u b).filtration (ν b w)) (b5_lattice _ (u b).filtration (ν b v)) := by
  let : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
  let : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
    fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
  intro u ν hloop Q χ hQ _ hcoords w v
  let e (b : B) := (mark.lattice b).symm.trans (ν b)
  have he (b : B) (j : abelianPeriodLattice (b1_complexFiber A (q b)).total) (t : ℝ) :
      (u b).cover ((t : ℂ) • b5_lattice _ (u b).filtration (e b j)) =
        abelianLatticeLoop (b1_complexFiber A (q b)).total j (t : UnitAddCircle) := by
    simpa only [e, AddEquiv.trans_apply, AddEquiv.apply_symm_apply] using
      hloop b ((mark.lattice b).symm j) t
  have hchern (b : B) (l m : abelianPeriodLattice X) :
      markedChernPairing A q L hP mark b l m = (Q b (ν b l) (ν b m) : ℚ) := by
    let F := (b1_complexFiber A (q b)).total
    have hcoordinate (j : abelianPeriodLattice X) : e b (mark.lattice b j) = ν b j := by
      simp only [e, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    calc
      _ = (Q b (e b (mark.lattice b l)) (e b (mark.lattice b m)) : ℚ) :=
        chernPairing_of_characterFactorCoordinates F (fibreLine A L (q b)) (u b) (e b) (he b)
          (Q b) (χ b) (hQ b) (hcoords b).some (mark.lattice b l) (mark.lattice b m)
      _ = _ := by rw [hcoordinate l, hcoordinate m]
  let period (b : B) (l : abelianPeriodLattice X) :=
    b5_lattice _ (u b).filtration (ν b l)
  let H (b : B) (l : abelianPeriodLattice X) :
      b5_V _ (u b).filtration →ₗ[ℂ] ℂ :=
    (-2 * Complex.I) • (((Q b).baseChange ℂ).flip
      (b2_conj _ (b5_lift _ (u b).filtration (u b).weightOne (period b l)))).comp
        (b5_lift _ (u b).filtration (u b).weightOne)
  have him (b : B) (l m : abelianPeriodLattice X) :
      (H b l (period b m)).im = (markedChernPairing A q L hP mark b l m : ℝ) := by
    rw [hchern, Rat.cast_intCast]
    exact b5_imaginary_lattice _ (u b).filtration (u b).weightOne (Q b) (hQ b)
      (ν b l) (ν b m)
  -- The real part is the alternating pairing with the second period multiplied by i.
  suffices hlocal :
      (∀ l m, IsLocallyConstant (fun b ↦ markedChernPairing A q L hP mark b l m)) ∧
      (∀ b₀ : B, ∃ (U : TopologicalSpace.Opens B), b₀ ∈ U ∧
        ∃ (n : ℕ) (p : Fin n → abelianPeriodLattice X) (a : Fin n → U → ℝ),
          (∀ j, Continuous (a j)) ∧
            ∀ b : U, Complex.I • period b v = ∑ j, (a j b : ℂ) • period b (p j)) by
    change Continuous (fun b ↦ H b w (period b v))
    have himag (m : abelianPeriodLattice X) : Continuous fun b ↦ (H b w (period b m)).im := by
      simp only [him]
      exact ((hlocal.1 w m).comp (fun r : ℚ ↦ (r : ℝ))).continuous
    rw [continuous_iff_continuousAt]
    intro b₀
    obtain ⟨U, hb₀, n, p, a, ha, hp⟩ := hlocal.2 b₀
    have hre (b : U) : (H b w (period b v)).re =
        ∑ j, a j b * (H b w (period b (p j))).im := by
      have heq := congrArg (H b w) (hp b)
      simp only [map_sum, map_smul, smul_eq_mul] at heq
      have h := congrArg Complex.imLm heq
      rw [map_sum] at h
      simpa only [Complex.imLm_coe, Complex.I_mul_im, Complex.im_ofReal_mul] using h
    have hreCont : Continuous fun b : U ↦ (H b w (period b v)).re := by
      simp only [hre]
      exact continuous_finsetSum _ fun j _ ↦ (ha j).mul ((himag (p j)).comp continuous_subtype_val)
    have hrestrict : Continuous fun b : U ↦ H b w (period b v) := by
      have h : Continuous (fun b : U ↦ ((H b w (period b v)).re : ℂ) +
          ((H b w (period b v)).im : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp hreCont).add
          ((Complex.continuous_ofReal.comp ((himag v).comp continuous_subtype_val)).mul
            continuous_const)
      simpa only [Complex.re_add_im] using h
    have hOn : ContinuousOn (fun b ↦ H b w (period b v)) (U : Set B) :=
      continuousOn_iff_continuous_domRestrict.mpr hrestrict
    exact hOn.continuousAt (U.isOpen.mem_nhds hb₀)
  let pulledChern (b : B) : HQ X 2 :=
    sheafPullbackLinear (TopCat.ofHom ⟨mark.fibre b, (mark.fibre b).continuous⟩) 2
      (fibreChernClass A L (q b) (hP b))
  let markedPeriod (b : B) (l : abelianPeriodLattice X) := (mark.lattice b l).val
  suffices hrelative : IsLocallyConstant pulledChern ∧
      (∀ b₀ : B, ∃ (U : TopologicalSpace.Opens B), b₀ ∈ U ∧
        ∃ (n : ℕ) (p : Fin n → abelianPeriodLattice X) (a : Fin n → U → ℝ),
          (∀ j, Continuous (a j)) ∧
            ∀ b : U, Complex.I • markedPeriod b v = ∑ j, (a j b : ℂ) • markedPeriod b (p j)) by
    refine ⟨?_, ?_⟩
    · intro l m
      have hpair (b : B) : bh4_periodPair X l m (pulledChern b) =
          markedChernPairing A q L hP mark b l m :=
        bh4_periodPair_sheafPullback_of_preservesPeriods
          (TopCat.ofHom ⟨mark.fibre b, (mark.fibre b).continuous⟩)
          l m (mark.lattice b l) (mark.lattice b m)
          (fun x ↦ mark.preservesPeriods b x l) (fun x ↦ mark.preservesPeriods b x m)
          (fibreChernClass A L (q b) (hP b))
      have hfun : (fun b ↦ bh4_periodPair X l m (pulledChern b)) =
          (fun b ↦ markedChernPairing A q L hP mark b l m) := funext hpair
      rw [← hfun]
      exact hrelative.1.comp (fun c : HQ X 2 ↦ bh4_periodPair X l m c)
    · intro b₀
      obtain ⟨U, hb₀, n, p, a, ha, hp⟩ := hrelative.2 b₀
      refine ⟨U, hb₀, n, p, a, ha, ?_⟩
      intro b
      let F := (b1_complexFiber A (q (b : B))).total
      obtain ⟨c, _, hc⟩ := FLTComplexAdaptersPointed.exists_pointedCoverEquiv_of_latticeLoops
        F (u b) (e b) (he b)
      have hperiod (j : abelianPeriodLattice X) : c (period b j) = markedPeriod b j := by
        simpa only [period, markedPeriod, e, AddEquiv.trans_apply, AddEquiv.symm_apply_apply] using
          hc (mark.lattice (b : B) j)
      apply c.injective
      simpa only [map_smul, map_sum, hperiod] using hp b
  exact ⟨isLocallyConstant_markedFibreChernClass M A q L hP X mark,
    fun b₀ ↦ exists_markedImaginaryPeriodCoefficients M A q hP X mark v b₀⟩

theorem normalizedInversion_halfPeriodScalar_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) (u : MarkedUniformization X)
    (e : abelianPeriodLattice X ≃+ (Fin u.rank → ℤ))
    (hloop : ∀ v (t : ℝ), u.cover ((t : ℂ) • b5_lattice _ u.filtration (e v)) =
      abelianLatticeLoop X v (t : UnitAddCircle))
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ)
    (hQ : b2_IsRiemannForm _ u.filtration Q) (hχ : ∀ l, ‖χ l‖ = 1)
    (coords : HasCharacterFactorCoordinates X L.module u Q χ 1)
    (φ : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module)
    (hzero : η[X].left ≫ ι[X].left = η[X].left)
    (hnormal : fixedLineAction L ι[X].left η[X].left hzero φ = Iso.refl _)
    (l : Fin u.rank → ℤ) (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left)
    (hhalf : p = u.cover ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l))
    (c : ℂ) (hscalar : fixedLineActionHasScalar L ι[X].left p.left hp φ c) :
    χ l * (b5_chi _ Q l : ℂ) = c := by
  letI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  obtain ⟨a, hcover, _⟩ := FLTComplexAdaptersPointed.exists_pointedCoverEquiv_of_latticeLoops
    X u e hloop
  have hcov0 : u.cover 0 = (1 : ComplexPoint X) := by
    rw [hcover, map_zero, complexExponential_zero] <;> rfl
  have hinv (v : b5_V _ u.filtration) : Point.map ι[X] (u.cover v) = u.cover (-v) := by
    change u.cover v ≫ (𝟙 X)⁻¹ = u.cover (-v)
    rw [GrpObj.comp_inv, Category.comp_id, hcover v, hcover (-v), map_neg]
    rw [← neg_one_smul ℝ (a v), complexExponential_smul, map_neg] <;> rfl
  exact SymmetricFlatLine.SymmetricFlatLineInversionProofs.normalizedInversion_scalar_of_cocycle
    u L φ hinv hcov0 hzero hnormal Q hQ.alt hQ.isotropic χ hχ coords l p hp hhalf c hscalar

private theorem fixedAction_eq_pc {Y Z : Scheme} (L : Line Y) (i : Y ⟶ Y)
    (p : Z ⟶ Y) (hp : p ≫ i = p) (φ : (Scheme.Modules.pullback i).obj L.module ≅ L.module) :
    fixedLineAction L i p hp φ = (pc p i p hp L.module).symm ≪≫ (Scheme.Modules.pullback p).mapIso φ :=
  rfl

private def pullbackSymmetry {Y Z : Scheme} (L : Line Y) (k : Z ⟶ Y)
    (i : Y ⟶ Y) (j : Z ⟶ Z) (hk : j ≫ k = k ≫ i)
    (φ : (Scheme.Modules.pullback i).obj L.module ≅ L.module) :
    (Scheme.Modules.pullback j).obj (L.pullback k).module ≅ (L.pullback k).module :=
  pc j k (k ≫ i) hk L.module ≪≫ (pc k i (k ≫ i) rfl L.module).symm ≪≫ (Scheme.Modules.pullback k).mapIso φ

private theorem fixedAction_pullbackSymmetry {W Z Y : Scheme} (L : Line Y)
    (k : Z ⟶ Y) (i : Y ⟶ Y) (j : Z ⟶ Z) (hk : j ≫ k = k ≫ i)
    (φ : (Scheme.Modules.pullback i).obj L.module ≅ L.module)
    (p : W ⟶ Z) (hp : p ≫ j = p) (r : W ⟶ Y) (hr : p ≫ k = r) (hi : r ≫ i = r) :
    fixedLineAction (L.pullback k) j p hp (pullbackSymmetry L k i j hk φ) ≪≫
        pc p k r hr L.module =
      pc p k r hr L.module ≪≫ fixedLineAction L i r hi φ := by
  let e := pc p k r hr L.module
  let e' := pc p k r hr ((Scheme.Modules.pullback i).obj L.module)
  let d := pc p j p hp ((Scheme.Modules.pullback k).obj L.module)
  let b := pc r i r hi L.module
  have ht : p ≫ (k ≫ i) = r := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ i) hr).trans hi)
  let t := pc p (k ≫ i) r ht L.module
  let u := (Scheme.Modules.pullback p).mapIso (pc j k (k ≫ i) hk L.module)
  let v := (Scheme.Modules.pullback p).mapIso (pc k i (k ≫ i) rfl L.module)
  have hu : u ≪≫ t = d ≪≫ e := Iso.ext (pc_assoc p j k p (k ≫ i) r hp hk ht hr L.module)
  have hv : v ≪≫ t = e' ≪≫ b := Iso.ext (pc_assoc p k i r (k ≫ i) r hr rfl ht hi L.module)
  have hn : (Scheme.Modules.pullback p).mapIso ((Scheme.Modules.pullback k).mapIso φ) ≪≫ e = e' ≪≫ (Scheme.Modules.pullback r).mapIso φ :=
    Iso.ext (pc_naturality p k r hr φ.hom)
  have hvt : v.symm ≪≫ e' = t ≪≫ b.symm := by
    have h := congrArg (fun s => v.symm ≪≫ s ≪≫ b.symm) hv.symm
    simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id, Iso.trans_refl] using h
  have hut : d.symm ≪≫ u ≪≫ t = e := by
    exact (congrArg (fun s => d.symm ≪≫ s) hu).trans (Iso.symm_self_id_assoc _ _)
  let P := Scheme.Modules.pullback p
  let α := pc j k (k ≫ i) hk L.module
  let β := pc k i (k ≫ i) rfl L.module
  let lifted := (Scheme.Modules.pullback k).mapIso φ
  have hm : P.mapIso (α ≪≫ β.symm ≪≫ lifted) = u ≪≫ v.symm ≪≫ P.mapIso lifted :=
    (P.mapIso_trans α (β.symm ≪≫ lifted)).trans
      (congrArg (fun s => u ≪≫ s) (P.mapIso_trans β.symm lifted))
  rw [fixedAction_eq_pc, fixedAction_eq_pc]
  change (d.symm ≪≫ P.mapIso (α ≪≫ β.symm ≪≫ lifted)) ≪≫ e =
    e ≪≫ b.symm ≪≫ (Scheme.Modules.pullback r).mapIso φ
  calc
    _ = d.symm ≪≫ u ≪≫ v.symm ≪≫ P.mapIso lifted ≪≫ e := by
      exact (congrArg (fun s => (d.symm ≪≫ s) ≪≫ e) hm).trans (by simp only [Iso.trans_assoc])
    _ = d.symm ≪≫ u ≪≫ v.symm ≪≫ e' ≪≫ (Scheme.Modules.pullback r).mapIso φ :=
      congrArg (fun s => d.symm ≪≫ u ≪≫ v.symm ≪≫ s) hn
    _ = (d.symm ≪≫ u ≪≫ t) ≪≫ b.symm ≪≫ (Scheme.Modules.pullback r).mapIso φ := by
      have h := congrArg (fun s => d.symm ≪≫ u ≪≫ s ≪≫ (Scheme.Modules.pullback r).mapIso φ) hvt
      simpa only [Iso.trans_assoc] using h
    _ = _ := congrArg (fun s => s ≪≫ b.symm ≪≫ (Scheme.Modules.pullback r).mapIso φ) hut

private theorem fixedAction_precomp {W Z Y : Scheme} (L : Line Y)
    (i : Y ⟶ Y) (k : Z ⟶ Y) (hk : k ≫ i = k) (φ : (Scheme.Modules.pullback i).obj L.module ≅ L.module)
    (p : W ⟶ Z) (r : W ⟶ Y) (hr : p ≫ k = r) (hi : r ≫ i = r) :
    (Scheme.Modules.pullback p).mapIso (fixedLineAction L i k hk φ) ≪≫ pc p k r hr L.module =
      pc p k r hr L.module ≪≫ fixedLineAction L i r hi φ := by
  let e := pc p k r hr L.module
  let e' := pc p k r hr ((Scheme.Modules.pullback i).obj L.module)
  let b := pc r i r hi L.module
  let v := (Scheme.Modules.pullback p).mapIso (pc k i k hk L.module)
  have hv : v ≪≫ e = e' ≪≫ b := Iso.ext (pc_assoc p k i r k r hr hk hr hi L.module)
  have hn : (Scheme.Modules.pullback p).mapIso ((Scheme.Modules.pullback k).mapIso φ) ≪≫ e = e' ≪≫ (Scheme.Modules.pullback r).mapIso φ :=
    Iso.ext (pc_naturality p k r hr φ.hom)
  have hve : v.symm ≪≫ e' = e ≪≫ b.symm := by
    have h := congrArg (fun s => v.symm ≪≫ s ≪≫ b.symm) hv.symm
    simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id, Iso.trans_refl] using h
  let P := Scheme.Modules.pullback p
  let α := pc k i k hk L.module
  let lifted := (Scheme.Modules.pullback k).mapIso φ
  rw [fixedAction_eq_pc, fixedAction_eq_pc]
  change P.mapIso (α.symm ≪≫ lifted) ≪≫ e =
    e ≪≫ b.symm ≪≫ (Scheme.Modules.pullback r).mapIso φ
  calc
    _ = v.symm ≪≫ P.mapIso lifted ≪≫ e :=
      (congrArg (fun s => s ≪≫ e) (P.mapIso_trans α.symm lifted)).trans (Iso.trans_assoc _ _ _)
    _ = v.symm ≪≫ e' ≪≫ (Scheme.Modules.pullback r).mapIso φ :=
      congrArg (fun s => v.symm ≪≫ s) hn
    _ = _ := by
      have h := congrArg (fun s => s ≪≫ (Scheme.Modules.pullback r).mapIso φ) hve
      simpa only [Iso.trans_assoc] using h

private theorem complexSpecFrame (L : Line (Spec ↧ℂ)) :
    Nonempty (L.module ≅ unit (Spec ↧ℂ)) := by
  let S := Spec (CommRingCat.of ℂ)
  let x : S := IsLocalRing.closedPoint ℂ
  obtain ⟨U, hx, ⟨F⟩⟩ := L.trivial x
  haveI : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have hU : U = ⊤ := top_unique fun y _ ↦ (Subsingleton.elim x y) ▸ hx
  subst U
  let j := Scheme.topIso S
  let E := ((restrictFunctorIsoPullback j.hom).app L.module).symm ≪≫ F
  exact ⟨((pullbackId S).app L.module).symm ≪≫
    (pc j.inv j.hom _ j.inv_hom_id L.module).symm ≪≫
    (Scheme.Modules.pullback j.inv).mapIso E ≪≫ pullbackUnit j.inv⟩

private theorem pullbackFrameScalar_top {Y Z : Scheme} (f : Z ⟶ Y) (a : unit Y ≅ unit Y) :
    let b := (pullbackUnit f).symm ≪≫ (Scheme.Modules.pullback f).mapIso a ≪≫ pullbackUnit f
    (frameScalar b ⊤ : Γ(Z, ⊤)) = f.appTop (frameScalar a ⊤ : Γ(Y, ⊤)) := by
  intro b
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  have hb : pushforwardUnit f ≫ (Scheme.Modules.pushforward f).map b.hom =
      a.hom ≫ pushforwardUnit f := calc
    _ = A.homEquiv _ _ ((pullbackUnit f).hom ≫ b.hom) := by
      rw [Adjunction.homEquiv_naturality_right, pullbackUnit_adjunct]
    _ = A.homEquiv _ _ ((Scheme.Modules.pullback f).map a.hom ≫ (pullbackUnit f).hom) := by
      simp only [b, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.hom_inv_id_assoc]
    _ = _ := by rw [Adjunction.homEquiv_naturality_left, pullbackUnit_adjunct]
  have he := congrArg (fun k => k.app ⊤ (1 : Γ(Y, ⊤))) hb
  change unitEndLinear b.hom ⊤ (f.appTop (1 : Γ(Y, ⊤))) =
    f.appTop (frameScalar a ⊤ : Γ(Y, ⊤)) at he
  change unitEndLinear b.hom ⊤ (1 : Γ(Z, ⊤)) = _
  simpa only [map_one] using he

theorem normalizedInversion_fibreScalar_of_fixedLift_aux
    (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M)
    (L : Line A.total.left) :
    letI : GrpObj A.total := A.group
    let F := (b1_complexFiber A σ).total
    let T := equalizer ι[A.total] (𝟙 A.total)
    let j := equalizer.ι ι[A.total] (𝟙 A.total)
    let torsion := Over.mk (T.hom ≫ M.hom)
    let incl : torsion ⟶ Over.mk (A.total.hom ≫ M.hom) :=
      Over.homMk j.left (by
        change j.left ≫ (A.total.hom ≫ M.hom) = T.hom ≫ M.hom
        rw [← Category.assoc, Over.w j])
    ∀ (φ : (Scheme.Modules.pullback ι[A.total].left).obj L.module ≅ L.module)
      (hzero : η[A.total].left ≫ ι[A.total].left = η[A.total].left)
      (hfixed : j.left ≫ ι[A.total].left = j.left) (a : unit T.left ≅ unit T.left),
      fixedLineAction L ι[A.total].left η[A.total].left hzero φ = Iso.refl _ →
      fixedLineAction L ι[A.total].left j.left hfixed φ =
        scalarActionIso (L.pullback j.left).module a →
      ∀ (x : ComplexPoint torsion) (p : ComplexPoint F),
        Point.map incl x = relTorus_fibreIncl M A σ p →
        ∃ (ψ : (Scheme.Modules.pullback ι[F].left).obj (fibreLine A L σ).module ≅
            (fibreLine A L σ).module)
          (hzeroF : η[F].left ≫ ι[F].left = η[F].left)
          (hp : p.left ≫ ι[F].left = p.left),
          fixedLineAction (fibreLine A L σ) ι[F].left η[F].left hzeroF ψ = Iso.refl _ ∧
          fixedLineActionHasScalar (fibreLine A L σ) ι[F].left p.left hp ψ
            (Point.evaluate ⊤ (frameScalar a ⊤ : Γ(T.left, ⊤)) x) := by
  letI : GrpObj A.total := A.group
  intro F T j torsion incl φ hzero hfixed a hnorm haction x p hpoint
  let k : F.left ⟶ A.total.left := pullback.fst A.total.hom σ.left
  have hk : ι[F].left ≫ k = k ≫ ι[A.total].left := b1_baseChange_inv_fst A σ.left
  let ψ := pullbackSymmetry L k ι[A.total].left ι[F].left hk φ
  have hzeroF : η[F].left ≫ ι[F].left = η[F].left :=
    congrArg Over.Hom.left (GrpObj.one_inv (G := F))
  have hpk : p.left ≫ k = x.left ≫ j.left := (congrArg Over.Hom.left hpoint).symm
  have hp : p.left ≫ ι[F].left = p.left := by
    apply pullback.hom_ext
    · change (p.left ≫ ι[F].left) ≫ k = p.left ≫ k
      rw [Category.assoc, hk, ← Category.assoc, hpk, Category.assoc, hfixed]
    · change (p.left ≫ ι[F].left) ≫ F.hom = p.left ≫ F.hom
      rw [Category.assoc, Over.w ι[F]]
  refine ⟨ψ, hzeroF, hp, ?_, ?_⟩
  · let r : Spec ↧ℂ ⟶ A.total.left := σ.left ≫ η[A.total].left
    have hr : η[F].left ≫ k = r := b1_baseChange_one_fst A σ.left
    have hi : r ≫ ι[A.total].left = r := Category.assoc _ _ _ |>.trans (congrArg (σ.left ≫ ·) hzero)
    let e := pc η[F].left k r hr L.module
    let e' := pc σ.left η[A.total].left r rfl L.module
    let actionF := fixedLineAction (fibreLine A L σ) ι[F].left η[F].left hzeroF ψ
    let actionR := fixedLineAction L ι[A.total].left r hi φ
    let P := Scheme.Modules.pullback σ.left
    have hf : actionF ≪≫ e = e ≪≫ actionR :=
      fixedAction_pullbackSymmetry L k ι[A.total].left ι[F].left hk φ η[F].left hzeroF r hr hi
    have hbase : P.mapIso (fixedLineAction L ι[A.total].left η[A.total].left hzero φ) ≪≫ e' =
        e' ≪≫ actionR :=
      fixedAction_precomp L ι[A.total].left η[A.total].left hzero φ σ.left r rfl hi
    have hbase' : e' ≪≫ actionR = e' :=
      hbase.symm.trans ((congrArg (fun s => P.mapIso s ≪≫ e') hnorm).trans
        ((congrArg (fun s => s ≪≫ e') (P.mapIso_refl _)).trans (Iso.refl_trans e')))
    have hn : actionR = Iso.refl _ :=
      (Iso.symm_self_id_assoc e' actionR).symm.trans
        ((congrArg (fun s => e'.symm ≪≫ s) hbase').trans (Iso.symm_self_id e'))
    have hf' : actionF ≪≫ e = e :=
      hf.trans ((congrArg (fun s => e ≪≫ s) hn).trans (Iso.trans_refl e))
    change actionF = Iso.refl _
    have hcancel : actionF ≪≫ e ≪≫ e.symm = actionF :=
      (congrArg (fun s => actionF ≪≫ s) (Iso.self_symm_id e)).trans (Iso.trans_refl actionF)
    have hpair : (actionF ≪≫ e) ≪≫ e.symm = e ≪≫ e.symm := congrArg (fun s => s ≪≫ e.symm) hf'
    exact hcancel.symm.trans ((Iso.trans_assoc actionF e e.symm).symm.trans
      (hpair.trans (Iso.self_symm_id e)))
  · let r := x.left ≫ j.left
    have hi : r ≫ ι[A.total].left = r := (Category.assoc _ _ _).trans (congrArg (x.left ≫ ·) hfixed)
    let e := pc p.left k r hpk L.module
    let e' := pc x.left j.left r rfl L.module
    let b := (pullbackUnit x.left).symm ≪≫ (Scheme.Modules.pullback x.left).mapIso a ≪≫ pullbackUnit x.left
    obtain ⟨frame⟩ := complexSpecFrame ((L.pullback j.left).pullback x.left)
    have hscalar : (Scheme.Modules.pullback x.left).mapIso (scalarActionIso (L.pullback j.left).module a) =
        scalarActionIso ((L.pullback j.left).pullback x.left).module b :=
      Iso.ext (scalarActionIso_pullback x.left (L.pullback j.left) a)
    let actionF := fixedLineAction (fibreLine A L σ) ι[F].left p.left hp ψ
    let actionR := fixedLineAction L ι[A.total].left r hi φ
    let s := scalarActionIso ((L.pullback j.left).pullback x.left).module b
    have hf : actionF ≪≫ e = e ≪≫ actionR :=
      fixedAction_pullbackSymmetry L k ι[A.total].left ι[F].left hk φ p.left hp r hpk hi
    have ht : s ≪≫ e' = e' ≪≫ actionR :=
      (congrArg (fun g => g ≪≫ e') (hscalar.symm.trans
        (congrArg (Scheme.Modules.pullback x.left).mapIso haction.symm))).trans
          (fixedAction_precomp L ι[A.total].left j.left hfixed φ x.left r rfl hi)
    have hline : s ≪≫ frame = frame ≪≫ b := by
      have h := scalarActionIso_naturality b frame.hom
      exact Iso.ext (h.trans (congrArg (fun s => frame.hom ≫ s.hom) (scalarActionIso_unit b)))
    have htr : actionR ≪≫ e'.symm ≪≫ frame = e'.symm ≪≫ s ≪≫ frame := calc
      _ = e'.symm ≪≫ e' ≪≫ actionR ≪≫ e'.symm ≪≫ frame := (Iso.symm_self_id_assoc e' _).symm
      _ = e'.symm ≪≫ (e' ≪≫ actionR) ≪≫ e'.symm ≪≫ frame :=
        congrArg (fun g => e'.symm ≪≫ g) (Iso.trans_assoc e' actionR _).symm
      _ = e'.symm ≪≫ (s ≪≫ e') ≪≫ e'.symm ≪≫ frame :=
        congrArg (fun g => e'.symm ≪≫ g ≪≫ e'.symm ≪≫ frame) ht.symm
      _ = e'.symm ≪≫ s ≪≫ e' ≪≫ e'.symm ≪≫ frame :=
        congrArg (fun g => e'.symm ≪≫ g) (Iso.trans_assoc s e' _)
      _ = _ := congrArg (fun g => e'.symm ≪≫ s ≪≫ g) (Iso.self_symm_id_assoc e' frame)
    let E := e ≪≫ e'.symm ≪≫ frame
    have hpair : actionF ≪≫ E = e ≪≫ actionR ≪≫ e'.symm ≪≫ frame :=
      (Iso.trans_assoc actionF e (e'.symm ≪≫ frame)).symm.trans
        ((congrArg (fun g => g ≪≫ e'.symm ≪≫ frame) hf).trans (Iso.trans_assoc e actionR _))
    have hright : e ≪≫ e'.symm ≪≫ frame ≪≫ b = E ≪≫ b :=
      (congrArg (fun g => e ≪≫ g) (Iso.trans_assoc e'.symm frame b).symm).trans
        (Iso.trans_assoc e (e'.symm ≪≫ frame) b).symm
    have hE : actionF ≪≫ E = E ≪≫ b := hpair.trans ((congrArg (fun g => e ≪≫ g) htr).trans
      ((congrArg (fun g => e ≪≫ e'.symm ≪≫ g) hline).trans hright))
    refine ⟨E, ?_⟩
    have hframe : E.symm ≪≫ actionF ≪≫ E = b :=
      (congrArg (fun g => E.symm ≪≫ g) hE).trans (Iso.symm_self_id_assoc E b)
    let ev : Γ(Spec ↧ℂ, ⊤) → ℂ := (Scheme.ΓSpecIso ↧ℂ).hom
    exact (congrArg (fun g => ev (frameScalar g ⊤ : Γ(Spec ↧ℂ, ⊤))) hframe).trans
      ((congrArg ev (pullbackFrameScalar_top x.left a)).trans
        (ComplexPoint.evaluate_top_eq_appTop _ x).symm)

#print axioms continuous_markedHermitianPairing_aux
#print axioms normalizedInversion_halfPeriodScalar_aux
#print axioms normalizedInversion_fibreScalar_of_fixedLift_aux

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
