module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.Coefficients
public import HodgeLean.Foundations.Library.IntegralHomology.Defs
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FunctionalRawCohomology
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralCocycleNaturality
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.TopOpenCohomologyEquivalence
import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexTopology.Basis
import HodgeLean.Foundations.Library.IntegralHomology.StageTwo.HomologyZero
import HodgeLean.Foundations.Program.SchoenTowerProjectiveParacompact

/-! # Degree-two coefficient injectivity from projective first integral homology -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory
open HodgeLean.Foundations.IntegralHomology HodgeLean.Foundations.IntegralHomology.StageTwo
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4CoefficientProofs

private theorem cocycleClass_zero_iff_boundary (K : CochainComplex (ModuleCat.{0} ℤ) ℕ)
    (n : ℕ) (φ : K.X n) (hφ : (K.sc n).g φ = 0) :
    cocycleClass K n φ hφ = 0 ↔ ∃ ψ : (K.sc n).X₁, (K.sc n).f ψ = φ := by
  let S := K.sc n
  let z : LinearMap.ker S.g.hom := ⟨φ, hφ⟩
  have hc : S.homologyι (cocycleClass K n φ hφ) = S.pOpcycles φ := by
    have hz : S.iCycles (S.moduleCatCyclesIso.inv z) = φ :=
      ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles z
    have hc := ConcreteCategory.congr_hom S.homology_π_ι (S.moduleCatCyclesIso.inv z)
    change S.homologyι (S.homologyπ (S.moduleCatCyclesIso.inv z)) = S.pOpcycles φ
    simpa only [ConcreteCategory.comp_apply, hz] using hc
  have hi := (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  rw [← hi.eq_iff, map_zero, hc, S.moduleCat_pOpcycles_eq_zero_iff]
  rfl

private theorem extend_functional_from_boundaries {R : Type} [CommRing R]
    (S : ShortComplex (ModuleCat.{0} R)) [Module.Projective R S.homology]
    [Module.Projective R (LinearMap.range S.g.hom)]
    (φ : S.X₁ →ₗ[R] R) (hφ : LinearMap.ker S.f.hom ≤ LinearMap.ker φ) :
    ∃ ψ : S.X₂ →ₗ[R] R, ψ.comp S.f.hom = φ := by
  let d := S.moduleCatToCycles
  have hker : LinearMap.ker d ≤ LinearMap.ker φ := by
    intro x hx
    apply hφ
    change d x = 0 at hx
    exact congrArg (fun y : LinearMap.ker S.g.hom ↦ y.val) hx
  let onBoundaries : LinearMap.range d →ₗ[R] R :=
    ((LinearMap.ker d).liftQ φ hker).comp d.quotKerEquivRange.symm.toLinearMap
  letI : Module.Projective R (LinearMap.ker S.g.hom ⧸ LinearMap.range d) :=
    Module.Projective.of_equiv S.moduleCatHomologyIso.toLinearEquiv
  obtain ⟨r, hr⟩ := submodule_retraction (LinearMap.range d)
  obtain ⟨p, hp⟩ := kernel_retraction S.g.hom
  refine ⟨onBoundaries.comp (r.comp p), LinearMap.ext fun x ↦ ?_⟩
  change onBoundaries (r (p (S.f x))) = φ x
  rw [show p (S.f x) = d x from hp (d x), show r (d x) = d.rangeRestrict x from
    hr (d.rangeRestrict x)]
  change (LinearMap.ker d).liftQ φ hker (d.quotKerEquivRange.symm (d.rangeRestrict x)) = φ x
  have he : d.quotKerEquivRange.symm (d.rangeRestrict x) = (LinearMap.ker d).mkQ x :=
    d.quotKerEquivRange_symm_apply_image x (d.mem_range_self x)
  exact (congrArg ((LinearMap.ker d).liftQ φ hker) he).trans (by rfl)

private theorem functional_coefficients_injective (C : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    [h₁ : Module.Projective ℤ (C.homology 1)]
    [h₀ : @Module.Projective ℤ _ _ _ (LinearMap.range (C.d 1 0).hom).module] :
    Function.Injective (HomologicalComplex.homologyMap
      (functionalCoefficientMap C (ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap)) 2) := by
  let KZ := functionalCochains C (ModuleCat.of ℤ ℤ)
  let KQ := functionalCochains C (ModuleCat.of ℤ ℚ)
  let f : KZ ⟶ KQ := functionalCoefficientMap C (ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap)
  apply (injective_iff_map_eq_zero (HomologicalComplex.homologyMap f 2).hom).2
  intro a ha
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass KZ 2 a
  have hfφ : (KQ.sc 2).g (f.f 2 φ) = 0 := by
    let j := (ComplexShape.up ℕ).next 2
    change KQ.d 2 j (f.f 2 φ) = 0
    have hc := ConcreteCategory.congr_hom (f.comm 2 j) φ
    simp only [ConcreteCategory.comp_apply] at hc
    rw [hc, show KZ.d 2 j φ = 0 from hφ, map_zero]
  change HomologicalComplex.homologyMap f 2 (cocycleClass KZ 2 φ hφ) = 0 at ha
  rw [cocycleClass_map f 2 φ hφ hfφ] at ha
  have hprev : (ComplexShape.up ℕ).prev 2 = 1 := CochainComplex.prev_nat_succ 1
  have hboundary := (cocycleClass_zero_iff_boundary KQ 2 (f.f 2 φ) hfφ).mp ha
  change ∃ ψ : KQ.X ((ComplexShape.up ℕ).prev 2), KQ.d _ 2 ψ = f.f 2 φ at hboundary
  rw [hprev] at hboundary
  obtain ⟨ψ, hψ⟩ := hboundary
  let φZ : C.X 2 →ₗ[ℤ] ℤ := φ
  let ψQ : C.X 1 →ₗ[ℤ] ℚ := ψ
  have hcast (x : C.X 2) : (φZ x : ℚ) = ψQ (C.d 2 1 x) :=
    congrArg (fun g : C.X 2 →ₗ[ℤ] ℚ ↦ g x) hψ.symm
  have hker : LinearMap.ker (C.d 2 1).hom ≤ LinearMap.ker φZ := by
    intro x hx
    change C.d 2 1 x = 0 at hx
    exact Int.cast_injective (α := ℚ) ((hcast x).trans (by rw [hx, map_zero, Int.cast_zero]))
  let S := C.sc' 2 1 0
  let e := ShortComplex.homologyMapIso (C.isoSc' 2 1 0
    (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0))
  letI : Module.Projective ℤ (C.sc 1).homology := h₁
  have hS : Module.Projective ℤ S.homology := Module.Projective.of_equiv e.toLinearEquiv
  obtain ⟨χ, hχ⟩ := @extend_functional_from_boundaries ℤ _ S hS h₀ φZ hker
  apply (cocycleClass_zero_iff_boundary KZ 2 φ hφ).mpr
  change ∃ ψ : KZ.X ((ComplexShape.up ℕ).prev 2), KZ.d _ 2 ψ = φ
  rw [hprev]
  exact ⟨χ, hχ⟩

private theorem topOpen_degreeZeroBoundaries_projective (T : TopCat.{0}) :
    @Module.Projective ℤ _ _ _
      (LinearMap.range ((TopOpenSingularChainComplex ℤ T).d 1 0).hom).module := by
  let C := TopOpenSingularChainComplex ℤ T
  let e := topOpenSingularChainComplexIso ℤ T
  let e₀ : C.X 0 ≅ (SingularChainComplex ℤ T).X 0 :=
    (HomologicalComplex.eval (ModuleCat ℤ) (.down ℕ) 0).mapIso e
  letI : Module.Free ℤ ((SingularChainComplex ℤ T).X 0) :=
    Module.Free.of_equiv (chainGroupFinsuppIso ℤ T 0).toLinearEquiv.symm
  letI : Module.Free ℤ (C.X 0) := Module.Free.of_equiv e₀.toLinearEquiv.symm
  letI : Module.Free ℤ ((SingularChainComplex ℤ T).homology 0) := integralHomologyZero_free T
  letI : Module.Free ℤ (C.homology 0) :=
    Module.Free.of_equiv (HomologicalComplex.homologyMapIso e 0).toLinearEquiv.symm
  let D := LinearMap.range (C.d 1 0).hom
  letI : Module ℤ D := D.module
  letI : Module ℤ (C.X 0 ⧸ D) := Submodule.Quotient.module D
  let eQ := C.isoHomologyι₀ ≪≫ ShortComplex.opcyclesMapIso
    (C.isoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero) ≪≫
    (C.sc' 1 0 0).moduleCatOpcyclesIso
  letI : Module.Free ℤ (C.X 0 ⧸ D) := Module.Free.of_equiv eQ.toLinearEquiv
  obtain ⟨r, hr⟩ := submodule_retraction D
  exact Module.Projective.of_split D.subtype r (LinearMap.ext fun z ↦ hr z)

/-- Projective first integral homology gives injectivity on degree-two constant-sheaf cohomology. -/
theorem integralToRational_injective_of_projective_h1 (X : Over (Spec ↧ℂ))
    [Smooth X.hom] [IsProjective X.hom]
    [h₁ : Module.Projective ℤ (H1 (TopCat.of (ComplexPoint X)))] :
    Function.Injective (integralToRational X) := by
  let T := TopCat.of (ComplexPoint X)
  let hT := HodgeLean.Foundations.ComplexTopology.finiteType_basis X
  letI : ∀ U : TopologicalSpace.Opens T, ParacompactSpace U :=
    fun U ↦ s2v_projective_openParacompactSpace X U
  let e := topOpenSingularChainComplexIso ℤ T
  letI : Module.Projective ℤ ((SingularChainComplex ℤ T).homology 1) := h₁
  have hTop : Module.Projective ℤ ((TopOpenSingularChainComplex ℤ T).homology 1) :=
    Module.Projective.of_equiv (HomologicalComplex.homologyMapIso e 1).toLinearEquiv.symm
  let eZ := functionalRawCohomologyEquiv ℤ T 2
  let eQ := functionalRawCohomologyEquiv ℚ T 2
  let k := functionalCoefficientMap (TopOpenSingularChainComplex ℤ T)
    (ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap)
  have hcompare (w : (functionalCochains (TopOpenSingularChainComplex ℤ T)
      (ModuleCat.of ℤ ℤ)).homology 2) :
      topOpenRationalCohomologyMap T hT 2 (eQ (HomologicalComplex.homologyMap k 2 w)) =
        integralToRational X (topOpenIntegralCohomologyMap T hT 2 (eZ w)) :=
    (congrArg (topOpenRationalCohomologyMap T hT 2)
      (functionalRawCohomologyEquiv_coefficients (Int.castAddHom ℚ) T 2 w)).trans
      (topOpenCohomologyMap_coefficients T hT 2 (eZ w))
  have hi := (topOpenIntegralCohomologyMap_bijective T hT 2).2
  have hq := (topOpenRationalCohomologyMap_bijective T hT 2).1
  intro a b hab
  obtain ⟨a', rfl⟩ := hi a
  obtain ⟨b', rfl⟩ := hi b
  obtain ⟨u, rfl⟩ := eZ.surjective a'
  obtain ⟨v, rfl⟩ := eZ.surjective b'
  have hcoeff := (hcompare u).trans (hab.trans (hcompare v).symm)
  have huv := @functional_coefficients_injective (TopOpenSingularChainComplex ℤ T) hTop
    (topOpen_degreeZeroBoundaries_projective T) u v (eQ.injective (hq hcoeff))
  exact congrArg (fun w ↦ topOpenIntegralCohomologyMap T hT 2 (eZ w)) huv

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4CoefficientProofs

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4CoefficientProofs.integralToRational_injective_of_projective_h1
