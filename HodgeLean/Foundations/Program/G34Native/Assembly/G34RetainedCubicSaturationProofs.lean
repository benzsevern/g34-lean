module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicDefs
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianRankLocusDefs
public import HodgeLean.Foundations.Library.Hilbert.SaturationCharts
import HodgeLean.Foundations.Library.Hilbert.ComplexProjPresentation
import all HodgeLean.Foundations.Library.Hilbert.ComplexProjDegreeBoundProofs
import all HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelEvaluationProofs
import all HodgeLean.Foundations.Library.Hilbert.QuotientHilbertCechProofs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HodgeLean.Papers
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Forms[" n "," d "]" => homogeneousSubmodule (Fin (n + 1)) ℂ d

namespace G34RetainedCubicEvaluatedIdealProofs

private theorem saturation_of_chart_generation {N d : ℕ} {I : SaturatedIdeal N}
    {J : (degreeProjectiveSpace N).left.IdealSheafData}
    (hI : ComplexProjPresents I J) (hgen : ComplexProjDegreeEquationsSpan I J d) :
    irrelevantSaturation N (Ideal.span ((equationSpace N I.ideal d).map
      (homogeneousSubmodule (Fin (N + 1)) ℂ d).subtype : Set (MvPolynomial (Fin (N + 1)) ℂ))) = I.ideal := by
  classical
  let G := Ideal.span ((equationSpace N I.ideal d).map
    (homogeneousSubmodule (Fin (N + 1)) ℂ d).subtype : Set (MvPolynomial (Fin (N + 1)) ℂ))
  have hle : G ≤ I.ideal := Ideal.span_le.mpr (by
    rintro _ ⟨a, ha, rfl⟩
    exact ha)
  refine le_antisymm (fun f hf => saturated_mem_of_coordinate_powers N I.ideal I.saturated f
    (fun i => let ⟨r, hr⟩ := hf i; ⟨r, hle hr⟩)) ?_
  intro f hf
  let S := homogeneousSubmodule (Fin (N + 1)) ℂ
  rw [← DirectSum.sum_support_decompose S f]
  apply Ideal.sum_mem
  intro e _
  let a := DirectSum.decompose S f e
  have ha : a.val ∈ I.ideal := I.homogeneous e hf
  intro i
  apply QuotientHilbertCechProofs.chartSpan_coordinatePower G a i
  have hratio := Ideal.subset_span
    (s := {z | ∃ (l : ℕ) (b : S l), b.val ∈ I.ideal ∧
      ProjSpace.homogeneousRatioSection ℂ N l b i = z})
    ⟨e, a, ha, rfl⟩
  rw [← hI i, hgen i] at hratio
  refine Ideal.span_mono (fun z hz => ?_) hratio
  obtain ⟨c, hc, hcz⟩ := hz
  exact ⟨d, c, Ideal.subset_span ⟨c, hc, rfl⟩, hcz⟩

theorem retainedCubic_saturationRank_aux
    {b : wtr_Domain 4} {d k : ℕ} (w : (graphCubeFrameAt b).domain)
    (K : Submodule ℂ Forms[(graphCubeFrameAt b).n,d])
    (hK : K = (retainedCubicRestriction w d).ker)
    (hs : Function.Surjective (retainedCubicRestriction w d))
    (hsNext : Function.Surjective (retainedCubicRestriction w (d + 1)))
    (hk : complexProjQuotientRank (retainedCubicImmersion w).ker d = k)
    (hkNext : complexProjQuotientRank (retainedCubicImmersion w).ker (d + 1) = 3 ^ 8 * (d + 1) ^ 8)
    (hgen : Epi ((pullbackPushforwardAdjunction (degreeProjectiveSpace (graphCubeFrameAt b).n).hom).counit.app
      (kernel ((pullbackPushforwardAdjunction (retainedCubicImmersion w).ker.subschemeι).unit.app
        (projectiveDegreeTwist (graphCubeFrameAt b).n d))))) :
    let N := (graphCubeFrameAt b).n
    ∃ I : SaturatedIdeal N, ComplexProjPresents I (retainedCubicImmersion w).ker ∧
      K = equationSpace N I.ideal d ∧ Module.finrank ℂ (_ ⧸ K) = k ∧
      3 ^ 8 * (d + 1) ^ 8 ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts N d K) ∧
      irrelevantSaturation N (Ideal.span (K.map (homogeneousSubmodule (Fin (N + 1)) ℂ d).subtype :
        Set (MvPolynomial (Fin (N + 1)) ℂ))) = I.ideal := by
  let N := (graphCubeFrameAt b).n
  let J := (retainedCubicImmersion w).ker
  obtain ⟨I, hI⟩ := complexProj_exists_saturatedIdeal J
  have hEq : K = equationSpace N I.ideal d := by
    rw [hK]
    ext a
    exact (LinearMap.mem_ker (f := retainedCubicRestriction w d)).trans
      (ComplexProjKernelEvaluationProofs.polynomial_global_kernel hI a)
  have hrank (e : ℕ) (he : Function.Surjective (retainedCubicRestriction w e)) :
      complexProjQuotientRank J e = quotientHilbertFunction N I.ideal e := by
    refine ComplexProjDegreeBoundProofs.rank_eq_hilbertFunction_of_surjective hI ?_
    dsimp only
    intro z
    obtain ⟨a, ha⟩ := he z
    exact ⟨projectiveTwistSectionEquiv ℂ N e a, ha⟩
  have hnext : nextDegreeProducts N d K ≤ equationSpace N I.ideal (d + 1) := by
    rw [hEq]
    refine iSup_le fun j => Submodule.map_le_iff_le_comap.mpr ?_
    intro a ha
    exact I.ideal.mul_mem_right (X j) ha
  let : Module.Finite ℂ Forms[N,d + 1] :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin (N + 1)) (R := ℂ) (d + 1))
  refine ⟨I, hI, hEq, ?_, ?_, ?_⟩
  · rw [hEq]
    exact (hrank d hs).symm.trans hk
  · rw [← hkNext, hrank (d + 1) hsNext]
    exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hnext)
  · rw [hEq]
    exact saturation_of_chart_generation hI
      ((complexProj_kernel_counit_epi_iff_degreeEquationsSpan hI d).mp hgen)

#print axioms retainedCubic_saturationRank_aux

end G34RetainedCubicEvaluatedIdealProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
