module

public import HodgeLean.Foundations.Program.TorusAlgebraizationDefs
public import HodgeLean.Foundations.Library.Analytic.Analytification
import HodgeLean.Foundations.Program.RelativeTorusAbelian
import HodgeLean.Foundations.Program.PrymVariationFramesTransport
import HodgeLean.Adapters.UniformizationBiholomorphic
import HodgeLean.Foundations.AnalyticDivisorAlgebraic2

/-! # Marked exponential uniformization in weight-one coordinates -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.AutomorphyLineBundle HodgeLean.Foundations.Program
open scoped TensorProduct ContDiff CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

/-- The cover of a projective complex variety in coordinates for a marked lattice.
The fibres are the lattice cosets, and holomorphic functions are tested on all opens.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1 and Prop. 1.1.2 (checked against source). -/
structure MarkedUniformization (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] where
  rank : ℕ
  filtration : Submodule ℂ (ℂ ⊗[ℤ] (Fin rank → ℤ))
  weightOne : b2_IsWeightOne (Fin rank → ℤ) filtration
  cover : b5_V (Fin rank → ℤ) filtration → ComplexPoint X
  continuous_cover : Continuous cover
  surjective_cover : Function.Surjective cover
  fibres : ∀ z w, cover z = cover w ↔
    ∃ l : Fin rank → ℤ, w = z + b5_lattice (Fin rank → ℤ) filtration l
  holomorphic_iff : ∀ (U : Opens (ComplexPoint X)) (s : U → ℂ),
    (f4_analytification X).IsHolFun s ↔
      (fun z : cover ⁻¹' (U : Set (ComplexPoint X)) ↦ s ⟨cover z, z.2⟩) ∈
        holomorphicOn (cover ⁻¹' (U : Set (ComplexPoint X)))

private theorem holomorphic_iff_exponential_cover (X : Over (Spec ↧ℂ)) (d m : ℕ)
    [GrpObj X] [IsCommMonObj X] [IsIntegral X.left] [SmoothOfRelativeDimension d X.hom]
    [IsProjective X.hom] (coordinates : (Fin m → ℂ) ≃L[ℂ] (Fin d → ℂ))
    (U : Opens (ComplexPoint X)) (s : U → ℂ) :
    let cover := fun z ↦ (complexExponential X d (coordinates z)).toMul
    (f4_analytification X).IsHolFun s ↔
      (fun z : cover ⁻¹' (U : Set (ComplexPoint X)) ↦ s ⟨cover z, z.2⟩) ∈
        holomorphicOn (cover ⁻¹' (U : Set (ComplexPoint X))) := by
  classical
  let cover : (Fin m → ℂ) → ComplexPoint X :=
    fun z ↦ (complexExponential X d (coordinates z)).toMul
  let extended (x : ComplexPoint X) : ℂ := if hx : x ∈ U then s ⟨x, hx⟩ else 0
  have hextended (x : U) : extended x = s x := dite_eq_left x.2
  have hcover : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin d → ℂ) ω cover :=
    (spec_contMDiff_complexExponential X d).comp coordinates.contDiff.contMDiff
  have hs : s = (fun x : U ↦ extended x) := funext fun x ↦ (hextended x).symm
  refine Iff.trans (b := ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω extended U) ?_ ?_
  · rw [hs]
    exact f4_isHolFun_iff_contMDiffOn X d extended U.isOpen
  constructor
  · intro hs
    have hd := contMDiffOn_iff_contDiffOn.mp
      (hs.comp hcover.contMDiffOn (Set.mapsTo_preimage cover U))
    exact ⟨extended ∘ cover, hd.differentiableOn (by simp), fun z ↦ (hextended ⟨cover z, z.2⟩).symm⟩
  · rintro ⟨G, hG, hvalue⟩ x hx
    have hOpen : IsOpen (cover ⁻¹' (U : Set (ComplexPoint X))) :=
      U.isOpen.preimage hcover.continuous
    have hd : ContMDiffOn 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) ω G
        (cover ⁻¹' (U : Set (ComplexPoint X))) :=
      contMDiffOn_iff_contDiffOn.mpr
        ((AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn hOpen hG).contDiffOn
          hOpen.uniqueDiffOn)
    obtain ⟨v, hv⟩ := surjective_complexExponential X d (Additive.ofMul x)
    obtain ⟨chart, hv', hchart, hinv⟩ := spec_complexExponential_localBiholomorph X d v
    have hxt : x ∈ chart.target := by
      rw [← show chart v = x from (hchart hv').symm.trans
        (congrArg Additive.toMul hv)]
      exact chart.map_source hv'
    let lift : ComplexPoint X → (Fin m → ℂ) := coordinates.symm ∘ chart.symm
    have hright (y : ComplexPoint X) (hy : y ∈ chart.target) : cover (lift y) = y := by
      change (complexExponential X d (coordinates (coordinates.symm (chart.symm y)))).toMul = y
      rw [coordinates.apply_symm_apply]
      exact (hchart (chart.map_target hy)).trans (chart.right_inv hy)
    have hmaps : Set.MapsTo lift ((U : Set (ComplexPoint X)) ∩ chart.target)
        (cover ⁻¹' (U : Set (ComplexPoint X))) :=
      fun y hy ↦ show cover (lift y) ∈ U from (hright y hy.2).symm ▸ hy.1
    have hlift := coordinates.symm.contDiff.contMDiff.comp_contMDiffOn hinv
    have hlocal : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω extended
        ((U : Set (ComplexPoint X)) ∩ chart.target) := by
      refine (hd.comp (hlift.mono Set.inter_subset_right) hmaps).congr ?_
      intro y hy
      have h := (hextended ⟨cover (lift y), hmaps hy⟩).trans (hvalue ⟨lift y, hmaps hy⟩)
      change extended (cover (lift y)) = G (lift y) at h
      rwa [hright y hy.2] at h
    exact (hlocal.contMDiffAt ((U.isOpen.inter chart.open_target).mem_nhds ⟨hx, hxt⟩)).contMDiffWithinAt

/-- Mark the exponential uniformization of a projective complex abelian variety
in weight-one coordinates, including the descent test for holomorphic functions on opens.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1 and Prop. 1.1.2 (checked against source). -/
def markedUniformization (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    MarkedUniformization X := by
  let d := dim X.left
  let Λ := b2_abelianLattice X
  let marking : (Fin (2 * d) → ℤ) ≃ₗ[ℤ] Λ := (complexExponentialLatticeBasis X d).equivFun.symm
  let eval := (b2_abelianEval X).comp (marking.toLinearMap.baseChange ℂ)
  let F := LinearMap.ker eval
  have hF : b2_IsWeightOne (Fin (2 * d) → ℤ) F :=
    b63e_weightOne_comap marking (b2_abelianF X) (b2_abelianF_isWeightOne X)
  have hsurj : Function.Surjective eval :=
    (b2a_eval_surjective X).comp (marking.baseChange ℤ ℂ).surjective
  let evalQuotient := eval.quotKerEquivOfSurjective hsurj
  let coordinates : b5_V (Fin (2 * d) → ℤ) F ≃L[ℂ] (Fin d → ℂ) :=
    ((b2_coord _).symm.trans evalQuotient).toContinuousLinearEquiv
  have hperiod (l : Fin (2 * d) → ℤ) :
      coordinates (b5_lattice (Fin (2 * d) → ℤ) F l) = (marking l : Fin d → ℂ) := by
    change evalQuotient ((b2_coord _).symm ((b2_coord _) (F.mkQ (1 ⊗ₜ[ℤ] l)))) = _
    rw [LinearEquiv.symm_apply_apply]
    change b2_abelianEval X ((1 : ℂ) ⊗ₜ[ℤ] marking l) = _
    rw [b2a_eval_tmul, one_smul]
  let cover : b5_V (Fin (2 * d) → ℤ) F → ComplexPoint X :=
    fun z ↦ (complexExponential X d (coordinates z)).toMul
  refine ⟨2 * d, F, hF, cover, (continuous_complexExponential X d).comp coordinates.continuous,
    (surjective_complexExponential X d).comp coordinates.surjective, ?_, ?_⟩
  · intro z w
    have hker : cover z = cover w ↔ coordinates (w - z) ∈ abelianPeriodLattice X := by
      change complexExponentialHom X d (coordinates z) =
        complexExponentialHom X d (coordinates w) ↔
          complexExponentialHom X d (coordinates (w - z)) = 0
      rw [map_sub, map_sub, sub_eq_zero, eq_comm]
    rw [hker]
    constructor
    · intro hw
      obtain ⟨l, hl⟩ := marking.surjective ⟨coordinates (w - z), hw⟩
      have h := (hperiod l).trans (congrArg Subtype.val hl)
      exact ⟨l, (sub_eq_iff_eq_add'.mp (coordinates.injective h.symm))⟩
    · rintro ⟨l, rfl⟩
      rw [add_sub_cancel_left, hperiod]
      exact (marking l).2
  · exact holomorphic_iff_exponential_cover X d _ coordinates

/-- Existence of a marking for the exponential cover.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 1.1.1 and Prop. 1.1.2 (checked against source). -/
theorem exists_markedUniformization (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    Nonempty (MarkedUniformization X) :=
  ⟨markedUniformization X⟩

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.exists_markedUniformization
