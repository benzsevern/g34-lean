module

public import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionChartPoints

/-! # The holomorphic graph in a finite chart of a line completion -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open Filter Opposite TopologicalSpace
open scoped ContDiff Manifold Topology
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne

namespace HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

variable {X Y : Over (Spec ↧ℂ)}
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]

private theorem continuousOn_of_affine_evaluations (U : Opens (ComplexPoint X))
    (W : Y.left.affineOpens) (F : ComplexPoint X → ComplexPoint Y)
    (hmem : ∀ x : U, (F x.val).underlying ∈ (W : Y.left.Opens))
    (hregular : ∀ t : Γ(Y.left, W),
      ContinuousOn (fun x ↦ Point.evaluate W t (F x)) U) :
    ContinuousOn F U := by
  obtain ⟨r, hr, hp⟩ := f4_exists_presentation Y W
  subst W
  let f : U → r.dom := fun x ↦ ⟨F x.val, hmem x⟩
  have hf : Continuous f := (f4_isEmbedding_of_generates r hp.1).continuous_iff.mpr (by
    apply continuous_pi
    intro j
    exact continuousOn_iff_continuous_domRestrict.mp (hregular (r.coord j)))
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hf)

set_option maxHeartbeats 400000 in
private theorem contMDiffOn_of_affine_evaluations (U : Opens (ComplexPoint X))
    (W : Y.left.affineOpens) (F : ComplexPoint X → ComplexPoint Y)
    (hmem : ∀ x : U, (F x.val).underlying ∈ (W : Y.left.Opens))
    (hregular : ∀ t : Γ(Y.left, W),
      ContMDiffOn 𝓘(ℂ, Fin (dim X.left) → ℂ) 𝓘(ℂ, ℂ) ω
        (fun x ↦ Point.evaluate W t (F x)) U) :
    ContMDiffOn 𝓘(ℂ, Fin (dim X.left) → ℂ) 𝓘(ℂ, Fin (dim Y.left) → ℂ) ω F U := by
  have hcontinuous := continuousOn_of_affine_evaluations U W F hmem
    (fun t ↦ (hregular t).continuousOn)
  intro x hx
  have hU := U.isOpen.mem_nhds hx
  have hFx := (hcontinuous x hx).continuousAt hU
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_target]
  refine ⟨hFx, contMDiffAt_pi_module_iff.mpr (fun j ↦ ?_)⟩
  let c := localChart Y (dim Y.left) (F x)
  let D := localEtaleCoordinates Y (dim Y.left) (F x)
  have hcx : F x ∈ c.source := mem_localChart_source Y (dim Y.left) (F x)
  have hsrc : ∀ᶠ y in 𝓝 x, F y ∈ c.source := hFx (c.open_source.mem_nhds hcx)
  have hxD : (F x).underlying ∈ D.ambientCoordinateOpen := by
    change F x ∈ Point.overOpen D.ambientCoordinateOpen
    have h := mem_coordinateNeighborhood_of_mem_localChart_source
      Y (dim Y.left) (F x) (F x) hcx
    simpa only [D, LocalEtaleCoordinates.ambientCoordinateOpen, Scheme.Opens.ι_image_top] using h
  obtain ⟨a, ha, hxa⟩ := W.2.exists_basicOpen_le ⟨(F x).underlying, hxD⟩ (hmem ⟨x, hx⟩)
  let t := Y.left.presheaf.map (homOfLE ha).op (D.ambientCoordinateSection j)
  obtain ⟨n, b, hb⟩ := Point.exists_evaluate_basicOpen_eq_div (X := Y) W.2 a t
  have hne := (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero a (F x) (hmem ⟨x, hx⟩)).mp hxa
  have han := ((hregular b x hx).contMDiffAt hU).div₀
    (((hregular a x hx).contMDiffAt hU).pow n) (pow_ne_zero n hne)
  refine han.congr_of_eventuallyEq ?_
  have hxa' : F x ∈ Point.overOpen (Y.left.basicOpen a) := hxa
  have hopen : ∀ᶠ y in 𝓝 x, F y ∈ Point.overOpen (Y.left.basicOpen a) :=
    hFx ((Point.isOpen_overOpen (Y.left.basicOpen a)).mem_nhds hxa')
  filter_upwards [hsrc, hopen] with y hyc hya
  exact (localChart_apply_component_eq_evaluate Y (dim Y.left) (F x) (F y) hyc j).trans
    ((Point.evaluate_res ha (D.ambientCoordinateSection j) (F y) hya).trans (hb _ hya))

variable [IsProjective X.hom] {L : Line X.left} [(splitModule L).IsQuasicoherent]
  [IsIntegral (completion X L).left] [Smooth (completion X L).hom]

set_option maxHeartbeats 400000 in
/-- A map given by the actual section coordinates in a finite chart is holomorphic on
  the corresponding analytic open of the base.
Source: Serre, GAGA (1956), §2, nos. 7 and 9. -/
theorem finiteChartPoint_contMDiffOn (i : AffineFrame L)
    (hi : Function.Bijective (chartPolynomialMap i))
    (s : ((analytifyModules X).obj L.module).val.obj (op ⊤))
    (F : ComplexPoint X → ComplexPoint (completion X L))
    (hF : ∀ x : analyticOpen X i.base, F x.val = finiteChartPoint i hi x
      (analyticCoefficient i s x)) :
    ContMDiffOn 𝓘(ℂ, Fin (dim X.left) → ℂ)
      𝓘(ℂ, Fin (dim (completion X L).left) → ℂ) ω F (analyticOpen X i.base) := by
  let U := analyticOpen X i.base
  let W : (completion X L).left.affineOpens := ⟨finiteChartOpen L i.base, by
    change IsAffineOpen (finiteChartOpen L i.base)
    rw [finiteChartOpen, Scheme.Hom.image_top_eq_opensRange]
    exact isAffineOpen_opensRange (finiteChartInclusion L i.base)⟩
  refine contMDiffOn_of_affine_evaluations U W F (fun x ↦ ?_) (fun t ↦ ?_)
  · rw [hF x]
    exact (finiteChartPoint_spec i hi x (analyticCoefficient i s x)).2.1
  · apply (f4_isHolFun_iff_contMDiffOn X (dim X.left)
      (fun x ↦ Point.evaluate W t (F x)) U.isOpen).mp
    have heval : (fun x : U ↦ Point.evaluate W t (F x.val)) =
        fun x : U ↦ Point.evaluate W t (finiteChartPoint i hi x (analyticCoefficient i s x)) :=
      funext fun x ↦ congrArg (Point.evaluate W t) (hF x)
    exact (congrArg (fun g : U → ℂ ↦ (f4_analytification X).IsHolFun g) heval).mpr
      (finiteChartPoint_reg_pullback_isHolFun i hi s t)

end HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.finiteChartPoint_contMDiffOn
