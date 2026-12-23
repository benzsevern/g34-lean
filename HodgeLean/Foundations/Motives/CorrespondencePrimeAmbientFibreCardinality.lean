module

public import HodgeLean.Foundations.Motives.CorrespondencePrimeSmoothCoverBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceOpenRestrictionFibreEquiv
public import HodgeLean.Foundations.Motives.CorrespondenceComponentSupportFibreEquiv

@[expose] public section

/-! # Original prime supported fibres and their actual generic degree -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Off an actual algebraic boundary, the original prime supported complex
fibre has cardinality equal to the original proper generic degree.
Source: Fulton, Intersection Theory, §1.4; finite etale analytification. -/
theorem prime_ambient_supported_fibre_cardinality_off_boundary
    {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (w : X.left) (hdeg : 0 < a1p_degree f.left w) :
    ∃ B : Closeds Y.left, (B : Set Y.left) ⊆ closure ({f.left w} : Set Y.left) ∧
      f.left w ∉ B ∧
      ∀ x : ComplexPoint Y, x ∈ cycleComponentSupport Y (f.left w) → x.underlying ∉ B →
        Nat.card {z : ComplexPoint X | z ∈ cycleComponentSupport X w ∧ Point.map f z = x} =
          a1p_degree f.left w := by
  obtain ⟨h, hcomm, V, U, hyV, hUne, g, hg, hfinite, hetale, hsmA, hsmB,
    hcover, hcard, B, hB, hwB, heB⟩ := positive_degree_component_smooth_cover_off_boundary f w hdeg
  let A := a2r_component X w
  let D := a2r_component Y (f.left w)
  let AV := openScheme A (h.left ⁻¹ᵁ V)
  let DV := openScheme D V
  let hV : AV ⟶ DV := Over.homMk (h.left ∣_ V) (by
    change (h.left ∣_ V) ≫ (V.ι ≫ D.hom) = (h.left ⁻¹ᵁ V).ι ≫ A.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w h])
  have hVcomm : hV ≫ openInclusion D V = openInclusion A (h.left ⁻¹ᵁ V) ≫ h := by
    apply Over.OverMorphism.ext
    exact morphismRestrict_ι h.left V
  have hgcomm : g ≫ openInclusion DV U = openInclusion AV (hV.left ⁻¹ᵁ U) ≫ hV := by
    apply Over.OverMorphism.ext
    change g.left ≫ U.ι = (hV.left ⁻¹ᵁ U).ι ≫ hV.left
    rw [hg]
    exact morphismRestrict_ι (h.left ∣_ V) U
  refine ⟨B, hB, hwB, ?_⟩
  intro x hx hxB
  let y := cycleComponentComplexPointLift Y (f.left w) x hx
  have hy : cycleComponentMap Y (f.left w) y = x := cycleComponentMap_lift Y (f.left w) x hx
  have hyB : cycleComponentι Y.left (f.left w) y.underlying ∉ B := by
    have he := congrArg Point.underlying hy
    change cycleComponentι Y.left (f.left w) y.underlying = x.underlying at he
    exact he.symm ▸ hxB
  have hyOpen : y.underlying ∈ V.ι ''ᵁ U := (heB y.underlying).mp hyB
  change y.underlying ∈ V.ι '' (U : Set V.toScheme) at hyOpen
  obtain ⟨u, huU, huy⟩ := hyOpen
  have hyV' : y ∈ Point.overOpen V := by
    change y.underlying ∈ V
    rw [← huy]
    exact u.property
  let yV := (openEquiv D V).symm ⟨y, hyV'⟩
  have hyVmap : Point.map (openInclusion D V) yV = y :=
    congrArg Subtype.val ((openEquiv D V).apply_symm_apply ⟨y, hyV'⟩)
  have hyVU : yV ∈ Point.overOpen U := by
    change yV.underlying ∈ U
    have he : yV.underlying = u := by
      apply Subtype.ext
      exact (congrArg Point.underlying hyVmap).trans huy.symm
    exact he.symm ▸ huU
  let yU := (openEquiv DV U).symm ⟨yV, hyVU⟩
  have hyUmap : Point.map (openInclusion DV U) yU = yV :=
    congrArg Subtype.val ((openEquiv DV U).apply_symm_apply ⟨yV, hyVU⟩)
  have hc₂ := Nat.card_congr (openRestrictionComplexFibreEquiv hV U g hgcomm yU)
  have hc₁ := Nat.card_congr (openRestrictionComplexFibreEquiv h V hV hVcomm
    (Point.map (openInclusion DV U) yU))
  have hc₀ := Nat.card_congr (componentSupportComplexFibreEquiv f w h hcomm
    (Point.map (openInclusion D V) (Point.map (openInclusion DV U) yU)))
  have hc := (hc₂.trans (hc₁.trans hc₀)).symm.trans (hcard yU)
  simpa only [hyUmap, hyVmap, hy] using hc

end HodgeLean.Foundations.Motives
