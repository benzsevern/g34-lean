module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionComponentCoverNormalChart
public import HodgeLean.Foundations.Motives.CorrespondenceComponentOpenPointLift
public import HodgeLean.Foundations.Motives.CorrespondenceComponentOpenSupportFibreVal

@[expose] public section

/-! # Original projection-prime normal charts away from the actual boundary -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.Adapters HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

/-- Off an actual algebraic boundary, every point of the original prime
fibre has a normal chart with identity vertical derivative in its specified
original projection product chart.
Source: Fulton, Intersection Theory, §§1.4, 7.1; Griffiths--Harris, §0.4. -/
theorem projection_prime_normal_charts_off_boundary
    (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (w : (gagam_product X Y).left)
    (hdeg : 0 < a1p_degree (CartesianMonoidalCategory.snd X Y).left w) :
    ∃ B : Closeds Y.left,
      (B : Set Y.left) ⊆ closure ({(CartesianMonoidalCategory.snd X Y).left w} : Set Y.left) ∧
      (CartesianMonoidalCategory.snd X Y).left w ∉ B ∧
      ∀ (x : ComplexPoint Y), x ∈ cycleComponentSupport Y ((CartesianMonoidalCategory.snd X Y).left w) →
        x.underlying ∉ B → ∀ (n r p : ℕ)
        (l : OpenPartialHomeomorph (ComplexPoint X) (Fin n → ℂ)),
        (∀ j, (f4_analytification X).IsHolFun (fun z : l.source => l z.1 j)) →
        ∀ (e : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin p → ℂ)))
        (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport Y.hom
          (Function.locallyFinsuppWithin.single ((CartesianMonoidalCategory.snd X Y).left w) (1 : ℚ)) ↔ (e y).2 = 0),
        a3b4_IsHolChart Y.hom e → x ∈ e.source → (e x).2 = 0 →
        ∀ a : ComplexPoint X, a ∈ l.source →
        (complexPointProdHomeomorph X Y).symm (a, x) ∈ cycleComponentSupport (gagam_product X Y) w →
        let Φ := (complexPointProdHomeomorph X Y).toOpenPartialHomeomorph.trans
          (projectionProductChart n r p l e)
        ∃ C : A3b4aGysinNormalChart (gagam_product X Y).hom
          (Function.locallyFinsuppWithin.single w (1 : ℚ)) (n + p),
          C.point = (complexPointProdHomeomorph X Y).symm (a, x) ∧
          HasFDerivAt (fun v => (C.chart (Φ.symm
            ((e x).1, v + Fin.append (l a) (0 : Fin p → ℂ)))).2)
            (ContinuousLinearMap.id ℂ (Fin (n + p) → ℂ)) 0 := by
  let f := CartesianMonoidalCategory.snd X Y
  letI : IsProper f.left := by
    change IsProper (Limits.pullback.snd X.hom Y.hom)
    infer_instance
  obtain ⟨h, hcomm, V, U, hyV, hUne, g, hg, hfinite, hetale, hsmA, hsmB,
    hcover, hcard, B, hB, hwB, heB⟩ :=
      positive_degree_component_smooth_cover_off_boundary f w hdeg
  refine ⟨B, hB, hwB, ?_⟩
  intro x hxS hxB n r p l hl e hS he hx hx0 a ha haz
  obtain ⟨y, hy⟩ := component_double_open_point_lift_off_boundary Y (f.left w) V U B heB x hxS hxB
  let A := openScheme (openScheme (a2r_component (gagam_product X Y) w) (h.left ⁻¹ᵁ V))
    ((h.left ∣_ V) ⁻¹ᵁ U)
  let AV := openScheme (a2r_component (gagam_product X Y) w) (h.left ⁻¹ᵁ V)
  let i := componentDoubleOpenInclusion (gagam_product X Y) w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U)
  let E := componentOpenSupportComplexFibreEquiv f w h hcomm V U g hg y
  have hy' : cycleComponentMap Y (f.left w)
      (Point.map (openInclusion (a2r_component Y (f.left w)) V)
        (Point.map (openInclusion (openScheme (a2r_component Y (f.left w)) V) U) y)) = x := hy
  let b : {z : ComplexPoint (gagam_product X Y) | z ∈ cycleComponentSupport (gagam_product X Y) w ∧
      Point.map f z = cycleComponentMap Y (f.left w)
        (Point.map (openInclusion (a2r_component Y (f.left w)) V)
          (Point.map (openInclusion (openScheme (a2r_component Y (f.left w)) V) U) y))} :=
    ⟨(complexPointProdHomeomorph X Y).symm (a, x), haz, by
      change ((complexPointProdHomeomorph X Y) ((complexPointProdHomeomorph X Y).symm (a, x))).2 = _
      rw [(complexPointProdHomeomorph X Y).apply_symm_apply]
      exact hy'.symm⟩
  let z : ComplexPoint A := (E.symm b).1
  have hz : Point.map i z = (complexPointProdHomeomorph X Y).symm (a, x) := by
    have hv := componentOpenSupportComplexFibreEquiv_val f w h hcomm V U g hg y (E.symm b)
    exact hv.symm.trans (congrArg Subtype.val (E.apply_symm_apply b))
  letI : Nonempty A.left := ⟨z.underlying⟩
  letI : Nonempty (h.left ⁻¹ᵁ V).toScheme := ⟨((h.left ∣_ V) ⁻¹ᵁ U).ι z.underlying⟩
  letI : IsIntegral (h.left ⁻¹ᵁ V).toScheme := isIntegral_of_isOpenImmersion (h.left ⁻¹ᵁ V).ι
  letI : IsIntegral A.left := isIntegral_of_isOpenImmersion ((h.left ∣_ V) ⁻¹ᵁ U).ι
  letI : Smooth A.hom := hsmA
  letI : LocallyOfFiniteType A.hom := by infer_instance
  letI : QuasiCompact A.hom := by
    change QuasiCompact (((h.left ∣_ V) ⁻¹ᵁ U).ι ≫
      (h.left ⁻¹ᵁ V).ι ≫ (a2r_component (gagam_product X Y) w).hom)
    infer_instance
  letI : IsSeparated A.hom := by
    change IsSeparated (((h.left ∣_ V) ⁻¹ᵁ U).ι ≫
      (h.left ⁻¹ᵁ V).ι ≫ cycleComponentι (gagam_product X Y).left w ≫ (gagam_product X Y).hom)
    infer_instance
  letI : SmoothOfRelativeDimension (dim A.left) A.hom := inferInstance
  have hzX : ((complexPointProdHomeomorph X Y) (Point.map i z)).1 ∈ l.source := by
    rw [hz, (complexPointProdHomeomorph X Y).apply_symm_apply]
    exact ha
  have hzY : Point.map f (Point.map i z) ∈ e.source := by
    change ((complexPointProdHomeomorph X Y) (Point.map i z)).2 ∈ e.source
    rw [hz, (complexPointProdHomeomorph X Y).apply_symm_apply]
    exact hx
  obtain ⟨C, hC, hd⟩ := projection_component_cover_normal_chart X Y w h hcomm V U g hg
    (dim A.left) n r p hcover.isLocalHomeomorph l hl e hS he z hzX hzY
  refine ⟨C, hC.trans hz, ?_⟩
  rw [hz] at hd
  have hc : ((complexPointProdHomeomorph X Y).toOpenPartialHomeomorph.trans
      (projectionProductChart n r p l e)) ((complexPointProdHomeomorph X Y).symm (a, x)) =
        ((e x).1, Fin.append (l a) (0 : Fin p → ℂ)) := by
    change projectionProductChart n r p l e
      ((complexPointProdHomeomorph X Y) ((complexPointProdHomeomorph X Y).symm (a, x))) = _
    rw [(complexPointProdHomeomorph X Y).apply_symm_apply]
    change ((e x).1, Fin.append (l a) (e x).2) = _
    rw [hx0]
  simpa only [hc] using hd

end HodgeLean.Foundations.Motives
