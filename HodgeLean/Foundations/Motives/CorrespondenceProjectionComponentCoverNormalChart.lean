module

public import HodgeLean.Foundations.Motives.CorrespondenceCoverSupportProjectionNormalChart
public import HodgeLean.Foundations.Motives.CorrespondenceComponentDoubleOpenEmbedding
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionProductHolomorphic

@[expose] public section

/-! # Original projection-prime normal charts on actual component-cover opens -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular Classical
open HodgeLean.Adapters HodgeLean.Foundations.Analytic Topology
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
section ProjectionCover
variable (X Y : Over (Spec ↧ℂ))
variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
variable (w : ((gagam_product X Y)).left)
variable (h : a2r_component (gagam_product X Y) w ⟶ a2r_component Y (((CartesianMonoidalCategory.snd X Y)).left w))
variable (hcomm : h.left ≫ cycleComponentι Y.left (((CartesianMonoidalCategory.snd X Y)).left w) = cycleComponentι ((gagam_product X Y)).left w ≫ ((CartesianMonoidalCategory.snd X Y)).left)
variable (V : (a2r_component Y (((CartesianMonoidalCategory.snd X Y)).left w)).left.Opens) (U : V.toScheme.Opens)
variable (g : (openScheme (openScheme (a2r_component (gagam_product X Y) w) (h.left ⁻¹ᵁ V)) ((h.left ∣_ V) ⁻¹ᵁ U)) ⟶ (openScheme (openScheme (a2r_component Y ((CartesianMonoidalCategory.snd X Y).left w)) V) U)) (hg : g.left = ((h.left ∣_ V) ∣_ U))
include hcomm hg

/-- Every actual component-cover point has an original prime normal chart
whose vertical derivative is the identity in the actual projection product chart.
Source: Fulton, Intersection Theory, §§1.4, 7.1; Griffiths--Harris, §0.4. -/
theorem projection_component_cover_normal_chart
    (d n r p : ℕ) [SmoothOfRelativeDimension d ((openScheme (openScheme (a2r_component (gagam_product X Y) w) (h.left ⁻¹ᵁ V)) ((h.left ∣_ V) ⁻¹ᵁ U))).hom]
    [LocallyOfFiniteType ((openScheme (openScheme (a2r_component (gagam_product X Y) w) (h.left ⁻¹ᵁ V)) ((h.left ∣_ V) ⁻¹ᵁ U))).hom] [QuasiCompact ((openScheme (openScheme (a2r_component (gagam_product X Y) w) (h.left ⁻¹ᵁ V)) ((h.left ∣_ V) ⁻¹ᵁ U))).hom] [IsSeparated ((openScheme (openScheme (a2r_component (gagam_product X Y) w) (h.left ⁻¹ᵁ V)) ((h.left ∣_ V) ⁻¹ᵁ U))).hom]
    (hloc : IsLocalHomeomorph (Point.map g))
    (l : OpenPartialHomeomorph (ComplexPoint X) (Fin n → ℂ))
    (hl : ∀ j, (f4_analytification X).IsHolFun (fun z : l.source => l z.1 j))
    (eY : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin p → ℂ)))
    (hS : ∀ y ∈ eY.source, y ∈ a3b4_cycleSupport Y.hom
      (Function.locallyFinsuppWithin.single (((CartesianMonoidalCategory.snd X Y)).left w) (1 : ℚ)) ↔ (eY y).2 = 0)
    (heY : a3b4_IsHolChart Y.hom eY)
    (z : ComplexPoint (openScheme (openScheme (a2r_component (gagam_product X Y) w) (h.left ⁻¹ᵁ V)) ((h.left ∣_ V) ⁻¹ᵁ U)))
    (hzX : ((complexPointProdHomeomorph X Y)
      (Point.map (componentDoubleOpenInclusion (gagam_product X Y) w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U)) z)).1 ∈ l.source)
    (hzY : Point.map (CartesianMonoidalCategory.snd X Y)
      (Point.map (componentDoubleOpenInclusion (gagam_product X Y) w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U)) z) ∈ eY.source) :
    let i := componentDoubleOpenInclusion (gagam_product X Y) w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U)
    let γ : AlgebraicCycle ((gagam_product X Y)).left ℚ := Function.locallyFinsuppWithin.single w 1
    let Φ := (complexPointProdHomeomorph X Y).toOpenPartialHomeomorph.trans
      (projectionProductChart n r p l eY)
    ∃ C : A3b4aGysinNormalChart ((gagam_product X Y)).hom γ (n + p), C.point = Point.map i z ∧
      HasFDerivAt (fun v => (C.chart (Φ.symm ((Φ (Point.map i z)).1,
        v + (Φ (Point.map i z)).2))).2) (ContinuousLinearMap.id ℂ (Fin (n + p) → ℂ)) 0 := by
  let i := componentDoubleOpenInclusion (gagam_product X Y) w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U)
  let j := componentDoubleOpenInclusion Y (((CartesianMonoidalCategory.snd X Y)).left w) V U
  let γ : AlgebraicCycle ((gagam_product X Y)).left ℚ := Function.locallyFinsuppWithin.single w 1
  let SΓ : Set (ComplexPoint (gagam_product X Y)) := a3b4_cycleSupport ((gagam_product X Y)).hom γ
  let S : Set (ComplexPoint Y) := a3b4_cycleSupport Y.hom
    (Function.locallyFinsuppWithin.single (((CartesianMonoidalCategory.snd X Y)).left w) (1 : ℚ))
  let I := componentDoubleOpenSupportMap (gagam_product X Y) w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U)
  let J := componentDoubleOpenSupportMap Y (((CartesianMonoidalCategory.snd X Y)).left w) V U
  have hiS : ∀ a, Point.map i a ∈ SΓ := by
    intro a
    exact (componentDoubleOpenSupportMap_coe (gagam_product X Y) w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U) a) ▸ (I a).2
  have hjS : ∀ b, Point.map j b ∈ S := by
    intro b
    exact (componentDoubleOpenSupportMap_coe Y (((CartesianMonoidalCategory.snd X Y)).left w) V U b) ▸ (J b).2
  have hi : IsOpenEmbedding (fun a => (⟨Point.map i a, hiS a⟩ : SΓ)) := by
    have he := componentDoubleOpenSupportMap_isOpenEmbedding (gagam_product X Y) w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U)
    have heq : (fun a => (⟨Point.map i a, hiS a⟩ : SΓ)) = I := by
      funext a
      apply Subtype.ext
      exact (componentDoubleOpenSupportMap_coe (gagam_product X Y) w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U) a).symm
    rw [heq]
    exact he
  have hj : IsOpenEmbedding (fun b => (⟨Point.map j b, hjS b⟩ : S)) := by
    have he := componentDoubleOpenSupportMap_isOpenEmbedding Y (((CartesianMonoidalCategory.snd X Y)).left w) V U
    have heq : (fun b => (⟨Point.map j b, hjS b⟩ : S)) = J := by
      funext b
      apply Subtype.ext
      exact (componentDoubleOpenSupportMap_coe Y (((CartesianMonoidalCategory.snd X Y)).left w) V U b).symm
    rw [heq]
    exact he
  let Φ := (complexPointProdHomeomorph X Y).toOpenPartialHomeomorph.trans
    (projectionProductChart n r p l eY)
  have hΦ : a3b4_IsHolChart ((gagam_product X Y)).hom Φ := projectionProductChart_isHolChart X Y (gagam_product X Y)
    (CartesianMonoidalCategory.fst X Y) (CartesianMonoidalCategory.snd X Y) (complexPointProdHomeomorph X Y) (fun _ => rfl)
    n r p l hl eY heY
  have hsource : Φ.source ⊆ Point.map (CartesianMonoidalCategory.snd X Y) ⁻¹' eY.source := by
    intro a ha
    exact ha.2.1.2
  have hcoord : ∀ a ∈ Φ.source, (Φ a).1 = (eY (Point.map (CartesianMonoidalCategory.snd X Y) a)).1 := fun _ _ => rfl
  have hzΦ : Point.map i z ∈ Φ.source := ⟨trivial, ⟨⟨hzX, hzY⟩, trivial⟩⟩
  exact cover_support_projection_normal_chart (openScheme (openScheme (a2r_component (gagam_product X Y) w) (h.left ⁻¹ᵁ V)) ((h.left ∣_ V) ⁻¹ᵁ U)) (openScheme (openScheme (a2r_component Y ((CartesianMonoidalCategory.snd X Y).left w)) V) U) (gagam_product X Y) Y d r (n + p) p γ S i j g (CartesianMonoidalCategory.snd X Y)
    (componentDoubleOpenInclusion_restriction_square (CartesianMonoidalCategory.snd X Y) w h hcomm V U g hg)
    hiS hi hjS hj hloc eY hS Φ hΦ hsource hcoord z hzΦ

end ProjectionCover
end HodgeLean.Foundations.Motives
