module

public import HodgeLean.Foundations.Motives.CorrespondenceSmoothSupportProjectionNormalChart
public import HodgeLean.Foundations.Motives.CorrespondenceOpenSupportTangentialChart
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section

/-! # Actual transverse normal charts from open support covers -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
open HodgeLean.Adapters Topology
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual local homeomorphism between open support parametrizations
supplies the original ambient normal chart transverse to its projection slice.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4; Fulton, Intersection Theory, §7.1. -/
theorem cover_support_projection_normal_chart
    (A B Z Y : Over (Spec ↧ℂ)) (d r c p : ℕ)
    [SmoothOfRelativeDimension d A.hom] [LocallyOfFiniteType A.hom]
    [QuasiCompact A.hom] [IsSeparated A.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (γ : AlgebraicCycle Z.left ℚ) (S : Set (ComplexPoint Y))
    (i : A ⟶ Z) (j : B ⟶ Y) (g : A ⟶ B) (s : Z ⟶ Y)
    (hcomm : i ≫ s = g ≫ j)
    (hiS : ∀ a, Point.map i a ∈ a3b4_cycleSupport Z.hom γ)
    (hi : IsOpenEmbedding (fun a => (⟨Point.map i a, hiS a⟩ : a3b4_cycleSupport Z.hom γ)))
    (hjS : ∀ b, Point.map j b ∈ S)
    (hj : IsOpenEmbedding (fun b => (⟨Point.map j b, hjS b⟩ : S)))
    (hg : IsLocalHomeomorph (Point.map g))
    (eY : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin p → ℂ)))
    (hS : ∀ y ∈ eY.source, y ∈ S ↔ (eY y).2 = 0)
    (Φ : OpenPartialHomeomorph (ComplexPoint Z) ((Fin r → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart Z.hom Φ)
    (hsource : Φ.source ⊆ Point.map s ⁻¹' eY.source)
    (hcoord : ∀ z ∈ Φ.source, (Φ z).1 = (eY (Point.map s z)).1)
    (a : ComplexPoint A) (ha : Point.map i a ∈ Φ.source) :
    ∃ C : A3b4aGysinNormalChart Z.hom γ c, C.point = Point.map i a ∧
      HasFDerivAt (fun v => (C.chart (Φ.symm ((Φ (Point.map i a)).1,
        v + (Φ (Point.map i a)).2))).2) (ContinuousLinearMap.id ℂ (Fin c → ℂ)) 0 := by
  have hc (u : ComplexPoint A) : Point.map s (Point.map i u) = Point.map j (Point.map g u) := by
    rw [← Point.map_comp_apply, hcomm, Point.map_comp_apply]
  let y := Point.map g a
  let jS : ComplexPoint B → S := fun b => ⟨Point.map j b, hjS b⟩
  let q := openSupportTangentialChart r p eY S hS jS hj y
  have hy : Point.map j y ∈ eY.source := by
    rw [← hc a]
    exact hsource ha
  have hyq : y ∈ q.source := by
    change y ∈ Set.univ ∧ Point.map j y ∈ eY.source
    exact ⟨trivial, hy⟩
  obtain ⟨G, haG, hG⟩ := hg a
  let e₀ := G.trans q
  have hae₀ : a ∈ e₀.source := by
    refine ⟨haG, ?_⟩
    change G a ∈ q.source
    rw [← hG]
    exact hyq
  let O := Point.map i ⁻¹' Φ.source
  have hO : IsOpen O := Φ.open_source.preimage (Point.continuous_map i)
  let e := e₀.restrOpen O hO
  have hae : a ∈ e.source := ⟨hae₀, ha⟩
  have he : e.source ⊆ Point.map i ⁻¹' Φ.source := fun _ hu => hu.2
  have hfirst : ∀ u ∈ e.source, (Φ (Point.map i u)).1 = e u := by
    intro u hu
    have hh := hcoord (Point.map i u) hu.2
    change (Φ (Point.map i u)).1 = (eY (Point.map j (G u))).1
    rw [hh, hc u, ← hG]
  exact smooth_support_projection_normal_chart A Z d r c γ Φ hΦ i hiS hi e he hfirst a hae

end HodgeLean.Foundations.Motives
