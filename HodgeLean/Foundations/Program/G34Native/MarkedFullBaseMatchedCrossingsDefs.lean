module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cRealLoops
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cLoopRepresentatives
public import HodgeLean.Foundations.Program.CurveJacobianRestTransverse
public import HodgeLean.Foundations.Program.HurwitzFamilyMarked
public import HodgeLean.Foundations.Program.G34Native.GaloisCurveCover

/-! The general layer for matched crossings: a homeomorphism of compact Riemann surfaces that is
`C¹` for the real structure and preserves the orientation sign of its real derivative everywhere
carries every pair of integral classes to matched transverse representatives with sign-preserving
derivative at each crossing. For a family of curves this is the intersection-number invariance
of transverse cycles under such moves, in the shape `curvePeriod_flat_of_transverseIntersection`
consumes. -/

noncomputable section

open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMatchedCrossings

open HodgeLean.Foundations.Program

/-- A homeomorphism of Riemann surfaces that is `C¹` for the real structure of the charts and whose
real derivative preserves the sign of the orientation form at every point (an orientation-preserving
`C¹` map; the sign clause forces the derivative to be invertible).
Source: Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 15 (orientation-preserving maps);
Farb–Margalit, *A Primer on Mapping Class Groups*, §1.4.2 (homeomorphisms and diffeomorphisms). -/
@[expose] public def IsOrientedC1 {C D : Type} [TopologicalSpace C] [TopologicalSpace D]
    [ChartedSpace ℂ C] [ChartedSpace ℂ D] (e : C ≃ₜ D) : Prop :=
  ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e ∧
    ∀ (x : C) (a d : ℂ), SignType.sign (b3_orient ℂ
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x a) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x d)) =
        SignType.sign (b3_orient ℂ a d)

-- The identity of `ℂ` is an oriented `C¹` homeomorphism.
example : IsOrientedC1 (Homeomorph.refl ℂ) := by
  refine ⟨contMDiff_id, fun x a d ↦ ?_⟩
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Homeomorph.refl ℂ) x = ContinuousLinearMap.id ℝ ℂ :=
    mfderiv_id
  rw [h]
  rfl

attribute [local instance] b3Forms_isManifold_real in
/-- The identity of a Riemann surface is an oriented `C¹` homeomorphism.
Source: Mathlib `contMDiff_id` and `mfderiv_id`. -/
public theorem isOrientedC1_refl (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] : IsOrientedC1 (Homeomorph.refl C) := by
  refine ⟨contMDiff_id, fun x a d ↦ ?_⟩
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Homeomorph.refl C) x =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x) :=
    mfderiv_id
  rw [h]
  rfl

/-- Push a `C¹` loop forward along a `C¹` map.
Source: Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 3 (composites of smooth curves);
Mathlib `ContMDiff.comp`. -/
@[expose] public def pushLoop {C D : Type} [TopologicalSpace C] [TopologicalSpace D]
    [ChartedSpace ℂ C] [ChartedSpace ℂ D] (e : C → D) (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e)
    (γ : b3_SmoothLoop ℂ C) : b3_SmoothLoop ℂ D :=
  ⟨e ∘ γ.1, γ.2.1.comp e, he.comp γ.2.2⟩

example {C D : Type} [TopologicalSpace C] [TopologicalSpace D]
    [ChartedSpace ℂ C] [ChartedSpace ℂ D] (e : C → D) (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e)
    (γ : b3_SmoothLoop ℂ C) (t : ℝ) : (pushLoop e he γ).1 t = e (γ.1 t) := rfl

attribute [local instance] b3Forms_isManifold_real in
/-- Every pair of integral classes on a compact Riemann surface has transverse `C¹`
representatives.
Source: `b6m_smooth_loopClass_surjective`, `b3Rest_exists_transverse` and `b6m_period_comparison`;
Guillemin–Pollack, *Differential Topology*, Ch. 2 §3 (transversality). -/
public theorem exists_transverse_representatives {C : Type} [TopologicalSpace C]
    [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (u v : b6m_H1 C) :
    ∃ α β : b3_SmoothLoop ℂ C,
      b6m_loopClass C α = u ∧ b6m_loopClass C β = v ∧ b3_Transverse ℂ α β := by
  obtain ⟨α, rfl⟩ := b6m_smooth_loopClass_surjective C u
  obtain ⟨δ, rfl⟩ := b6m_smooth_loopClass_surjective C v
  obtain ⟨β, htr, hper⟩ := b3Rest_exists_transverse (E := ℂ) (C := C) (Module.finrank_self ℂ) α δ
  obtain ⟨P, hP⟩ := b6m_period_comparison C
  refine ⟨α, β, rfl, P.injective ?_, htr⟩
  rw [hP, hP]
  exact Subtype.ext hper

/-- An oriented `C¹` homeomorphism matches every pair of integral classes with transverse
representatives whose crossings it differentiates with preserved orientation sign.
Source: `exists_transverse_representatives` and `pushLoop`; Guillemin–Pollack, *Differential
Topology*, Ch. 3 §3 (oriented intersection numbers under orientation-preserving maps). -/
public theorem matched_of_isOrientedC1 {C D : Type} [TopologicalSpace C] [TopologicalSpace D]
    [ChartedSpace ℂ C] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ, ℂ) ω C]
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (e : C ≃ₜ D) (he : IsOrientedC1 e) (u v : b6m_H1 C) :
    ∃ (α β : b3_SmoothLoop ℂ C) (α' β' : b3_SmoothLoop ℂ D),
      b6m_loopClass C α = u ∧
      b6m_loopClass C β = v ∧
      (∀ t : ℝ, e (α.1 t) = α'.1 t) ∧
      (∀ t : ℝ, e (β.1 t) = β'.1 t) ∧
      b3_Transverse ℂ α β ∧
      (∀ s t : ℝ, α.1 s = β.1 t →
        MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (α.1 s) ∧
        ∀ a d : ℂ, SignType.sign (b3_orient ℂ
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (α.1 s) a)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (α.1 s) d)) =
            SignType.sign (b3_orient ℂ a d)) := by
  obtain ⟨α, β, hα, hβ, htr⟩ := exists_transverse_representatives u v
  refine ⟨α, β, pushLoop e he.1 α, pushLoop e he.1 β, hα, hβ, fun _ ↦ rfl, fun _ ↦ rfl, htr, ?_⟩
  intro s _ _
  exact ⟨he.1.mdifferentiableAt one_ne_zero, he.2 (α.1 s)⟩

/-- The family form: if every move of a family of curves has the integral homology action of an
oriented `C¹` homeomorphism, then every move has an oriented representative with matched
transverse representatives. This is the shape of the body of
`MarkedFullBaseAmbientFlat.HasMatchedCrossings` (an existential representative with the same
`H₁` action), not the `hgeom` binder of
`CommonPrymVariation.curvePeriod_flat_of_transverseIntersection`, which fixes `move p` itself; main's
proof of `flat_of_matchedCrossings` re-chooses the move per path to bridge the two.
Source: `matched_of_isOrientedC1`. -/
public theorem matchedCrossings_of_orientedRepresentatives
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (move : ∀ {b c : B}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hrep : ∀ {b c : B} (p : Path.Homotopic.Quotient b c), ∃ e : (D b).C ≃ₜ (D c).C,
      b6m_H1Equiv e = b6m_H1Equiv (move p) ∧ IsOrientedC1 e)
    {b c : B} (p : Path.Homotopic.Quotient b c) :
    ∃ e : (D b).C ≃ₜ (D c).C,
      b6m_H1Equiv e = b6m_H1Equiv (move p) ∧
      ∀ u v : b6m_H1 (D b).C,
        ∃ (α β : b3_SmoothLoop ℂ (D b).C) (α' β' : b3_SmoothLoop ℂ (D c).C),
          b6m_loopClass (D b).C α = u ∧
          b6m_loopClass (D b).C β = v ∧
          (∀ t : ℝ, e (α.1 t) = α'.1 t) ∧
          (∀ t : ℝ, e (β.1 t) = β'.1 t) ∧
          b3_Transverse ℂ α β ∧
          (∀ s t : ℝ, α.1 s = β.1 t →
            MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (α.1 s) ∧
            ∀ a d : ℂ, SignType.sign (b3_orient ℂ
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (α.1 s) a)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (α.1 s) d)) =
                SignType.sign (b3_orient ℂ a d)) := by
  obtain ⟨e, hH1, he⟩ := hrep p
  exact ⟨e, hH1, matched_of_isOrientedC1 e he⟩

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMatchedCrossings
