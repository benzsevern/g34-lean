module

public import HodgeLean.Foundations.Program.G34Native.SmoothCapIntersectionProofs
public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveWindingPeriods
public import HodgeLean.Foundations.Program.CurveJacobianUnimodAlg
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cLoopRepresentatives

/-! # Surface Poincaré duality on `H₁`: every integral class is a cap with the fundamental class

Scope. Claimed, for a compact connected Riemann surface `T`:
* `exists_integral_cocycle_of_period_functional` (HD-1): every additive functional
  `λ : Λ_T → ℤ` on the period lattice is the evaluation of an integral singular `1`-cocycle on the
  actual singular cycles of smooth loops;
* `surface_cap_surjective` (HD-2): for a period comparison `P`, an intersection form `Q` and a
  pointwise normalized fundamental class `w`, every class `u : H₁(T; ℤ)` is `ψ ⌢ w` for an integral
  singular `1`-cocycle `ψ` (the shape of the `hdual` binder of
  `endpointLift_intersection_of_fundamentalClass`);
* `surface_cap_surjective_of_fundamentalClass`: the same with `P` and `Q` chosen from
  `b6m_period_comparison` and `b3_exists_intersectionForm`.
Not claimed: the instantiation at the selected curve (HD-3, FM-5a). -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Adapters
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- **HD-1.** Every integral functional on the period lattice of a compact connected Riemann
surface is the evaluation of an integral singular `1`-cocycle on smooth loop cycles: realize
`λ` as the real-period functional of a holomorphic form `θ` (`b3Unimod_exists_form`), then take the
winding cocycle of the circle-valued real primitive of `θ`
(`integralPrimitiveWinding_smoothLoop`).
Source: Forster, Lectures on Riemann Surfaces (GTM 81, 1981), §§19–21 (periods, the real primitive
of a form with integral periods); Hatcher, Algebraic Topology (2002), §3.1 (integral circle
cohomology); citation not checked against the text. -/
theorem exists_integral_cocycle_of_period_functional
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (l : b3_periodLattice ℂ T →+ ℤ) :
    ∃ κ : Simplicial.Cocycle ℤ (TopCat.toSSet.obj (TopCat.of T)) 1,
      ∀ γ : b3_SmoothLoop ℂ T,
        κ.1 (smoothLoopSingularCycle γ).1 = l (b3_latticePeriod ℂ T γ) := by
  obtain ⟨θ, hθ⟩ := b3Unimod_exists_form (E := ℂ) (C := T) (Module.finrank_self ℂ)
    ((Int.castAddHom ℝ).comp l)
  have hper : ∀ γ : b3_SmoothLoop ℂ T,
      (b3_period ℂ T γ θ).re = (l (b3_latticePeriod ℂ T γ) : ℝ) :=
    fun γ ↦ hθ (b3_latticePeriod ℂ T γ)
  have hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m :=
    fun γ ↦ ⟨_, hper γ⟩
  obtain ⟨p₀⟩ := (inferInstance : Nonempty T)
  refine ⟨circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) 0, fun γ ↦ ?_⟩
  have h := integralPrimitiveWinding_smoothLoop θ hint p₀ 0 γ
  rw [hper γ] at h
  exact_mod_cast h

set_option maxHeartbeats 400000 in
/-- **HD-2.** Surface Poincaré duality on `H₁`: on a compact connected Riemann surface with a
pointwise normalized fundamental class `w`, every integral class is the cap product of an integral
singular `1`-cocycle with `w`. The cocycle realizes `−Q(P u, ·)` on smooth loops (HD-1); the
cap-first intersection convention (`smooth_cap_intersection_aux`) then gives
`Q (P (ψ ⌢ w)) = Q (P u)` on all loop classes, and unimodularity of `Q`
(`b3_intersectionForm_bijective`) with injectivity of `P` gives `ψ ⌢ w = u`.
Source: Hatcher, Algebraic Topology (2002), §3.3, Theorem 3.30 (Poincaré duality) and the
cap-product naturality there; Farkas–Kra, Riemann Surfaces (2nd ed., 1992), Ch. III
(unimodular intersection form); citation not checked against the text. -/
theorem surface_cap_surjective
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (P : b6m_H1 T ≃ₗ[ℤ] b3_periodLattice ℂ T)
    (hP : ∀ γ : b3_SmoothLoop ℂ T,
      P (b6m_loopClass T γ) = b3_latticePeriod ℂ T γ)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ T))
    (hQ : b3_IsIntersectionForm ℂ Q)
    (w : Homology ℤ (TopCat.of T) 2)
    (hw : ∀ x : T,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x) :
    ∀ u : b6m_H1 T,
      ∃ (ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
        (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0),
        Simplicial.capHomologyMap ℤ 1 1 ψ hψ w = u := by
  intro u
  obtain ⟨κ, hκ⟩ := exists_integral_cocycle_of_period_functional (T := T)
    (-(Q (P u))).toAddMonoidHom
  refine ⟨κ.1, κ.2, ?_⟩
  apply P.injective
  apply (b3_intersectionForm_bijective (E := ℂ) (C := T) (Module.finrank_self ℂ) Q hQ).1
  refine LinearMap.ext fun μ ↦ ?_
  obtain ⟨a, rfl⟩ := P.surjective μ
  obtain ⟨γ, rfl⟩ := b6m_smooth_loopClass_surjective T a
  have hcap := smooth_cap_intersection_aux P.toLinearMap hP Q hQ w hw κ.1 κ.2
    (smoothLoopSingularCycle γ)
  rw [smoothLoopSingularCycle_class] at hcap
  change Q (P (Simplicial.capHomologyMap ℤ 1 1 κ.1 κ.2 w)) (P (b6m_loopClass T γ)) =
    -κ.1 (smoothLoopSingularCycle γ).1 at hcap
  rw [hcap, hκ γ, ← hP γ]
  simp

set_option maxHeartbeats 400000 in
/-- HD-2 with the period comparison and the intersection form chosen from `b6m_period_comparison`
and `b3_exists_intersectionForm`. Source: Hatcher, Algebraic Topology (2002), §3.3, Theorem 3.30
(Poincaré duality); citation not checked against the text. -/
theorem surface_cap_surjective_of_fundamentalClass
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (w : Homology ℤ (TopCat.of T) 2)
    (hw : ∀ x : T,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x) :
    ∀ u : b6m_H1 T,
      ∃ (ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
        (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0),
        Simplicial.capHomologyMap ℤ 1 1 ψ hψ w = u := by
  obtain ⟨P, hP⟩ := b6m_period_comparison T
  obtain ⟨Q, hQ⟩ := b3_exists_intersectionForm (E := ℂ) (C := T) (Module.finrank_self ℂ)
  exact surface_cap_surjective P hP Q hQ w hw

end HodgeLean.Foundations.Program.G34Native
