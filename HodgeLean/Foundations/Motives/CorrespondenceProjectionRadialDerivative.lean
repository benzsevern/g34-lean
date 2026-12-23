module

public import HodgeLean.Foundations.Motives.CorrespondenceDifferentiableChartOrientation
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCharts

@[expose] public section

/-! # Actual radial normal-coordinate derivatives for projection slices -/
noncomputable section
open AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual overall chart compression followed by the original normal-disk
compression has an injective complex derivative at its original zero parameter.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4. -/
theorem projection_radial_normal_derivative_injective
    (n p : ℕ) (a : Fin n → ℂ) (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    let A := a3b5_appendCoordinatesEquiv n p
    let b := OpenPartialHomeomorph.univBall (Fin.append a (0 : Fin p → ℂ)) δ
    let k := OpenPartialHomeomorph.univBall (0 : Fin p → ℂ) ρ
    ∃ T : (Fin (n + p) → ℂ) →L[ℂ] (Fin (n + p) → ℂ), Function.Injective T ∧
      HasFDerivAt (fun v => A ((A.symm (b v)).1, k (A.symm (b v)).2)) T 0 := by
  let A := a3b5_appendCoordinatesEquiv n p
  let b := OpenPartialHomeomorph.univBall (Fin.append a (0 : Fin p → ℂ)) δ
  let k := OpenPartialHomeomorph.univBall (0 : Fin p → ℂ) ρ
  let Lδ : (Fin (n + p) → ℂ) →L[ℂ] (Fin (n + p) → ℂ) :=
    (δ : ℂ) • ContinuousLinearMap.id ℂ (Fin (n + p) → ℂ)
  let Lρ : (Fin p → ℂ) →L[ℂ] (Fin p → ℂ) :=
    (ρ : ℂ) • ContinuousLinearMap.id ℂ (Fin p → ℂ)
  let D := (ContinuousLinearMap.id ℂ (Fin n → ℂ)).prodMap Lρ
  let T := A.toContinuousLinearMap.comp (D.comp (A.symm.toContinuousLinearMap.comp Lδ))
  have hb : HasFDerivAt b Lδ (0 : Fin (n + p) → ℂ) :=
    (piHasFDerivAt_iff_normed (n + p) _ Lδ 0).mp
      (hasFDerivAt_univBall_complex (n + p) (Fin.append a 0) δ hδ)
  have hk : HasFDerivAt k Lρ (0 : Fin p → ℂ) :=
    (piHasFDerivAt_iff_normed p _ Lρ 0).mp (hasFDerivAt_univBall_complex p 0 ρ hρ)
  have hcenter : A.symm (b 0) = (a, (0 : Fin p → ℂ)) := by
    rw [show b 0 = Fin.append a 0 from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact A.symm_apply_apply (a, 0)
  have hp : HasFDerivAt (Prod.map id k) D (a, (0 : Fin p → ℂ)) :=
    HasFDerivAt.prodMap (a, (0 : Fin p → ℂ)) (hasFDerivAt_id a) hk
  have hp' : HasFDerivAt (Prod.map id k) D (A.symm (b 0)) := by rw [hcenter]; exact hp
  have hpre := A.symm.hasFDerivAt.comp 0 hb
  have hpost := A.hasFDerivAt.comp 0 (hp'.comp 0 hpre)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hLρ : Function.Injective Lρ := by
    intro u v huv
    apply smul_right_injective (Fin p → ℂ) hρc
    simpa only [Lρ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply] using huv
  have hLδ : Function.Injective Lδ := by
    intro u v huv
    apply smul_right_injective (Fin (n + p) → ℂ) hδc
    simpa only [Lδ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply] using huv
  have hD : Function.Injective D := by
    intro u v huv
    apply Prod.ext
    · change (D u).1 = (D v).1
      exact congrArg Prod.fst huv
    · exact hLρ (congrArg Prod.snd huv)
  refine ⟨T, ?_, ?_⟩
  · intro u v huv
    apply hLδ
    apply A.symm.injective
    apply hD
    apply A.injective
    exact huv
  · exact hpost

end HodgeLean.Foundations.Motives
