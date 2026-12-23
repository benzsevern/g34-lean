module

public import HodgeLean.Foundations.Program.G34Native.FactorRootRationalCharacters
public import HodgeLean.Foundations.Program.G34Native.FactorScalarCupBilinear

@[expose] public section

/-! # Rational projections of the original root cocycles -/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {r : ℕ} (g : Fin r → PrintedReflectionGroup)

/-- Any rational-linear projection of the root coordinate is a scalar cocycle.
Source: Hatcher, Algebraic Topology, §3.1; naturality in the coefficient module. -/
theorem printedRootProjection_cocycle (f : ParabolicK →ₗ[ℚ] ℚ)
    (c : hg_eqCocycles printedParabolicRepresentation g) :
    hg2_delta1 ℚ ℚ g (fun e => f (printedRootFunctional (c.1 e))) = 0 := by
  ext τ
  have hc := congrFun ((Submodule.mem_inf.mp c.property).2) τ
  change c.1 (hg_face0 g τ) - c.1 (hg_face1 τ) + c.1 (hg_face2 τ) = 0 at hc
  have h := congrArg (fun v => f (printedRootFunctional v)) hc
  simp only [map_add, map_sub, map_zero] at h
  change f (printedRootFunctional (c.1 (hg2_face0 g τ))) -
    f (printedRootFunctional (c.1 (hg2_face1 τ))) +
    f (printedRootFunctional (c.1 (hg2_face2 τ))) = 0
  rcases τ with ⟨i, x⟩ | ⟨i, x⟩ <;>
    simpa only [hg_face0, hg_face1, hg_face2, hg2_face0, hg2_face1, hg2_face2] using h

/-- Projection of the original root character agrees with cycle evaluation of
that same projected cochain, with coefficient one.
Source: Hatcher, Algebraic Topology, §3.1; G34 v1.5, Proposition 7.1. -/
theorem printedRootProjection_cycle (f : ParabolicK →ₗ[ℚ] ℚ)
    (c : hg_eqCocycles printedParabolicRepresentation g)
    (z : LinearMap.ker (hg2_bd1 ℤ g)) :
    scalarCycleEvaluation g (fun e => f (printedRootFunctional (c.1 e))) z =
      f (printedRootCharacter g (Submodule.Quotient.mk c) (Submodule.Quotient.mk z)) := by
  change z.1.sum (fun e n => (n : ℚ) * f (printedRootFunctional (c.1 e))) =
    f (printedRootFunctional (hg6_evalVec printedParabolicRepresentation g c (Submodule.Quotient.mk z)))
  rw [hg6_evalVec_mk]
  simp only [hg6_pairVec, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_smul, Int.cast_smul_eq_zsmul, map_zsmul, zsmul_eq_mul]

end HodgeLean.Foundations.Program.G34Native
