module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoverMarking
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryVHSPullback
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry

@[expose] public section

/-! # The actual diagonal polarized variation -/
noncomputable section
open Manifold
open scoped ContDiff UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- The holomorphic diagonal into the retained polydisc.
Source: Schmid, Invent. Math. 22 (1973), §4 (diagonal restriction).
-/
def boundary_diagonalDisc (n : ℕ) : C(e1_punctured, boundary_punctured n) where
  toFun u := ⟨fun _ ↦ u.val, fun _ ↦ u.property⟩
  continuous_toFun := (continuous_pi fun _ ↦ continuous_subtype_val).subtype_mk _

/-- The diagonal is holomorphic in the specified manifold models.
Source: Griffiths, Periods of integrals III, §1.
-/
theorem boundary_diagonalDisc_holomorphic (n : ℕ) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) ω (boundary_diagonalDisc n) := by
  intro u
  apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (U := boundary_punctured n) (boundary_diagonalDisc n) _ _).mp
  have h : ContDiff ℂ ω (fun z : ℂ ↦ fun _ : Fin n ↦ z) := by fun_prop
  exact h.contMDiff.contMDiffAt.comp u contMDiff_subtype_val.contMDiffAt

/-- The simultaneous exponential restricts to E1's exponential on the diagonal.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
theorem boundary_diagonalDisc_cover (n : ℕ) (z : ℍ) :
    boundary_cover n (fun _ ↦ z) = boundary_diagonalDisc n (e1_cover z) := rfl

/-- The diagonal VHS is the literal holomorphic inverse image, including its form
and effective filtration, on the whole rational complexification.
Source: Griffiths, Periods of integrals III, §1; Schmid, §4.
-/
def boundary_diagonalVHS {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) :
    d1_PolarizedVHS ℂ e1_punctured :=
  boundary_pullbackVHS V hw h0 (boundary_diagonalDisc n)
    (boundary_diagonalDisc_holomorphic n)

/-- The diagonal lifted filtration is E1's period map with the same reference marking.
Source: Schmid, Invent. Math. 22 (1973), §4, inverse-transport convention.
-/
theorem boundary_diagonal_period {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (z₀ z : ℍ) (p : ℤ) :
    boundary_lifted V (fun _ ↦ z₀) (fun _ ↦ z) p =
      e1_periodMap (boundary_diagonalVHS V hw h0) z₀ z p := by
  letI := boundary_simplyConnected_pi (fun _ : Fin n ↦ ℍ)
  let γ := (PathConnectedSpace.somePath z z₀).map
    (continuous_pi (fun _ : Fin n ↦ continuous_id))
  have hp := SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath (fun _ : Fin n ↦ z) (fun _ ↦ z₀)) γ
  have he : Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath (fun _ : Fin n ↦ z) (fun _ ↦ z₀)).map
        (boundary_cover n).continuous) =
      (Path.Homotopic.Quotient.mk
        ((PathConnectedSpace.somePath z z₀).map e1_cover.continuous)).map
          (boundary_diagonalDisc n) := by
    rw [← Path.Homotopic.Quotient.mk_map]
    exact Quotient.sound (hp.map (boundary_cover n))
  unfold boundary_lifted e1_periodMap e1_liftTransport
  change (V.F p _).map _ = ((V.F p _).map
    (LinearEquiv.baseChange ℚ ℂ _ _ ((V.L.pullback (boundary_diagonalDisc n)).transport
      (Path.Homotopic.Quotient.mk
        ((PathConnectedSpace.somePath z z₀).map e1_cover.continuous)))).toLinearMap)
  rw [he, d1_LocalSystem.pullback_transport]
  rfl

end HodgeLean.Foundations.Program
