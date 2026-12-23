module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProductCover
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedPeriod

@[expose] public section


/-!
# Analytic charts for the simultaneous cover

Realize both finite products as open subsets of complex vector spaces, retaining the
coordinate exponential. This avoids a change to D1's manifold model.
-/
noncomputable section
open Manifold
open scoped ContDiff UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- The product upper half-plane as an open subset of complex coordinate space.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
def boundary_upperChart (n : ℕ) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨{z | ∀ i, 0 < (z i).im}, by
    simpa only [Set.ofPred_forall, Function.comp_apply, Set.setOf_and] using isOpen_iInter_of_finite (fun i : Fin n ↦
      isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply i)))⟩

/-- The punctured polydisc in the same coordinate order.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
def boundary_puncturedChart (n : ℕ) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨{u | ∀ i, 0 < ‖u i‖ ∧ ‖u i‖ < 1}, by
    simpa only [Set.ofPred_forall, Function.comp_apply, Set.setOf_and] using isOpen_iInter_of_finite (fun i : Fin n ↦
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply i))).inter
        (isOpen_lt (continuous_norm.comp (continuous_apply i)) continuous_const))⟩

/-- The coordinatewise identification with the topological product cover.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
def boundary_upperChart_homeomorph (n : ℕ) : boundary_upperChart n ≃ₜ (Fin n → ℍ) where
  toFun z i := ⟨z.val i, z.property i⟩
  invFun z := ⟨fun i ↦ (z i : ℂ), fun i ↦ (z i).im_pos⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i ↦
    UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
      ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := (continuous_pi fun i ↦
    UpperHalfPlane.continuous_coe.comp (continuous_apply i)).subtype_mk _

/-- The analytic cover chart is simply connected, with the retained product identification.
Source: Hatcher, *Algebraic Topology*, Proposition 1.12; Schmid, §4.
-/
theorem boundary_upperChart_simplyConnected (n : ℕ) :
    SimplyConnectedSpace (boundary_upperChart n) := by
  letI := boundary_productCover_simplyConnected (Fin n)
  exact (boundary_upperChart_homeomorph n).toHomotopyEquiv.simplyConnectedSpace

/-- The specified simultaneous exponential map in complex manifold charts.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
def boundary_chartCover (n : ℕ) : C(boundary_upperChart n, boundary_puncturedChart n) where
  toFun z := ⟨fun i ↦ Function.Periodic.qParam 1 (z.val i),
    fun i ↦ e1_qParam_mem ⟨z.val i, z.property i⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hcoord : Continuous (fun z : boundary_upperChart n ↦ z.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    unfold Function.Periodic.qParam
    exact Complex.continuous_exp.comp ((continuous_const.mul hcoord).div_const _)

/-- The retained simultaneous covering projection is holomorphic in all coordinates.
Source: Schmid, Invent. Math. 22 (1973), §4; the exponential is entire.
-/
theorem boundary_chartCover_holomorphic (n : ℕ) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (boundary_chartCover n) := by
  intro z
  have h : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (Subtype.val ∘ boundary_chartCover n) z := by
    have h1 : ContDiff ℂ ω (fun w : Fin n → ℂ ↦
        fun i ↦ Complex.exp (2 * Real.pi * Complex.I * w i / (1 : ℝ))) := by
      fun_prop
    exact h1.contMDiff.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (U := boundary_puncturedChart n) (boundary_chartCover n) _ _).mp h

/-- The actual marked Hodge filtration is holomorphic on the simultaneous cover.
Source: Griffiths III, Publ. Math. IHÉS 38 (1970), §1; Schmid, §4 before (4.12).
-/
theorem boundary_polydisc_liftedPeriod_holomorphic (n : ℕ)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_puncturedChart n))
    (z₀ : boundary_upperChart n) (p : ℤ) :
    letI := boundary_upperChart_simplyConnected n
    d1_IsHolomorphicFamilyOn (Fin n → ℂ)
      (fun z ↦ boundary_liftedPeriod V (boundary_chartCover n) z₀ z p) Set.univ := by
  letI := boundary_upperChart_simplyConnected n
  letI : LocallyPathConnectedSpace (boundary_upperChart n) :=
    ChartedSpace.locallyPathConnectedSpace (Fin n → ℂ) _
  exact boundary_liftedPeriod_holomorphic V _ (boundary_chartCover_holomorphic n) z₀ p

end HodgeLean.Foundations.Program
