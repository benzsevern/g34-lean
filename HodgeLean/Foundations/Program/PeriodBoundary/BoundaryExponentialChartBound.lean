module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryExponentialChartContinuity
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCellNeighbourhood

@[expose] public section

/-! # Uniform bounds for small exponential perturbations in a fixed chart -/
noncomputable section
open Module Set Filter Topology Metric
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
open HodgeBlocks
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

/-- Small nilpotent matrices acting on small cell coordinates stay in the
same cell with any prescribed positive coordinate bound, whenever the
perturbed flag belongs to the retained compact dual.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.14)--(8.16);
joint continuity of the exponential action and the big-cell embedding. -/
theorem boundary_exp_cell_bound
    (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)
    (hQ : Q.Nondegenerate) (hs : ∀ x y, Q x y = (-1 : ℚ) ^ n * Q y x)
    {G₀ C : d1b_Flag V} (h₀ : G₀ ∈ d1b_CompactDual n Q f)
    (hC : C ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C)
    (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : MatV) (Y : d1b_nilCoord Q C),
      IsNilpotent ((d1b_endCoord V).symm a) → ‖a‖ < δ → ‖Y‖ < δ →
      (fun p ↦ (d1b_cell G₀ (Y : _) p).map (e1_expNil ((d1b_endCoord V).symm a))) ∈
        d1b_CompactDual n Q f →
      ∃ Z : d1b_nilCoord Q C, ‖Z‖ < r ∧ d1b_cell G₀ (Z : _) =
        fun p ↦ (d1b_cell G₀ (Y : _) p).map (e1_expNil ((d1b_endCoord V).symm a)) := by
  obtain ⟨U, hU, hb⟩ := boundary_cell_bounded_neighbourhood n Q f hQ hs h₀ hC ho r hr
  let a₀ : {a : MatV // IsNilpotent ((d1b_endCoord V).symm a)} :=
    ⟨0, by simpa using (isNilpotent_zero : IsNilpotent (0 : Module.End ℂ (ℂ ⊗[ℚ] V)))⟩
  let t₀ := (a₀, (0 : d1b_nilCoord Q C))
  let F := fun t : {a : MatV // IsNilpotent ((d1b_endCoord V).symm a)} × d1b_nilCoord Q C ↦
    (fun p ↦ (d1b_cell G₀ (t.2 : _) p).map
      (e1_expNil ((d1b_endCoord V).symm t.1.val)) : d1b_Flag V)
  have hF : Continuous (Y := d1b_Flag V) F := boundary_continuous_exp_cell hC G₀
  have hz : F t₀ = G₀ := by
    funext p
    simp [F, t₀, a₀, d1b_cell, PeriodDomainGeometryGeo_expNil_zero, Module.End.one_eq_id]
  have hev : ∀ᶠ t in 𝓝 t₀, F t ∈ U := hF.continuousAt.eventually (hz.symm ▸ hU)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, ?_⟩
  intro a Y ha haδ hYδ hmem
  apply hb _ (hd (y := (⟨a, ha⟩, Y)) ?_) hmem
  change max (dist a 0) (dist Y 0) < δ
  simpa only [dist_zero_right, max_lt_iff] using And.intro haδ hYδ

#print axioms boundary_exp_cell_bound
end HodgeLean.Foundations.Program
