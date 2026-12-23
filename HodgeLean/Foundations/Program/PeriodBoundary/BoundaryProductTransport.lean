module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateMonodromy
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section

/-! # Ordered coordinate factorization of product transport -/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program

/-- A product loop is the ordered product of its single-coordinate loops.
Source: Hatcher, Algebraic Topology, Proposition 1.12.
-/
theorem boundary_product_loop_factorization {X : Type*} [TopologicalSpace X]
    (n : ℕ) (b : Fin n → X)
    (γ : ∀ i, Path.Homotopic.Quotient (b i) (b i)) :
    (List.ofFn fun i : Fin n ↦
      FundamentalGroup.fromPath (boundary_coordinateLoop b γ i)).prod =
      FundamentalGroup.fromPath (Path.Homotopic.pi γ) := by
  classical
  have hp : ∀ k, FundamentalGroup.map ⟨_, continuous_apply k⟩ b
      ((List.ofFn fun i : Fin n ↦
        FundamentalGroup.fromPath (boundary_coordinateLoop b γ i)).prod) =
      FundamentalGroup.fromPath (γ k) := by
    intro k
    rw [map_list_prod, List.map_ofFn]
    have he : (fun i : Fin n ↦ FundamentalGroup.map ⟨_, continuous_apply k⟩ b
        (FundamentalGroup.fromPath (boundary_coordinateLoop b γ i))) =
        (fun i ↦ if k = i then FundamentalGroup.fromPath (γ k) else 1) := by
      funext i
      change FundamentalGroup.fromPath (Path.Homotopic.proj k
        (boundary_coordinateLoop b γ i)) = _
      rw [boundary_coordinateLoop, Path.Homotopic.proj_pi]
      split_ifs <;> rfl
    simp only [Function.comp_def]
    rw [he]
    have hm : (List.ofFn fun i : Fin n ↦
        if k = i then FundamentalGroup.fromPath (γ k) else 1) =
        (List.ofFn id).map (fun i : Fin n ↦
          if k = i then FundamentalGroup.fromPath (γ k) else 1) := by
      rw [List.map_ofFn]
      rfl
    rw [hm]
    rw [List.prod_map_eq_pow_single k _ (by
      intro i hi _
      exact if_neg (Ne.symm hi))]
    rw [List.count_eq_one_of_mem (List.nodup_ofFn.mpr Function.injective_id)
      (by simp only [List.mem_ofFn]; exact ⟨k, rfl⟩), pow_one, if_pos rfl]
  apply End.ext
  have hpi := Path.Homotopic.pi_proj
    (FundamentalGroup.toPath ((List.ofFn fun i : Fin n ↦
      FundamentalGroup.fromPath (boundary_coordinateLoop b γ i)).prod))
  change FundamentalGroup.toPath _ = Path.Homotopic.pi γ
  rw [← hpi]
  congr 1
  funext k
  exact congrArg FundamentalGroup.toPath (hp k)

/-- Parallel transport of a product loop is the ordered product of coordinate transports.
Source: Schmid, Invent. Math. 22 (1973), §4; Hatcher, Proposition 1.12.
-/
theorem boundary_product_transport {X : Type*} [TopologicalSpace X]
    (n : ℕ) (L : d1_LocalSystem (Fin n → X)) (b : Fin n → X)
    (γ : ∀ i, Path.Homotopic.Quotient (b i) (b i)) :
    (List.ofFn fun i : Fin n ↦ boundary_coordinateT L b γ i).prod =
      (L.transport (Path.Homotopic.pi γ)).toLinearMap := by
  let ρ : FundamentalGroup (Fin n → X) b →* Module.End ℚ (L.fiber b) :=
    (ModuleCat.endRingEquiv (L.functor.obj (FundamentalGroupoid.mk b))).toMonoidHom.comp
      (L.functor.mapEnd (FundamentalGroupoid.mk b))
  have hρ : ∀ δ : Path.Homotopic.Quotient b b,
      ρ (FundamentalGroup.fromPath δ) = (L.transport δ).toLinearMap := by
    intro δ
    rfl
  have h := congrArg ρ (boundary_product_loop_factorization n b γ)
  rw [map_list_prod, List.map_ofFn] at h
  simpa only [Function.comp_def, hρ, boundary_coordinateT] using h

end HodgeLean.Foundations.Program
