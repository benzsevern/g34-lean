module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import HodgeLean.Papers.WeilTransferDefs
import Mathlib.Analysis.Convex.Contractible
import HodgeLean.Papers.WeilTransfer

@[expose] public section

open HodgeLean.Papers

namespace HodgeLean.Foundations.Program

theorem wtr_domain_simplyConnectedSpace_aux (n : ℕ) : SimplyConnectedSpace (wtr_Domain n) := by
  change SimplyConnectedSpace ↥(wtr_Domain n : Set (Fin (n ^ 2) → ℂ))
  rw [wtr_domain_coe]
  have hzero : (0 : Fin (n ^ 2) → ℂ) ∈ wtr_periodSet n := by
    rw [← wtr_domain_coe]
    exact wtr_zero_mem n
  letI : ContractibleSpace ↥(wtr_periodSet n) :=
    (wtr_periodSet_convex n).contractibleSpace ⟨0, hzero⟩
  exact SimplyConnectedSpace.ofContractible ↥(wtr_periodSet n)

theorem exists_transportFrame_aux
    {R : Type*} [Semiring R]
    {B : Type*} [TopologicalSpace B] [SimplyConnectedSpace B] (b₀ : B)
    (A V : B → Type*)
    [∀ m, AddCommMonoid (A m)] [∀ m, Module R (A m)]
    [∀ m, AddCommMonoid (V m)] [∀ m, Module R (V m)]
    (ι : ∀ m, A m ≃ₗ[R] V m)
    (τ : ∀ {m m' : B}, Path.Homotopic.Quotient m m' → V m ≃ₗ[R] V m')
    (S : ∀ m, Submodule R (A m))
    (hflat : ∀ m (γ : Path.Homotopic.Quotient m b₀),
      (S m).map ((ι m).trans (τ γ)).toLinearMap =
        (S b₀).map (ι b₀).toLinearMap) :
    ∃ (φ : ∀ m, A m ≃ₗ[R] V b₀) (W : Submodule R (V b₀)),
      (∀ m (γ : Path.Homotopic.Quotient m b₀), φ m = (ι m).trans (τ γ)) ∧
      ∀ m, (S m).map (φ m).toLinearMap = W := by
  let γ₀ (m : B) : Path.Homotopic.Quotient m b₀ :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath m b₀)
  refine ⟨fun m ↦ (ι m).trans (τ (γ₀ m)), (S b₀).map (ι b₀).toLinearMap, ?_, ?_⟩
  · intro m γ
    exact congrArg (fun δ : Path.Homotopic.Quotient m b₀ ↦ (ι m).trans (τ δ))
      (Subsingleton.elim (γ₀ m) γ)
  · intro m
    exact hflat m (γ₀ m)

#print axioms wtr_domain_simplyConnectedSpace_aux
#print axioms exists_transportFrame_aux

end HodgeLean.Foundations.Program
