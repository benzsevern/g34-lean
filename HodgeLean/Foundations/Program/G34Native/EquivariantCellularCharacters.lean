module

public import HodgeLean.Foundations.Program.PrymParabolicSaturatedComparison

@[expose] public section

/-! # Evaluation of equivariant cellular cohomology on integral cycles -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type} [Group G] [Field K] [Fintype ι] [DecidableEq ι]
  {r : ℕ} (σ : G →* Matrix ι ι K) (g : Fin r → G)

/-- Evaluation on integral homology before quotienting by coboundaries.
Source: Hatcher, Algebraic Topology, §3.1, universal coefficients;
Brown, Cohomology of Groups, Ch. III, §5. -/
def equivariantCocycleCharacters :
    hg_eqCocycles σ g →ₗ[K] (hg2_H1 ℤ g →ₗ[ℤ] (ι → K)) where
  toFun := hg6_evalVec σ g
  map_add' := hg6_evalVec_add σ g
  map_smul' := hg6_evalVec_smul σ g

/-- Evaluation descends through exactly the equivariant coboundaries.
Source: Hatcher, §3.1; `hg6_evalVec_eq_zero_of_mem`. -/
def equivariantCellularCharacters :
    hg_eqH1 σ g →ₗ[K] (hg2_H1 ℤ g →ₗ[ℤ] (ι → K)) :=
  Submodule.liftQ _ (equivariantCocycleCharacters σ g)
    (fun c hc => hg6_evalVec_eq_zero_of_mem σ g c hc)

/-- Evaluation of a class represented by the supplied cocycle uses coefficient one.
Source: the quotient evaluation construction. -/
theorem equivariantCellularCharacters_mk (c : hg_eqCocycles σ g) :
    equivariantCellularCharacters σ g (Submodule.Quotient.mk c) = hg6_evalVec σ g c := rfl

/-- The descended character retains the exact original deck action.
Source: Brown, Ch. III, §5; `hg6_evalVec_act`. -/
theorem equivariantCellularCharacters_act (c : hg_eqH1 σ g) (h : G)
    (z : hg2_H1 ℤ g) :
    equivariantCellularCharacters σ g c (hg2_H1act ℤ g h z) =
      σ h *ᵥ equivariantCellularCharacters σ g c z := by
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ c
  exact hg6_evalVec_act σ g c h z

/-- The evaluation of an equivariant cohomology class determines the class.
The invertible group order is the normalization needed to average a coboundary.
Source: Hatcher, §3.1; Brown, Ch. III, §5;
`hg6_mem_coboundaries_of_evalVec`. -/
theorem equivariantCellularCharacters_injective [Fintype G]
    (hp : (List.ofFn g).prod = 1) (hG : (Fintype.card G : K) ≠ 0) :
    Function.Injective (equivariantCellularCharacters σ g) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact hg6_mem_coboundaries_of_evalVec σ g hp hG c hx

#print axioms equivariantCocycleCharacters
#print axioms equivariantCellularCharacters
#print axioms equivariantCellularCharacters_mk
#print axioms equivariantCellularCharacters_act
#print axioms equivariantCellularCharacters_injective
end HodgeLean.Foundations.Program.G34Native
