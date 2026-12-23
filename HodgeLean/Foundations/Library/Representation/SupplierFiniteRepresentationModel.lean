module

public import HodgeLean.Papers.PapersSupplyDefs

/-! Finite coordinate models retaining characters across carrier universes. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Express a finite-dimensional representation on its finite coordinate space to obtain
 an FDRep at the scalar field universe.
Source: Mathlib, Module.finBasis and LinearEquiv.conj. -/
def supplierFiniteRepresentationModel {k G W : Type*} [Field k] [Monoid G]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (ρ : Representation k G W) :
    FDRep k G := by
  let e := (Module.finBasis k W).equivFun
  let σ : Representation k G (Fin (Module.finrank k W) → k) :=
    { toFun := fun g => e.conjRingEquiv (ρ g)
      map_one' := by rw [map_one, map_one]
      map_mul' := fun g h => by rw [map_mul, map_mul] }
  exact FDRep.of σ

/-- Passing to finite coordinates retains the original character, including its convention.
Source: Mathlib, LinearMap.trace_conj'. -/
theorem supplier_finiteRepresentationModel_character {k G W : Type*} [Field k] [Monoid G]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (ρ : Representation k G W) (g : G) :
    (supplierFiniteRepresentationModel ρ).character g = ρ.character g := by
  change LinearMap.trace k (Fin (Module.finrank k W) → k)
    (((Module.finBasis k W).equivFun).conj (ρ g)) = LinearMap.trace k W (ρ g)
  exact LinearMap.trace_conj' _ _

end HodgeLean.Foundations.Program.G34Native
