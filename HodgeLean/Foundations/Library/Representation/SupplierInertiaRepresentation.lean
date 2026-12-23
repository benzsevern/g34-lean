module

public import HodgeLean.Foundations.Library.Representation.SupplierWeightClifford
public import HodgeLean.Foundations.Library.Representation.SupplierIrreducibleSimple

/-! The actual representation of the inertia subgroup on a joint weight space. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory

/-- The inertia subgroup preserves the specified joint weight space.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
def supplierInertiaWeight {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (A : Subgroup G) [A.Normal] (χ : A →* kˣ) :
    Subrepresentation (ρ.comp (supplierWeightStabilizer A χ).subtype) where
  toSubmodule := supplierWeightSpace ρ A χ
  apply_mem_toSubmodule g v hv := by
    have hg : supplierConjugateWeight A χ (g : G) = χ := g.property
    have h := supplier_weightSpace_conjugate ρ A χ (g : G) v hv
    rwa [hg] at h

/-- The finite-dimensional inertia representation uses the literal joint weight subspace.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
abbrev supplierInertiaFDRep {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) (A : Subgroup G) [A.Normal] (χ : A →* kˣ) :
    FDRep k (supplierWeightStabilizer A χ) :=
  FDRep.of (supplierInertiaWeight V.ρ A χ).toRepresentation

/-- A nonzero inertia weight representation of a simple representation is irreducible.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_inertia_irreducible {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) :
    Representation.IsIrreducible (supplierInertiaWeight V.ρ A χ).toRepresentation := by
  classical
  let W := supplierWeightSpace V.ρ A χ
  let ρI := (supplierInertiaWeight V.ρ A χ).toRepresentation
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hbt : (⊥ : Subrepresentation ρI) ≠ ⊤ := by
    intro h
    have he : (⊥ : Submodule k W) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top he
  let _ : Nontrivial (Subrepresentation ρI) := nontrivial_of_ne _ _ hbt
  apply IsSimpleOrder.of_forall_eq_top
  intro S hSn
  have hnS : S.toSubmodule ≠ ⊥ := by
    intro h
    apply hSn
    apply Subrepresentation.toSubmodule_injective
    exact h
  let U : Submodule k V := S.toSubmodule.map W.subtype
  have hUW : U ≤ W := by
    rintro _ ⟨w, _, rfl⟩
    exact w.property
  have hUn : U ≠ ⊥ := by
    obtain ⟨w, hw, hwn⟩ := S.toSubmodule.ne_bot_iff.mp hnS
    intro h
    have hm : (w : V) ∈ U := ⟨w, hw, rfl⟩
    rw [h] at hm
    exact hwn (Subtype.ext ((Submodule.mem_bot k).mp hm))
  have hstable : ∀ g : supplierWeightStabilizer A χ, ∀ v ∈ U, V.ρ (g : G) v ∈ U := by
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨ρI g w, S.apply_mem_toSubmodule g hw, rfl⟩
  have heq := supplier_inertia_invariant_subspace V A χ U hUW hUn hstable
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.eq_top_iff'.mpr
  intro w
  have hm : (w : V) ∈ U := by rw [heq]; exact w.property
  obtain ⟨u, hu, hue⟩ := hm
  have huw : u = w := Subtype.ext hue
  exact huw ▸ hu

/-- The actual finite-dimensional inertia representation of a nonzero weight is simple.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_inertia_simple {k G : Type*} [Field k] [Group G]
    (V : FDRep k G) [Simple V] (A : Subgroup G) [A.Normal] (χ : A →* kˣ)
    (hn : supplierWeightSpace V.ρ A χ ≠ ⊥) : Simple (supplierInertiaFDRep V A χ) := by
  apply supplier_simple_of_irreducible
  exact supplier_inertia_irreducible V A χ hn

end HodgeLean.Foundations.Program.G34Native
