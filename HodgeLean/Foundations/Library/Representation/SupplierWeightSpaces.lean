module

public import HodgeLean.Papers.PapersSupplyDefs

/-! Joint weight subspaces used in elementary-group monomiality. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- The simultaneous eigenspace of a subgroup for a units-valued character.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
def supplierWeightSpace (ρ : Representation k G V) (A : Subgroup G) (χ : A →* kˣ) :
    Submodule k V :=
  ⨅ a : A, Module.End.eigenspace (ρ a) (χ a : k)

/-- Membership in a weight subspace retains the specified character value at every element.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_mem_weightSpace (ρ : Representation k G V) (A : Subgroup G)
    (χ : A →* kˣ) (v : V) :
    v ∈ supplierWeightSpace ρ A χ ↔ ∀ a : A, ρ a v = (χ a : k) • v := by
  simp only [supplierWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- Weight subspaces for different characters intersect trivially.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_weightSpace_disjoint (ρ : Representation k G V) (A : Subgroup G)
    (χ ψ : A →* kˣ) (hne : χ ≠ ψ) :
    Disjoint (supplierWeightSpace ρ A χ) (supplierWeightSpace ρ A ψ) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : A, χ a ≠ ψ a := by
    by_contra h
    push_neg at h
    exact hne (MonoidHom.ext h)
  rw [disjoint_iff_inf_le]
  intro v hv
  have hχ := (supplier_mem_weightSpace ρ A χ v).mp hv.1 a
  have hψ := (supplier_mem_weightSpace ρ A ψ v).mp hv.2 a
  have hz : ((χ a : k) - (ψ a : k)) • v = 0 := by
    rw [sub_smul, ← hχ, ← hψ, sub_self]
  have hc : (χ a : k) - (ψ a : k) ≠ 0 :=
    sub_ne_zero.mpr (fun h => ha (Units.ext h))
  exact (smul_eq_zero.mp hz).resolve_left hc

/-- Conjugation of a subgroup character, with inverse conjugation on its argument.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
def supplierConjugateWeight (A : Subgroup G) [A.Normal] (χ : A →* kˣ) (g : G) :
    A →* kˣ :=
  χ.comp (MulAut.conjNormal g).symm.toMonoidHom

/-- An action operator carries a weight vector to the corresponding conjugated weight space.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_weightSpace_conjugate (ρ : Representation k G V)
    (A : Subgroup G) [A.Normal] (χ : A →* kˣ) (g : G) (v : V)
    (hv : v ∈ supplierWeightSpace ρ A χ) :
    ρ g v ∈ supplierWeightSpace ρ A (supplierConjugateWeight A χ g) := by
  apply (supplier_mem_weightSpace ρ A _ _).mpr
  intro a
  let b : A := (MulAut.conjNormal g).symm a
  have hb := (supplier_mem_weightSpace ρ A χ v).mp hv b
  have he : (a : G) * g = g * (b : G) := by
    simp only [b, MulAut.conjNormal_symm_apply]
    group
  have hact : ρ a (ρ g v) = ρ g (ρ b v) := by
    change (ρ (a : G) * ρ g) v = (ρ g * ρ (b : G)) v
    rw [← map_mul, ← map_mul, he]
  rw [hact, hb, map_smul]
  rfl

/-- Successive weight conjugations follow the ambient group product.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16. -/
theorem supplier_conjugateWeight_mul (A : Subgroup G) [A.Normal]
    (χ : A →* kˣ) (g h : G) :
    supplierConjugateWeight A (supplierConjugateWeight A χ h) g =
      supplierConjugateWeight A χ (g * h) := by
  ext a
  change (χ ((MulAut.conjNormal h).symm ((MulAut.conjNormal g).symm a)) : k) =
    (χ ((MulAut.conjNormal (g * h)).symm a) : k)
  apply congrArg (fun x : A => (χ x : k))
  apply Subtype.ext
  simp only [MulAut.conjNormal_symm_apply, mul_inv_rev]
  group

end HodgeLean.Foundations.Program.G34Native
