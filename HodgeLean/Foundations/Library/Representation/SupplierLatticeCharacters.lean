module

public import HodgeLean.Foundations.Library.Representation.SupplierSplitCharacters

@[expose] public section

/-! Determinant characters for actual commuting group actions. -/

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

variable {G U : Type} [Group G] [Fintype G] [Group U]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A commuting action acts on the multiplicity spaces of the same retained module.
Source: Serre, Linear Representations of Finite Groups, §2.6; G34 v1.5, §4.2. -/
def supplierMultiplicityRepresentation (σ : FDRep ℂ G) (ρ : Representation ℂ G V)
    (α : Representation ℂ U V)
    (hc : ∀ u, α u ∈ Subalgebra.centralizer ℂ (Set.range ρ)) :
    Representation ℂ U (rfd_mult σ ρ) where
  toFun u := rfd_multAct σ ρ (α u) (hc u)
  map_one' := by
    ext φ x
    change α 1 ((φ : σ →ₗ[ℂ] V) x) = (φ : σ →ₗ[ℂ] V) x
    rw [map_one, Module.End.one_apply]
  map_mul' u v := by
    ext φ x
    change α (u * v) ((φ : σ →ₗ[ℂ] V) x) = α u (α v ((φ : σ →ₗ[ℂ] V) x))
    rw [map_mul, Module.End.mul_apply]

/-- The multiplicity determinant is a character of the actual commuting action group.
Source: G34 v1.5, §4.2, the characters eτ. -/
def supplierDeterminantCharacter (σ : FDRep ℂ G) (ρ : Representation ℂ G V)
    (α : Representation ℂ U V)
    (hc : ∀ u, α u ∈ Subalgebra.centralizer ℂ (Set.range ρ)) : U →* ℂˣ :=
  (LinearMap.det.comp (supplierMultiplicityRepresentation σ ρ α hc)).toHomUnits

omit [Fintype G] [FiniteDimensional ℂ V] in
/-- Its scalar value is the existing general multiplicity determinant.
Source: G34 v1.5, §4.2, definition of eτ. -/
theorem supplier_determinant_character_value (σ : FDRep ℂ G) (ρ : Representation ℂ G V)
    (α : Representation ℂ U V)
    (hc : ∀ u, α u ∈ Subalgebra.centralizer ℂ (Set.range ρ)) (u : U) :
    (supplierDeterminantCharacter σ ρ α hc u : ℂ) = rfd_det σ ρ (α u) (hc u) := rfl

section Split

variable {I K : Type*} [Fintype I] [Fintype K]

/-- Each integral/mod-two lattice vector is a character on the split determinant torus.
Source: G34 v1.5, §4.2, X*(T). -/
def supplierSplitCharacter (a : (I → ℤ) × (K → ZMod 2)) :
    ((I → ℂˣ) × (K → rootsOfUnity 2 ℂ)) →* ℂˣ where
  toFun t := supplierSplitValue a t.1 t.2
  map_one' := by simp [supplierSplitValue]
  map_mul' x y := by
    simp only [supplierSplitValue, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
      Subgroup.coe_mul, mul_zpow, mul_pow, Finset.prod_mul_distrib]
    ac_rfl

/-- Lattice addition is the pointwise product of the split characters.
Source: G34 v1.5, §4.2, the character group law. -/
def supplierSplitCharacterMap : Multiplicative ((I → ℤ) × (K → ZMod 2)) →*
    (((I → ℂˣ) × (K → rootsOfUnity 2 ℂ)) →* ℂˣ) where
  toFun a := supplierSplitCharacter (Multiplicative.toAdd a)
  map_one' := by ext t; simp [supplierSplitCharacter, supplierSplitValue]
  map_mul' a b := by
    ext t
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      (supplier_split_value_add (Multiplicative.toAdd a) (Multiplicative.toAdd b) t.1 t.2)

/-- The map to split characters is injective, so its torsion coordinate is faithful.
Source: G34 v1.5, §4.2, independent determinant characters. -/
theorem supplier_split_character_map_injective :
    Function.Injective (supplierSplitCharacterMap (I := I) (K := K)) := by
  intro a b hab
  apply Multiplicative.toAdd.injective
  apply supplier_split_value_injective
  funext t s
  exact congrArg (fun f => f (t, s)) hab

end Split

#print axioms supplier_determinant_character_value
#print axioms supplier_split_character_map_injective

end HodgeLean.Foundations.Program.G34Native
