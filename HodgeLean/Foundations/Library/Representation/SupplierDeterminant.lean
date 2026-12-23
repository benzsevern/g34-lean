module

public import HodgeLean.Foundations.Library.Representation.RestrictionMultiplicity
public import HodgeLean.Foundations.Library.Representation.SupplierRealCharacters

@[expose] public section

/-! The supplier determinant comparison for a general finite group and symplectic module. -/

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open CategoryTheory HodgeLean.Papers

variable {G : Type} [Group G] [Fintype G]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {I K O : Type} [Fintype I] [Fintype K] [Fintype O]

/-- Evaluate integer and mod-two coordinates on the multiplicity determinants.
Source: G34 v1.5, §4.2, the display for X*(T) and the definition of a(χ). -/
def supplierCharacterValue
    (τ : I → FDRep ℂ G) (η : K → FDRep ℂ G) (ρ : Representation ℂ G V)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (a : (I → ℤ) × (K → ZMod 2)) : ℂ :=
  (∏ i, rfd_det (τ i) ρ u hu ^ a.1 i) *
    ∏ j, rfd_det (η j) ρ u hu ^ (a.2 j).val

/-- A full irreducible enumeration, arranged by the three form types, computes the
supplier determinant in the integral/mod-two coordinates. The ambient representation is ρ.
Source: G34 v1.5, §4.2; Serre, Linear Representations of Finite Groups, §§2.6, 13.2. -/
theorem supplier_induced_character
    (τ τbar : I → FDRep ℂ G) (η : K → FDRep ℂ G) (θ : O → FDRep ℂ G)
    (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ω.Nondegenerate) (hωalt : ω.IsAlt)
    (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (hτ : ∀ i, Simple (τ i)) (hτbar : ∀ i, Simple (τbar i))
    (hη : ∀ j, Simple (η j)) (hθ : ∀ j, Simple (θ j))
    (hbar : ∀ i g, (τbar i).character g = star ((τ i).character g))
    (hηsd : ∀ j g, (η j).character g = star ((η j).character g))
    (hθorth : ∀ j, rfd_indicator (θ j) = 1)
    (hdist : ∀ a b,
      Nonempty ((Sum.elim (Sum.elim τ τbar) (Sum.elim η θ) a) ≅
        (Sum.elim (Sum.elim τ τbar) (Sum.elim η θ) b)) → a = b)
    (hcov : ∀ σ : FDRep ℂ G, Simple σ → ∃ a,
      Nonempty (σ ≅ Sum.elim (Sum.elim τ τbar) (Sum.elim η θ) a))
    (H : Subgroup G) (χ : H →* ℂˣ)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (huω : ∀ x y, ω (u x) (u y) = ω x y) :
    LinearMap.det (rfd_eigenAct ρ H χ u hu) =
      supplierCharacterValue τ η ρ u hu (papersA τ τbar η H χ) := by
  let σ : ((I ⊕ I) ⊕ (K ⊕ O)) → FDRep ℂ G :=
    Sum.elim (Sum.elim τ τbar) (Sum.elim η θ)
  have hs : ∀ a, Simple (σ a) := by
    intro a
    rcases a with (i | i) | (j | j)
    · exact hτ i
    · exact hτbar i
    · exact hη j
    · exact hθ j
  rw [rfd_det_eigen σ ρ hs hdist hcov H χ u hu]
  simp only [σ, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    rfd_finrank_eigen_eq_papersMult]
  have hp : ∀ i, rfd_det (τbar i) ρ u hu * rfd_det (τ i) ρ u hu = 1 :=
    fun i => rfd_det_mul_dual ρ ω hω hωG _ _ (hτ i) (hbar i) u hu huω
  have hq : ∀ j, rfd_det (η j) ρ u hu ^ 2 = 1 := by
    intro j
    rw [sq]
    exact rfd_det_mul_dual ρ ω hω hωG _ _ (hη j) (hηsd j) u hu huω
  have ho : ∀ j, rfd_det (θ j) ρ u hu = 1 :=
    fun j => rfd_det_orthogonal ρ ω hω hωalt hωG _ (hθ j) (hθorth j) u hu huω
  simp only [ho, one_pow, Finset.prod_const_one, mul_one]
  unfold supplierCharacterValue
  congr 1
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change rfd_det (τ i) ρ u hu ^ papersMult H (τ i) χ *
      rfd_det (τbar i) ρ u hu ^ papersMult H (τbar i) χ =
      rfd_det (τ i) ρ u hu ^
        ((papersMult H (τ i) χ : ℤ) - papersMult H (τbar i) χ)
    rw [zpow_sub₀ (right_ne_zero_of_mul_eq_one (hp i)), zpow_natCast,
      zpow_natCast, div_eq_mul_inv, eq_inv_of_mul_eq_one_left (hp i), inv_pow]
  · apply Finset.prod_congr rfl
    intro j _
    change rfd_det (η j) ρ u hu ^ papersMult H (η j) χ =
      rfd_det (η j) ρ u hu ^ (papersMult H (η j) χ : ZMod 2).val
    rw [ZMod.val_natCast]
    conv_lhs => rw [← Nat.mod_add_div (papersMult H (η j) χ) 2,
      pow_add, pow_mul, hq j, one_pow, mul_one]

#print axioms supplier_induced_character

end HodgeLean.Foundations.Program.G34Native
