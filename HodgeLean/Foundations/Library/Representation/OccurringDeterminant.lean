module

public import HodgeLean.Foundations.Library.Representation.OccurringCharacterIndex
public import HodgeLean.Foundations.Library.Representation.RestrictionMultiplicity

@[expose] public section

/-! # Removing absent constituents from the actual determinant -/
noncomputable section
open CategoryTheory HodgeLean.Papers
namespace HodgeLean.Foundations
attribute [local instance] Classical.decEq Fintype.ofFinite
variable {G V : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A zero multiplicity space contributes the unit determinant, for every centralizer map.
Source: determinant on a zero dimensional space; Serre, §2.6. -/
theorem multiplicity_det_eq_one_of_rank_zero (σ : FDRep ℂ G)
    (ρ : Representation ℂ G V) (u : Module.End ℂ V)
    (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (h : Module.finrank ℂ (rfd_mult σ ρ) = 0) : rfd_det σ ρ u hu = 1 := by
  exact LinearMap.det_eq_one_of_finrank_eq_zero h _

/-- Deleting precisely the absent constituents preserves any weighted determinant product.
Source: Serre, §2.6; determinant on the zero multiplicity space. -/
theorem occurring_determinant_product (ρ : Representation ℂ G V)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (m : SimpleCharacterIndex G → ℕ) :
    (∏ i : SimpleCharacterIndex G, rfd_det (simpleCharacterRep G i) ρ u hu ^ m i) =
      ∏ i : OccurringCharacterIndex ρ, rfd_det (simpleCharacterRep G i.val) ρ u hu ^ m i.val := by
  classical
  have hsplit := Fintype.prod_subtype_mul_prod_subtype
    (fun i : SimpleCharacterIndex G =>
      0 < Module.finrank ℂ (rfd_mult (simpleCharacterRep G i) ρ))
    (fun i => rfd_det (simpleCharacterRep G i) ρ u hu ^ m i)
  have hz : (∏ i : {i : SimpleCharacterIndex G //
      ¬0 < Module.finrank ℂ (rfd_mult (simpleCharacterRep G i) ρ)},
      rfd_det (simpleCharacterRep G i.val) ρ u hu ^ m i.val) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [multiplicity_det_eq_one_of_rank_zero _ ρ u hu (Nat.eq_zero_of_not_pos i.property), one_pow]
  rw [hz, mul_one] at hsplit
  exact hsplit.symm

/-- The subgroup eigenspace determinant uses exactly the occurring simple characters.
Source: Serre, §§2.6, 7.1; `rfd_det_eigen`. -/
theorem occurring_eigen_determinant (ρ : Representation ℂ G V)
    (H : Subgroup G) (χ : H →* ℂˣ)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ)) :
    LinearMap.det (rfd_eigenAct ρ H χ u hu) =
      ∏ i : OccurringCharacterIndex ρ,
        rfd_det (simpleCharacterRep G i.val) ρ u hu ^ papersMult H (simpleCharacterRep G i.val) χ := by
  rw [rfd_det_eigen (simpleCharacterRep G) ρ (fun _ => inferInstance)
    (fun i j h => (simpleCharacterRep_iso_iff G i j).mp h) (simpleCharacterRep_covers G)]
  simp_rw [rfd_finrank_eigen_eq_papersMult]
  exact occurring_determinant_product ρ u hu _

end HodgeLean.Foundations
