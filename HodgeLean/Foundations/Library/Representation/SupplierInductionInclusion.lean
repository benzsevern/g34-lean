module

public import HodgeLean.Foundations.Library.Representation.SupplierInductionTransitivity

/-! Transitivity in the internal-to-ambient subgroup convention. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers

/-- Induction respects equality of its subgroup domain.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_induction_subgroup_congr {k G : Type*} [Field k]
    [Group G] [Fintype G] (J K : Subgroup G) [iJ : Fintype J] [iK : Fintype K]
    (h : J = K) (ψ : K → k) (g : G) :
    papersIndCF J (fun z => ψ (MulEquiv.subgroupCongr h z)) g = papersIndCF K ψ g := by
  subst K
  have hi : iJ = iK := Subsingleton.elim _ _
  cases hi
  rfl

/-- Transitivity after mapping an internal subgroup into the ambient group.
Source: Serre, Linear Representations of Finite Groups, §7.2, Theorem 12. -/
theorem supplier_induction_map_subtype {k G : Type*} [Field k] [CharZero k]
    [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    (J : Subgroup H) [Fintype J] [Fintype (J.map H.subtype)]
    [Fintype ((J.map H.subtype).subgroupOf H)] (ψ : J → k) (g : G) :
    papersIndCF H (papersIndCF J ψ) g =
      papersIndCF (J.map H.subtype)
        (fun z => ψ ((J.equivMapOfInjective H.subtype H.subtype_injective).symm z)) g := by
  classical
  let K := J.map H.subtype
  let eJ : J ≃* K := J.equivMapOfInjective H.subtype H.subtype_injective
  have hKH : K ≤ H := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have heq : K.subgroupOf H = J := by
    ext h
    exact Subgroup.mem_map_iff_mem H.subtype_injective
  let ψK : K → k := fun z => ψ (eJ.symm z)
  have hi : (fun z : K.subgroupOf H => ψK (Subgroup.subgroupOfEquivOfLe hKH z)) =
      (fun z => ψ (MulEquiv.subgroupCongr heq z)) := by
    funext z
    change ψ (eJ.symm (Subgroup.subgroupOfEquivOfLe hKH z)) = _
    apply congrArg ψ
    apply eJ.injective
    rw [eJ.apply_symm_apply]
    apply Subtype.ext
    rfl
  have hind : papersIndCF (K.subgroupOf H)
      (fun z => ψK (Subgroup.subgroupOfEquivOfLe hKH z)) = papersIndCF J ψ := by
    rw [hi]
    funext h
    exact supplier_induction_subgroup_congr _ _ heq ψ h
  rw [← hind]
  exact supplier_induction_transitivity K H hKH ψK g

end HodgeLean.Foundations.Program.G34Native
