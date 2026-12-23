module

public import HodgeLean.Papers.PapersSupplyDefs

/-! The abelian normal subgroup needed by the nilpotent monomiality argument. -/

@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open scoped commutatorElement

/-- A noncommutative nilpotent group contains a noncentral commutative normal subgroup.
Source: Serre, Linear Representations of Finite Groups, §8.5, proof of Theorem 16;
Mathlib, the strict upper central series and the cyclic-center-quotient criterion. -/
theorem supplier_nilpotent_normal_abelian {G : Type*} [Group G] [Group.IsNilpotent G]
    (hnc : ¬ IsMulCommutative G) :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ ¬ A ≤ Subgroup.center G := by
  classical
  have htwo : 2 ≤ Group.nilpotencyClass G := by
    by_contra h
    have hle : Group.nilpotencyClass G ≤ 1 := by omega
    let _ : CommGroup G := commGroupOfNilpotencyClass hle
    exact hnc inferInstance
  have h12 : Subgroup.upperCentralSeries G 1 < Subgroup.upperCentralSeries G 2 :=
    (Subgroup.upperCentralSeries.StrictMonoOn G)
      (by change 1 ≤ Group.nilpotencyClass G; omega) htwo (by decide)
  obtain ⟨x, hx2, hxn1⟩ := SetLike.exists_of_lt h12
  have hxnot : x ∉ Subgroup.center G := by
    rwa [Subgroup.upperCentralSeries_one] at hxn1
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hqx : q x ∈ Subgroup.center (G ⧸ Subgroup.center G) := by
    apply Subgroup.mem_center_iff.mpr
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) z
    have hxc : ⁅x, g⁆ ∈ Subgroup.center G := by
      have hc : ⁅x, g⁆ ∈ Subgroup.upperCentralSeries G 1 :=
        (Subgroup.mem_upperCentralSeries_succ_iff.mp hx2) g
      rwa [Subgroup.upperCentralSeries_one] at hc
    have hcomm : ⁅q x, q g⁆ = 1 := by
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr hxc
    exact (commutatorElement_eq_one_iff_commute.mp hcomm).symm.eq
  let L := Subgroup.zpowers (q x)
  have hLc : L ≤ Subgroup.center (G ⧸ Subgroup.center G) := Subgroup.zpowers_le.mpr hqx
  let _ : L.Normal := Subgroup.normal_of_le_center hLc
  let A := L.comap q
  let f : A →* L := q.subgroupComap L
  have hker : f.ker ≤ Subgroup.center A := by
    intro a ha
    have hfa : f a = 1 := ha
    have hqa : q (a : G) = 1 := congrArg Subtype.val hfa
    have hac : (a : G) ∈ Subgroup.center G := (QuotientGroup.eq_one_iff _).mp hqa
    apply Subgroup.mem_center_iff.mpr
    intro b
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hac (b : G)
  have hAcomm : IsMulCommutative A :=
    f.isMulCommutative_of_isCyclic_of_ker_le_center hker
  refine ⟨A, inferInstance, hAcomm, ?_⟩
  intro hAc
  exact hxnot (hAc (Subgroup.mem_zpowers (q x)))

/-- The elementary presentation retained by suppliers makes the group nilpotent.
Source: Serre, Linear Representations of Finite Groups, §10.1;
Mathlib, IsPGroup.isNilpotent and Group.isNilpotent_congr. -/
theorem supplier_elementary_nilpotent {G : Type*} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (C P : Subgroup G) (hC : IsCyclic C) (hP : IsPGroup p P)
    (hprod : Nonempty (C × P ≃* G)) : Group.IsNilpotent G := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : IsCyclic C := hC
  let _ : Group.IsNilpotent C := inferInstance
  let _ : Group.IsNilpotent P := hP.isNilpotent
  obtain ⟨e⟩ := hprod
  exact (Group.isNilpotent_congr e).mp inferInstance

end HodgeLean.Foundations.Program.G34Native
