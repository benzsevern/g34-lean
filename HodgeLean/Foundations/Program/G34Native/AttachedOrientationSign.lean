module

public import HodgeLean.Foundations.Program.G34Native.AttachedFundamentalClass

@[expose] public section

/-! # The unit ambiguity between integral orientation markings -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- Two integral rank-one markings assign unit coordinates to a generator.
Source: Hatcher, Algebraic Topology, §3.3, generators of integral top homology. -/
theorem generator_coordinate_eq_one_or_neg_one
    {M : Type} [AddCommGroup M] [Module ℤ M]
    (e f : M ≃ₗ[ℤ] ℤ) (x : M) (hx : e x = 1) : f x = 1 ∨ f x = -1 := by
  obtain ⟨y, hy⟩ := f.surjective 1
  have hyx : y = (e y) • x := by
    apply e.injective
    rw [map_zsmul, hx, zsmul_eq_mul, Int.cast_id, mul_one]
  have hprod : (e y) * f x = 1 := by
    calc
      (e y) * f x = f ((e y) • x) := by
        simpa only [zsmul_eq_mul, Int.cast_id] using (map_zsmul f (e y) x).symm
      _ = f y := congrArg f hyx.symm
      _ = 1 := hy
  have hu : IsUnit (f x) := by
    refine ⟨⟨f x, e y, ?_, hprod⟩, rfl⟩
    rw [mul_comm, hprod]
  exact Int.isUnit_eq_one_or hu

/-- An actual cellular orientation generator has coordinate ±1 in any specified
integral top-homology marking. The marking need not be the cellular one.
Source: Hatcher, Algebraic Topology, Theorems 2.35 and 3.26. -/
theorem attachedFundamentalClass_coordinate_sign
    {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
    {T : Type} [TopologicalSpace T] [T2Space T]
    (hr : 0 < r) (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    (f : Homology ℤ (TopCat.of T) 2 ≃ₗ[ℤ] ℤ) :
    f (attachedFundamentalClass F hp hg) = 1 ∨
      f (attachedFundamentalClass F hp hg) = -1 := by
  obtain ⟨e, hx⟩ := attachedFundamentalClass_generator hr F hp hg he ht
  exact generator_coordinate_eq_one_or_neg_one e f _ hx

#print axioms generator_coordinate_eq_one_or_neg_one
#print axioms attachedFundamentalClass_coordinate_sign
end HodgeLean.Foundations.Program.G34Native
