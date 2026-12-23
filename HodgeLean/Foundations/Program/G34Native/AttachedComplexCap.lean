module

public import HodgeLean.Foundations.Program.G34Native.AttachedComplexOrientation
public import HodgeLean.Foundations.Program.G34Native.AttachedCapHomology

@[expose] public section

/-! # Barycentric dual cycles against a complex fundamental class -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual dual cycles are caps with one complex fundamental class and one
shared orientation sign, simultaneously for all integral cocycles.
Source: Hatcher, Algebraic Topology, §3.3, cap products and Theorem 3.26;
Forster, Lectures on Riemann Surfaces, §§2–4. -/
theorem attachedDualCycle_complex_cap
    {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) 1 T]
    (hr : 0 < r) (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri) :
    ∃ (w : Homology ℤ (TopCat.of T) 2) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      (∀ x : T, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x) ∧
      ∀ (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
        (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0),
        ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
          (attachedDualCycle F hp hg φ hφ) =
            ε • Simplicial.capHomologyMap ℤ 1 1 φ hφ w := by
  obtain ⟨ε, hε, horient⟩ := attachedFundamentalClass_complex_orientation hr F hp hg he ht
  obtain ⟨w, hw⟩ := b6m_surface_absoluteOrientation ℤ (C := T)
  have hclass : attachedFundamentalClass F hp hg = ε • w := by
    apply sub_eq_zero.mp
    apply b6m_absolute_topHomology_point_detection ℤ (E := ℂ) Complex.finrank_real_complex
    intro x
    rw [map_sub, map_zsmul, horient x, hw x, sub_self]
  exact ⟨w, ε, hε, hw, fun φ hφ ↦ attachedDualCycle_class_of_orientation F hp hg φ hφ w ε hclass⟩

#print axioms attachedDualCycle_complex_cap
end HodgeLean.Foundations.Program.G34Native
