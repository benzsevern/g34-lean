module

public import HodgeLean.Foundations.Program.G34Native.AttachedComplexCap

@[expose] public section

/-! # Transport from complex cap normalization to the supplied dual cells -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- A specified complex cap/intersection comparison gives one signed dual-cell
comparison for all cocycles and cycles. The complex cap equation is an explicit
input, with the cap-first convention and its negative evaluation sign.
Source: Hatcher, Algebraic Topology, §3.3, cap products and oriented intersections. -/
theorem attachedDualCycle_pairing_of_complex_cap
    {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) 1 T]
    (hr : 0 < r) (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    {L : Type} [AddCommGroup L] [Module ℤ L]
    (P : b6m_H1 T →ₗ[ℤ] L) (Q : LinearMap.BilinForm ℤ L)
    (hcap : ∀ w : Homology ℤ (TopCat.of T) 2,
      (∀ x : T, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x) →
      ∀ (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
        (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
        (z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom),
        Q (P (Simplicial.capHomologyMap ℤ 1 1 φ hφ w))
          (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)) = -φ z.1) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
        (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
        (z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom),
        Q (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
            (attachedDualCycle F hp hg φ hφ)))
          (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)) = ε * φ z.1 := by
  obtain ⟨w, ε, hε, hw, hdual⟩ := attachedDualCycle_complex_cap hr F hp hg he ht
  refine ⟨-ε, ?_, fun φ hφ z ↦ ?_⟩
  · rcases hε with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])
  · rw [hdual φ hφ]
    simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id, hcap w hw φ hφ z]
    ring

#print axioms attachedDualCycle_pairing_of_complex_cap
end HodgeLean.Foundations.Program.G34Native
