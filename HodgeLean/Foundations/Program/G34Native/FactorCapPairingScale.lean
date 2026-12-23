module

public import HodgeLean.Foundations.Program.G34Native.AttachedCapIntersectionTransport
public import HodgeLean.Foundations.Program.G34Native.AttachedSignedCup

@[expose] public section

/-! # One integral scale for the retained cap and cup markings -/
set_option maxHeartbeats 200000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- One orientation sign works for every pair of represented integral characters.
The period marking and the characteristic maps are the supplied ones.
Source: Hatcher, Algebraic Topology, §3.3, cap/cup evaluation. -/
theorem attachedCup_pairing_scale_of_cap
    {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) 1 T]
    (hr : 0 < r) (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    {L : Type} [AddCommGroup L] [Module ℤ L]
    (P : b6m_H1 T →ₗ[ℤ] L) (Q : LinearMap.BilinForm ℤ L)
    (hQ : ∀ x y, Q x y = -Q y x)
    (hcap : ∀ w : Homology ℤ (TopCat.of T) 2,
      (∀ x : T, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x) →
      ∀ (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
        (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
        (z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom),
        Q (P (Simplicial.capHomologyMap ℤ 1 1 φ hφ w))
          (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)) = -φ z.1) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      ∀ (φ ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
        (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
        (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0)
        (a b : b6m_H1 T),
        (∀ z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom,
          φ z.1 = Q (P a) (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z))) →
        (∀ z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom,
          ψ z.1 = Q (P b) (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z))) →
        HodgeLean.Foundations.Singular.cupCochain (TopCat.of T) 1 1 φ ψ
          (hg5_chain2 F.tri hg2_orient) = c * Q (P a) (P b) := by
  obtain ⟨ε, hε, hdual⟩ := attachedDualCycle_pairing_of_complex_cap hr F hp hg he ht P Q hcap
  refine ⟨-ε, ?_, fun φ ψ hφ hψ a b ha hb ↦ ?_⟩
  · rcases hε with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by rw [h, neg_neg])
  · exact attachedCup_eq_signed_period_pairing F hp hg P Q hQ ε φ ψ hφ hψ a b ha hb
      (hdual φ hφ)

end HodgeLean.Foundations.Program.G34Native
