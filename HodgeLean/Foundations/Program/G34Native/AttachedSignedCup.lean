module

public import HodgeLean.Foundations.Program.G34Native.AttachedCupDuality

@[expose] public section

/-! # Orientation signs in the dual-cell cup comparison -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
  {T : Type} [TopologicalSpace T]
  (F : hg8_DeltaMap g T) (hp : (List.ofFn g).prod = 1)
  (hg : Subgroup.closure (Set.range g) = ⊤)

/-- The orientation sign in dual-cell evaluation occurs once in the cup pairing.
The dual-cell equation is an explicit input, for the same supplied triangles.
Source: Hatcher, Algebraic Topology, §3.3, the cap/cup evaluation identity. -/
theorem attachedCup_eq_signed_pairing_of_dual
    (Q : LinearMap.BilinForm ℤ (b6m_H1 T)) (hQ : ∀ x y, Q x y = -Q y x)
    (ε : ℤ)
    (φ ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0)
    (a b : b6m_H1 T)
    (ha : ∀ z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom,
      φ z.1 = Q a (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z))
    (hb : ∀ z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom,
      ψ z.1 = Q b (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z))
    (hdual : ∀ z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom,
      Q (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
          (attachedDualCycle F hp hg φ hφ))
        (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z) = ε * φ z.1) :
    HodgeLean.Foundations.Singular.cupCochain (TopCat.of T) 1 1 φ ψ
        (hg5_chain2 F.tri hg2_orient) = -ε * Q a b := by
  let K := (SingularChainComplex ℤ (TopCat.of T)).sc 1
  obtain ⟨zb, rfl⟩ := K.moduleCatHomologyClass_surjective b
  rw [attachedCup_dualChain F hp hg φ ψ hφ hψ]
  change ψ (attachedDualCycle F hp hg φ hφ).1 = _
  rw [hb]
  exact (hQ _ _).trans ((congrArg Neg.neg ((hdual zb).trans
    (congrArg (fun n : ℤ ↦ ε * n) (ha zb)))).trans (neg_mul ε _).symm)

/-- The same signed calculation in any specified integral homology marking.
No compatibility of an independently chosen marking is inferred.
Source: Hatcher, Algebraic Topology, §3.3; pullback of bilinear forms. -/
theorem attachedCup_eq_signed_period_pairing
    {L : Type} [AddCommGroup L] [Module ℤ L]
    (P : b6m_H1 T →ₗ[ℤ] L)
    (Q : LinearMap.BilinForm ℤ L) (hQ : ∀ x y, Q x y = -Q y x)
    (ε : ℤ)
    (φ ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0)
    (a b : b6m_H1 T)
    (ha : ∀ z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom,
      φ z.1 = Q (P a) (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)))
    (hb : ∀ z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom,
      ψ z.1 = Q (P b) (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)))
    (hdual : ∀ z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom,
      Q (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
          (attachedDualCycle F hp hg φ hφ)))
        (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)) = ε * φ z.1) :
    HodgeLean.Foundations.Singular.cupCochain (TopCat.of T) 1 1 φ ψ
        (hg5_chain2 F.tri hg2_orient) = -ε * Q (P a) (P b) :=
  attachedCup_eq_signed_pairing_of_dual F hp hg (Q.compl₁₂ P P)
    (fun x y ↦ hQ (P x) (P y)) ε φ ψ hφ hψ a b ha hb hdual

#print axioms attachedCup_eq_signed_pairing_of_dual
#print axioms attachedCup_eq_signed_period_pairing
end HodgeLean.Foundations.Program.G34Native
