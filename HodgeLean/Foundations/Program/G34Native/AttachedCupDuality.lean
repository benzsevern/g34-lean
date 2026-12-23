module

public import HodgeLean.Foundations.Program.G34Native.AttachedCupDualChain

@[expose] public section

/-! # Cap classes and the intersection pairing in arbitrary cellular coordinates -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
  {T : Type} [TopologicalSpace T]
  (F : hg8_DeltaMap g T) (hp : (List.ofFn g).prod = 1)
  (hg : Subgroup.closure (Set.range g) = ⊤)

set_option backward.isDefEq.respectTransparency false in
/-- The barycentric dual cycle on the original supplied triangles.
Source: Hatcher, Algebraic Topology, §3.3, dual cells and cap products. -/
def attachedDualCycle
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0) :
    LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom :=
  ⟨hga_dualChain F (fun ε ↦ φ (hg5_chain1 F.edge (Finsupp.single ε 1))) hg2_orient, by
    change ((SingularChainComplex ℤ (TopCat.of T)).d 1 ((ComplexShape.down ℕ).next 1)).hom _ = 0
    rw [ChainComplex.next_nat_succ 0]
    exact attachedDualChain_cycle F hp hg φ hφ⟩

set_option backward.isDefEq.respectTransparency false in
/-- The explicit singular boundary identifies the cap and dual homology classes.
Source: Hatcher, Algebraic Topology, §3.3; `attachedCap_dualChain_boundary`. -/
theorem attachedCap_eq_dual_homology
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0) :
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (attachedCapCycle F hp hg φ hφ) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (attachedDualCycle F hp hg φ hφ) := by
  obtain ⟨w, hw⟩ := attachedCap_dualChain_boundary F hp hg φ hφ
  have hz := hg8_class_eq_zero_of_d (SingularChainComplex ℤ (TopCat.of T)) 1
    (attachedCapCycle F hp hg φ hφ - attachedDualCycle F hp hg φ hφ) w hw
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

/-- The cup/intersection sign follows from a specified dual-cycle pairing equation.
The dual-cycle pairing is an explicit input; this statement supplies its algebraic consequence.
Source: Hatcher, Algebraic Topology, §3.3, Poincaré duality and the cap product. -/
theorem attachedCup_eq_neg_pairing_of_dual
    (Q : LinearMap.BilinForm ℤ (b6m_H1 T)) (hQ : ∀ x y, Q x y = -Q y x)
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
        (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z) = φ z.1) :
    HodgeLean.Foundations.Singular.cupCochain (TopCat.of T) 1 1 φ ψ
        (hg5_chain2 F.tri hg2_orient) = -Q a b := by
  let K := (SingularChainComplex ℤ (TopCat.of T)).sc 1
  obtain ⟨zb, rfl⟩ := K.moduleCatHomologyClass_surjective b
  rw [attachedCup_dualChain F hp hg φ ψ hφ hψ]
  change ψ (attachedDualCycle F hp hg φ hφ).1 = _
  rw [hb]
  exact (hQ _ _).trans (congrArg Neg.neg ((hdual zb).trans (ha zb)))

#print axioms attachedDualCycle
#print axioms attachedCap_eq_dual_homology
#print axioms attachedCup_eq_neg_pairing_of_dual
end HodgeLean.Foundations.Program.G34Native
