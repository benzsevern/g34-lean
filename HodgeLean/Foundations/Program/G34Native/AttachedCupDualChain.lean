module

public import HodgeLean.Foundations.Program.G34Native.AttachedFundamentalClass
public import HodgeLean.Foundations.Program.PrymParabolicIntersectionDualGlobal

@[expose] public section

/-! # Singular cap and barycentric dual chains for arbitrary retained tuples -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
  {T : Type} [TopologicalSpace T]
  (F : hg8_DeltaMap g T) (hp : (List.ofFn g).prod = 1)
  (hg : Subgroup.closure (Set.range g) = ⊤)

include hp hg

/-- The Alexander–Whitney cap chain and the original barycentric dual chain differ by
an actual singular boundary, on the supplied triangles.
Source: Hatcher, Algebraic Topology, §3.3; `hga_dualChain_comparison`. -/
theorem attachedCap_dualChain_boundary
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0) :
    ∃ w : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 2,
      Simplicial.boundary ℤ 1 w =
        Simplicial.cap ℤ 1 1 φ (hg5_chain2 F.tri hg2_orient) -
          hga_dualChain F (fun ε ↦ φ (hg5_chain1 F.edge (Finsupp.single ε 1))) hg2_orient := by
  obtain ⟨w, hw⟩ := hga_dualChain_comparison F _ (hga_restriction_cocycle F φ hφ) hg2_orient
  have hb : hg2_bd2 ℤ g hg2_orient = 0 := by
    change hg2_orient ∈ LinearMap.ker (hg2_bd2 ℤ g)
    rw [hg2_cycles2 g hp hg]
    exact Submodule.mem_span_singleton_self _
  rw [hb, map_zero, add_zero, hga_cellCap_realization] at hw
  exact ⟨w, hw⟩

/-- Singular cup evaluation is evaluation of the second cocycle on the explicit
barycentric dual chain of the first. All characteristic maps are retained.
Source: Hatcher, Algebraic Topology, §3.3; `hga_cup_eq_cap_evaluation`. -/
theorem attachedCup_dualChain
    (φ ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0) :
    HodgeLean.Foundations.Singular.cupCochain (TopCat.of T) 1 1 φ ψ
        (hg5_chain2 F.tri hg2_orient) =
      ψ (hga_dualChain F (fun ε ↦ φ (hg5_chain1 F.edge (Finsupp.single ε 1))) hg2_orient) := by
  obtain ⟨w, hw⟩ := attachedCap_dualChain_boundary F hp hg φ hφ
  have he := LinearMap.congr_fun hψ w
  change ψ (Simplicial.boundary ℤ 1 w) = 0 at he
  rw [hw, map_sub] at he
  rw [hga_cup_eq_cap_evaluation]
  exact sub_eq_zero.mp he

set_option backward.isDefEq.respectTransparency false in
/-- The cap of the supplied orientation cycle with an actual singular cocycle is a cycle.
Source: Hatcher, Algebraic Topology, §3.3, boundary formula for cap products. -/
def attachedCapCycle
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0) :
    LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom :=
  ⟨Simplicial.cap ℤ 1 1 φ (hg5_chain2 F.tri hg2_orient), by
    change ((SingularChainComplex ℤ (TopCat.of T)).d 1 ((ComplexShape.down ℕ).next 1)).hom _ = 0
    rw [ChainComplex.next_nat_succ 0]
    change Simplicial.boundary ℤ 0 (Simplicial.cap ℤ 1 1 φ (hg5_chain2 F.tri hg2_orient)) = 0
    rw [Simplicial.boundary_cap_eq_of_cocycle ℤ 1 0 φ hφ]
    have hd : Simplicial.boundary ℤ 1 (hg5_chain2 F.tri hg2_orient) = 0 :=
      attachedFundamentalChain_cycle F hp hg 1
    rw [hd, map_zero, smul_zero]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original barycentric dual chain is a cycle, without a new choice of cellular maps.
Source: Hatcher, Algebraic Topology, §3.3; `attachedCap_dualChain_boundary`. -/
theorem attachedDualChain_cycle
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0) :
    Simplicial.boundary ℤ 0
      (hga_dualChain F (fun ε ↦ φ (hg5_chain1 F.edge (Finsupp.single ε 1))) hg2_orient) = 0 := by
  obtain ⟨w, hw⟩ := attachedCap_dualChain_boundary F hp hg φ hφ
  have hd := ConcreteCategory.congr_hom ((SingularChainComplex ℤ (TopCat.of T)).d_comp_d 2 1 0) w
  change Simplicial.boundary ℤ 0 (Simplicial.boundary ℤ 1 w) = 0 at hd
  have hc := (attachedCapCycle F hp hg φ hφ).property
  change ((SingularChainComplex ℤ (TopCat.of T)).d 1 ((ComplexShape.down ℕ).next 1)).hom _ = 0 at hc
  rw [ChainComplex.next_nat_succ 0] at hc
  change Simplicial.boundary ℤ 0 (Simplicial.cap ℤ 1 1 φ (hg5_chain2 F.tri hg2_orient)) = 0 at hc
  rw [hw, map_sub, hc, zero_sub, neg_eq_zero] at hd
  exact hd

#print axioms attachedCap_dualChain_boundary
#print axioms attachedCup_dualChain
#print axioms attachedCapCycle
#print axioms attachedDualChain_cycle
end HodgeLean.Foundations.Program.G34Native
