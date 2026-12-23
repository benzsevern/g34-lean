module

public import HodgeLean.Foundations.Program.G34Native.SingularDualCap

@[expose] public section

/-! # The dual-spoke comparison for arbitrary singular cycles -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T]

/-- The triangle comparison extends to every singular two-chain. The correction
depends only on its boundary, with no triangulation or cover data.
Source: Hatcher, Algebraic Topology, §3.3, barycentric dual cells. -/
theorem singular_cap_dual_chain
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (c : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 2) :
    ∃ v : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 2,
      Simplicial.boundary ℤ 1 v = Simplicial.cap ℤ 1 1 φ c -
        singularDualChain φ c + singularEdgeTail φ (Simplicial.boundary ℤ 1 c) := by
  choose v hv using singular_cap_dual_simplex φ hφ
  let V := singularChainLift 2 v
  have he : (Simplicial.boundary ℤ 1).comp V =
      Simplicial.cap ℤ 1 1 φ - singularDualChain φ +
        (singularEdgeTail φ).comp (Simplicial.boundary ℤ 1) := by
    suffices hcat : ModuleCat.ofHom ((Simplicial.boundary ℤ 1).comp V) =
        ModuleCat.ofHom (Simplicial.cap ℤ 1 1 φ - singularDualChain φ +
          (singularEdgeTail φ).comp (Simplicial.boundary ℤ 1)) from
      congrArg ModuleCat.Hom.hom hcat
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ℤ at a
    have hi : ((TopCat.toSSet.obj (TopCat.of T)).ιChainComplex
        (R := ModuleCat.of ℤ ℤ) σ).hom a = a • Simplicial.chainOfSimplex ℤ σ := by
      rw [Simplicial.chainOfSimplex, ← map_zsmul]
      simp
    change ((Simplicial.boundary ℤ 1).comp V)
        (((TopCat.toSSet.obj (TopCat.of T)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a) =
      (Simplicial.cap ℤ 1 1 φ - singularDualChain φ +
        (singularEdgeTail φ).comp (Simplicial.boundary ℤ 1))
        (((TopCat.toSSet.obj (TopCat.of T)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a)
    rw [hi, map_zsmul, map_zsmul]
    congr 1
    simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      V, singularChainLift_simplex] using hv σ
  exact ⟨V c, LinearMap.congr_fun he c⟩

/-- For a singular cycle the edge-tail correction vanishes.
Source: Hatcher, Algebraic Topology, §3.3, dual-cell comparison. -/
theorem singular_cap_dual_cycle
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (c : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 2)
    (hc : Simplicial.boundary ℤ 1 c = 0) :
    ∃ v : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 2,
      Simplicial.boundary ℤ 1 v = Simplicial.cap ℤ 1 1 φ c - singularDualChain φ c := by
  simpa only [hc, map_zero, add_zero] using singular_cap_dual_chain φ hφ c

/-- The barycentric dual expression of a singular two-cycle is a one-cycle. -/
theorem singularDualChain_cycle
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (c : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 2)
    (hc : Simplicial.boundary ℤ 1 c = 0) :
    Simplicial.boundary ℤ 0 (singularDualChain φ c) = 0 := by
  obtain ⟨v, hv⟩ := singular_cap_dual_cycle φ hφ c hc
  have hd := ConcreteCategory.congr_hom
    ((SingularChainComplex ℤ (TopCat.of T)).d_comp_d 2 1 0) v
  change Simplicial.boundary ℤ 0 (Simplicial.boundary ℤ 1 v) = 0 at hd
  have hcap := Simplicial.boundary_cap_eq_of_cocycle ℤ 1 0 φ hφ c
  simp only [hc, map_zero, smul_zero] at hcap
  rw [hv, map_sub, hcap, zero_sub, neg_eq_zero] at hd
  exact hd

/-- The dual-spoke cycle of a specified singular two-cycle. -/
def singularDualCycle
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (c : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 2).g.hom) :
    LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom :=
  ⟨singularDualChain φ c.1, by
    change ((SingularChainComplex ℤ (TopCat.of T)).d 1
      ((ComplexShape.down ℕ).next 1)).hom _ = 0
    rw [ChainComplex.next_nat_succ 0]
    apply singularDualChain_cycle φ hφ c.1
    have hc := c.2
    change ((SingularChainComplex ℤ (TopCat.of T)).d 2
      ((ComplexShape.down ℕ).next 2)).hom _ = 0 at hc
    rw [ChainComplex.next_nat_succ 1] at hc
    exact hc⟩

/-- Every singular cap class is represented by the dual-spoke cycle of the same
specified singular two-cycle.
Source: Hatcher, Algebraic Topology, §3.3, dual cells and cap products. -/
theorem capHomologyMap_eq_singularDualCycle
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (c : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 2).g.hom) :
    Simplicial.capHomologyMap ℤ 1 1 φ hφ
        (((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass c) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (singularDualCycle φ hφ c) := by
  have hc : Simplicial.boundary ℤ 1 c.1 = 0 := by
    have hc := c.2
    change ((SingularChainComplex ℤ (TopCat.of T)).d 2
      ((ComplexShape.down ℕ).next 2)).hom _ = 0 at hc
    rw [ChainComplex.next_nat_succ 1] at hc
    exact hc
  let d : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom :=
    ⟨Simplicial.cap ℤ 1 1 φ c.1, by
      change ((SingularChainComplex ℤ (TopCat.of T)).d 1
        ((ComplexShape.down ℕ).next 1)).hom _ = 0
      rw [ChainComplex.next_nat_succ 0]
      change Simplicial.boundary ℤ 0 (Simplicial.cap ℤ 1 1 φ c.1) = 0
      have hcap := Simplicial.boundary_cap_eq_of_cocycle ℤ 1 0 φ hφ c.1
      simpa only [hc, map_zero, smul_zero] using hcap⟩
  have hclass : Simplicial.capHomologyMap ℤ 1 1 φ hφ
      (((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass c) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass d :=
    ShortComplex.moduleCatHomologyClass_naturality
      (Simplicial.capShortComplexHom ℤ 1 1 φ hφ) c
  rw [hclass]
  obtain ⟨v, hv⟩ := singular_cap_dual_cycle φ hφ c.1 hc
  have hz := hg8_class_eq_zero_of_d (SingularChainComplex ℤ (TopCat.of T)) 1
    (d - singularDualCycle φ hφ c) v hv
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

end HodgeLean.Foundations.Program.G34Native
