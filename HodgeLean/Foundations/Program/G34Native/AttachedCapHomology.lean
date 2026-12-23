module

public import HodgeLean.Foundations.Program.G34Native.AttachedSignedCup
public import HodgeLean.Foundations.Program.G34Native.AttachedOrientationSign

@[expose] public section

/-! # Dual-cell homology from the actual orientation class -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
  {T : Type} [TopologicalSpace T]
  (F : hg8_DeltaMap g T) (hp : (List.ofFn g).prod = 1)
  (hg : Subgroup.closure (Set.range g) = ⊤)

/-- The cap map on actual singular homology sends the supplied orientation class
to the class of its explicit cap cycle.
Source: Hatcher, Algebraic Topology, §3.3, cap products on homology. -/
theorem attachedCapCycle_class_eq_cap
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0) :
    Simplicial.capHomologyMap ℤ 1 1 φ hφ (attachedFundamentalClass F hp hg) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (attachedCapCycle F hp hg φ hφ) := by
  exact ShortComplex.moduleCatHomologyClass_naturality
    (Simplicial.capShortComplexHom ℤ 1 1 φ hφ)
    ⟨hg5_chain2 F.tri hg2_orient, attachedFundamentalChain_cycle F hp hg _⟩

/-- A signed equality of orientation classes transports to every dual-cell class,
with that same sign. All characteristic maps remain the supplied maps.
Source: Hatcher, Algebraic Topology, §3.3, linearity of the cap map. -/
theorem attachedDualCycle_class_of_orientation
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (u : Homology ℤ (TopCat.of T) 2) (ε : ℤ)
    (hu : attachedFundamentalClass F hp hg = ε • u) :
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (attachedDualCycle F hp hg φ hφ) =
      ε • Simplicial.capHomologyMap ℤ 1 1 φ hφ u := by
  rw [← attachedCap_eq_dual_homology F hp hg φ hφ,
    ← attachedCapCycle_class_eq_cap F hp hg φ hφ, hu, map_zsmul]

#print axioms attachedCapCycle_class_eq_cap
#print axioms attachedDualCycle_class_of_orientation
end HodgeLean.Foundations.Program.G34Native
