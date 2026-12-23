module

public import HodgeLean.Foundations.Program.G34Native.CellularH1Deck
public import HodgeLean.Foundations.Program.G34Native.SingularCurveFactor

@[expose] public section

/-! # Singular characters evaluated on the specified cellular cycles -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Finite G] {r : ℕ} {g : Fin r → G}
  {T : Type} [TopologicalSpace T] [T2Space T]
  (F : hg8_DeltaMap g T) (hv : Function.Injective F.vert)
  (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
  (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)

/-- The integral comparison equivalence whose map is exactly the given singular chain map.
Source: Hatcher, Algebraic Topology, Theorem 2.35; `attached_H1_comparison`. -/
def attachedH1Equiv : hg2_H1 ℤ g ≃ₗ[ℤ] b6m_H1 T :=
  LinearEquiv.ofBijective (hg8_H1map F) (attached_H1_comparison F hv he ht)

/-- Rational singular H¹ as characters of the oriented cellular first homology, using the
normalized coefficient comparison and the given characteristic maps.
Source: Hatcher, Algebraic Topology, §3.A; `singularH1Characters`, `attached_H1_comparison`. -/
def cellularSingularH1Characters :
    Cohomology ℚ (TopCat.of T) 1 ≃ₗ[ℚ] (hg2_H1 ℤ g →+ ℚ) :=
  (singularH1Characters (TopCat.of T)).trans (markedCharacters (attachedH1Equiv F hv he ht).toAddEquiv)

/-- Evaluation retains the class of the supplied cellular cycle with coefficient one.
Source: Hatcher, Algebraic Topology, §§2.1, 3.A; the definitions of the comparison maps. -/
theorem cellularSingularH1Characters_apply (α : Cohomology ℚ (TopCat.of T) 1)
    (z : hg2_H1 ℤ g) :
    cellularSingularH1Characters F hv he ht α z =
      singularH1Characters (TopCat.of T) α (hg8_H1map F z) := rfl

/-- Evaluating on a deck translate uses the original singular deck map, when the actual edge
maps are equivariant. This retains the same integral comparison inside the rational characters.
Source: Hatcher, Algebraic Topology, §§2.1, 3.A, naturality of homology and its dual. -/
theorem cellularSingularH1Characters_deck [MulAction G T]
    (hC : ∀ h : G, Continuous (fun c : T => h • c))
    (hedge : ∀ (h : G) ε, (⟨fun c : T => h • c, hC h⟩ : C(T, T)).comp (F.edge ε) =
      F.edge (hg2_actEdge h ε))
    (α : Cohomology ℚ (TopCat.of T) 1) (h : G) (z : hg2_H1 ℤ g) :
    cellularSingularH1Characters F hv he ht α (hg2_H1act ℤ g h z) =
      singularH1Characters (TopCat.of T) α
        (homologyMap ℤ 1 (TopCat.ofHom ⟨fun c : T => h • c, hC h⟩) (hg8_H1map F z)) := by
  rw [cellularSingularH1Characters_apply, cellular_H1_deck F hC hedge]

#print axioms attachedH1Equiv
#print axioms cellularSingularH1Characters
#print axioms cellularSingularH1Characters_apply
#print axioms cellularSingularH1Characters_deck
end HodgeLean.Foundations.Program.G34Native
