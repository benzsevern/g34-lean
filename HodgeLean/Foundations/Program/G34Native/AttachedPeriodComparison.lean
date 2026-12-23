module

public import HodgeLean.Foundations.Program.G34Native.CellularSingularCharacters
public import HodgeLean.Foundations.Program.G34Native.CurveSingularDeckNaturality

@[expose] public section

/-! # Integral periods of the supplied oriented cellular decomposition -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}
  (D : GaloisCurveCover G r) (F : hg8_DeltaMap D.root D.C)
  (hv : Function.Injective F.vert)
  (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
  (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)

/-- Integral periods evaluated on the actual characteristic maps, with coefficient one.
Source: Hatcher, Algebraic Topology, Theorem 2.35; Farkas–Kra, Riemann Surfaces, Ch. III. -/
def attachedPeriodEquiv : hg2_H1 ℤ D.root ≃ₗ[ℤ] b3_periodLattice ℂ D.C :=
  (attachedH1Equiv F hv he ht).trans (b6m_period_comparison D.C).choose

/-- The period marking retains the supplied singular chain map.
Source: Hatcher, Algebraic Topology, Theorem 2.35; the definition of `attachedPeriodEquiv`. -/
theorem attachedPeriodEquiv_apply (z : hg2_H1 ℤ D.root) :
    attachedPeriodEquiv D F hv he ht z =
      (b6m_period_comparison D.C).choose (hg8_H1map F z) := rfl

/-- Equivariance of the original edge attachments gives equivariance on integral periods.
Source: Hatcher, Algebraic Topology, §§1.3, 2.1; Farkas–Kra, Ch. III. -/
theorem attachedPeriodEquiv_deck
    (hd : ∀ (h : G) ε,
      (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
        (F.edge ε) = F.edge (hg2_actEdge h ε)) (h : G) (z : hg2_H1 ℤ D.root) :
    attachedPeriodEquiv D F hv he ht (hg2_H1act ℤ D.root h z) =
      b4_latticeAct ℂ h (attachedPeriodEquiv D F hv he ht z) := by
  rw [attachedPeriodEquiv_apply, cellular_H1_deck F
    (fun h => (D.holomorphic_action h).continuous) hd, curvePeriodMark_deck]
  rfl

/-- Finite integral group-ring sums retain the same projector denominator on periods.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§1.2, 12.1–12.2. -/
theorem attachedPeriodEquiv_groupRing
    (hd : ∀ (h : G) ε,
      (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
        (F.edge ε) = F.edge (hg2_actEdge h ε)) (a : G → ℤ) (z : hg2_H1 ℤ D.root) :
    attachedPeriodEquiv D F hv he ht (∑ h, a h • hg2_H1act ℤ D.root h z) =
      b4_groupEnd ℂ a (attachedPeriodEquiv D F hv he ht z) := by
  let e := (attachedPeriodEquiv D F hv he ht).toAddEquiv.toAddMonoidHom
  change e (∑ h, a h • hg2_H1act ℤ D.root h z) = b4_groupEnd ℂ a (e z)
  simp only [map_sum e, map_zsmul e, show ∀ x, e x = attachedPeriodEquiv D F hv he ht x from
    fun _ => rfl, attachedPeriodEquiv_deck D F hv he ht hd,
    b4_groupEnd, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]

#print axioms attachedPeriodEquiv
#print axioms attachedPeriodEquiv_apply
#print axioms attachedPeriodEquiv_deck
#print axioms attachedPeriodEquiv_groupRing
end HodgeLean.Foundations.Program.G34Native
