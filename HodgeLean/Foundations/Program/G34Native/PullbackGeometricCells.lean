module

public import HodgeLean.Foundations.Program.G34Native.AttachmentCellTransport

@[expose] public section

/-! # Geometric cells pulled back along a finite cover -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Lifts of embedded compact cells, indexed by their deck translates, give the attachment
contract over the inverse image of the base skeleton. Freeness is needed only off that
skeleton, so ramification at its vertices is allowed.
Source: Hatcher, Algebraic Topology, §§1.3, 2.2 (lifting cells of a covering space). -/
theorem pullback_geometric_cells {X Y D J G : Type}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [TopologicalSpace D] [CompactSpace D] [Group G] [MulAction G X]
    {A : Set Y} {B : Set D} {Φ : J → C(D, Y)}
    (hc : hg8_Cells A B Φ) (p : C(X, Y))
    (L : J × G → C(D, X))
    (hproj : ∀ j h a, p (L (j, h) a) = Φ j a)
    (hdeck : ∀ j h a, L (j, h) a = h • L (j, 1) a)
    (hfree : ∀ x, p x ∉ A → ∀ h : G, h • x = x → h = 1)
    (htrans : ∀ x z, p x = p z → ∃ h : G, h • x = z) :
    hg8_Cells (p ⁻¹' A) B L where
  closedA := hc.closedA.preimage p.continuous
  emb j := (L j).continuous.isClosedEmbedding fun a b hab =>
    (hc.emb j.1).injective ((hproj j.1 j.2 a).symm.trans
      ((congrArg p hab).trans (hproj j.1 j.2 b)))
  bdry j a ha := by
    change p (L j a) ∈ A
    rw [hproj]
    exact hc.bdry j.1 a ha
  int j a ha := by
    change p (L j a) ∉ A
    rw [hproj]
    exact hc.int j.1 a ha
  disj := by
    rintro ⟨j, h⟩ ⟨k, l⟩ a b ha hb hab
    have hp : Φ j a = Φ k b :=
      (hproj j h a).symm.trans ((congrArg p hab).trans (hproj k l b))
    have hj : j = k := hc.disj j k a b ha hb hp
    subst k
    have ha' : a = b := (hc.emb j).injective hp
    subst b
    have heq : h • L (j, 1) a = l • L (j, 1) a := by
      rw [← hdeck, ← hdeck]
      exact hab
    have hfix : (l⁻¹ * h) • L (j, 1) a = L (j, 1) a := by
      rw [mul_smul, heq, inv_smul_smul]
    have hbase : p (L (j, 1) a) ∉ A := by
      rw [hproj]
      exact hc.int j a ha
    have hh : h = l := (inv_mul_eq_one.mp (hfree _ hbase _ hfix)).symm
    exact Prod.ext rfl hh
  cov := by
    intro x hx
    obtain ⟨j, a, ha⟩ := hc.cov (p x) hx
    obtain ⟨h, hh⟩ := htrans (L (j, 1) a) x ((hproj j 1 a).trans ha)
    exact ⟨(j, h), a, (hdeck j h a).trans hh⟩

#print axioms pullback_geometric_cells
end HodgeLean.Foundations.Program.G34Native
