module

public import HodgeLean.Foundations.Program.G34Native.DeltaMapSkeletonTransport
public import HodgeLean.Foundations.Program.G34Native.EdgeIndexTransport
public import HodgeLean.Foundations.Program.G34Native.PeripheralTriangleLifts

@[expose] public section

/-! # Exact inverse images of the two peripheral skeleta -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

theorem GaloisCurveCover.peripheral_skeleta
    {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) (hr : 0 < r)
    (A : hg8_DeltaMap (fun _ : Fin r => (1 : Unit)) (OnePoint ℂ))
    (F : hg8_DeltaMap D.root D.C)
    (hp : ∀ ε t, D.map (F.edge ε t) = A.edge ((edgeSheetEquiv G r ε).1) t)
    (hd : ∀ h ε t, F.edge (hg2_actEdge h ε) t = h • F.edge ε t) :
    hg8_skel0 F = D.map ⁻¹' hg8_skel0 A ∧
      hg8_skel1 F = D.map ⁻¹' hg8_skel1 A := by
  have hsur (ε : hg2_Edge Unit r) (t : unitInterval) (z : D.C)
      (hz : D.map z = A.edge ε t) : ∃ e, F.edge e t = z := by
    let e := (edgeSheetEquiv G r).symm (ε, 1)
    have he : (edgeSheetEquiv G r e).1 = ε := by
      exact congrArg Prod.fst ((edgeSheetEquiv G r).apply_symm_apply (ε, 1))
    obtain ⟨h, hh⟩ := D.galois.2 (F.edge e t) z (by rw [hp, he, hz])
    exact ⟨hg2_actEdge h e, (hd h e t).trans hh⟩
  have hv : hg8_skel0 F = D.map ⁻¹' hg8_skel0 A := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      change D.map (F.vert v) ∈ hg8_skel0 A
      obtain ⟨e, he | he⟩ := vertex_on_edge hr D.root v
      · rw [he, ← (F.ends e).1, hp, (A.ends _).1]
        exact ⟨_, rfl⟩
      · rw [he, ← (F.ends e).2, hp, (A.ends _).2]
        exact ⟨_, rfl⟩
    · rintro ⟨v, hv⟩
      obtain ⟨e, he | he⟩ := vertex_on_edge hr (fun _ : Fin r => (1 : Unit)) v
      · obtain ⟨ε, hε⟩ := hsur e 0 z (hv.symm.trans
          ((congrArg A.vert he).trans (A.ends e).1.symm))
        exact ⟨hg2_src D.root ε, (F.ends ε).1.symm.trans hε⟩
      · obtain ⟨ε, hε⟩ := hsur e 1 z (hv.symm.trans
          ((congrArg A.vert he).trans (A.ends e).2.symm))
        exact ⟨hg2_tgt D.root ε, (F.ends ε).2.symm.trans hε⟩
  refine ⟨hv, ?_⟩
  ext z
  rw [delta_skeleton_edges hr F, delta_skeleton_edges hr A]
  constructor
  · intro hz
    obtain ⟨ε, t, rfl⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨(edgeSheetEquiv G r ε).1, t, (hp ε t).symm⟩
  · intro hz
    obtain ⟨ε, t, ht⟩ := Set.mem_iUnion.mp hz
    obtain ⟨e, he⟩ := hsur ε t z ht.symm
    exact Set.mem_iUnion.mpr ⟨e, t, he⟩

#print axioms GaloisCurveCover.peripheral_skeleta
end HodgeLean.Foundations.Program.G34Native
