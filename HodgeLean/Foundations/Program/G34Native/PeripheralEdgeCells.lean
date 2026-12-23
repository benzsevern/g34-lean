module

public import HodgeLean.Foundations.Program.G34Native.PeripheralDeltaAssembly

@[expose] public section

/-! # Edge attachments in the lifted peripheral skeleton -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

theorem GaloisCurveCover.peripheral_edge_cells
    {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) (hr : 0 < r) (y : D.puncturedBase)
    (γ : Fin r → FundamentalGroup D.puncturedBase y)
    (B : PeripheralBaseCells D.branch y γ) (F : hg8_DeltaMap D.root D.C)
    (hp : ∀ ε t, D.map (F.edge ε t) = B.base.edge ((edgeSheetEquiv G r ε).1) t)
    (hd : ∀ h ε t, F.edge (hg2_actEdge h ε) t = h • F.edge ε t) :
    hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
      hg8_Iends (hg8_edge1 F) := by
  classical
  have hs := D.peripheral_skeleta hr B.base F hp hd
  have hinj (ε : hg2_Edge G r) : Function.Injective (F.edge ε) := by
    intro t u he
    apply (B.edge_cells.emb ((edgeSheetEquiv G r ε).1)).injective
    apply Subtype.ext
    exact (hp ε t).symm.trans ((congrArg D.map he).trans (hp ε u))
  have hint (ε : hg2_Edge G r) (t : unitInterval) (ht : t ∉ hg8_Iends) :
      D.map (F.edge ε t) ∉ hg8_skel0 B.base := by
    rw [hp]
    exact B.edge_cells.int _ t ht
  have hregular (ε : hg2_Edge G r) (t : unitInterval) (ht : t ∉ hg8_Iends) :
      D.map (F.edge ε t) ∉ Set.range D.branch := by
    rintro ⟨i, hi⟩
    apply hint ε t ht
    exact ⟨_, (B.branch_vertex i).trans hi⟩
  refine ⟨(Set.finite_range F.vert).isClosed.preimage continuous_subtype_val,
    fun ε => (hg8_edge1 F ε).continuous.isClosedEmbedding (fun t u he =>
      hinj ε (congrArg Subtype.val he)), ?_, ?_, ?_, ?_⟩
  · intro ε t ht
    rcases ht with rfl | rfl
    · exact ⟨_, (F.ends ε).1.symm⟩
    · exact ⟨_, (F.ends ε).2.symm⟩
  · intro ε t ht he
    exact hint ε t ht (by
      have he' : F.edge ε t ∈ hg8_skel0 F := he
      rw [hs.1] at he'
      exact he')
  · intro ε ζ t u ht hu he
    have he' : F.edge ε t = F.edge ζ u := congrArg Subtype.val he
    have hbase : B.base.edge ((edgeSheetEquiv G r ε).1) t =
        B.base.edge ((edgeSheetEquiv G r ζ).1) u :=
      (hp ε t).symm.trans ((congrArg D.map he').trans (hp ζ u))
    have hb := B.edge_cells.disj _ _ t u ht hu (Subtype.ext hbase)
    have htu : t = u := (B.edge_cells.emb _).injective (by
      apply Subtype.ext
      change B.base.edge ((edgeSheetEquiv G r ζ).1) t =
        B.base.edge ((edgeSheetEquiv G r ζ).1) u
      exact hb ▸ hbase)
    subst u
    let h := (edgeSheetEquiv G r ζ).2 * ((edgeSheetEquiv G r ε).2)⁻¹
    have ha : hg2_actEdge h ε = ζ := by
      apply (edgeSheetEquiv G r).injective
      rw [edgeSheetEquiv_act]
      apply Prod.ext
      · exact hb
      · dsimp [h]
        exact inv_mul_cancel_right _ _
    have hfix : h • F.edge ε t = F.edge ε t := by
      rw [← hd, ha]
      exact he'.symm
    have hmem : h ∈ MulAction.stabilizer G (F.edge ε t) := hfix
    rw [D.unramified_elsewhere _ (hregular ε t ht)] at hmem
    have hone : h = 1 := Subgroup.mem_bot.mp hmem
    rw [hone] at ha
    rcases ε with ⟨i, g⟩ | ⟨i, g⟩ | ⟨i, g⟩ <;>
      simpa only [hg2_actEdge, one_mul] using ha
  · intro z hz
    rcases z.2 with hv | he
    · exact (hz hv).elim
    · obtain ⟨ε, t, he⟩ := Set.mem_iUnion.mp he
      exact ⟨ε, t, Subtype.ext he⟩

#print axioms GaloisCurveCover.peripheral_edge_cells
end HodgeLean.Foundations.Program.G34Native
