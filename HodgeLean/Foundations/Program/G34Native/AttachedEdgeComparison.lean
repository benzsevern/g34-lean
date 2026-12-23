module

public import HodgeLean.Foundations.Program.PrymParabolicSkeletaProofs

@[expose] public section

/-! # Cellular comparison for arbitrary puncture counts

The characteristic maps retain the ordered faces and edge orientations of `hg8_DeltaMap`.
The attachment assumptions concern actual maps into the same space.
-/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

variable {G : Type} [Group G] [Finite G] {r : ℕ} {g : Fin r → G}
  {T : Type} [TopologicalSpace T] [T2Space T]

/-- The oriented edge classes are an integral basis of the relative first homology for any
finite deck group and puncture count, when the specified edges are attached intervals.
Source: Hatcher, Algebraic Topology, Lemma 2.34 and Theorem 2.35. -/
theorem attached_edge_comparison (F : hg8_DeltaMap g T)
    (hcells : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
      hg8_Iends (hg8_edge1 F)) :
    Function.Bijective (hg8_edgeRel F) ∧
      ∀ n, n ≠ 1 → Subsingleton (RelativeHomology ℤ (hg8_pair10 F) n) := by
  classical
  have hchain : ∀ ε, hg8_chainMap (hg8_edge1 F ε) 1
      (hg5_chain1 (fun _ : Unit ↦ ContinuousMap.id unitInterval) (Finsupp.single () 1)) =
      hg5_chain1 (hg8_edge1 F) (Finsupp.single ε 1) := by
    intro ε
    rw [hg8_chain1_map]
    simp only [hg5_chain1, Finsupp.linearCombination_single]
    rfl
  have hcell : ∀ ε, relativeHomologyMap ℤ 1 (hg8_cellMap hcells ε) hg8_Igen =
      hg8_edgeRel F (Finsupp.single ε 1) := by
    intro ε
    refine (hg8_relClass_map ℤ (hg8_cellMap hcells ε) 0 ⟨_, hg8_Iid_relCycle⟩
      (by
        have h := hg8_edge_relCycle F (Finsupp.single ε 1)
        rw [← hchain ε] at h
        exact h)).trans ?_
    exact congrArg (hg8_relClass ℤ (hg8_pair10 F) 0) (Subtype.ext (hchain ε))
  have : Fintype (hg2_Edge G r) := Fintype.ofFinite _
  have hsum : ∀ c : hg2_Edge G r →₀ ℤ, hg8_edgeRel F c =
      ∑ ε, relativeHomologyMap ℤ 1 (hg8_cellMap hcells ε) (c ε • hg8_Igen) := by
    intro c
    conv_lhs => rw [← Finsupp.univ_sum_single c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [map_zsmul, hcell]
    refine (congrArg (hg8_edgeRel F) ?_).trans (map_zsmul (hg8_edgeRel F) (c ε) _)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨⟨fun c c' h ↦ ?_, fun x ↦ ?_⟩, fun k hk ↦ ⟨fun x y ↦ ?_⟩⟩
  · rw [← sub_eq_zero] at h ⊢
    rw [← map_sub, hsum] at h
    ext ε
    exact hg8_Igen_smul_eq_zero _ (hg8_cells_independent ℤ hcells hg8_Imodel 1 _ h ε)
  · obtain ⟨y, hy⟩ := hg8_cells_span ℤ hcells hg8_Imodel 1 x
    choose n hn using fun ε ↦ hg8_I_H1_span (y ε)
    refine ⟨Finsupp.equivFunOnFinite.symm n, ?_⟩
    rw [hsum, hy]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [hn ε]
    rfl
  · obtain ⟨y', hy'⟩ := hg8_cells_span ℤ hcells hg8_Imodel k x
    obtain ⟨y'', hy''⟩ := hg8_cells_span ℤ hcells hg8_Imodel k y
    rw [hy', hy'']
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [hg8_I_H_eq_zero k hk (y' ε), hg8_I_H_eq_zero k hk (y'' ε)]

#print axioms attached_edge_comparison
end HodgeLean.Foundations.Program.G34Native
