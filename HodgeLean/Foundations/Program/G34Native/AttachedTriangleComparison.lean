module

public import HodgeLean.Foundations.Program.G34Native.AttachedEdgeComparison

@[expose] public section

/-! # Relative triangle classes for arbitrary puncture counts -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- For attached oriented triangles, the specified singular triangle classes are an integral
basis in degree two and the other relative homology groups vanish. The face order is retained.
Source: Hatcher, Algebraic Topology, Lemma 2.34 and Theorem 2.35. -/
theorem attached_triangle_comparison {G : Type} [Group G] [Finite G]
    {r : ℕ} {g : Fin r → G} {T : Type} [TopologicalSpace T] [T2Space T]
    (F : hg8_DeltaMap g T) (hcells : hg8_Cells (hg8_skel1 F) hg8_bd F.tri) :
    Function.Bijective (hg8_triRel F) ∧
      ∀ n, n ≠ 2 → Subsingleton (RelativeHomology ℤ (hg8_pair21 F) n) := by
  classical
  have hchain : ∀ τ, hg8_chainMap (F.tri τ) 2
      (hg5_chain2 (fun _ : Unit ↦ ContinuousMap.id (StdSimplex ℝ (Fin 3))) (Finsupp.single () 1)) =
      hg5_chain2 F.tri (Finsupp.single τ 1) := by
    intro τ
    rw [hg8_chain2_map]
    simp only [hg5_chain2, Finsupp.linearCombination_single]
    rfl
  have hcell : ∀ τ, relativeHomologyMap ℤ 2 (hg8_cellMap hcells τ) hg8_Tgen =
      hg8_triRel F (Finsupp.single τ 1) := by
    intro τ
    refine (hg8_relClass_map ℤ (hg8_cellMap hcells τ) 1 ⟨_, hg8_Tid_relCycle⟩
      (by
        have h : (hg5_chain2 F.tri (Finsupp.single τ 1) :
            (SingularChainComplex ℤ (hg8_pair21 F).fst).X (1 + 1)) ∈
            hg8_relCycles ℤ (hg8_pair21 F) 1 := hg8_tri_relCycle F (Finsupp.single τ 1)
        rw [← hchain τ] at h
        exact h)).trans ?_
    exact congrArg (hg8_relClass ℤ (hg8_pair21 F) 1) (Subtype.ext (hchain τ))
  have : Fintype (hg2_Tri G r) := Fintype.ofFinite _
  have hsum : ∀ c : hg2_Tri G r →₀ ℤ, hg8_triRel F c =
      ∑ τ, relativeHomologyMap ℤ 2 (hg8_cellMap hcells τ) (c τ • hg8_Tgen) := by
    intro c
    conv_lhs => rw [← Finsupp.univ_sum_single c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_zsmul, hcell]
    refine (congrArg (hg8_triRel F) ?_).trans (map_zsmul (hg8_triRel F) (c τ) _)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨⟨fun c c' h ↦ ?_, fun x ↦ ?_⟩, fun k hk ↦ ⟨fun x y ↦ ?_⟩⟩
  · rw [← sub_eq_zero] at h ⊢
    rw [← map_sub, hsum] at h
    ext τ
    exact hg8_Tgen_smul_eq_zero _ (hg8_cells_independent ℤ hcells hg8_Tmodel 2 _ h τ)
  · obtain ⟨y, hy⟩ := hg8_cells_span ℤ hcells hg8_Tmodel 2 x
    choose n hn using fun τ ↦ hg8_T_H2_span (y τ)
    refine ⟨Finsupp.equivFunOnFinite.symm n, ?_⟩
    rw [hsum, hy]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hn τ]
    rfl
  · obtain ⟨y', hy'⟩ := hg8_cells_span ℤ hcells hg8_Tmodel k x
    obtain ⟨y'', hy''⟩ := hg8_cells_span ℤ hcells hg8_Tmodel k y
    rw [hy', hy'']
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hg8_T_H_eq_zero k hk (y' τ), hg8_T_H_eq_zero k hk (y'' τ)]

#print axioms attached_triangle_comparison
end HodgeLean.Foundations.Program.G34Native
