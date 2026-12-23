module

public import HodgeLean.Foundations.Program.G34Native.AttachedTriangleComparison
public import HodgeLean.Foundations.Program.PrymParabolicIntersectionHomology

@[expose] public section

/-! # The integral orientation class for arbitrary Nielsen tuples -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
  {T : Type} [TopologicalSpace T]

/-- The supplied oriented triangles form an actual singular cycle.
Source: Hatcher, Algebraic Topology, §§2.1, 3.3; `hg2_cycles2`. -/
theorem attachedFundamentalChain_cycle (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤) (j : ℕ) :
    ((SingularChainComplex ℤ (TopCat.of T)).d 2 j).hom
      (hg5_chain2 F.tri hg2_orient) = 0 := by
  by_cases hj : j = 1
  · subst hj
    change Simplicial.boundary ℤ 1 (hg5_chain2 F.tri hg2_orient) = 0
    rw [hg5_bd_chain2 F.tri F.edge _ _ _ F.faces hg2_orient]
    change hg5_chain1 F.edge (hg2_bd2 ℤ g hg2_orient) = 0
    have h : hg2_bd2 ℤ g hg2_orient = 0 := by
      change hg2_orient ∈ LinearMap.ker (hg2_bd2 ℤ g)
      rw [hg2_cycles2 g hp hg]
      exact Submodule.mem_span_singleton_self _
    rw [h, map_zero]
  · rw [HomologicalComplex.shape _ _ _ (by simp only [ComplexShape.down_Rel]; omega)]
    rfl

/-- The integral homology class of the original supplied orientation cycle.
Source: Hatcher, Algebraic Topology, §3.3. -/
def attachedFundamentalClass (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤) :
    Homology ℤ (TopCat.of T) 2 :=
  ((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass
    ⟨hg5_chain2 F.tri hg2_orient, attachedFundamentalChain_cycle F hp hg _⟩

set_option backward.isDefEq.respectTransparency false in
/-- Projection retains the original relative triangle class and its coefficient one.
Source: Hatcher, Algebraic Topology, §§2.1, 2.2; naturality of the homology class. -/
theorem attachedFundamentalClass_proj (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤) :
    hg8_proj (hg8_pair21 F) 2 (attachedFundamentalClass F hp hg) =
      hg8_triRel F hg2_orient := by
  exact ShortComplex.moduleCatHomologyClass_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (relativeChainProjection ℤ (hg8_pair21 F)))
    ⟨hg5_chain2 F.tri hg2_orient, attachedFundamentalChain_cycle F hp hg _⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual edge and triangle attachments identify the orientation cycle as a generator
of integral H₂. No comparison with the complex orientation is assumed here.
Source: Hatcher, Algebraic Topology, Theorem 2.35 and §3.3. -/
theorem attachedFundamentalClass_generator_of_relative [T2Space T]
    (hr : 0 < r) (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤)
    (hrel : Subsingleton (RelativeHomology ℤ (hg8_pair10 F) 2))
    (htri : Function.Bijective (hg8_triRel F))
    (hedge : Function.Injective (hg8_edgeRel F)) :
    ∃ e : Homology ℤ (TopCat.of T) 2 ≃ₗ[ℤ] ℤ,
      e (attachedFundamentalClass F hp hg) = 1 := by
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  letI := hga_skel0_homology F 2 (by omega)
  letI := hrel
  have hi0 := hga_proj_injective (hg8_pair10 F) 2
  letI : Subsingleton (Homology ℤ (hg8_pair21 F).snd 2) := hi0.subsingleton
  have hi := hga_proj_injective (hg8_pair21 F) 2
  let s : ℤ →ₗ[ℤ] Homology ℤ (hg8_pair21 F).fst 2 :=
    LinearMap.toSpanSingleton ℤ _ (attachedFundamentalClass F hp hg)
  have hsproj (n : ℤ) : hg8_proj (hg8_pair21 F) 2 (s n) =
      hg8_triRel F (n • hg2_orient) := by
    calc
      hg8_proj (hg8_pair21 F) 2 (s n) =
          n • hg8_proj (hg8_pair21 F) 2 (attachedFundamentalClass F hp hg) := by
        have hs : s n = n • attachedFundamentalClass F hp hg :=
          int_smul_eq_zsmul (inferInstance : Module ℤ (Homology ℤ (hg8_pair21 F).fst 2)) n _
        exact (congrArg (hg8_proj (hg8_pair21 F) 2) hs).trans
          (map_zsmul (hg8_proj (hg8_pair21 F) 2) n (attachedFundamentalClass F hp hg))
      _ = n • hg8_triRel F hg2_orient := congrArg (fun x ↦ n • x) (attachedFundamentalClass_proj F hp hg)
      _ = hg8_triRel F (n • hg2_orient) := (map_zsmul (hg8_triRel F) n hg2_orient).symm
  have hsinj : Function.Injective s := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro n hn
    have he : n • (hg2_orient : hg2_Tri G r →₀ ℤ) = 0 := by
      apply htri.1
      rw [← hsproj, show s n = 0 from hn]
      simp only [map_zero]
    have hc := congrArg (fun w : hg2_Tri G r →₀ ℤ ↦ w (Sum.inl (0, 1))) he
    change n = 0
    simpa only [Finsupp.smul_apply, (hg2_orient_coeffs (0 : Fin r) (1 : G)).1,
      smul_eq_mul, mul_one, Finsupp.zero_apply] using hc
  have hssurj : Function.Surjective s := by
    intro x
    obtain ⟨w, hw⟩ := htri.2 (hg8_proj (hg8_pair21 F) 2 x)
    have hw0 : hg2_bd2 ℤ g w = 0 := by
      apply hedge
      rw [← hg8_connecting2, hw, hga_delta_proj (hg8_pair21 F) 1 x]
      simp only [map_zero]
    have hwm : w ∈ Submodule.span ℤ {hg2_orient} := by
      rw [← hg2_cycles2 g hp hg]
      exact hw0
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.mp hwm
    refine ⟨n, hi ?_⟩
    rw [hsproj, hn, hw]
  let e := (LinearEquiv.ofBijective s ⟨hsinj, hssurj⟩).symm
  refine ⟨e, ?_⟩
  have he := (LinearEquiv.ofBijective s ⟨hsinj, hssurj⟩).symm_apply_apply 1
  change e (s 1) = 1 at he
  have hs1 : s 1 = attachedFundamentalClass F hp hg := by
    exact LinearMap.toSpanSingleton_apply_one _ _ _
  rwa [hs1] at he

/-- For the actual attachment contracts, the same orientation class generates integral H₂.
Source: Hatcher, Algebraic Topology, Theorem 2.35 and Theorem 3.26. -/
theorem attachedFundamentalClass_generator [T2Space T]
    (hr : 0 < r) (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri) :
    ∃ e : Homology ℤ (TopCat.of T) 2 ≃ₗ[ℤ] ℤ,
      e (attachedFundamentalClass F hp hg) = 1 := by
  obtain ⟨hei, her⟩ := attached_edge_comparison F he
  exact attachedFundamentalClass_generator_of_relative hr F hp hg
    (her 2 (by omega)) (attached_triangle_comparison F ht).1 hei.1

#print axioms attachedFundamentalChain_cycle
#print axioms attachedFundamentalClass
#print axioms attachedFundamentalClass_proj
#print axioms attachedFundamentalClass_generator_of_relative
#print axioms attachedFundamentalClass_generator
end HodgeLean.Foundations.Program.G34Native
