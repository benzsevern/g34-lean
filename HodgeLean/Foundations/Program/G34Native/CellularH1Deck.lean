module

public import HodgeLean.Foundations.Program.G34Native.AttachedH1Comparison

@[expose] public section

/-! # Equivariance of the original cellular-to-singular map -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Equivariance of the oriented edge maps gives equivariance of the actual homology map.
No independently chosen homology equivalence is used.
Source: Hatcher, Algebraic Topology, §2.1, naturality of the induced map on homology. -/
theorem cellular_H1_deck {G : Type} [Group G] {r : ℕ} {g : Fin r → G}
    {T : Type} [TopologicalSpace T] [MulAction G T]
    (F : hg8_DeltaMap g T) (hC : ∀ h : G, Continuous (fun c : T => h • c))
    (hedge : ∀ (h : G) ε, (⟨fun c : T => h • c, hC h⟩ : C(T, T)).comp (F.edge ε) =
      F.edge (hg2_actEdge h ε)) (h : G) (x : hg2_H1 ℤ g) :
    hg8_H1map F (hg2_H1act ℤ g h x) =
      homologyMap ℤ 1 (TopCat.ofHom ⟨fun c : T => h • c, hC h⟩) (hg8_H1map F x) := by
  let φ : C(T, T) := ⟨fun c : T => h • c, hC h⟩
  have hedge' : ∀ ε, φ.comp (F.edge ε) = F.edge (hg2_actEdge h ε) := hedge h
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hc : hg8_chainMap φ 1 (hg5_chain1 F.edge z.1) =
      hg5_chain1 F.edge (hg2_chainAct1 ℤ h z.1) := by
    rw [hg8_chain1_map]
    simp only [hedge', hg2_chainAct1, Finsupp.lmapDomain_apply, hg5_chain1,
      Finsupp.linearCombination_mapDomain]
    rfl
  have e1 : ∀ z', hg8_H1map F (Submodule.Quotient.mk z') =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass (hg8_cycle1 F z') :=
    fun _ ↦ rfl
  have e2 : hg2_H1act ℤ g h (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨hg2_chainAct1 ℤ h z.1, by
        rw [LinearMap.mem_ker, hg2_bd1_act, LinearMap.mem_ker.mp z.2, map_zero]⟩ := rfl
  rw [e2, e1, e1]
  let Fm := ((singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom φ)
  let S := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (.down ℕ) 1).map Fm
  change _ = (ShortComplex.homologyMap S).hom _
  refine (congrArg _ ?_).trans (ShortComplex.moduleCatHomologyClass_naturality S _).symm
  exact Subtype.ext hc.symm

#print axioms cellular_H1_deck
end HodgeLean.Foundations.Program.G34Native
