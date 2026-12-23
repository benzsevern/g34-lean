module

public import HodgeLean.Foundations.Program.G34Native.SingularSquareBoundary
public import HodgeLean.Foundations.Program.G34Native.SingularRelativeCocycleDescent

@[expose] public section

/-! # Relative cycles carried by periodic singular squares -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- A periodic square whose two side loops lie in a subspace gives an actual
relative cycle. The seam cancels as a singular chain.
Source: Hatcher, Algebraic Topology, §2.1, relative chains. -/
theorem singularSquare_relative_cycle {X : Type} [TopologicalSpace X]
    (H : C(unitInterval × unitInterval, X)) (A : Set X)
    (hseam : singularSquareTop H = singularSquareBottom H)
    (hr : ∀ t, singularSquareRightReverse H t ∈ A)
    (hl : ∀ t, singularSquareLeft H t ∈ A) :
    let P := TopPair.ofSubset (X := TopCat.of X) A
    (((relativeChainFunctor ℤ).obj P).sc 2).g.hom
      (((relativeChainProjection ℤ P).f 2).hom (singularSquareChain H)) = 0 := by
  intro P
  let r : C(unitInterval, A) :=
    ⟨fun t ↦ ⟨singularSquareRightReverse H t, hr t⟩,
      (singularSquareRightReverse H).continuous.subtype_mk _⟩
  let l : C(unitInterval, A) :=
    ⟨fun t ↦ ⟨singularSquareLeft H t, hl t⟩,
      (singularSquareLeft H).continuous.subtype_mk _⟩
  let u := Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex r) +
    Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex l)
  have hu : hg8_chainMap (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) 1 u =
      Simplicial.boundary ℤ 1 (singularSquareChain H) := by
    rw [singularSquare_boundary, hseam]
    simp only [u, map_add, Simplicial.chainOfSimplex_map]
    have er : (TopCat.toSSet.map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)))).app _
          (b3Rest2_pathSimplex r) = b3Rest2_pathSimplex (singularSquareRightReverse H) := rfl
    have el : (TopCat.toSSet.map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)))).app _
          (b3Rest2_pathSimplex l) = b3Rest2_pathSimplex (singularSquareLeft H) := rfl
    rw [er, el]
    abel
  let K := (relativeChainFunctor ℤ).obj P
  change (K.d 2 ((ComplexShape.down ℕ).next 2)).hom _ = 0
  rw [ChainComplex.next_nat_succ 1]
  have hd := congrArg (fun m ↦ m.hom (singularSquareChain H))
    ((relativeChainProjection ℤ P).comm 2 1)
  change (K.d 2 1).hom (((relativeChainProjection ℤ P).f 2).hom _) =
    ((relativeChainProjection ℤ P).f 1).hom
      (Simplicial.boundary ℤ 1 (singularSquareChain H)) at hd
  rw [hd]
  have hz := congrArg (fun m ↦ (m.f 1).hom u)
    (subspaceChainMap_relativeChainProjection ℤ P)
  exact (congrArg ((relativeChainProjection ℤ P).f 1).hom hu.symm).trans hz

end HodgeLean.Foundations.Program.G34Native
