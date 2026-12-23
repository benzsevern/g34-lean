module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCycleLift
public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.RationalHomologyManifold.CapSmallChains
public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.RationalHomologyManifold.PrismSumHomotopy

@[expose] public section

/-! # Actual homology support of locally zero cap products
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Foundations.RationalHomologyManifold
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A cocycle zero on one member of an open cover caps every homology class
into the image of the other member's actual singular homology.
Source: Hatcher, Algebraic Topology, §§2.1 and 3.3, subordinate chains and cap support. -/
theorem supported_cap_homology_lift (X : TopCat.{0}) (U A : Set X)
    (hU : IsOpen U) (hA : IsOpen A) (hcover : U ∪ A = Set.univ) (p q : ℕ)
    (φ : Cocycle ℚ (TopCat.toSSet.obj X) p)
    (hφ : cochainMap ℚ (TopCat.toSSet.map (TopPair.ofSubset (X := X) U).map) p φ.1 = 0)
    (w : (SingularChainComplex ℚ X).homology (p + q)) :
    ∃ y : (((chainPairFunctor ℚ).obj (TopPair.ofSubset (X := X) A)).left).homology q,
      HomologicalComplex.homologyMap
        ((chainPairFunctor ℚ).obj (TopPair.ofSubset (X := X) A)).hom q y =
          capHomologyMap ℚ p q φ.1 φ.2 w := by
  let K := SingularChainComplex ℚ X
  obtain ⟨z, rfl⟩ := (K.sc (p + q)).moduleCatHomologyClass_surjective w
  obtain ⟨m, hm⟩ := relative_cap_subdivision_eventually_zero X U A hU hA hcover p q φ.1 hφ z.1
  let s := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ)
    (p + q)).map (rationalSubdivisionIterate X m)
  let z' := ShortComplex.moduleCatCycleMap s z
  let c := capShortComplexHom ℚ p q φ.1 φ.2
  let v := ShortComplex.moduleCatCycleMap c z'
  have hv : (relativeChainProjection ℚ (TopPair.ofSubset (X := X) A)).f q v.1 = 0 := by
    have he : v.1 = cap ℚ p q φ.1 ((rationalSubdivisionIterate X m).f (p + q) z.1) := by
      change (c.τ₂.hom) (s.τ₂.hom z.1) = _
      simp only [c, capShortComplexHom_τ₂]
      rfl
    rw [he]
    simpa only [Nat.add_zero] using hm 0
  obtain ⟨y, hy⟩ := supported_homology_class_lift (TopPair.ofSubset (X := X) A) q v hv
  refine ⟨y, hy.trans ?_⟩
  have hs := ShortComplex.moduleCatHomologyClass_naturality s z
  have hid : HomologicalComplex.homologyMap (rationalSubdivisionIterate X m) (p + q) =
      𝟙 (K.homology (p + q)) := by
    simpa using (rationalPrismSumHomotopy X m).homologyMap_eq (p + q)
  change HomologicalComplex.homologyMap (rationalSubdivisionIterate X m) (p + q)
    ((K.sc (p + q)).moduleCatHomologyClass z) =
      (K.sc (p + q)).moduleCatHomologyClass z' at hs
  rw [hid] at hs
  change (K.sc q).moduleCatHomologyClass (ShortComplex.moduleCatCycleMap c z') = _
  exact (ShortComplex.moduleCatHomologyClass_naturality c z').symm.trans
    (congrArg (capHomologyMap ℚ p q φ.1 φ.2) hs.symm)

#print axioms supported_cap_homology_lift
end HodgeLean.Foundations.Motives
