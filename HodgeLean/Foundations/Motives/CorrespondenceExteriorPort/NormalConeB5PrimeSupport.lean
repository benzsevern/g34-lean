module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5NormalizedSupport
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5PrimeCharts

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular

set_option backward.isDefEq.respectTransparency false in

theorem a3b5_prime_normalized_support_eq (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [IsNoetherian X.left] [Smooth X.hom] [IsSeparated X.hom]
    (x : X.left) (p : ℕ) (hx : Order.coheight x = p) (T : Closeds (ComplexPoint X))
    (hT : (T : Set (ComplexPoint X)) ⊆ a3b4_cycleSupport X.hom
      (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance))
    (β : RelativeCohomology ℚ (TopPair.ofSubset (T : Set (ComplexPoint X))ᶜ) (2 * p))
    (hβ : a3b4_IsCycleClass X.hom
      (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) p
      (a3b5_enlarge hT (2 * p) β)) :
    (T : Set (ComplexPoint X)) = a3b4_cycleSupport X.hom
      (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) := by
  let s := cycleComponentι X.left x ≫ X.hom
  let Y := Over.mk s
  let A := s.smoothLocus
  let i : Y ⟶ X := Over.homMk (cycleComponentι X.left x) rfl
  haveI : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (cycleComponentι X.left x))
  haveI : IsIntegral Y.left := inferInstanceAs (IsIntegral (cycleComponent X.left x))
  haveI : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType s)
  obtain ⟨z₀, hz₀⟩ := s.dense_smoothLocus_of_perfectField.nonempty
  letI : Nonempty A := ⟨⟨z₀, hz₀⟩⟩
  have hd := a3b5_imageCycle_dense_open i A
  have hs := a3b5_imageCycle_support_eq_range i
  change a3b4_cycleSupport X.hom
    (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) =
      Set.range (Point.map i) at hs
  apply Set.Subset.antisymm hT
  apply hd.trans
  apply closure_minimal ?_ T.isClosed
  rintro b ⟨z, hz, rfl⟩
  let H := openHomeomorph Y A
  let zA := H.symm ⟨z, hz⟩
  have hzA : Point.map (openInclusion Y A) zA = z :=
    congrArg Subtype.val (H.apply_symm_apply ⟨z, hz⟩)
  obtain ⟨e, hez, he, hhol⟩ := a3b5_prime_smooth_holChart X x p hx zA
  change Point.map i (Point.map (openInclusion Y A) zA) ∈ e.source at hez
  rw [hzA] at hez
  have hbS : Point.map i z ∈ a3b4_cycleSupport X.hom
      (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) := by
    rw [hs]
    exact ⟨z, rfl⟩
  obtain ⟨W, hW, hWo, hbW, hnorm⟩ := hβ (dim X.left - p) e he (Point.map i z) hez hbS hhol
  have hm : a3b4_multiplicity X.hom
      (a3b3_imageCycle (ccm3_primeIdeal X.left x).subschemeι inferInstance) (Point.map i z) = 1 := by
    apply a3b5_prime_imageCycle_multiplicity
    rwa [a3b5_prime_imageCycle_support] at hbS
  rw [hm, one_smul] at hnorm
  exact a3b5_normalized_point_mem_support (TopCat.of (ComplexPoint X)) _ T hT T.isClosed
    (dim X.left - p) p e he (Point.map i z) hez hbS β W hW hWo hbW hnorm

#print axioms a3b5_prime_normalized_support_eq
end HodgeLean.Adapters
