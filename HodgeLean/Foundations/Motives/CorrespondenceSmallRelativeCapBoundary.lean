module

public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCap

@[expose] public section

/-! # Signed boundary compatibility for cap on complement-small chains
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The descended actual relative cap has the original signed boundary
formula on the complement-small quotient.
Source: Hatcher, Algebraic Topology, §3.3, the cap boundary formula. -/
theorem smallRelativeCap_boundary (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (hu : relativeCoboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u = 0)
    (c : (ccm14_smallRelativeComplex X S T).X (p + (q + 1))) :
    relativeBoundary ℚ (TopPair.ofSubset (X := X) Tᶜ) q
      (smallRelativeCap X S T p (q + 1) u c) =
      (-1 : ℚ) ^ p • smallRelativeCap X S T p q u
        ((ccm14_smallRelativeComplex X S T).d (p + (q + 1)) (p + q) c) := by
  letI : Epi ((ccm14_smallProjection X S T).f (p + (q + 1))) :=
    epi_of_isColimit_cofork (ccm14_projectionIsCokernel X S T (p + (q + 1)))
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ccm14_smallProjection X S T).f (p + (q + 1)))).mp inferInstance c
  have hπ := ConcreteCategory.congr_hom
    ((ccm14_smallProjection X S T).comm (p + (q + 1)) (p + q)) z
  have hcap := LinearMap.congr_fun
    (boundary_triadCapLift_eq_of_cocycle ℚ X Sᶜ Tᶜ p q u hu) z
  rw [smallRelativeCap_projection]
  simp only [ConcreteCategory.comp_apply] at hπ
  rw [hπ, smallRelativeCap_projection]
  exact hcap

#print axioms smallRelativeCap_boundary
end HodgeLean.Foundations.Motives
