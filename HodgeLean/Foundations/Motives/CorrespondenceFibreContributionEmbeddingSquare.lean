module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportEmbeddingTransport
public import HodgeLean.Foundations.Motives.CorrespondenceFibreLocalizationMap

@[expose] public section

/-! # Original fibre contributions through embedded neighbourhood squares
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A commuting square of actual embeddings carries each restricted fibre
contribution to exactly the original ambient fibre contribution.
Source: Hatcher, Algebraic Topology, §2.2, excision and local degree. -/
theorem fibre_contribution_embedding_square
    {X X' Y Y' : TopCat.{0}} [T1Space X] [T1Space X']
    (f : X ⟶ Y) (g : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hcomm : u ≫ f = g ≫ v) (y : Y')
    (hA : (g ⁻¹' ({y} : Set Y')).Finite)
    (hB : (f ⁻¹' ({v y} : Set Y)).Finite)
    (n : ℕ) (x : X') (hx : g x = y)
    (α : RelativeHomology ℚ (pointComplementPair x) n) :
    relativeHomologyMap ℚ n (fibreComplementPairMap f (v y))
      (finiteSupportContribution X (f ⁻¹' ({v y} : Set Y)) hB n
        ⟨u x, (ConcreteCategory.congr_hom hcomm x).trans (congrArg v hx)⟩
        (relativeHomologyMap ℚ n (injectivePointPairMap u hu x) α)) =
    relativeHomologyMap ℚ n (injectivePointPairMap v hv y)
      (relativeHomologyMap ℚ n (fibreComplementPairMap g y)
        (finiteSupportContribution X' (g ⁻¹' ({y} : Set Y')) hA n ⟨x, hx⟩ α)) := by
  have hc (z : X') : f (u z) = v (g z) := ConcreteCategory.congr_hom hcomm z
  let A := g ⁻¹' ({y} : Set Y')
  let B := f ⁻¹' ({v y} : Set Y)
  have hAB : u ⁻¹' B = A := by
    ext z
    change f (u z) = v y ↔ g z = y
    rw [hc z]
    exact hv.eq_iff
  let J := specifiedSupportPairMap u A B hAB
  have hJ : J ≫ fibreComplementPairMap f (v y) =
      fibreComplementPairMap g y ≫ injectivePointPairMap v hv y := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext z
      apply Subtype.ext
      exact ConcreteCategory.congr_hom hcomm z.val
    · ext z
      exact ConcreteCategory.congr_hom hcomm z
  have he := finiteSupportContribution_embedding_transport u hu A B hAB hA hB n ⟨x, hx⟩ α
  change relativeHomologyMap ℚ n J
      (finiteSupportContribution X' A hA n ⟨x, hx⟩ α) = _ at he
  rw [← he, ← LinearMap.comp_apply, ← relativeHomologyMap_comp, hJ,
    relativeHomologyMap_comp, LinearMap.comp_apply]

end HodgeLean.Foundations.Motives
