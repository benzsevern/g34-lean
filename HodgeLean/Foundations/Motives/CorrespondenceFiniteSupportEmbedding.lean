module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportContributionCoordinates
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeMapOffSupport

@[expose] public section

/-! # Individual finite-support contributions under actual embeddings
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs Classical
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original ambient map with its literal inverse-image support pair.
Source: Hatcher, Algebraic Topology, §2.1. -/
def preimageSupportPairMap {X Y : TopCat.{0}} (f : X ⟶ Y) (B : Set Y) :
    TopPair.ofSubset (X := X) (f ⁻¹' B)ᶜ ⟶ TopPair.ofSubset (X := Y) Bᶜ :=
  TopPair.ofSubsetHom f (fun _ hx => hx)

/-- An injective ambient map carries the original point-complement pair.
Source: Hatcher, Algebraic Topology, §2.2. -/
def injectivePointPairMap {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Function.Injective f) (x : X) :
    pointComplementPair x ⟶ pointComplementPair (f x) :=
  TopPair.ofSubsetHom f (fun _ hx h => hx (hf h))

/-- Each actual finite-support contribution is carried to its corresponding
ambient contribution by an injective map, including embeddings of open
component neighbourhoods. No scalar is introduced.
Source: Hatcher, Algebraic Topology, §2.2, excision and relative Mayer--Vietoris. -/
theorem finiteSupportContribution_embedding {X Y : TopCat.{0}} [T1Space X] [T1Space Y]
    (f : X ⟶ Y) (hf : Function.Injective f) (B : Set Y) (hB : B.Finite)
    (hA : (f ⁻¹' B).Finite) (n : ℕ) (x : f ⁻¹' B)
    (α : RelativeHomology ℚ (pointComplementPair x.val) n) :
    relativeHomologyMap ℚ n (preimageSupportPairMap f B)
      (finiteSupportContribution X (f ⁻¹' B) hA n x α) =
    finiteSupportContribution Y B hB n ⟨f x.val, x.property⟩
      (relativeHomologyMap ℚ n (injectivePointPairMap f hf x.val) α) := by
  let E := finiteSupportLocalizationEquiv Y B hB n
  apply E.injective
  change finiteSupportLocalization Y B n
      (relativeHomologyMap ℚ n (preimageSupportPairMap f B)
        (finiteSupportContribution X (f ⁻¹' B) hA n x α)) =
    E (E.symm (Pi.single ⟨f x.val, x.property⟩
      (relativeHomologyMap ℚ n (injectivePointPairMap f hf x.val) α)))
  rw [LinearEquiv.apply_symm_apply]
  funext y
  change relativeHomologyMap ℚ n
      (supportInclusionPairMap Y (Set.singleton_subset_iff.mpr y.property))
      (relativeHomologyMap ℚ n (preimageSupportPairMap f B)
        (finiteSupportContribution X (f ⁻¹' B) hA n x α)) = _
  rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp]
  by_cases hy : ∃ z, f z = y.val
  · rcases y with ⟨y, hyB⟩
    obtain ⟨z, rfl⟩ := hy
    let z' : f ⁻¹' B := ⟨z, hyB⟩
    have he : preimageSupportPairMap f B ≫
        supportInclusionPairMap Y (Set.singleton_subset_iff.mpr hyB) =
      supportInclusionPairMap X (Set.singleton_subset_iff.mpr z'.property) ≫
        injectivePointPairMap f hf z := by
      apply MorphismProperty.Arrow.Hom.ext <;> rfl
    rw [he, relativeHomologyMap_comp, LinearMap.comp_apply]
    have hc := congrFun (finiteSupportLocalization_contribution X (f ⁻¹' B) hA n x α) z'
    change relativeHomologyMap ℚ n
      (supportInclusionPairMap X (Set.singleton_subset_iff.mpr z'.property))
      (finiteSupportContribution X (f ⁻¹' B) hA n x α) = _ at hc
    rw [hc]
    by_cases hz : z' = x
    · have hzv : z = x.val := congrArg Subtype.val hz
      subst z
      simp only [z', Pi.single_eq_same]
    · have hyx : (⟨f z, hyB⟩ : B) ≠ ⟨f x.val, x.property⟩ := by
        intro h
        exact hz (Subtype.ext (hf (congrArg Subtype.val h)))
      rw [Pi.single_eq_of_ne hz, map_zero, Pi.single_eq_of_ne hyx]
  · have hzero : relativeHomologyMap ℚ n
        (preimageSupportPairMap f B ≫
          supportInclusionPairMap Y (Set.singleton_subset_iff.mpr y.property)) = 0 := by
      apply relativeHomologyMap_zero_of_range_subset ({y.val} : Set Y)ᶜ
      intro z hz
      exact hy ⟨z, hz⟩
    rw [hzero, LinearMap.zero_apply]
    have hyx : y ≠ ⟨f x.val, x.property⟩ := by
      intro h
      exact hy ⟨x.val, (congrArg Subtype.val h).symm⟩
    rw [Pi.single_eq_of_ne hyx]

end HodgeLean.Foundations.Motives
