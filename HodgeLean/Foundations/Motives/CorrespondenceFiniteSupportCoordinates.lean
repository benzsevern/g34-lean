module

public import HodgeLean.Foundations.Motives.CorrespondenceFiniteSupportAssembly

@[expose] public section

/-! # Actual point coordinates on finite relative supports
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restrict an actual relative class to every point of its specified support.
Source: Hatcher, Algebraic Topology, §2.2, local homology. -/
def finiteSupportLocalization (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    RelativeHomology ℚ (TopPair.ofSubset (X := X) Aᶜ) n →ₗ[ℚ]
      ∀ x : A, RelativeHomology ℚ (TopPair.ofSubset (X := X) ({x.val} : Set X)ᶜ) n where
  toFun c x := relativeHomologyMap ℚ n
    (supportInclusionPairMap X (Set.singleton_subset_iff.mpr x.property)) c
  map_add' _ _ := by funext x; exact map_add _ _ _
  map_smul' _ _ := by funext x; exact map_smul _ _ _

/-- The original point-restriction map is bijective for every finite support,
without an orientation or manifold premise.
Source: Hatcher, Algebraic Topology, §2.2, relative Mayer--Vietoris. -/
theorem finiteSupportLocalization_bijective (X : TopCat.{0}) [T1Space X]
    (A : Set X) (hA : A.Finite) (n : ℕ) :
    Function.Bijective (finiteSupportLocalization X A n) := by
  classical
  constructor
  · intro c d hcd
    apply sub_eq_zero.mp
    apply finite_support_detected_by_points X A hA n (c - d)
    intro x hx
    have he := congrFun hcd ⟨x, hx⟩
    change relativeHomologyMap ℚ n
      (supportInclusionPairMap X (Set.singleton_subset_iff.mpr hx)) c =
      relativeHomologyMap ℚ n
        (supportInclusionPairMap X (Set.singleton_subset_iff.mpr hx)) d at he
    rw [map_sub, he, sub_self]
  · intro v
    let v' : ∀ x : X, RelativeHomology ℚ
        (TopPair.ofSubset (X := X) ({x} : Set X)ᶜ) n :=
      fun x => if hx : x ∈ A then v ⟨x, hx⟩ else 0
    obtain ⟨c, hc⟩ := finite_support_local_classes_exist X A hA n v'
    refine ⟨c, ?_⟩
    funext x
    exact (hc x.val x.property).trans (dif_pos x.property)

#print axioms finiteSupportLocalization
#print axioms finiteSupportLocalization_bijective
end HodgeLean.Foundations.Motives
