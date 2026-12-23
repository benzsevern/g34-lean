module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportNaturality
public import HodgeLean.Adapters.NormalConeB4Defs

@[expose] public section

/-! # Ordinary classes after forgetting relative supports
-/

noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Restricting to the universal neighborhood and then forgetting support
gives the original absolute class under the universal-subtype homeomorphism. -/
theorem relativeCohomologyToAbsolute_univ_restriction
    (R : Type) [Field R] (M : TopCat) (S : Set M) (n : ℕ)
    (β : RelativeCohomology R (TopPair.ofSubset (X := M) Sᶜ) n) :
    cohomologyMap R n
      (TopCat.ofHom ⟨(Homeomorph.Set.univ M).symm, (Homeomorph.Set.univ M).symm.continuous⟩)
      (relativeCohomologyToAbsolute R (neighborhoodSupportComplementPair Set.univ S) n
        (relativeCohomologyMap R n (HodgeLean.Adapters.a3b4_neighborhoodPairMap Set.univ S) β)) =
      relativeCohomologyToAbsolute R (TopPair.ofSubset (X := M) Sᶜ) n β := by
  rw [relativeCohomologyToAbsolute_map]
  have hc : TopCat.ofHom
      ⟨(Homeomorph.Set.univ M).symm, (Homeomorph.Set.univ M).symm.continuous⟩ ≫
      TopPair.Hom.fst (HodgeLean.Adapters.a3b4_neighborhoodPairMap Set.univ S) = 𝟙 M := rfl
  have hcomp := LinearMap.congr_fun (cohomologyMap_comp R n
    (TopCat.ofHom ⟨(Homeomorph.Set.univ M).symm, (Homeomorph.Set.univ M).symm.continuous⟩)
    (TopPair.Hom.fst (HodgeLean.Adapters.a3b4_neighborhoodPairMap Set.univ S)))
    (relativeCohomologyToAbsolute R (TopPair.ofSubset (X := M) Sᶜ) n β)
  rw [hc, cohomologyMap_id] at hcomp
  exact hcomp.symm

/-- Ambiently homotopic maps give equal ordinary pullbacks of a relative class. -/
theorem relative_class_absolute_pullback_homotopy
    (R : Type) [Field R] {M : TopCat} {Y : TopPair} {f g : M ⟶ Y.fst}
    (H : TopCat.Homotopy f g) (n : ℕ) (β : RelativeCohomology R Y n) :
    cohomologyMap R n f (relativeCohomologyToAbsolute R Y n β) =
      cohomologyMap R n g (relativeCohomologyToAbsolute R Y n β) := by
  let f' : TopPair.ofTopCat M ⟶ Y := TopPair.ofHom f (TopCat.isInitialPEmpty.to _)
    (by ext x; exact PEmpty.elim x)
  let g' : TopPair.ofTopCat M ⟶ Y := TopPair.ofHom g (TopCat.isInitialPEmpty.to _)
    (by ext x; exact PEmpty.elim x)
  have heq : relativeCohomologyMap R n f' = relativeCohomologyMap R n g' :=
    relativeCohomology_homotopy_from_empty H n
  have hβ := congrArg (relativeCohomologyToAbsolute R (TopPair.ofTopCat M) n)
    (LinearMap.congr_fun heq β)
  rw [relativeCohomologyToAbsolute_map, relativeCohomologyToAbsolute_map] at hβ
  exact hβ

end HodgeLean.Foundations.Motives
