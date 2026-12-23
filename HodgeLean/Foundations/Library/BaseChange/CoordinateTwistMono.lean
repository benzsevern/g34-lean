module

public import HodgeLean.Foundations.Library.BaseChange.CoherentFiniteSums

@[expose] public section

/-! # The coordinate-power embedding of a native module sheaf -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace AlgebraicGeometry.ProjSpace
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra Abelian.hasFiniteBiproducts
variable (R : Type u) [CommRing R] (n : ℕ)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- Coordinate-power tensors jointly detect sections on every open subset.
Source: Hartshorne, Algebraic Geometry, II.5, standard affine cover. -/
theorem coordinateTwist_sections_jointly_injective (F : (Proj 𝒜).Modules)
    (d : ℕ) (U : (Proj 𝒜).Opens) (x y : Γ(F, U))
    (h : ∀ j : Fin (n + 1),
      (tensorGlobalSectionHom F (tensorPowSection (twistingCoordinateSection R n j) d)).app U x =
      (tensorGlobalSectionHom F (tensorPowSection (twistingCoordinateSection R n j) d)).app U y) :
    x = y := by
  let V : ULift.{u} (Fin (n + 1)) → (Proj 𝒜).Opens := fun i => U ⊓ twistingCover R n i
  apply (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible F V U
    (fun _ => inf_le_left) (by
      dsimp only [V]
      rw [← inf_iSup_eq, iSup_twistingCover, inf_top_eq])).1 x y
  intro i
  let φ := tensorGlobalSectionHom F
    (tensorPowSection (twistingCoordinateSection R n i.down) d)
  have heq := congrArg (fun z : Γ(F ⊗ (twistingSheaf R n).tensorPow d, U) =>
    (F ⊗ (twistingSheaf R n).tensorPow d).presheaf.map
      (homOfLE (inf_le_left : V i ≤ U)).op z) (h i.down)
  have hn (z : Γ(F, U)) :
      φ.app (V i) (F.presheaf.map (homOfLE (inf_le_left : V i ≤ U)).op z) =
        (F ⊗ (twistingSheaf R n).tensorPow d).presheaf.map
          (homOfLE (inf_le_left : V i ≤ U)).op (φ.app U z) :=
    (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality
      (homOfLE (inf_le_left : V i ≤ U)).op) z)
  rw [← hn x, ← hn y] at heq
  exact ((isFrameOn_twistingCoordinateSection R n i.down).tensorPowSection_monoidalV2 d
    |>.bijective_tensorSections F le_top inf_le_right).1 heq

/-- The actual coordinate-power morphism into a finite sum of twists. -/
def coordinateTwistEmbedding (F : (Proj 𝒜).Modules) (d : ℕ) :
    F ⟶ ⨁ (fun _ : ULift.{u} (Fin (n + 1)) => F ⊗ (twistingSheaf R n).tensorPow d) :=
  biproduct.lift fun j =>
    tensorGlobalSectionHom F (tensorPowSection (twistingCoordinateSection R n j.down) d)

/-- The coordinate-power embedding is monic for every native module, with
no regularity or torsion-free hypothesis.
Source: Hartshorne, Algebraic Geometry, II.5, coordinate trivializations. -/
theorem coordinateTwistEmbedding_mono (F : (Proj 𝒜).Modules) (d : ℕ) :
    Mono (coordinateTwistEmbedding R n F d) := by
  constructor
  intro Z g h heq
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro z
  apply coordinateTwist_sections_jointly_injective R n F d U
  intro j
  have hj := congrArg (fun k => k ≫ biproduct.π
    (fun _ : ULift.{u} (Fin (n + 1)) => F ⊗ (twistingSheaf R n).tensorPow d) (ULift.up j)) heq
  simp only [Category.assoc, coordinateTwistEmbedding, biproduct.lift_π] at hj
  exact congrArg (fun k : Z ⟶ F ⊗ (twistingSheaf R n).tensorPow d => k.app U z) hj

#print axioms coordinateTwist_sections_jointly_injective
#print axioms coordinateTwistEmbedding
#print axioms coordinateTwistEmbedding_mono
end AlgebraicGeometry.ProjSpace
