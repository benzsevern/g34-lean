module

public import HodgeLean.Foundations.Library.Families.AbelianDeformJointLiftDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformLineTwistDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs

/-! Coordinates for the degree-one comparisons and the degree-two line correction. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformCohomology (CechPullback structureCech)
open AbelianDeformGluing (MarkedSmoothLift derivationCech)
open AbelianDeformMorphism (ComparisonMaps MorphismCover morphismCech)
open AbelianDeformPolarisation (Lie tangentPoint)
open AbelianDeformRosati (MumfordThickening)

universe u

/-- The marked fibre, induced cover, generator and its two actions used to
compute the twist comparison maps.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure TwistClosedFibre {k R : Type u} [Field k] [CommRing R] (ρ : R →+* k)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (j : X ⟶ X) (K : X.OrderedAffineCover) where
  fibre : Over (Spec (CommRingCat.of k))
  reduction : fibre.left ⟶ X
  square : IsPullback reduction fibre.hom f (Spec.map (CommRingCat.ofHom ρ))
  cover : fibre.left.OrderedAffineCover
  index : cover.ι ≃ K.ι
  preimage : ∀ i, cover.U i = reduction ⁻¹ᵁ K.U (index i)
  group : RelativeGroupLaw k fibre.hom
  generator : fibre ⟶ fibre
  reduces : generator.left ≫ reduction = reduction ≫ j
  refinement : fibre.left.OrderedAffineCover
  pullGenerator : CechPullback generator cover refinement
  pullIdentity : CechPullback (𝟙 fibre) cover refinement
  U : (structureCech fibre cover).homology 1 →ₗ[k] (structureCech fibre cover).homology 1
  U_on_refinement : ∀ w, pullIdentity.onH 1 (U w) = pullGenerator.onH 1 w
  D : Lie fibre group →ₗ[k] Lie fibre group
  D_on_points : ∀ v, (tangentPoint fibre group (D v)).val =
    (tangentPoint fibre group v).val ≫ generator.left

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

/-- The old Mumford square uses the reduction map of the marked smooth lift.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev markedTwistMumfordThickening
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (L : MarkedSmoothLift f π) (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R' L.g)
    (hadd : pullback.map f f L.g L.g L.reduction L.reduction
        σ[π] L.pullback.w.symm L.pullback.w.symm ≫
        Polarisation.addMor L.g G' = Polarisation.addMor f G ≫ L.reduction) :
    MumfordThickening f L.g G G' where
  base := σ[π]
  reduction := L.reduction
  cartesian := L.pullback
  add_commutes := hadd

/-- Degree-one coordinates for the actual coefficient maps into the common
morphism complex. Both maps act on the same twist class with the kernel of
the given base map as its coefficient module.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure GeneratorTwistCoordinates
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R']
    (π : R' →+* R) (ρ : R →+* k)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ X) (hj : j ≫ f = f)
    {K : X.OrderedAffineCover} {F : MorphismCover j K K}
    (T : ComparisonMaps j ((Category.assoc j f σ[π]).symm.trans (congrArg (· ≫ σ[π]) hj))
      (RingHom.ker π) F)
    (P : TwistClosedFibre ρ f j K) where
  twist :
    letI : Module k (RingHom.ker π) := Module.compHom _ (algebraMap k R')
    (CD[f; π; K].homology 1) ≃ₗ[ℤ]
      (((structureCech P.fibre P.cover).homology 1 ⊗[k] Lie P.fibre P.group) ⊗[k] RingHom.ker π)
  comparison :
    letI : Module k (RingHom.ker π) := Module.compHom _ (algebraMap k R')
    (CM[f; π; j; F].homology 1) ≃ₗ[ℤ]
      (((structureCech P.fibre P.cover).homology 1 ⊗[k] Lie P.fibre P.group) ⊗[k] RingHom.ker π)
  target_commutes :
    letI : Module k (RingHom.ker π) := Module.compHom _ (algebraMap k R')
    ∀ ξ : CD[f; π; K].cycles 1,
      comparison ((HomologicalComplex.homologyMap T.target 1).hom ((CD[f; π; K].homologyπ 1).hom ξ)) =
        TensorProduct.map (TensorProduct.map P.U LinearMap.id) LinearMap.id
          (twist ((CD[f; π; K].homologyπ 1).hom ξ))
  source_commutes :
    letI : Module k (RingHom.ker π) := Module.compHom _ (algebraMap k R')
    ∀ ξ : CD[f; π; K].cycles 1,
      comparison ((HomologicalComplex.homologyMap T.source 1).hom ((CD[f; π; K].homologyπ 1).hom ξ)) =
        TensorProduct.map (TensorProduct.map LinearMap.id P.D) LinearMap.id
          (twist ((CD[f; π; K].homologyπ 1).hom ξ))

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
