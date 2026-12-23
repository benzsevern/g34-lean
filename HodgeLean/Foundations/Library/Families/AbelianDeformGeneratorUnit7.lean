module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Proofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorRefinement
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Operators

/-! Degree-one operator and defect comparisons for the marked abelian scheme.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism
open AbelianDeformCohomology (structureCech)
open AbelianDeformPolarisation (Lie)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

/-- Composition summands agree in homology on a common paired refinement.
The two evaluations differ by the mixed-pair Čech coboundary.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem compositionSummands_eq_on_common_refinement :
    CompositionSummandsAgreeOnRefinement.{u} :=
  compositionSummands_eq_on_common_refinement_aux

/-- The affine tangent coordinates transport both comparison maps in degree one.
The target acts on coherent cohomology and the source on the Lie factor.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem invariant_degreeOne_cech_transport
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (K : X.left.OrderedAffineCover) (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (ops : DegreeOneEndomorphismOperators ρ X K₀) :
    let X₀ := BC[ρ].obj X
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let E := ((structureCech X₀ K₀).homology 1 ⊗[k] Lie X₀ G₀) ⊗[k] RingHom.ker (π : R' →+* R)
    let C := CD[X.hom; (π : R' →+* R); K]
    ∃ (eC : C.homology 1 ≃+ E) (coord : InvariantDefectCoordinates π ρ X K),
      ∀ (j : X ⟶ X) [IsMonHom j] (F : MorphismCover j.left K K)
        (hj : j.left ≫ (X.hom ≫ σ[(π : R' →+* R)]) = X.hom ≫ σ[(π : R' →+* R)])
        (T : ComparisonMaps j.left hj (RingHom.ker (π : R' →+* R)) F) (x : C.homology 1),
        coord.equiv j F K₀ ((HomologicalComplex.homologyMap T.target 1).hom x) =
          TensorProduct.map (TensorProduct.map (ops.coherent j) LinearMap.id) LinearMap.id (eC x) ∧
        coord.equiv j F K₀ ((HomologicalComplex.homologyMap T.source 1).hom x) =
          TensorProduct.map (TensorProduct.map LinearMap.id (ops.lie j)) LinearMap.id (eC x) :=
  invariant_degreeOne_cech_transport_aux π ρ hπ hsmall X K K₀ ops

/-- The class of the composite is the sum of the two transported defect terms.
Both classes use the normalized coordinates on their respective covers.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem invariant_degreeOne_composite_defect
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (K₀ : (BC[ρ].obj X).left.OrderedAffineCover) (ops : DegreeOneEndomorphismOperators ρ X K₀)
    (j : X ⟶ X) [IsMonHom j] {K : X.left.OrderedAffineCover}
    (F : MorphismCover j.left K K) (H : MorphismCover j.left F.cover F.cover)
    (coord : InvariantDefectCoordinates π ρ X K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L) :
    let J : MorphismCover (j ≫ j).left K K := compositeMorphismCover F F H
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    let N := CM[X.hom; (π : R' →+* R); (j ≫ j).left; J]
    ∀ (m : LocalMaps j.left F A A) (z : M.cycles 1),
      m.RepresentsDefect e e ((M.iCycles 1).hom z) →
      ∀ (m' : LocalMaps (j ≫ j).left J A A) (z' : N.cycles 1),
        m'.RepresentsDefect e e ((N.iCycles 1).hom z') →
        let o := coord.equiv j F K₀ ((M.homologyπ 1).hom z)
        coord.equiv (j ≫ j) J K₀ ((N.homologyπ 1).hom z') =
          TensorProduct.map (TensorProduct.map (ops.coherent j) LinearMap.id) LinearMap.id o +
          TensorProduct.map (TensorProduct.map LinearMap.id (ops.lie j)) LinearMap.id o :=
  invariant_degreeOne_composite_defect_aux compositionSummands_eq_on_common_refinement
    π ρ hπ hsmall X K₀ ops j F H coord A e he L hL

/-- The defect class of the marked realization is additive under pointwise addition.
The marked identity has defect class zero.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem invariant_degreeOne_defect_additive
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (coord : InvariantDefectCoordinates π ρ X K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L) :
    let X₀ := BC[ρ].obj X
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let E := ((structureCech X₀ K₀).homology 1 ⊗[k] Lie X₀ G₀) ⊗[k] RingHom.ker (π : R' →+* R)
    ∃ o : Additive (X ⟶ X) →+ E,
      o (Additive.ofMul (𝟙 X)) = 0 ∧
      ∀ (j : X ⟶ X) (F : MorphismCover j.left K K),
        let M := CM[X.hom; (π : R' →+* R); j.left; F]
        ∀ (m : LocalMaps j.left F A A) (z : M.cycles 1),
          m.RepresentsDefect e e ((M.iCycles 1).hom z) →
          o (Additive.ofMul j) = coord.equiv j F K₀ ((M.homologyπ 1).hom z) :=
  invariant_degreeOne_defect_additive_aux π ρ hπ hsmall X K₀ coord A e he L hL

#print axioms compositionSummands_eq_on_common_refinement
#print axioms invariant_degreeOne_cech_transport
#print axioms invariant_degreeOne_composite_defect
#print axioms invariant_degreeOne_defect_additive

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
