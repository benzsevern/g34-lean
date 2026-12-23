module

import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Split
import all HodgeLean.Foundations.Library.Families.AbelianDeformMorphismProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorComposition
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorLocalComposition

/-! The two coordinate contributions of the defect of composed local maps. -/

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism

universe u

attribute [local instance 1100] Preorder.smallCategory

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

set_option maxHeartbeats 400000 in
private theorem composite_cycle_summands
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R} [Surjective σ[π]]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (H : MorphismCover j F.cover F.cover) (e : A.Transitions) (he : e.IsCocycle)
    {m : LocalMaps j F A A} :
    let M := CM[f; π; j; F]
    let N := CM[f; π; j ≫ j; compositeMorphismCover F F H]
    ∀ (z : M.cycles 1) (zz : N.cycles 1),
      m.RepresentsDefect e e ((M.iCycles 1).hom z) →
      (compositeLocalMaps H e m).RepresentsDefect e e ((N.iCycles 1).hom zz) →
      ∃ v w : N.cycles 1, zz = v + w ∧
        CompositionCochainFormulas hj (RingHom.ker π) H ((M.iCycles 1).hom z)
          ((N.iCycles 1).hom v) ((N.iCycles 1).hom w) := by
  intro M N z zz hz hzz
  have hsplit := compositeDefect_cycles_eq_add (π := π) (f := f) (j := j)
    (K := K) (F := F) (A := A) (m := m) hj H e he z hz zz hzz
  obtain ⟨_, _, v, w, hsum, hv, hw, hlocal⟩ := hsplit
  refine ⟨v, w, hsum, ?_⟩
  rw [hv, hw]
  exact hlocal

set_option maxHeartbeats 800000 in
private theorem composite_defect_class_summands
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [IsSeparated X.hom] (j : X ⟶ X)
    {K : X.left.OrderedAffineCover} (F : MorphismCover j.left K K)
    (H : MorphismCover j.left F.cover F.cover)
    (A : LiftAtlas π X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom π) (hL : e.Realizes L)
    (hj : j.left ≫ (X.hom ≫ σ[π]) = X.hom ≫ σ[π]) :
    let J : MorphismCover (j ≫ j).left K K := compositeMorphismCover F F H
    let M := CM[X.hom; π; j.left; F]
    let N := CM[X.hom; π; (j ≫ j).left; J]
    ∀ (m : LocalMaps j.left F A A) (z : M.cycles 1),
      m.RepresentsDefect e e ((M.iCycles 1).hom z) →
      ∀ (m' : LocalMaps (j ≫ j).left J A A) (z' : N.cycles 1),
        m'.RepresentsDefect e e ((N.iCycles 1).hom z') →
        ∃ v w : N.cycles 1, (N.homologyπ 1).hom z' = (N.homologyπ 1).hom (v + w) ∧
          CompositionCochainFormulas hj (RingHom.ker π) H ((M.iCycles 1).hom z)
            ((N.iCycles 1).hom v) ((N.iCycles 1).hom w) := by
  intro J M N m z hz m' z' hz'
  letI : Surjective σ[π] := AbelianDeformMorphism.specMap_surjective_squareZero hπ hI
  have hobstruction := morphism_lift_obstruction_eq_zero_iff π hπ hI X.hom X.hom
    (j ≫ j).left (Over.w (j ≫ j))
    J A A e e he he L L hL hL
  obtain ⟨_, _, hclass, _⟩ := hobstruction
  let mm := compositeLocalMaps H e m
  obtain ⟨zz, hzz⟩ := (hclass mm).1
  -- The obstruction class compares representatives on the given paired cover.
  have hsame : (N.homologyπ 1).hom z' = (N.homologyπ 1).hom zz :=
    ((hclass m').2 z' hz').trans (((hclass mm).2 zz hzz).symm)
  have hsplit := composite_cycle_summands (π := π) (f := X.hom) (j := j.left)
    (K := K) (F := F) (A := A) (m := m) hj H e he z zz hz hzz
  obtain ⟨v, w, hsum, hlocal⟩ := hsplit
  exact ⟨v, w, hsame.trans (congrArg (N.homologyπ 1).hom hsum), hlocal⟩

/-- Additive coordinates send the homology class of a cycle sum to the sum of the coordinates. -/
private theorem coordinate_sum_of_homology_eq
    {R' : Type u} [CommRing R'] (C : CochainComplex (ModuleCat.{u} R') ℕ)
    {E : Type u} [AddCommGroup E] (c : C.homology 1 ≃+ E)
    (z v w : C.cycles 1) {a b : E}
    (hsum : (C.homologyπ 1).hom z = (C.homologyπ 1).hom (v + w))
    (hv : c ((C.homologyπ 1).hom v) = a) (hw : c ((C.homologyπ 1).hom w) = b) :
    c ((C.homologyπ 1).hom z) = a + b := by
  let q : C.cycles 1 →ₗ[R'] C.homology 1 := (C.homologyπ 1).hom
  calc
    c (q z) = c (q (v + w)) := congrArg c hsum
    _ = c (q v + q w) := congrArg c (q.map_add v w)
    _ = c (q v) + c (q w) := c.map_add (q v) (q w)
    _ = a + b := congrArg₂ (· + ·) hv hw

set_option maxHeartbeats 400000 in
private theorem composite_summands_coordinate_sum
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
    (hj : j.left ≫ (X.hom ≫ σ[(π : R' →+* R)]) = X.hom ≫ σ[(π : R' →+* R)]) :
    let J : MorphismCover (j ≫ j).left K K := compositeMorphismCover F F H
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    let N := CM[X.hom; (π : R' →+* R); (j ≫ j).left; J]
    ∀ (z : M.cycles 1) (z' v w : N.cycles 1),
      (N.homologyπ 1).hom z' = (N.homologyπ 1).hom (v + w) →
      CompositionCochainFormulas hj (RingHom.ker (π : R' →+* R)) H ((M.iCycles 1).hom z)
        ((N.iCycles 1).hom v) ((N.iCycles 1).hom w) →
      let o := coord.equiv j F K₀ ((M.homologyπ 1).hom z)
      coord.equiv (j ≫ j) J K₀ ((N.homologyπ 1).hom z') =
        TensorProduct.map (TensorProduct.map (ops.coherent j) LinearMap.id) LinearMap.id o +
        TensorProduct.map (TensorProduct.map LinearMap.id (ops.lie j)) LinearMap.id o := by
  intro J M N z z' v w hsum hlocal o
  have heval := invariant_degreeOne_composite_summands π ρ hπ hsmall X K₀ ops j (K := K)
    F H coord hj z v w (by
      intro s P U hU Q a
      exact hlocal s P U hU Q a)
  refine coordinate_sum_of_homology_eq N (coord.equiv (j ≫ j) J K₀) z' v w ?_ ?_ ?_
  · exact hsum
  · exact heval.1
  · exact heval.2

#print axioms composite_cycle_summands
#print axioms composite_defect_class_summands
#print axioms composite_summands_coordinate_sum

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
