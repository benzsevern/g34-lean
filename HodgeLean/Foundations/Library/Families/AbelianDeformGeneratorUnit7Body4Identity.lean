module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Defs
public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism

/-! The identity endomorphism has zero defect coordinate (Unit 7, body 4, step U3).

Implication from main's `morphism_lift_obstruction_eq_zero_iff`: the identity of the
marked lift is a marked morphism over `𝟙 X`, so the obstruction class vanishes, and the
coordinate equivalence sends zero to zero. Nothing is claimed about other endomorphisms.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

/-- The defect coordinate of the identity endomorphism is zero, for every paired cover, local maps
and representing cycle; `j` is any name for `𝟙 X`. Consumer: body 4,
`invariant_degreeOne_defect_additive_aux`, for `o (Additive.ofMul (𝟙 X)) = 0`. Source: G34 v1.5 §2.1
(moduli setting, checked against source) (the identity lift has zero obstruction). -/
theorem invariant_degreeOne_defect_coord_id
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hI : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X] [IsSeparated X.hom]
    {K : X.left.OrderedAffineCover} (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (coord : InvariantDefectCoordinates π ρ X K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L)
    (j : X ⟶ X) (hj : j = 𝟙 X) (F : MorphismCover j.left K K) :
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    ∀ (m : LocalMaps j.left F A A) (z : M.cycles 1),
      m.RepresentsDefect e e ((M.iCycles 1).hom z) →
      coord.equiv j F K₀ ((M.homologyπ 1).hom z) = 0 := by
  intro M m z hz
  have hm : j.left ≫ X.hom = X.hom := Over.w j
  obtain ⟨-, o, ho, hzero⟩ :=
    morphism_lift_obstruction_eq_zero_iff (π : R' →+* R) hπ hI X.hom X.hom j.left hm
      F A A e e he he L L hL hL
  have hred : L.reduction ≫ 𝟙 L.Y = j.left ≫ L.reduction := by
    subst hj
    rw [Category.comp_id, Over.id_left, Category.id_comp]
  have h0 : o = 0 :=
    hzero.2 ⟨{ hom := 𝟙 L.Y, overBase := Category.id_comp _, reduce := hred }⟩
  have hz0 : (M.homologyπ 1).hom z = 0 := ((ho m).2 z hz).trans h0
  rw [hz0, map_zero]

#print axioms invariant_degreeOne_defect_coord_id

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
