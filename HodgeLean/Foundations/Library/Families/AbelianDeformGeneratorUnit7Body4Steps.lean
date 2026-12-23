module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Body4StepsProofs

/-! Steps for Unit 7, body 4 (`invariant_degreeOne_defect_additive_aux`).

Statements only: independence of the defect coordinate from the choices, the lifted group law
on the marked lift, and additivity of the coordinates through it. The identity step is in
`AbelianDeformGeneratorUnit7Body4Identity`. Nothing is claimed about evaluation of the class.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

/-- The coordinate of the degree-one defect class of `j` does not depend on the paired
cover, the local maps or the representing cycle. Consumer: body 4,
`invariant_degreeOne_defect_additive_aux` (AbelianDeformGeneratorUnit7Proofs.lean:167).
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (the morphism obstruction class). -/
theorem invariant_degreeOne_defect_coord_indep
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (coord : InvariantDefectCoordinates π ρ X K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L)
    (j : X ⟶ X) (F F' : MorphismCover j.left K K) :
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    let M' := CM[X.hom; (π : R' →+* R); j.left; F']
    ∀ (m : LocalMaps j.left F A A) (z : M.cycles 1)
      (m' : LocalMaps j.left F' A A) (z' : M'.cycles 1),
      m.RepresentsDefect e e ((M.iCycles 1).hom z) →
      m'.RepresentsDefect e e ((M'.iCycles 1).hom z') →
      coord.equiv j F K₀ ((M.homologyπ 1).hom z) =
        coord.equiv j F' K₀ ((M'.homologyπ 1).hom z') :=
  invariant_degreeOne_defect_coord_indep_aux π ρ hπ hsmall X K₀ coord A e he L hL j F F'

/-- The marked lift carries a relative group law whose multiplication reduces to the
group law of `X` along the marked reduction. Consumer: `invariant_degreeOne_defect_coord_mul`
(hypotheses `G'`, `hG'`) and body 4 (AbelianDeformGeneratorUnit7Proofs.lean:167).
Source: FLT port at 6e837e75,
`GoodReductionJacobian.RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_smallExtension`
(checked against the repo port), and G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem exists_markedLift_relativeGroupLaw
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) :
    let G := @GoodReductionJacobian.relativeGroupLawOfGrpObj R _ _ X.hom ‹GrpObj X›
    ∃ G' : GoodReductionJacobian.RelativeGroupLaw R' L.g,
      ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R))
        (P Q : NeronModelInfra.SchemeHomOver t X.hom),
        (G.mul t P Q).1 ≫ L.reduction =
          (G'.mul (t ≫ σ[(π : R' →+* R)])
            ⟨P.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, Q.2]⟩).1 :=
  exists_markedLift_relativeGroupLaw_aux π ρ hπ hsmall X L

/-- Through a lifted group law on the marked lift, the defect coordinates of `j`, `l` and
the pointwise product `j * l` can be represented so that the product's coordinate is the sum.
Consumer: body 4, `invariant_degreeOne_defect_additive_aux`
(AbelianDeformGeneratorUnit7Proofs.lean:167).
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem invariant_degreeOne_defect_coord_mul
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [IsLocalRing R'] [IsArtinianRing R'] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (coord : InvariantDefectCoordinates π ρ X K)
    (A : LiftAtlas (π : R' →+* R) X.hom K) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift X.hom (π : R' →+* R)) (hL : e.Realizes L)
    (G' : GoodReductionJacobian.RelativeGroupLaw R' L.g)
    (hG' : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R))
        (P Q : NeronModelInfra.SchemeHomOver t X.hom),
        ((@GoodReductionJacobian.relativeGroupLawOfGrpObj R _ _ X.hom ‹GrpObj X›).mul
            t P Q).1 ≫ L.reduction =
          (G'.mul (t ≫ σ[(π : R' →+* R)])
            ⟨P.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ L.reduction, by rw [Category.assoc, L.pullback.w, ← Category.assoc, Q.2]⟩).1)
    (j l : X ⟶ X) :
    ∃ (F : MorphismCover j.left K K) (F' : MorphismCover l.left K K)
      (F'' : MorphismCover (j * l).left K K)
      (m : LocalMaps j.left F A A) (m' : LocalMaps l.left F' A A)
      (m'' : LocalMaps (j * l).left F'' A A)
      (z : (CM[X.hom; (π : R' →+* R); j.left; F]).cycles 1)
      (z' : (CM[X.hom; (π : R' →+* R); l.left; F']).cycles 1)
      (z'' : (CM[X.hom; (π : R' →+* R); (j * l).left; F'']).cycles 1),
      m.RepresentsDefect e e (((CM[X.hom; (π : R' →+* R); j.left; F]).iCycles 1).hom z) ∧
      m'.RepresentsDefect e e (((CM[X.hom; (π : R' →+* R); l.left; F']).iCycles 1).hom z') ∧
      m''.RepresentsDefect e e
        (((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).iCycles 1).hom z'') ∧
      coord.equiv (j * l) F'' K₀
          (((CM[X.hom; (π : R' →+* R); (j * l).left; F'']).homologyπ 1).hom z'') =
        coord.equiv j F K₀ (((CM[X.hom; (π : R' →+* R); j.left; F]).homologyπ 1).hom z) +
          coord.equiv l F' K₀ (((CM[X.hom; (π : R' →+* R); l.left; F']).homologyπ 1).hom z') :=
  invariant_degreeOne_defect_coord_mul_aux π ρ hπ hsmall X K₀ coord A e he L hL G' hG' j l

#print axioms invariant_degreeOne_defect_coord_indep
#print axioms exists_markedLift_relativeGroupLaw
#print axioms invariant_degreeOne_defect_coord_mul

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
