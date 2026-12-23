module

public import HodgeLean.Foundations.Library.Families.AbelianDeformAffineMonHomStepsProofs

/-! # The differential of a group endomorphism in translated chart coordinates

For a commutative group object `G` over `Spec k` and a monoid endomorphism `h` of `G`,
translation to the unit commutes with `h` on lifts of points, and the translated
coordinates of a chart derivation transform under `h` by one additive map `dh` on the
derivations at the unit chart. This is the chart-level form of the differential of
`h` on the tangent space at the unit; doubling (`dh = 2 •`) is the case already filled
as `translatedAffineChartCoordinates_doubling`.

What is claimed: the two statements below, for an arbitrary `IsMonHom` morphism (the
point-level one) and an arbitrary `IsMonHom` endomorphism (the chart-level one). What
is not claimed: a formula for `dh` beyond these transformation laws, an identification
of `dh` with a Lie-algebra map, or the generator faces and Čech comparison built on it. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformAffineMonHomSteps

open AbelianDeformAffineCoordinatesProofs (commGroupOfPoints translatePointLift affineOver
  affineOverMap translatedAffineChartCoordinates)

universe v u

/-- Translation to the unit commutes with a monoid morphism of commutative group objects: the translate of
`a ≫ h` over `b ≫ h` is the translate of `a` over `b`, followed by `h`. Source: SGA 3 (Demazure–Grothendieck,
1970 edition), Exp. II, §3 (the Lie functor is defined on the kernel of reduction of points and is functorial
in group morphisms; citation not checked against the text); G34 v1.5 §6, l.364–371 (used in the deformation
step behind thm:transfer (SM.b)). -/
theorem translatePointLift_monHom {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] (G H : CommGrp C)
    (h : G.X ⟶ H.X) [IsMonHom h]
    {T U : C} (i : T ⟶ U) (r : U ⟶ T) (hir : i ≫ r = 𝟙 T)
    (b : T ⟶ G.X) (a : {a : U ⟶ G.X // i ≫ a = b}) :
    (translatePointLift H i r hir (b ≫ h)
      ⟨a.val ≫ h, by rw [← Category.assoc, a.property]⟩).val =
        (translatePointLift G i r hir b a).val ≫ h :=
  translatePointLift_monHom_aux G H h i r hir b a

/-- A monoid endomorphism `h` of a commutative group object over `Spec k` has a chart-level
differential: one additive map `dh` on derivations at the unit chart such that, whenever `h` maps a
chart `src` through `f` to a chart `tgt` and the derivation `w` on `tgt` is the pullback of `v`
along `f`, the translated coordinates of `w` are `dh` of those of `v`. Source: SGA 3
(Demazure–Grothendieck, 1970 edition), Exp. II, §3 and 4.11 (Lie functor and invariant derivations,
functorial in group morphisms; citation not checked against the text); G34 v1.5 §6, l.364–371 (used
in the deformation step behind thm:transfer (SM.b)). -/
theorem exists_translatedAffineChartCoordinates_monHom
    {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Module k M] [Module A M] [IsScalarTower k A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) (h : G.X ⟶ G.X) [IsMonHom h]
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (ε : B →ₐ[k] k) (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1) :
    letI : Module B M := Module.compHom M ((Algebra.ofId k A).comp ε).toRingHom
    ∃ dh : Derivation k B M →+ Derivation k B M,
      ∀ {C E : Type u} [CommRing C] [CommRing E] [Algebra k C] [Algebra k E]
        [Algebra C A] [Algebra E A] [IsScalarTower k C A] [IsScalarTower k E A]
        [Module C M] [Module E M] [IsScalarTower k C M] [IsScalarTower k E M]
        [IsScalarTower C A M] [IsScalarTower E A M]
        (src : affineOver k C ⟶ G.X) (tgt : affineOver k E ⟶ G.X) (f : E →ₐ[k] C)
        (v : Derivation k C M) (w : Derivation k E M),
        src ≫ h = affineOverMap f ≫ tgt →
        (∀ x, algebraMap C A (f x) = algebraMap E A x) → (∀ x, v (f x) = w x) →
        translatedAffineChartCoordinates G j ε hj tgt w =
          dh (translatedAffineChartCoordinates G j ε hj src v) :=
  exists_translatedAffineChartCoordinates_monHom_aux G h j ε hj

#print axioms translatePointLift_monHom
#print axioms exists_translatedAffineChartCoordinates_monHom

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformAffineMonHomSteps
