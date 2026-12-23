module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphismProofs

/-!
# Čech gluing of morphisms

Compare two scheme obstructions along a morphism, detect existence of a
marked morphism between two specified lifts, and compute how this obstruction
changes when either descent cocycle is twisted.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformMorphism

open AbelianDeformGluing

universe u

/-- Refine the source atlas by affine opens that each map into a selected
chart of the target atlas.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem nonempty_morphismCover
    {X Y : Scheme.{u}} (m : X ⟶ Y)
    (K : X.OrderedAffineCover) (J : Y.OrderedAffineCover) :
    Nonempty (MorphismCover m K J) :=
  nonempty_morphismCover_aux m K J

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

/-- The source differential and the target pullback give the same degree-two
obstruction class on the common refinement. The boundary witnessing equality is
the signed pairwise discrepancy of local lifts of the morphism.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem scheme_obstruction_natural_for_morphism
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [IsSeparated g]
    (m : X ⟶ Y) (hm : m ≫ g = f)
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} (F : MorphismCover m K J)
    (A : LiftAtlas π f K) (B : LiftAtlas π g J)
    (e : A.Transitions) (d : B.Transitions)
    (zx : (derivationCech (f ≫ σ[π]) (RingHom.ker π) K).cycles 2)
    (zy : (derivationCech (g ≫ σ[π]) (RingHom.ker π) J).cycles 2)
    (hx : e.RepresentsDefect zx) (hy : d.RepresentsDefect zy) :
    let hbase : m ≫ (g ≫ σ[π]) = f ≫ σ[π] :=
      (Category.assoc m g σ[π]).symm.trans (congrArg (· ≫ σ[π]) hm)
    let CX := derivationCech (f ≫ σ[π]) (RingHom.ker π) K
    let CY := derivationCech (g ≫ σ[π]) (RingHom.ker π) J
    let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
    ∃ (T : ComparisonMaps m hbase (RingHom.ker π) F)
      (a : LocalMaps m F A B) (b : C.X 1),
      a.RepresentsDefect e d b ∧
      (C.d 1 2).hom b =
        (T.target.f 2).hom ((CY.iCycles 2).hom zy) -
          (T.source.f 2).hom ((CX.iCycles 2).hom zx) ∧
      (HomologicalComplex.homologyMap T.target 2).hom ((CY.homologyπ 2).hom zy) =
        (HomologicalComplex.homologyMap T.source 2).hom ((CX.homologyπ 2).hom zx) :=
  scheme_obstruction_natural_for_morphism_aux π hπ hI f g m hm F A B e d zx zy hx hy

/-- For two marked lifts realizing descent, the pairwise discrepancies give a
degree-one class independent of the local morphism lifts. The class vanishes
exactly when there is a morphism of the specified marked global lifts.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem morphism_lift_obstruction_eq_zero_iff
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [IsSeparated g]
    (m : X ⟶ Y) (hm : m ≫ g = f)
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} (F : MorphismCover m K J)
    (A : LiftAtlas π f K) (B : LiftAtlas π g J)
    (e : A.Transitions) (d : B.Transitions)
    (he : e.IsCocycle) (hd : d.IsCocycle)
    (LX : MarkedSmoothLift f π) (LY : MarkedSmoothLift g π)
    (hLX : e.Realizes LX) (hLY : d.Realizes LY) :
    let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
    Nonempty (LocalMaps m F A B) ∧
      ∃ o : C.homology 1,
        (∀ a : LocalMaps m F A B,
          (∃ z : C.cycles 1, a.RepresentsDefect e d ((C.iCycles 1).hom z)) ∧
          ∀ z : C.cycles 1, a.RepresentsDefect e d ((C.iCycles 1).hom z) →
            (C.homologyπ 1).hom z = o) ∧
        (o = 0 ↔ Nonempty (MarkedMorphism m LX LY)) :=
  morphism_lift_obstruction_eq_zero_iff_aux π hπ hI f g m hm F A B e d he hd LX LY hLX hLY

/-- Twist the two descent cocycles on the same chart lifts. The obstruction
changes by the target twist pulled back minus the source twist composed with
the differential, using the same local maps on the paired charts.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem morphism_lift_obstruction_twist
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [IsSeparated g]
    (m : X ⟶ Y) (hm : m ≫ g = f)
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} (F : MorphismCover m K J)
    (A : LiftAtlas π f K) (B : LiftAtlas π g J)
    {e e' : A.Transitions} {d d' : B.Transitions}
    (he : e.IsCocycle) (hd : d.IsCocycle)
    (a : LocalMaps m F A B)
    (zx : (derivationCech (f ≫ σ[π]) (RingHom.ker π) K).cycles 1)
    (zy : (derivationCech (g ≫ σ[π]) (RingHom.ker π) J).cycles 1)
    (hx : e.ChangesBy e' zx) (hy : d.ChangesBy d' zy)
    (z : (morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F).cycles 1)
    (hz : a.RepresentsDefect e d
      (((morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F).iCycles 1).hom z)) :
    let hbase : m ≫ (g ≫ σ[π]) = f ≫ σ[π] :=
      (Category.assoc m g σ[π]).symm.trans (congrArg (· ≫ σ[π]) hm)
    let CX := derivationCech (f ≫ σ[π]) (RingHom.ker π) K
    let CY := derivationCech (g ≫ σ[π]) (RingHom.ker π) J
    let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
    ∀ T : ComparisonMaps m hbase (RingHom.ker π) F,
      ∃ z' : C.cycles 1,
        a.RepresentsDefect e' d' ((C.iCycles 1).hom z') ∧
        (C.iCycles 1).hom z' = (C.iCycles 1).hom z +
          ((T.target.f 1).hom ((CY.iCycles 1).hom zy) -
            (T.source.f 1).hom ((CX.iCycles 1).hom zx)) ∧
        (C.homologyπ 1).hom z' = (C.homologyπ 1).hom z +
          ((HomologicalComplex.homologyMap T.target 1).hom ((CY.homologyπ 1).hom zy) -
            (HomologicalComplex.homologyMap T.source 1).hom ((CX.homologyπ 1).hom zx)) :=
  morphism_lift_obstruction_twist_aux π hπ hI f g m hm F A B he hd a zx zy hx hy z hz

#print axioms nonempty_morphismCover
#print axioms scheme_obstruction_natural_for_morphism
#print axioms morphism_lift_obstruction_eq_zero_iff
#print axioms morphism_lift_obstruction_twist

end HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
