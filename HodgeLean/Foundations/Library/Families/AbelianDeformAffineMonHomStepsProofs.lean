module

public import HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
meta import Batteries.Tactic.OpenPrivate

/-! Bodies for the differential of a group endomorphism in translated chart coordinates. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformAffineMonHomSteps

open AbelianDeformAffineCoordinatesProofs (commGroupOfPoints translatePointLift affineOver
  affineOverMap translatedAffineChartCoordinates unitDerivationLiftsEquiv unitDerivationLiftsEquiv_add)

open private translatedDerivationLiftsEquiv affineChartDerivationLift derivationToSquareZero
  affineOverMap_comp specSquareZero_restriction_section
  from HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs

open CartesianMonoidalCategory (lift toUnit)

universe v u

private theorem commGroupOfPoints_one_comp {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] (T : C) (G H : CommGrp C)
    (h : G.X ⟶ H.X) [IsMonHom h] :
    letI := commGroupOfPoints T G
    letI := commGroupOfPoints T H
    (1 : T ⟶ G.X) ≫ h = 1 := by
  change (toUnit T ≫ η[G.X]) ≫ h = toUnit T ≫ η[H.X]
  rw [Category.assoc, IsMonHom.one_hom]

private theorem commGroupOfPoints_mul_comp {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] (T : C) (G H : CommGrp C)
    (h : G.X ⟶ H.X) [IsMonHom h] (x y : T ⟶ G.X) :
    letI := commGroupOfPoints T G
    letI := commGroupOfPoints T H
    (x * y) ≫ h = (x ≫ h) * (y ≫ h) := by
  change (lift x y ≫ μ[G.X]) ≫ h = lift (x ≫ h) (y ≫ h) ≫ μ[H.X]
  rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, CartesianMonoidalCategory.lift_map]

theorem translatePointLift_monHom_aux {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] (G H : CommGrp C)
    (h : G.X ⟶ H.X) [IsMonHom h]
    {T U : C} (i : T ⟶ U) (r : U ⟶ T) (hir : i ≫ r = 𝟙 T)
    (b : T ⟶ G.X) (a : {a : U ⟶ G.X // i ≫ a = b}) :
    (translatePointLift H i r hir (b ≫ h)
      ⟨a.val ≫ h, by rw [← Category.assoc, a.property]⟩).val =
        (translatePointLift G i r hir b a).val ≫ h := by
  change lift ((r ≫ b ≫ h) ≫ ι[H.X]) (a.val ≫ h) ≫ μ[H.X] =
    (lift ((r ≫ b) ≫ ι[G.X]) a.val ≫ μ[G.X]) ≫ h
  rw [Category.assoc (lift _ _) μ[G.X] h, IsMonHom.mul_hom, ← Category.assoc (lift _ _),
    CartesianMonoidalCategory.lift_map]
  simp only [Category.assoc, GrpObj.inv_hom]

theorem exists_translatedAffineChartCoordinates_monHom_aux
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
          dh (translatedAffineChartCoordinates G j ε hj src v) := by
  let e := (Algebra.ofId k A).comp ε
  letI : Algebra B A := e.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algHom e
  letI : Module B M := Module.compHom M e.toRingHom
  letI : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
  letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  letI := commGroupOfPoints (affineOver k A) G
  letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
  let unit := unitDerivationLiftsEquiv (M := M) G j hj
  have hunit (d : Derivation k B M) :
      affineOverMap (TrivSqZeroExt.fstHom k A M) ≫ (unit d).val ≫ h = 1 := by
    rw [← Category.assoc, (unit d).property]
    exact commGroupOfPoints_one_comp (affineOver k A) G G h
  let φ : Derivation k B M → Derivation k B M := fun d => unit.symm ⟨(unit d).val ≫ h, hunit d⟩
  have hφ (d : Derivation k B M) : (unit (φ d)).val = (unit d).val ≫ h :=
    congrArg Subtype.val (unit.apply_symm_apply _)
  have hadd (x y : Derivation k B M) : (unit (x + y)).val = (unit x).val * (unit y).val :=
    unitDerivationLiftsEquiv_add G j hj x y
  refine ⟨AddMonoidHom.mk' φ fun d d' => ?_, ?_⟩
  · apply unit.injective
    apply Subtype.ext
    rw [hφ (d + d'), hadd d d', hadd (φ d) (φ d'), hφ d, hφ d']
    exact commGroupOfPoints_mul_comp _ G G h _ _
  intro C E _ _ _ _ _ _ _ _ _ _ _ _ _ _ src tgt f v w hcharts hbase hderiv
  let b := affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src
  let b' := affineOverMap (IsScalarTower.toAlgHom k E A) ≫ tgt
  have hpoint : b ≫ h = b' := by
    have hcomp : (IsScalarTower.toAlgHom k C A).comp f = IsScalarTower.toAlgHom k E A :=
      AlgHom.ext hbase
    change (affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src) ≫ h = b'
    rw [Category.assoc, hcharts, ← Category.assoc, ← affineOverMap_comp, hcomp]
  let i := affineOverMap (TrivSqZeroExt.fstHom k A M)
  let r := affineOverMap (TrivSqZeroExt.inlAlgHom k A M)
  have hir : i ≫ r = 𝟙 _ := Over.OverMorphism.ext (specSquareZero_restriction_section A M)
  let s := translatedDerivationLiftsEquiv G (M := M) b j hj
  let t := translatedDerivationLiftsEquiv G (M := M) b' j hj
  let d := s.symm (affineChartDerivationLift src v)
  have hs : (s d).val = affineOverMap (derivationToSquareZero (A := A) v) ≫ src :=
    congrArg Subtype.val (s.apply_symm_apply (affineChartDerivationLift src v))
  have hkey : (translatedDerivationLiftsEquiv G (M := M) (b ≫ h) j hj (φ d)).val =
      (s d).val ≫ h := by
    let a := s d
    let translate := translatePointLift G i r hir (b ≫ h)
    let mapped : {x : affineOver k (TrivSqZeroExt A M) ⟶ G.X // i ≫ x = b ≫ h} :=
      ⟨a.val ≫ h, by rw [← Category.assoc, a.property]⟩
    have ha : translatePointLift G i r hir b a = unit d :=
      (translatePointLift G i r hir b).apply_symm_apply _
    have hn : translate (translatedDerivationLiftsEquiv G (M := M) (b ≫ h) j hj (φ d)) =
        unit (φ d) :=
      translate.apply_symm_apply _
    have hm := translatePointLift_monHom_aux G G h i r hir b a
    change (translate mapped).val = (translatePointLift G i r hir b a).val ≫ h at hm
    have he : translate (translatedDerivationLiftsEquiv G (M := M) (b ≫ h) j hj (φ d)) =
        translate mapped := by
      apply Subtype.ext
      rw [hn, hm, ha, hφ d]
    exact congrArg Subtype.val (translate.injective he)
  have hcomp : (derivationToSquareZero (A := A) v).comp f = derivationToSquareZero (A := A) w :=
    AlgHom.ext fun x => TrivSqZeroExt.ext (hbase x) (hderiv x)
  change t.symm (affineChartDerivationLift tgt w) = φ d
  apply t.injective
  rw [t.apply_symm_apply]
  apply Subtype.ext
  change affineOverMap (derivationToSquareZero (A := A) w) ≫ tgt =
    (translatedDerivationLiftsEquiv G (M := M) b' j hj (φ d)).val
  rw [← hpoint, hkey, hs, Category.assoc, hcharts, ← Category.assoc, ← affineOverMap_comp, hcomp]

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformAffineMonHomSteps
