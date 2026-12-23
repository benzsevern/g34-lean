module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorComparisonSteps
public import HodgeLean.Foundations.Library.Families.AbelianDeformAffineMonHomSteps
public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineMonHomStepsProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformTangentPointZero
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent
import HodgeLean.Foundations.Library.BundleThom.SubcomplexChainIntersectionPullbackHelpers
meta import Batteries.Tactic.OpenPrivate

/-! Proofs for the unit-16 packaging of the generator comparison. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorPackagingSteps

open AbelianDeformAffineCoordinatesProofs (commGroupOfPoints affineOver affineOverMap affineOpenOver
  translatePointLift translatedAffineChartCoordinates translatedAffineChartCoordinates_bijective
  translatedAffineChartCoordinates_natural unitDerivationLiftsEquiv unitDerivationLiftsEquiv_add)
open AbelianDeformAffineMonHomSteps (translatePointLift_monHom_aux)
open AbelianDeformGeneratorFacesSteps (IsCoefficientDifferential)
open AbelianDeformMorphism (ComparisonMaps MorphismCover)
open AbelianDeformPolarisation (Lie tangentPoint identityStalkAlgebra)
open AbelianDeformTwistHandoff (TwistClosedFibre GeneratorTwistCoordinates)
open GoodReductionJacobian (RelativeGroupLaw)
open CartesianMonoidalCategory (toUnit)

open private translatedDerivationLiftsEquiv affineChartDerivationLift derivationToSquareZero
  affineOverMap_comp specSquareZero_restriction_section splitSquareZeroMap
  from HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs

open private commGroupOfPoints_one_comp commGroupOfPoints_mul_comp
  from HodgeLean.Foundations.Library.Families.AbelianDeformAffineMonHomStepsProofs

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local macro "fibreGroup[" G:term ", " L:term ", " h:term "]" : term =>
  `(@CommGrp.mk _ _ _ _ (Over.mk ($G).hom) ($L).grpObjOverMk $h)

/-- The differential of a monoid endomorphism `h` on derivations at the unit chart: the
derivation whose unit square-zero lift is the lift of `d` followed by `h`. -/
private noncomputable def monHomDerivation
    {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Module k M] [Module A M] [IsScalarTower k A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) (h : G.X ⟶ G.X) [IsMonHom h]
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (ε : B →ₐ[k] k) (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1) :
    letI : Module B M := Module.compHom M ((Algebra.ofId k A).comp ε).toRingHom
    Derivation k B M →+ Derivation k B M := by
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
  refine AddMonoidHom.mk' φ fun d d' => ?_
  apply unit.injective
  apply Subtype.ext
  rw [hφ (d + d'), hadd d d', hadd (φ d) (φ d'), hφ d, hφ d']
  exact commGroupOfPoints_mul_comp _ G G h _ _

/-- The transformation law of `exists_translatedAffineChartCoordinates_monHom` for the explicit
map `monHomDerivation`. -/
private theorem translatedAffineChartCoordinates_monHomDerivation
    {k A B M : Type u} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Module k M] [Module A M] [IsScalarTower k A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) (h : G.X ⟶ G.X) [IsMonHom h]
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (ε : B →ₐ[k] k) (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    {C E : Type u} [CommRing C] [CommRing E] [Algebra k C] [Algebra k E]
    [Algebra C A] [Algebra E A] [IsScalarTower k C A] [IsScalarTower k E A]
    [Module C M] [Module E M] [IsScalarTower k C M] [IsScalarTower k E M]
    [IsScalarTower C A M] [IsScalarTower E A M]
    (src : affineOver k C ⟶ G.X) (tgt : affineOver k E ⟶ G.X) (f : E →ₐ[k] C)
    (v : Derivation k C M) (w : Derivation k E M) (hcharts : src ≫ h = affineOverMap f ≫ tgt)
    (hbase : ∀ x, algebraMap C A (f x) = algebraMap E A x) (hderiv : ∀ x, v (f x) = w x) :
    translatedAffineChartCoordinates G j ε hj tgt w =
      monHomDerivation G h j ε hj (translatedAffineChartCoordinates G j ε hj src v) := by
  let e := (Algebra.ofId k A).comp ε
  let : Algebra B A := e.toRingHom.toAlgebra
  let : IsScalarTower k B A := IsScalarTower.of_algHom e
  let : Module B M := Module.compHom M e.toRingHom
  let : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
  let : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  let : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  let : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let := commGroupOfPoints (affineOver k A) G
  let := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
  let unit := unitDerivationLiftsEquiv (M := M) G j hj
  have hφ (d : Derivation k B M) :
      (unit (monHomDerivation G h j ε hj d)).val = (unit d).val ≫ h := by
    change (unit (unit.symm ⟨(unit d).val ≫ h, _⟩)).val = _
    rw [unit.apply_symm_apply]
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
  have hkey : (translatedDerivationLiftsEquiv G (M := M) (b ≫ h) j hj
      (monHomDerivation G h j ε hj d)).val = (s d).val ≫ h := by
    let a := s d
    let translate := translatePointLift G i r hir (b ≫ h)
    let mapped : {x : affineOver k (TrivSqZeroExt A M) ⟶ G.X // i ≫ x = b ≫ h} :=
      ⟨a.val ≫ h, by rw [← Category.assoc, a.property]⟩
    have ha : translatePointLift G i r hir b a = unit d :=
      (translatePointLift G i r hir b).apply_symm_apply _
    have hn : translate (translatedDerivationLiftsEquiv G (M := M) (b ≫ h) j hj
        (monHomDerivation G h j ε hj d)) = unit (monHomDerivation G h j ε hj d) :=
      translate.apply_symm_apply _
    have hm := translatePointLift_monHom_aux G G h i r hir b a
    change (translate mapped).val = (translatePointLift G i r hir b a).val ≫ h at hm
    have he : translate (translatedDerivationLiftsEquiv G (M := M) (b ≫ h) j hj
        (monHomDerivation G h j ε hj d)) = translate mapped := by
      apply Subtype.ext
      rw [hn, hm, ha, hφ d]
    exact congrArg Subtype.val (translate.injective he)
  have hcomp : (derivationToSquareZero (A := A) v).comp f = derivationToSquareZero (A := A) w :=
    AlgHom.ext fun x => TrivSqZeroExt.ext (hbase x) (hderiv x)
  change t.symm (affineChartDerivationLift tgt w) = monHomDerivation G h j ε hj d
  apply t.injective
  rw [t.apply_symm_apply]
  apply Subtype.ext
  change affineOverMap (derivationToSquareZero (A := A) w) ≫ tgt =
    (translatedDerivationLiftsEquiv G (M := M) b' j hj (monHomDerivation G h j ε hj d)).val
  rw [← hpoint, hkey, hs, Category.assoc, hcharts, ← Category.assoc, ← affineOverMap_comp, hcomp]

/-- Naturality of `monHomDerivation` along a map of base point algebras `f : A → A'` and an
`f`-semilinear map of coefficients `l : M → N`. -/
private theorem monHomDerivation_natural
    {k A A' B M N : Type u} [CommRing k] [CommRing A] [CommRing A'] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Algebra k A] [Algebra k A'] [Algebra k B]
    [Module k M] [Module k N] [Module A M] [Module A' N] [IsScalarTower k A M]
    [IsScalarTower k A' N]
    (G : CommGrp (Over (Spec (CommRingCat.of k)))) (h : G.X ⟶ G.X) [IsMonHom h]
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left] (ε : B →ₐ[k] k)
    (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    (hj' : letI := commGroupOfPoints (affineOver k A') G
      affineOverMap ((Algebra.ofId k A').comp ε) ≫ j = 1)
    (f : A →ₐ[k] A') (l : M →ₗ[k] N) (hl : ∀ a m, l (a • m) = f a • l m)
    (d : letI : Module B M := Module.compHom M ((Algebra.ofId k A).comp ε).toRingHom
      Derivation k B M)
    (e : letI : Module B N := Module.compHom N ((Algebra.ofId k A').comp ε).toRingHom
      Derivation k B N)
    (he : ∀ x, l (d x) = e x) (x : B) :
    l (monHomDerivation G h j ε hj d x) = monHomDerivation G h j ε hj' e x := by
  let a := (Algebra.ofId k A).comp ε
  let a' := (Algebra.ofId k A').comp ε
  let : Algebra B A := a.toRingHom.toAlgebra
  let : Algebra B A' := a'.toRingHom.toAlgebra
  let : IsScalarTower k B A := IsScalarTower.of_algHom a
  let : IsScalarTower k B A' := IsScalarTower.of_algHom a'
  let : Module B M := Module.compHom M a.toRingHom
  let : Module B N := Module.compHom N a'.toRingHom
  let : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower B A' N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
  let : IsScalarTower k B N := IsScalarTower.to₁₂₄ k B A' N
  let : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  let : Module A'ᵐᵒᵖ N := Module.compHom N (RingEquiv.toOpposite A').symm.toRingHom
  let : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  let : IsCentralScalar A' N := ⟨fun _ _ => rfl⟩
  let : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let : IsScalarTower k A'ᵐᵒᵖ N := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let := commGroupOfPoints (affineOver k A) G
  let := commGroupOfPoints (affineOver k A') G
  let := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
  let := commGroupOfPoints (affineOver k (TrivSqZeroExt A' N)) G
  let unit := unitDerivationLiftsEquiv (M := M) G j hj
  let unit' := unitDerivationLiftsEquiv (M := N) G j hj'
  let ψ := splitSquareZeroMap f l hl
  have hnat (d₁ : Derivation k B M) (e₁ : Derivation k B N) (he₁ : ∀ x, l (d₁ x) = e₁ x) :
      affineOverMap ψ ≫ (unit d₁).val = (unit' e₁).val := by
    have hc : ψ.comp (derivationToSquareZero (A := A) d₁) =
        derivationToSquareZero (A := A') e₁ :=
      AlgHom.ext fun y => TrivSqZeroExt.ext (f.commutes (ε y)) (he₁ y)
    change affineOverMap ψ ≫ (affineOverMap (derivationToSquareZero (A := A) d₁) ≫ j) =
      affineOverMap (derivationToSquareZero (A := A') e₁) ≫ j
    rw [← Category.assoc, ← affineOverMap_comp, hc]
  have hφ (d₁ : Derivation k B M) :
      (unit (monHomDerivation G h j ε hj d₁)).val = (unit d₁).val ≫ h := by
    change (unit (unit.symm ⟨(unit d₁).val ≫ h, _⟩)).val = _
    rw [unit.apply_symm_apply]
  have hφ' (e₁ : Derivation k B N) :
      (unit' (monHomDerivation G h j ε hj' e₁)).val = (unit' e₁).val ≫ h := by
    change (unit' (unit'.symm ⟨(unit' e₁).val ≫ h, _⟩)).val = _
    rw [unit'.apply_symm_apply]
  let lB : M →ₗ[B] N :=
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun b m => by
        change l (algebraMap k A (ε b) • m) = algebraMap k A' (ε b) • l m
        rw [hl, f.commutes] }
  have hsuff : lB.compDer (monHomDerivation G h j ε hj d) = monHomDerivation G h j ε hj' e := by
    apply unit'.injective
    apply Subtype.ext
    rw [hφ' e, ← hnat d e he, ← hnat (monHomDerivation G h j ε hj d) _ (fun _ => rfl), hφ d,
      Category.assoc]
  exact DFunLike.congr_fun hsuff x

theorem exists_isCoefficientDifferential_of_isMonHom_aux
    {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) (m₀ : X₀.X ⟶ X₀.X) [hm₀ : IsMonHom m₀]
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg X₀.X.hom U
    ∃ τ : coordinates.coefficients ⟶ coordinates.coefficients,
      IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates τ := by
  let this := sectionAlg X₀.X.hom U
  let τfun : coordinates.coefficients → coordinates.coefficients := fun v =>
    TensorProduct.lid k coordinates.coefficients ((coordinates.equiv k).symm
      (monHomDerivation X₀ m₀ (affineOpenOver X₀.X hU) ε (hunit k)
        (coordinates.equiv k (1 ⊗ₜ v))))
  have hτ (v : coordinates.coefficients) : coordinates.equiv k (1 ⊗ₜ τfun v) =
      monHomDerivation X₀ m₀ (affineOpenOver X₀.X hU) ε (hunit k)
        (coordinates.equiv k (1 ⊗ₜ v)) := by
    simp only [τfun]
    rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
  have hsmul (c : k) (v : coordinates.coefficients) : τfun (c • v) = c • τfun v := by
    apply (TensorProduct.lid k coordinates.coefficients).symm.injective
    apply (coordinates.equiv k).injective
    rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, hτ]
    let _ : Module Γ(X₀.X.left, U) (k ⊗[k] I) :=
      Module.compHom (k ⊗[k] I) ((Algebra.ofId k k).comp ε).toRingHom
    refine Derivation.ext fun x => ?_
    have hn := monHomDerivation_natural X₀ m₀ (affineOpenOver X₀.X hU) ε (hunit k) (hunit k)
      (AlgHom.id k k) (c • LinearMap.id) (fun a m => smul_comm c a m)
      (coordinates.equiv k (1 ⊗ₜ v)) (coordinates.equiv k (1 ⊗ₜ (c • v))) (fun y => by
        rw [coordinates.equiv_tmul, coordinates.equiv_tmul, LinearMap.smul_apply,
          LinearMap.id_apply, map_smul, TensorProduct.tmul_smul]) x
    rw [← hn, ← hτ, coordinates.equiv_tmul, coordinates.equiv_tmul, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul, TensorProduct.tmul_smul]
  let τlin : coordinates.coefficients →ₗ[k] coordinates.coefficients :=
    { toFun := τfun
      map_add' := fun v v' => by simp only [τfun, TensorProduct.tmul_add, map_add]
      map_smul' := hsmul }
  refine ⟨ModuleCat.ofHom τlin, ⟨?_⟩⟩
  intro C E _ _ _ _ _ _ src tgt v w hcharts hderiv t ht
  rw [translatedAffineChartCoordinates_monHomDerivation X₀ m₀ (affineOpenOver X₀.X hU) ε (hunit C)
    src tgt (IsScalarTower.toAlgHom k E C) v w hcharts (fun _ => rfl) hderiv, ← ht]
  clear ht
  induction t with
  | tmul a v₀ =>
    rw [LinearMap.lTensor_tmul]
    let _ : Module Γ(X₀.X.left, U) (C ⊗[k] I) :=
      Module.compHom (C ⊗[k] I) ((Algebra.ofId k C).comp ε).toRingHom
    refine Derivation.ext fun x => ?_
    let la : k ⊗[k] I →ₗ[k] C ⊗[k] I :=
      (TensorProduct.mk k C I a).comp (TensorProduct.lid k I).toLinearMap
    have hla (i : I) : la (1 ⊗ₜ i) = a ⊗ₜ i := by
      simp only [la, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul,
        TensorProduct.mk_apply]
    have hn := monHomDerivation_natural X₀ m₀ (affineOpenOver X₀.X hU) ε (hunit k) (hunit C)
      (Algebra.ofId k C) la (fun c m => by rw [map_smul]; exact (algebraMap_smul C c (la m)).symm)
      (coordinates.equiv k (1 ⊗ₜ v₀)) (coordinates.equiv C (a ⊗ₜ v₀)) (fun y => by
        rw [coordinates.equiv_tmul, coordinates.equiv_tmul, hla]) x
    rw [← hn, ← hτ, coordinates.equiv_tmul, coordinates.equiv_tmul, hla]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Helpers for the coefficient identification

(2a) A coefficient differential acts on the tangent vectors at the unit by composing with the
endomorphism; (2b) the cotangent coordinates turn that composition into precomposition with one
endomorphism of the cotangent space; (2c) the cotangent space is finite dimensional once the ideal
is nonzero, so the coordinates with values in the ideal are the Lie algebra tensored with the ideal.
-/

/-- Derivations into a module on which the chart ring acts through an augmentation. -/
private abbrev AugDer {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    (ε : B →ₐ[k] k) (M : Type u) [AddCommGroup M] [Module k M] : Type u :=
  letI := Module.compHom M ε.toRingHom
  Derivation k B M

/-- The scalar action on derivations through an augmentation. -/
private noncomputable abbrev augDerModule {k B : Type u} [CommRing k] [CommRing B]
    [Algebra k B] (ε : B →ₐ[k] k) (M : Type u) [AddCommGroup M] [Module k M] :
    Module k (AugDer ε M) :=
  letI := Module.compHom M ε.toRingHom
  letI : IsScalarTower k B M := ⟨fun r b m => by
    change ε (r • b) • m = r • (ε b • m)
    rw [map_smul, smul_eq_mul, mul_smul]⟩
  inferInstance

attribute [local instance] augDerModule

private theorem isCentralScalar_of_op_eq {k : Type u} [CommRing k] (M : Type u)
    [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    (h : ∀ (c : k) (m : M), MulOpposite.op c • m = c • m) : IsCentralScalar k M :=
  ⟨h⟩

private theorem isScalarTower_op_of_central {k : Type u} [CommRing k] (M : Type u)
    [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    IsScalarTower k kᵐᵒᵖ M :=
  ⟨fun r a x => by
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
    rw [← MulOpposite.op_smul, op_smul_eq_smul, op_smul_eq_smul, smul_eq_mul, mul_smul]⟩

/-- The square-zero point of a derivation through an augmentation. -/
private def squareZeroPoint {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    (ε : B →ₐ[k] k) {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M] (d : AugDer ε M) : B →ₐ[k] TrivSqZeroExt k M :=
  letI := Module.compHom M ε.toRingHom
  { toFun := fun x => (ε x, d x)
    map_one' := TrivSqZeroExt.ext (map_one ε) d.map_one_eq_zero
    map_zero' := TrivSqZeroExt.ext (map_zero ε) (map_zero d)
    map_add' := fun x y => TrivSqZeroExt.ext (map_add ε x y) (map_add d x y)
    map_mul' := fun x y => by
      refine TrivSqZeroExt.ext (map_mul ε x y) ?_
      change d (x * y) = ε x • d y + MulOpposite.op (ε y) • d x
      rw [d.leibniz, IsCentralScalar.op_smul_eq_smul]
      rfl
    commutes' := fun r => TrivSqZeroExt.ext (ε.commutes r) (d.map_algebraMap r) }

/-- A derivation through an augmentation followed by a linear map. -/
private def compLinDer {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    (ε : B →ₐ[k] k) {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (l : M →ₗ[k] N) (d : AugDer ε M) : AugDer ε N :=
  letI := Module.compHom M ε.toRingHom
  letI := Module.compHom N ε.toRingHom
  { toLinearMap := l ∘ₗ d.toLinearMap
    map_one_eq_zero' := by
      change l (d 1) = 0
      rw [d.map_one_eq_zero, map_zero]
    leibniz' := fun a b => by
      change l (d (a * b)) = ε a • l (d b) + ε b • l (d a)
      rw [d.leibniz, map_add]
      exact congrArg₂ (· + ·) (l.map_smul (ε a) (d b)) (l.map_smul (ε b) (d a)) }

/-- Two derivations through an augmentation as one derivation into the square. -/
private def pairDer {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    (ε : B →ₐ[k] k) {M : Type u} [AddCommGroup M] [Module k M] (d₁ d₂ : AugDer ε M) :
    AugDer ε (M × M) :=
  letI := Module.compHom M ε.toRingHom
  letI := Module.compHom (M × M) ε.toRingHom
  { toLinearMap := d₁.toLinearMap.prod d₂.toLinearMap
    map_one_eq_zero' := Prod.ext d₁.map_one_eq_zero d₂.map_one_eq_zero
    leibniz' := fun a b => Prod.ext (d₁.leibniz a b) (d₂.leibniz a b) }

/-- On a chart whose source point is the unit, the translated coordinates of a
derivation with values over the base field give the same square-zero point. -/
private theorem translatedAffineChartCoordinates_unitPoint {k B C M : Type u} [CommRing k]
    [CommRing B] [CommRing C] [AddCommGroup M] [Algebra k B] [Algebra k C] [Algebra C k]
    [IsScalarTower k C k] [Module k M] [Module C M] [IsScalarTower k C M]
    [IsScalarTower C k M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (ε : B →ₐ[k] k) (hj : letI := commGroupOfPoints (affineOver k k) G
      affineOverMap ((Algebra.ofId k k).comp ε) ≫ j = 1)
    (s : affineOver k C ⟶ G.X)
    (hs : letI := commGroupOfPoints (affineOver k k) G
      affineOverMap (IsScalarTower.toAlgHom k C k) ≫ s = 1) (e : Derivation k C M) :
    letI : Module kᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite k).symm.toRingHom
    letI : IsCentralScalar k M := ⟨fun _ _ => rfl⟩
    letI : IsScalarTower k kᵐᵒᵖ M := ⟨fun r a x => by
      change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
      exact smul_assoc r (MulOpposite.unop a) x⟩
    affineOverMap (squareZeroPoint ((Algebra.ofId k k).comp ε)
        (translatedAffineChartCoordinates G j ε hj s e)) ≫ j =
      affineOverMap (derivationToSquareZero (A := k) e) ≫ s := by
  let : Module kᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite k).symm.toRingHom
  let : IsCentralScalar k M := ⟨fun _ _ => rfl⟩
  let : IsScalarTower k kᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let : Algebra B k := ((Algebra.ofId k k).comp ε).toRingHom.toAlgebra
  let : IsScalarTower k B k := IsScalarTower.of_algHom ((Algebra.ofId k k).comp ε)
  let : Module B M := Module.compHom M ((Algebra.ofId k k).comp ε).toRingHom
  let : IsScalarTower B k M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B k M
  have hT := (translatedDerivationLiftsEquiv G (M := M)
    (affineOverMap (IsScalarTower.toAlgHom k C k) ≫ s) j hj).apply_symm_apply
      (affineChartDerivationLift (A := k) s e)
  have hval : (letI := commGroupOfPoints (affineOver k (TrivSqZeroExt k M)) G;
      (affineOverMap (TrivSqZeroExt.inlAlgHom k k M) ≫
        (affineOverMap (IsScalarTower.toAlgHom k C k) ≫ s)) *
        (affineOverMap (squareZeroPoint ((Algebra.ofId k k).comp ε)
          (translatedAffineChartCoordinates G j ε hj s e)) ≫ j)) =
      affineOverMap (derivationToSquareZero (A := k) e) ≫ s := congrArg Subtype.val hT
  have hr : (letI := commGroupOfPoints (affineOver k (TrivSqZeroExt k M)) G;
      affineOverMap (TrivSqZeroExt.inlAlgHom k k M) ≫
        (affineOverMap (IsScalarTower.toAlgHom k C k) ≫ s) = 1) := by
    rw [hs]
    change affineOverMap (TrivSqZeroExt.inlAlgHom k k M) ≫ (toUnit _ ≫ η[G.X]) =
      toUnit _ ≫ η[G.X]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit]
  rw [hr] at hval
  exact (one_mul _).symm.trans hval

/-- (2a) A coefficient differential of a unit-preserving endomorphism acts on the
square-zero points at the unit by composing with the endomorphism. -/
private theorem coefficientDifferential_squareZeroPoint {k I : Type u} [Field k]
    [AddCommGroup I] [Module k I]
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) (m₀ : X₀.X ⟶ X₀.X)
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (hm₀ : letI := commGroupOfPoints (affineOver k k) X₀
      (1 : affineOver k k ⟶ X₀.X) ≫ m₀ = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (τ : letI := sectionAlg X₀.X.hom U
      coordinates.coefficients ⟶ coordinates.coefficients)
    (hτ : IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates τ)
    (v₀ : letI := sectionAlg X₀.X.hom U; coordinates.coefficients) :
    letI := sectionAlg X₀.X.hom U
    letI : Module kᵐᵒᵖ (k ⊗[k] I) := Module.compHom _ (RingEquiv.toOpposite k).symm.toRingHom
    letI := isCentralScalar_of_op_eq (k := k) (k ⊗[k] I) (fun _ _ => rfl)
    affineOverMap (squareZeroPoint ((Algebra.ofId k k).comp ε)
        (coordinates.equiv k (1 ⊗ₜ τ.hom v₀))) ≫ affineOpenOver X₀.X hU =
      (affineOverMap (squareZeroPoint ((Algebra.ofId k k).comp ε)
        (coordinates.equiv k (1 ⊗ₜ v₀))) ≫ affineOpenOver X₀.X hU) ≫ m₀ := by
  let := sectionAlg X₀.X.hom U
  let : Module kᵐᵒᵖ (k ⊗[k] I) := Module.compHom _ (RingEquiv.toOpposite k).symm.toRingHom
  have := isCentralScalar_of_op_eq (k := k) (k ⊗[k] I) (fun _ _ => rfl)
  obtain ⟨v, hv⟩ := (translatedAffineChartCoordinates_bijective (A := Γ(X₀.X.left, U))
    (C := Γ(X₀.X.left, U)) (M := Γ(X₀.X.left, U) ⊗[k] I) X₀ (affineOpenOver X₀.X hU) ε
    (hunit _) (affineOpenOver X₀.X hU)).2 (coordinates.equiv _ (1 ⊗ₜ v₀))
  have hid : affineOverMap (IsScalarTower.toAlgHom k Γ(X₀.X.left, U) Γ(X₀.X.left, U)) =
      𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id _)) = 𝟙 _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  have hchart := hτ.chart (C := Γ(X₀.X.left, U)) (E := Γ(X₀.X.left, U))
    (affineOpenOver X₀.X hU) (affineOpenOver X₀.X hU ≫ m₀) v v
    (by rw [hid, Category.id_comp]) (fun _ => rfl) (1 ⊗ₜ v₀) hv.symm
  rw [LinearMap.lTensor_tmul] at hchart
  let : Algebra Γ(X₀.X.left, U) k := ((Algebra.ofId k k).comp ε).toRingHom.toAlgebra
  let : IsScalarTower k Γ(X₀.X.left, U) k := IsScalarTower.of_algHom ((Algebra.ofId k k).comp ε)
  have hl : ∀ (a : Γ(X₀.X.left, U)) (m : Γ(X₀.X.left, U) ⊗[k] I),
      TensorProduct.map ((Algebra.ofId k k).comp ε).toLinearMap LinearMap.id (a • m) =
        (Algebra.ofId k k).comp ε a •
          TensorProduct.map ((Algebra.ofId k k).comp ε).toLinearMap LinearMap.id m := by
    intro a m
    induction m using TensorProduct.inductionOn with
    | tmul b i =>
      simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul, smul_eq_mul,
        AlgHom.toLinearMap_apply, map_mul, LinearMap.id_apply]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  let lB : Γ(X₀.X.left, U) ⊗[k] I →ₗ[Γ(X₀.X.left, U)] k ⊗[k] I :=
    { toFun := TensorProduct.map ((Algebra.ofId k k).comp ε).toLinearMap LinearMap.id
      map_add' := map_add _
      map_smul' := fun a m => (hl a m).trans (algebraMap_smul k a _) }
  have hnat : ∀ (src : affineOver k Γ(X₀.X.left, U) ⟶ X₀.X) (x : Γ(X₀.X.left, U)),
      TensorProduct.map ((Algebra.ofId k k).comp ε).toLinearMap LinearMap.id
          (translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit _) src v x) =
        translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit k) src
          (lB.compDer v) x :=
    fun src x => translatedAffineChartCoordinates_natural X₀ (affineOpenOver X₀.X hU) ε
      (hunit _) (hunit k) src v (lB.compDer v) ((Algebra.ofId k k).comp ε)
      (TensorProduct.map ((Algebra.ofId k k).comp ε).toLinearMap LinearMap.id) hl
      (fun _ => rfl) (fun _ => rfl) x
  have h1 : translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit k)
      (affineOpenOver X₀.X hU) (lB.compDer v) = coordinates.equiv k (1 ⊗ₜ v₀) := by
    refine DFunLike.ext _ _ fun x => ?_
    rw [← hnat, hv, coordinates.equiv_tmul, coordinates.equiv_tmul, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply]
  have h2 : translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit k)
      (affineOpenOver X₀.X hU ≫ m₀) (lB.compDer v) =
        coordinates.equiv k (1 ⊗ₜ τ.hom v₀) := by
    refine DFunLike.ext _ _ fun x => ?_
    rw [← hnat, hchart, coordinates.equiv_tmul, coordinates.equiv_tmul,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply]
  have hε : IsScalarTower.toAlgHom k Γ(X₀.X.left, U) k = (Algebra.ofId k k).comp ε :=
    AlgHom.ext fun _ => rfl
  have hs₁ : (letI := commGroupOfPoints (affineOver k k) X₀
      affineOverMap (IsScalarTower.toAlgHom k Γ(X₀.X.left, U) k) ≫
        affineOpenOver X₀.X hU = 1) := by
    rw [hε]
    exact hunit k
  have hs₂ : (letI := commGroupOfPoints (affineOver k k) X₀
      affineOverMap (IsScalarTower.toAlgHom k Γ(X₀.X.left, U) k) ≫
        (affineOpenOver X₀.X hU ≫ m₀) = 1) := by
    rw [← Category.assoc, hs₁]
    exact hm₀
  have hu₁ := translatedAffineChartCoordinates_unitPoint X₀ (affineOpenOver X₀.X hU) ε
    (hunit k) (affineOpenOver X₀.X hU) hs₁ (lB.compDer v)
  have hu₂ := translatedAffineChartCoordinates_unitPoint X₀ (affineOpenOver X₀.X hU) ε
    (hunit k) (affineOpenOver X₀.X hU ≫ m₀) hs₂ (lB.compDer v)
  rw [h1] at hu₁
  rw [h2] at hu₂
  rw [hu₂, hu₁, Category.assoc]

/-- The tangent vector at the unit carried by a derivation on a chart through the unit. -/
private noncomputable def chartTangent {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) (j : affineOver k B ⟶ X₀.X)
    (ε : B →ₐ[k] k) {e₀ : Spec (CommRingCat.of k) ⟶ X₀.X.left}
    (hj : (affineOverMap ε ≫ j).left = e₀)
    (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    (d : AugDer ε M) : TangentPoints X₀.X.hom e₀ M :=
  ⟨(affineOverMap (squareZeroPoint ε d) ≫ j).left,
    Over.w (affineOverMap (squareZeroPoint ε d) ≫ j), by
    have hfst : (TrivSqZeroExt.fstHom k k M).comp (squareZeroPoint ε d) = ε :=
      AlgHom.ext fun _ => rfl
    change (affineOverMap (TrivSqZeroExt.fstHom k k M)).left ≫
      (affineOverMap (squareZeroPoint ε d) ≫ j).left = e₀
    rw [← Over.comp_left, ← Category.assoc, ← affineOverMap_comp, hfst, hj]⟩

private theorem chartTangent_bijective {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) (j : affineOver k B ⟶ X₀.X)
    [IsOpenImmersion j.left] (ε : B →ₐ[k] k) {e₀ : Spec (CommRingCat.of k) ⟶ X₀.X.left}
    (hj : (affineOverMap ε ≫ j).left = e₀)
    (hj₁ : letI := commGroupOfPoints (affineOver k k) X₀
      affineOverMap ε ≫ j = 1)
    (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    [IsScalarTower k kᵐᵒᵖ M] :
    Function.Bijective (chartTangent X₀ j ε hj M) := by
  let : Algebra B k := ε.toRingHom.toAlgebra
  let : IsScalarTower k B k := IsScalarTower.of_algHom ε
  let : Module B M := Module.compHom M ε.toRingHom
  let : IsScalarTower B k M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B k M
  have hε : IsScalarTower.toAlgHom k B k = ε := AlgHom.ext fun _ => rfl
  let E := unitDerivationLiftsEquiv (A := k) (M := M) X₀ j (by rw [hε]; exact hj₁)
  constructor
  · intro d₁ d₂ h
    apply E.injective
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact congrArg Subtype.val h
  · intro v
    obtain ⟨d, hd⟩ := E.surjective ⟨Over.homMk v.1 v.2.1, by
      apply Over.OverMorphism.ext
      change SquareZero.basePoint k M ≫ v.1 = _
      rw [v.2.2, ← hj, hj₁]⟩
    exact ⟨d, TangentPoints.ext (congrArg (fun a => a.val.left) hd)⟩

private theorem chartTangent_compLinDer {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) (j : affineOver k B ⟶ X₀.X)
    (ε : B →ₐ[k] k) {e₀ : Spec (CommRingCat.of k) ⟶ X₀.X.left}
    (hj : (affineOverMap ε ≫ j).left = e₀)
    {M N : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
    (l : M →ₗ[k] N) (d : AugDer ε M) :
    chartTangent X₀ j ε hj N (compLinDer ε l d) = (chartTangent X₀ j ε hj M d).map l := by
  apply TangentPoints.ext
  have hcomp : (TrivSqZeroExt.map l).comp (squareZeroPoint ε d) =
      squareZeroPoint ε (compLinDer ε l d) :=
    AlgHom.ext fun x => TrivSqZeroExt.ext
      (show (TrivSqZeroExt.map l (squareZeroPoint ε d x)).fst = ε x from
        TrivSqZeroExt.fst_map l _)
      (show (TrivSqZeroExt.map l (squareZeroPoint ε d x)).snd = l (d x) from
        TrivSqZeroExt.snd_map l _)
  change (affineOverMap (squareZeroPoint ε (compLinDer ε l d)) ≫ j).left =
    (affineOverMap (TrivSqZeroExt.map l)).left ≫ (affineOverMap (squareZeroPoint ε d) ≫ j).left
  rw [← Over.comp_left, ← Category.assoc, ← affineOverMap_comp, hcomp]

/-- The cotangent coordinates of tangent vectors at the identity used by `tangentPoint`. -/
-- choice-def: private helper; `tangentCoordinates_map` states its defining property
private noncomputable def tangentCoordinates {k : Type u} [Field k]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom) :=
  Classical.choose (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace G.hom
    (L.one (𝟙 _)).val (L.one (𝟙 _)).2)

private theorem tangentCoordinates_map {k : Type u} [Field k]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (V : Type u) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
    (W : Type u) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W]
    (φ : V →ₗ[k] W) (v : TangentPoints G.hom (L.one (𝟙 _)).val V) :
    letI := identityStalkAlgebra G L
    tangentCoordinates G L W (v.map φ) = φ ∘ₗ tangentCoordinates G L V v :=
  Classical.choose_spec (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace G.hom
    (L.one (𝟙 _)).val (L.one (𝟙 _)).2) V W φ v

/-- Composing tangent vectors at the identity with an endomorphism fixing the identity. -/
private noncomputable def tangentPush {k : Type u} [Field k] (G : Over (Spec (CommRingCat.of k)))
    (L : RelativeGroupLaw k G.hom) (g : G ⟶ G)
    (hg : (L.one (𝟙 _)).val ≫ g.left = (L.one (𝟙 _)).val)
    {V : Type u} [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
    (v : TangentPoints G.hom (L.one (𝟙 _)).val V) :
    TangentPoints G.hom (L.one (𝟙 _)).val V :=
  ⟨v.1 ≫ g.left, by rw [Category.assoc, Over.w g, v.2.1], by
    rw [← Category.assoc, v.2.2, hg]⟩

/-- (2b) In cotangent coordinates, composing with an endomorphism fixing the identity is
precomposition with one endomorphism of the cotangent space. -/
private theorem tangentCoordinates_push {k : Type u} [Field k]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom) (g : G ⟶ G)
    (hg : (L.one (𝟙 _)).val ≫ g.left = (L.one (𝟙 _)).val) :
    letI := identityStalkAlgebra G L
    ∃ θ : IsLocalRing.CotangentSpace (G.left.presheaf.stalk
        (((L.one (𝟙 _)).val).base (IsLocalRing.closedPoint k))) →ₗ[k]
        IsLocalRing.CotangentSpace (G.left.presheaf.stalk
        (((L.one (𝟙 _)).val).base (IsLocalRing.closedPoint k))),
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
        (v : TangentPoints G.hom (L.one (𝟙 _)).val V),
        tangentCoordinates G L V (tangentPush G L g hg v) =
          tangentCoordinates G L V v ∘ₗ θ := by
  let := identityStalkAlgebra G L
  let : Module kᵐᵒᵖ (IsLocalRing.CotangentSpace (G.left.presheaf.stalk
      (((L.one (𝟙 _)).val).base (IsLocalRing.closedPoint k)))) :=
    Module.compHom _ (RingEquiv.toOpposite k).symm.toRingHom
  have := isCentralScalar_of_op_eq (k := k) (IsLocalRing.CotangentSpace (G.left.presheaf.stalk
      (((L.one (𝟙 _)).val).base (IsLocalRing.closedPoint k)))) (fun _ _ => rfl)
  refine ⟨tangentCoordinates G L _ (tangentPush G L g hg
    ((tangentCoordinates G L _).symm LinearMap.id)), fun V _ _ _ _ v => ?_⟩
  have hu : ((tangentCoordinates G L _).symm LinearMap.id).map
      (tangentCoordinates G L V v) = v := by
    apply (tangentCoordinates G L V).injective
    rw [tangentCoordinates_map, Equiv.apply_symm_apply, LinearMap.comp_id]
  have hpush : tangentPush G L g hg (((tangentCoordinates G L _).symm LinearMap.id).map
      (tangentCoordinates G L V v)) = (tangentPush G L g hg
        ((tangentCoordinates G L _).symm LinearMap.id)).map (tangentCoordinates G L V v) :=
    TangentPoints.ext (Category.assoc _ _ _)
  calc tangentCoordinates G L V (tangentPush G L g hg v)
      = tangentCoordinates G L V ((tangentPush G L g hg
          ((tangentCoordinates G L _).symm LinearMap.id)).map (tangentCoordinates G L V v)) := by
        rw [← hpush, hu]
    _ = _ := tangentCoordinates_map G L _ V _ _

private theorem chartCoordinates_compLinDer {k B : Type u} [Field k] [CommRing B]
    [Algebra k B] (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    (j : affineOver k B ⟶ (fibreGroup[G, L, hcomm]).X) (ε : B →ₐ[k] k)
    (hj : (affineOverMap ε ≫ j).left = (L.one (𝟙 _)).val)
    {M N : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
    (l : M →ₗ[k] N) (d : AugDer ε M) :
    letI := identityStalkAlgebra G L
    tangentCoordinates G L N (chartTangent _ j ε hj N (compLinDer ε l d)) =
      l ∘ₗ tangentCoordinates G L M (chartTangent _ j ε hj M d) := by
  let := identityStalkAlgebra G L
  rw [chartTangent_compLinDer]
  exact tangentCoordinates_map G L M N l _

private theorem chartCoordinates_add {k B : Type u} [Field k] [CommRing B]
    [Algebra k B] (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    (j : affineOver k B ⟶ (fibreGroup[G, L, hcomm]).X) (ε : B →ₐ[k] k)
    (hj : (affineOverMap ε ≫ j).left = (L.one (𝟙 _)).val)
    {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    (d₁ d₂ : AugDer ε M) :
    letI := identityStalkAlgebra G L
    tangentCoordinates G L M (chartTangent _ j ε hj M (d₁ + d₂)) =
      tangentCoordinates G L M (chartTangent _ j ε hj M d₁) +
        tangentCoordinates G L M (chartTangent _ j ε hj M d₂) := by
  let := identityStalkAlgebra G L
  let := Module.compHom M ε.toRingHom
  have hsum : d₁ + d₂ =
      compLinDer ε (LinearMap.fst k M M + LinearMap.snd k M M) (pairDer ε d₁ d₂) :=
    Derivation.ext fun _ => rfl
  have h₁ : compLinDer ε (LinearMap.fst k M M) (pairDer ε d₁ d₂) = d₁ :=
    Derivation.ext fun _ => rfl
  have h₂ : compLinDer ε (LinearMap.snd k M M) (pairDer ε d₁ d₂) = d₂ :=
    Derivation.ext fun _ => rfl
  rw [hsum, chartCoordinates_compLinDer, LinearMap.add_comp, ← chartCoordinates_compLinDer,
    ← chartCoordinates_compLinDer, h₁, h₂]

private theorem chartCoordinates_smul {k B : Type u} [Field k] [CommRing B]
    [Algebra k B] (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    (j : affineOver k B ⟶ (fibreGroup[G, L, hcomm]).X) (ε : B →ₐ[k] k)
    (hj : (affineOverMap ε ≫ j).left = (L.one (𝟙 _)).val)
    {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    (c : k) (d : AugDer ε M) :
    letI := identityStalkAlgebra G L
    tangentCoordinates G L M (chartTangent _ j ε hj M (c • d)) =
      (RingHom.id k) c • tangentCoordinates G L M (chartTangent _ j ε hj M d) := by
  let := identityStalkAlgebra G L
  let := Module.compHom M ε.toRingHom
  have hc : c • d = compLinDer ε (c • LinearMap.id) d := Derivation.ext fun _ => rfl
  rw [hc, chartCoordinates_compLinDer]
  exact LinearMap.ext fun _ => rfl

/-- The cotangent coordinates of derivations on a chart through the unit. -/
private noncomputable def chartCoordinates {k B : Type u} [Field k] [CommRing B]
    [Algebra k B] (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    (j : affineOver k B ⟶ (fibreGroup[G, L, hcomm]).X) (ε : B →ₐ[k] k)
    (hj : (affineOverMap ε ≫ j).left = (L.one (𝟙 _)).val)
    (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    letI := identityStalkAlgebra G L
    AugDer ε M →ₗ[k] (IsLocalRing.CotangentSpace (G.left.presheaf.stalk
      (((L.one (𝟙 _)).val).base (IsLocalRing.closedPoint k))) →ₗ[k] M) :=
  letI := identityStalkAlgebra G L
  { toFun := fun d => tangentCoordinates G L M (chartTangent _ j ε hj M d)
    map_add' := chartCoordinates_add G L hcomm j ε hj
    map_smul' := chartCoordinates_smul G L hcomm j ε hj }

private theorem one_left_eq_one_val {k : Type u} [Field k]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom)) :
    (letI := commGroupOfPoints (affineOver k k) (fibreGroup[G, L, hcomm]);
      (1 : affineOver k k ⟶ (fibreGroup[G, L, hcomm]).X)).left = (L.one (𝟙 _)).val := by
  have hT : (affineOver k k).hom = 𝟙 (Spec (CommRingCat.of k)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap k k)) = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  exact (congrArg Subtype.val
    (RelativeGroupLaw.overHomEquivSchemeHomOver_one L (affineOver k k))).trans
      (congrArg (fun t => (L.one t).val) hT)

private theorem one_val_comp_of_tangentPoint {k : Type u} [Field k]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom) (g : G ⟶ G)
    (D : Lie G L →ₗ[k] Lie G L)
    (hD : ∀ v, (tangentPoint G L (D v)).val = (tangentPoint G L v).val ≫ g.left) :
    (L.one (𝟙 _)).val ≫ g.left = (L.one (𝟙 _)).val := by
  have h := hD 0
  rw [map_zero, AbelianDeformTangentPointZero.tangentPoint_zero_val, Category.assoc] at h
  have h' := congrArg (SquareZero.basePoint k k ≫ ·) h
  simp only [SquareZero.basePoint_toBase_assoc] at h'
  exact h'.symm

/-- Derivations through the augmentation with values in a nonzero ideal are finite sums
of coordinates, so any linear map satisfying the Leibniz rule at the augmentation takes
values in one finitely generated subspace. -/
private theorem exists_fg_of_coordinates {k B I W : Type u} [Field k] [CommRing B]
    [Algebra k B] [AddCommGroup I] [Module k I] [AddCommGroup W] [Module k W]
    (ε : B →ₐ[k] k) (coordinates : AugmentationDerivationCoordinates (I := I) ε)
    (i₀ : I) (φ : Module.Dual k I) (hφ : φ i₀ = 1) (ev : B →ₗ[k] W)
    (hev : ∀ a b, ev (a * b) = ε a • ev b + ε b • ev a) :
    ∃ M₀ : Submodule k W, M₀.FG ∧ ∀ x, ev x ∈ M₀ := by
  let : Module kᵐᵒᵖ W := Module.compHom W (RingEquiv.toOpposite k).symm.toRingHom
  let : IsCentralScalar k W := ⟨fun _ _ => rfl⟩
  let : Module B (TrivSqZeroExt k W ⊗[k] I) :=
    Module.compHom _ ((Algebra.ofId k (TrivSqZeroExt k W)).comp ε).toRingHom
  let P0 : W →ₗ[k] TrivSqZeroExt k W ⊗[k] I :=
    (TensorProduct.mk k _ I).flip i₀ ∘ₗ TrivSqZeroExt.inrHom k W
  let d : Derivation k B (TrivSqZeroExt k W ⊗[k] I) :=
    { toLinearMap := P0 ∘ₗ ev
      map_one_eq_zero' := by
        have h1 : ev 1 = 0 := by
          have h := hev 1 1
          rw [mul_one, map_one ε, one_smul] at h
          exact left_eq_add.mp h
        change P0 (ev 1) = 0
        rw [h1, map_zero]
      leibniz' := fun a b => by
        change P0 (ev (a * b)) = algebraMap k (TrivSqZeroExt k W) (ε a) • P0 (ev b) +
          algebraMap k (TrivSqZeroExt k W) (ε b) • P0 (ev a)
        rw [hev, map_add, map_smul, map_smul, algebraMap_smul, algebraMap_smul] }
  let P : TrivSqZeroExt k W ⊗[k] I →ₗ[k] W :=
    TensorProduct.rid k W ∘ₗ TensorProduct.map (TrivSqZeroExt.sndHom k W) φ
  have key : ∀ t : TrivSqZeroExt k W ⊗[k] coordinates.coefficients,
      ∃ M₀ : Submodule k W, M₀.FG ∧ ∀ x, P (coordinates.equiv _ t x) ∈ M₀ := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
      refine ⟨k ∙ TrivSqZeroExt.snd a, Submodule.fg_span_singleton _, fun x => ?_⟩
      rw [coordinates.equiv_tmul]
      change TensorProduct.rid k W (TensorProduct.map (TrivSqZeroExt.sndHom k W) φ
        (a ⊗ₜ coordinates.evaluate x v)) ∈ _
      rw [TensorProduct.map_tmul, TensorProduct.rid_tmul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨M₁, hM₁, h₁⟩ := h₁
      obtain ⟨M₂, hM₂, h₂⟩ := h₂
      refine ⟨M₁ ⊔ M₂, hM₁.sup hM₂, fun x => ?_⟩
      rw [map_add]
      change P (coordinates.equiv _ t₁ x + coordinates.equiv _ t₂ x) ∈ _
      rw [map_add]
      exact Submodule.add_mem_sup (h₁ x) (h₂ x)
  obtain ⟨M₀, hfg, hmem⟩ := key ((coordinates.equiv _).symm d)
  refine ⟨M₀, hfg, fun x => ?_⟩
  have h := hmem x
  rw [AddEquiv.apply_symm_apply] at h
  have hP : P (d x) = ev x := by
    change TensorProduct.rid k W (TensorProduct.map (TrivSqZeroExt.sndHom k W) φ
      (TrivSqZeroExt.inr (ev x) ⊗ₜ i₀)) = ev x
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, hφ, one_smul]
    rfl
  rwa [hP] at h

/-- (2c) Coordinates with values in a nonzero ideal force the augmentation derivations
with values in the base field to be finite dimensional. -/
private theorem finite_augDer_of_coordinates {k B I : Type u} [Field k] [CommRing B]
    [Algebra k B] [AddCommGroup I] [Module k I] [Nontrivial I] (ε : B →ₐ[k] k)
    (coordinates : AugmentationDerivationCoordinates (I := I) ε) :
    Module.Finite k (AugDer ((Algebra.ofId k k).comp ε) k) := by
  let := Module.compHom k ((Algebra.ofId k k).comp ε).toRingHom
  obtain ⟨i₀, hi₀⟩ := exists_ne (0 : I)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hi₀
  let ev : B →ₗ[k] Module.Dual k (AugDer ((Algebra.ofId k k).comp ε) k) :=
    { toFun := fun x =>
        { toFun := fun δ => δ x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun x y => LinearMap.ext fun δ => map_add δ x y
      map_smul' := fun c x => LinearMap.ext fun δ => δ.map_smul c x }
  obtain ⟨M₀, hfg, hev⟩ := exists_fg_of_coordinates ε coordinates i₀ φ hφ ev
    fun a b => LinearMap.ext fun δ => δ.leibniz a b
  have : Module.Finite k M₀ := Module.Finite.iff_fg.mpr hfg
  let F : AugDer ((Algebra.ofId k k).comp ε) k →ₗ[k] Module.Dual k M₀ :=
    M₀.subtype.dualMap ∘ₗ Module.Dual.eval k _
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun δ hδ =>
    Derivation.ext fun x => LinearMap.congr_fun hδ ⟨ev x, hev x⟩
  exact FiniteDimensional.of_injective F hF

private theorem dualTensor_comp {k C I : Type u} [Field k] [AddCommGroup C] [Module k C]
    [Module.Finite k C] [AddCommGroup I] [Module k I] (θ : C →ₗ[k] C)
    (D : Module.Dual k C →ₗ[k] Module.Dual k C) (hD : ∀ v, D v = v ∘ₗ θ)
    (f : C →ₗ[k] k ⊗[k] I) :
    ((dualTensorHomEquiv k C (k ⊗[k] I)).symm ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl k _) (TensorProduct.lid k I)) (f ∘ₗ θ) =
      LinearMap.rTensor I D (((dualTensorHomEquiv k C (k ⊗[k] I)).symm ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl k _) (TensorProduct.lid k I)) f) := by
  set Λ := (dualTensorHomEquiv k C (k ⊗[k] I)).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl k (Module.Dual k C)) (TensorProduct.lid k I) with hΛ
  have key : ∀ s, Λ.symm s ∘ₗ θ = Λ.symm (LinearMap.rTensor I D s) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul l i =>
      rw [LinearMap.rTensor_tmul, hD]
      exact LinearMap.ext fun _ => rfl
    | add s₁ s₂ h₁ h₂ => simp only [map_add, LinearMap.add_comp, h₁, h₂]
  apply Λ.symm.injective
  rw [LinearEquiv.symm_apply_apply, ← key, LinearEquiv.symm_apply_apply]

theorem exists_coefficients_iso_lie_rTensor_aux
    {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    (g : G ⟶ G) (D : Lie G L →ₗ[k] Lie G L)
    (hD : ∀ v, (tangentPoint G L (D v)).val = (tangentPoint G L v).val ≫ g.left)
    {U : (fibreGroup[G, L, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      Γ((fibreGroup[G, L, hcomm]).X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) (fibreGroup[G, L, hcomm])
        affineOverMap ((Algebra.ofId k A).comp ε) ≫
          affineOpenOver (fibreGroup[G, L, hcomm]).X hU = 1)
    (coordinates : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
    ∃ c : coordinates.coefficients ≅ ModuleCat.of k (Lie G L ⊗[k] I),
      ∀ τ : coordinates.coefficients ⟶ coordinates.coefficients,
        IsCoefficientDifferential (fibreGroup[G, L, hcomm]) (Over.homMk g.left (Over.w g))
          hU ε hunit coordinates τ →
        τ ≫ c.hom = c.hom ≫ ModuleCat.ofHom (LinearMap.rTensor I D) := by
  let := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
  have hone := one_left_eq_one_val G L hcomm
  have hj : (affineOverMap ((Algebra.ofId k k).comp ε) ≫
      affineOpenOver (fibreGroup[G, L, hcomm]).X hU).left = (L.one (𝟙 _)).val := by
    rw [hunit k]
    exact hone
  have hg := one_val_comp_of_tangentPoint G L g D hD
  have hm₀ : (letI := commGroupOfPoints (affineOver k k) (fibreGroup[G, L, hcomm])
      (1 : affineOver k k ⟶ (fibreGroup[G, L, hcomm]).X) ≫
        (Over.homMk g.left (Over.w g) :
          (fibreGroup[G, L, hcomm]).X ⟶ (fibreGroup[G, L, hcomm]).X) = 1) := by
    let := commGroupOfPoints (affineOver k k) (fibreGroup[G, L, hcomm])
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    change _ ≫ g.left = _
    rw [hone, hg]
  let := identityStalkAlgebra G L
  obtain ⟨θ, hθ⟩ := tangentCoordinates_push G L g hg
  have hDθ : ∀ v, D v = v ∘ₗ θ := by
    intro v
    have h1 : tangentPoint G L (D v) = tangentPush G L g hg (tangentPoint G L v) :=
      TangentPoints.ext (hD v)
    have h2 := congrArg (tangentCoordinates G L k) h1
    change tangentCoordinates G L k ((tangentCoordinates G L k).symm (D v)) =
      tangentCoordinates G L k (tangentPush G L g hg ((tangentCoordinates G L k).symm v)) at h2
    rw [Equiv.apply_symm_apply, hθ, Equiv.apply_symm_apply] at h2
    exact h2
  let : Module Γ((fibreGroup[G, L, hcomm]).X.left, U) (k ⊗[k] I) :=
    Module.compHom _ ((Algebra.ofId k k).comp ε).toRingHom
  rcases subsingleton_or_nontrivial I with hI | hI
  · have : Subsingleton (k ⊗[k] I) := (TensorProduct.lid k I).toEquiv.subsingleton
    have : Subsingleton coordinates.coefficients := ⟨fun v w => by
      have h : coordinates.equiv k (1 ⊗ₜ v) = coordinates.equiv k (1 ⊗ₜ w) :=
        Derivation.ext fun _ => Subsingleton.elim _ _
      exact (TensorProduct.lid k _).symm.injective ((coordinates.equiv k).injective h)⟩
    have : Subsingleton (Lie G L ⊗[k] I) := subsingleton_of_forall_eq 0 fun s => by
      induction s using TensorProduct.inductionOn with
      | tmul l i => rw [Subsingleton.elim i 0, TensorProduct.tmul_zero]
      | add s₁ s₂ h₁ h₂ => rw [h₁, h₂, add_zero]
    exact ⟨(LinearEquiv.ofSubsingleton coordinates.coefficients (Lie G L ⊗[k] I)).toModuleIso,
      fun τ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
  · let : Module kᵐᵒᵖ (k ⊗[k] I) := Module.compHom _ (RingEquiv.toOpposite k).symm.toRingHom
    have := isCentralScalar_of_op_eq (k := k) (k ⊗[k] I) (fun _ _ => rfl)
    have := isScalarTower_op_of_central (k := k) (k ⊗[k] I)
    have := isScalarTower_op_of_central (k := k) k
    have hΔ : Module.Finite k (AugDer ((Algebra.ofId k k).comp ε) k) :=
      finite_augDer_of_coordinates ε coordinates
    have hsurj := ((tangentCoordinates G L k).bijective.comp (chartTangent_bijective _
      (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj (hunit k) k)).2
    have hLie : Module.Finite k (Lie G L) := Module.Finite.of_surjective
      (chartCoordinates G L hcomm (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj k) hsurj
    have : Module.Finite k (IsLocalRing.CotangentSpace (G.left.presheaf.stalk
        (((L.one (𝟙 _)).val).base (IsLocalRing.closedPoint k)))) :=
      (_root_.Module.finite_dual_iff (K := k)).mp hLie
    let δ : coordinates.coefficients ≃ₗ[k] AugDer ((Algebra.ofId k k).comp ε) (k ⊗[k] I) :=
      LinearEquiv.ofBijective
        { toFun := fun v => coordinates.equiv k (1 ⊗ₜ v)
          map_add' := fun v w => by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun c v => Derivation.ext fun x => by
            change coordinates.equiv k (1 ⊗ₜ (c • v)) x = c • coordinates.equiv k (1 ⊗ₜ v) x
            rw [coordinates.equiv_tmul, coordinates.equiv_tmul, map_smul,
              TensorProduct.tmul_smul] }
        ((coordinates.equiv k).bijective.comp (TensorProduct.lid k _).symm.bijective)
    let Ψ := LinearEquiv.ofBijective
      (chartCoordinates G L hcomm (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj
        (k ⊗[k] I))
      ((tangentCoordinates G L _).bijective.comp (chartTangent_bijective _
        (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj (hunit k) (k ⊗[k] I)))
    refine ⟨(δ ≪≫ₗ Ψ ≪≫ₗ ((dualTensorHomEquiv k _ (k ⊗[k] I)).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl k _) (TensorProduct.lid k I))).toModuleIso,
      fun τ hτ => ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v₀
    have h2a := coefficientDifferential_squareZeroPoint (fibreGroup[G, L, hcomm])
      (Over.homMk g.left (Over.w g)) hU ε hunit hm₀ coordinates τ hτ v₀
    have hT : chartTangent _ (affineOpenOver _ hU) _ hj (k ⊗[k] I) (δ (τ.hom v₀)) =
        tangentPush G L g hg
          (chartTangent _ (affineOpenOver _ hU) _ hj (k ⊗[k] I) (δ v₀)) :=
      TangentPoints.ext (congrArg CommaMorphism.left h2a)
    have hstep : Ψ (δ (τ.hom v₀)) = Ψ (δ v₀) ∘ₗ θ := by
      change tangentCoordinates G L _ (chartTangent _ (affineOpenOver _ hU) _ hj (k ⊗[k] I)
        (δ (τ.hom v₀))) = tangentCoordinates G L _ (chartTangent _ (affineOpenOver _ hU) _ hj
          (k ⊗[k] I) (δ v₀)) ∘ₗ θ
      rw [hT, hθ]
    change ((dualTensorHomEquiv k _ (k ⊗[k] I)).symm ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl k _) (TensorProduct.lid k I)) (Ψ (δ (τ.hom v₀))) =
      LinearMap.rTensor I D (((dualTensorHomEquiv k _ (k ⊗[k] I)).symm ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl k _) (TensorProduct.lid k I)) (Ψ (δ v₀)))
    rw [hstep]
    exact dualTensor_comp θ D hDθ _

theorem ideal_module_compHom_algebraMap_eq_aux
    {k R' : Type u} [CommSemiring k] [CommRing R'] [Algebra k R'] (J : Ideal R') :
    (Module.compHom J (algebraMap k R') : Module k J) = (inferInstance : Module k J) :=
  Module.ext' _ _ fun c x => Subtype.ext (Algebra.smul_def c x.1).symm

/-- Degree-one homology of the coefficient complexes: the two face identities of a cochain
comparison with `E = (coefficientFunctor ρ V).mapHomologicalComplex` give additive identifications
of `H¹` with `H¹(C₀) ⊗ V` under which the source map is `H¹(refinement) ⊗ τ` and the target map
is `H¹(generator) ⊗ id` (tensoring over a field is exact). -/
private theorem homology_coefficient_comparison
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (V : ModuleCat.{u} k) (τ : V ⟶ V)
    {C₀ D₀ : CochainComplex (ModuleCat.{u} k) ℕ} (refinement generator : C₀ ⟶ D₀)
    {C D : CochainComplex (ModuleCat.{u} S) ℕ} (source target : C ⟶ D) :
    let E := (AbelianDeformTangentCoordinates.coefficientFunctor ρ V).mapHomologicalComplex
      (ComplexShape.up ℕ)
    let eτ := (NatTrans.mapHomologicalComplex
      (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
        (ModuleCat.restrictScalars ρ)) (ComplexShape.up ℕ)).app D₀
    ∀ (eC : C ≅ E.obj C₀) (eD : D ≅ E.obj D₀),
      source ≫ eD.hom = eC.hom ≫ (E.map refinement ≫ eτ) →
      target ≫ eD.hom = eC.hom ≫ E.map generator →
      ∃ (α : C.homology 1 ≃+ C₀.homology 1 ⊗[k] V) (β : D.homology 1 ≃+ D₀.homology 1 ⊗[k] V),
        (∀ x, β ((HomologicalComplex.homologyMap source 1).hom x) =
          TensorProduct.map (HomologicalComplex.homologyMap refinement 1).hom τ.hom (α x)) ∧
        ∀ x, β ((HomologicalComplex.homologyMap target 1).hom x) =
          TensorProduct.map (HomologicalComplex.homologyMap generator 1).hom LinearMap.id
            (α x) := by
  intro E eτ eC eD hsource htarget
  let F := AbelianDeformTangentCoordinates.coefficientFunctor ρ V
  let H := HomologicalComplex.homologyFunctor (ModuleCat S) (ComplexShape.up ℕ) 1
  let H₀ := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) 1
  have : PreservesFiniteColimits (MonoidalCategory.tensorRight V) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)
  have : PreservesFiniteColimits F := comp_preservesFiniteColimits
    (MonoidalCategory.tensorRight V) (ModuleCat.restrictScalars ρ)
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  let aC : H.obj (E.obj C₀) ≅ F.obj (H₀.obj C₀) := (C₀.sc 1).mapHomologyIso F
  let aD : H.obj (E.obj D₀) ≅ F.obj (H₀.obj D₀) := (D₀.sc 1).mapHomologyIso F
  have naturality (g : C₀ ⟶ D₀) :
      H.map (E.map g) ≫ aD.hom = aC.hom ≫ F.map (H₀.map g) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℕ) 1).map g) F
  let twistNat : F ⟶ F := Functor.whiskerRight
    ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ) (ModuleCat.restrictScalars ρ)
  have htwistNat : H.map eτ ≫ aD.hom = aD.hom ≫ twistNat.app (H₀.obj D₀) := by
    have h : ShortComplex.homologyMap ((D₀.sc 1).mapNatTrans twistNat) =
        aD.hom ≫ twistNat.app (H₀.obj D₀) ≫ aD.inv :=
      ShortComplex.homologyMap_mapNatTrans (D₀.sc 1) twistNat
    change ShortComplex.homologyMap ((D₀.sc 1).mapNatTrans twistNat) ≫ aD.hom = _
    rw [h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let bC := H.mapIso eC ≪≫ aC
  let bD := H.mapIso eD ≪≫ aD
  have hs : H.map source ≫ bD.hom =
      bC.hom ≫ F.map (H₀.map refinement) ≫ twistNat.app (H₀.obj D₀) := by
    change H.map source ≫ (H.map eD.hom ≫ aD.hom) =
      (H.map eC.hom ≫ aC.hom) ≫ F.map (H₀.map refinement) ≫ twistNat.app (H₀.obj D₀)
    rw [← Category.assoc, ← H.map_comp, hsource, H.map_comp, H.map_comp]
    simp only [Category.assoc]
    rw [htwistNat, ← Category.assoc (H.map (E.map refinement)), naturality]
    simp only [Category.assoc]
  have ht : H.map target ≫ bD.hom = bC.hom ≫ F.map (H₀.map generator) := by
    change H.map target ≫ (H.map eD.hom ≫ aD.hom) =
      (H.map eC.hom ≫ aC.hom) ≫ F.map (H₀.map generator)
    rw [← Category.assoc, ← H.map_comp, htarget, H.map_comp, Category.assoc, naturality,
      Category.assoc]
  refine ⟨bC.toLinearEquiv.toAddEquiv, bD.toLinearEquiv.toAddEquiv, fun x => ?_, fun x => ?_⟩
  · refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) x).trans ?_
    change (LinearMap.lTensor _ τ.hom)
        ((LinearMap.rTensor _ (HomologicalComplex.homologyMap refinement 1).hom) (bC.hom.hom x)) =
      TensorProduct.map (HomologicalComplex.homologyMap refinement 1).hom τ.hom (bC.hom.hom x)
    exact LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor ..) _
  · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ht) x

/-- The generator pullback through a refinement: if `U` is the degree-one operator of `g` read
through one refinement pair (`pullIdentity`, `pullGenerator`), then on any further pair
(`ref`, `gen`) reached from `L` by the refinement `incl`, `gen ∘ incl = ref ∘ incl ∘ U` on `H¹`. -/
private theorem onH_generator_eq_refinement_onH
    {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {g : X ⟶ X}
    {L M K J : X.left.OrderedAffineCover}
    (pullIdentity : AbelianDeformCohomology.CechPullback (𝟙 X) L M)
    (pullGenerator : AbelianDeformCohomology.CechPullback g L M)
    (U : (AbelianDeformCohomology.structureCech X L).homology 1 →ₗ[k]
      (AbelianDeformCohomology.structureCech X L).homology 1)
    (hU : ∀ w, pullIdentity.onH 1 (U w) = pullGenerator.onH 1 w)
    (incl : AbelianDeformCohomology.CechPullback (𝟙 X) L K)
    (ref : AbelianDeformCohomology.CechPullback (𝟙 X) K J)
    (gen : AbelianDeformCohomology.CechPullback g K J)
    (w : (AbelianDeformCohomology.structureCech X L).homology 1) :
    gen.onH 1 (incl.onH 1 w) = ref.onH 1 (incl.onH 1 (U w)) := by
  obtain ⟨T, hT⟩ := AbelianDeformGeneratorUnit7Coherent.exists_isPullbackOperator L g
  have hTU : T = U := by
    apply LinearMap.ext
    intro v
    apply (AbelianDeformCohomology.structureCech_affineRefinement_bijective X pullIdentity 1
      one_pos).1
    rw [hU]
    exact (hT M pullGenerator pullIdentity v).symm
  let G : AbelianDeformCohomology.CechPullback g L J :=
    AbelianDeformCohomology.cechPullbackOfCharts g L J (incl.chart ∘ gen.chart)
      fun i => (gen.mapsTo i).trans fun _ hz => incl.mapsTo (gen.chart i) hz
  let Q : AbelianDeformCohomology.CechPullback (𝟙 X) L J :=
    AbelianDeformCohomology.cechPullbackOfCharts (𝟙 X) L J (incl.chart ∘ ref.chart)
      fun i => (ref.mapsTo i).trans fun _ hz => incl.mapsTo (ref.chart i) hz
  rw [← AbelianDeformCohomology.cechPullback_onH_comp incl gen G (Category.comp_id g).symm,
    ← AbelianDeformCohomology.cechPullback_onH_comp incl ref Q (Category.id_comp (𝟙 X)).symm, ← hTU]
  exact hT J G Q w

/-- Equal module structures on `J` give an additive identification of the two tensor products
`N ⊗[k] J` that commutes with `f ⊗ id`. -/
private theorem exists_tensor_addEquiv_of_module_eq {k N J : Type u} [CommSemiring k]
    [AddCommGroup N] [Module k N] [AddCommGroup J] (i₁ i₂ : Module k J) (h : i₁ = i₂) :
    ∃ e : (letI := i₁; N ⊗[k] J) ≃+ (letI := i₂; N ⊗[k] J),
      ∀ (f : N →ₗ[k] N) (z : letI := i₁; N ⊗[k] J),
        e ((letI := i₁; TensorProduct.map f (LinearMap.id (R := k) (M := J))) z) =
          (letI := i₂; TensorProduct.map f (LinearMap.id (R := k) (M := J))) (e z) := by
  subst h
  exact ⟨AddEquiv.refl _, fun _ _ => rfl⟩

theorem nonempty_generatorTwistCoordinates_of_isCoefficientDifferential_aux
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (j : X ⟶ X) (hj : j ≫ f = f)
    {K : X.OrderedAffineCover} (F : MorphismCover j K K)
    (T : ComparisonMaps j
      ((Category.assoc j f σ[(π : R' →+* R)]).symm.trans
        (congrArg (· ≫ σ[(π : R' →+* R)]) hj)) (RingHom.ker (π : R' →+* R)) F)
    (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (hcomm : letI := P.group.grpObjOverMk; IsCommMonObj (Over.mk P.fibre.hom))
    {U : (fibreGroup[P.fibre, P.group, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      Γ((fibreGroup[P.fibre, P.group, hcomm]).X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) (fibreGroup[P.fibre, P.group, hcomm])
        affineOverMap ((Algebra.ofId k A).comp ε) ≫
          affineOpenOver (fibreGroup[P.fibre, P.group, hcomm]).X hU = 1)
    (coordinates : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      AugmentationDerivationCoordinates (I := RingHom.ker (π : R' →+* R)) ε)
    (τ : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      coordinates.coefficients ⟶ coordinates.coefficients)
    (hτ : IsCoefficientDifferential (fibreGroup[P.fibre, P.group, hcomm])
      (Over.homMk P.generator.left (Over.w P.generator)) hU ε hunit coordinates τ)
    (c : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      coordinates.coefficients ≅
        ModuleCat.of k (Lie P.fibre P.group ⊗[k] RingHom.ker (π : R' →+* R)))
    (hc : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      τ ≫ c.hom = c.hom ≫
        ModuleCat.ofHom (LinearMap.rTensor (RingHom.ker (π : R' →+* R)) P.D)) :
    Nonempty (GeneratorTwistCoordinates (π : R' →+* R) (ρ : R →+* k) f j hj T P) := by
  let _ := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
  -- (4b) the closed-fibre data of the generator cochain comparison
  have : IsClosedImmersion σ[(π : R' →+* R)] := IsClosedImmersion.spec_of_surjective _ hπ
  have : IsClosedImmersion σ[(ρ : R →+* k)] :=
    IsClosedImmersion.spec_of_surjective _ fun x => ⟨algebraMap k R x, ρ.commutes x⟩
  have : IsClosedImmersion P.reduction :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) P.square.flip inferInstance
  have hsep : IsSeparated P.fibre.hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) P.square inferInstance
  have : IsSeparated (fibreGroup[P.fibre, P.group, hcomm]).X.hom := hsep
  have : (fibreGroup[P.fibre, P.group, hcomm]).X.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from (fibreGroup[P.fibre, P.group, hcomm]).X.hom]
    infer_instance
  have hAffine : ∀ V : X.Opens, IsAffineOpen V → IsAffineOpen (P.reduction ⁻¹ᵁ V) :=
    fun V hV => hV.preimage P.reduction
  have hcomp : σ[(ρ.comp π : R' →+* k)] = σ[(ρ : R →+* k)] ≫ σ[(π : R' →+* R)] :=
    Spec.map_comp (CommRingCat.ofHom (π : R' →+* R)) (CommRingCat.ofHom (ρ : R →+* k))
  have hφ : IsPullback P.reduction (fibreGroup[P.fibre, P.group, hcomm]).X.hom
      (f ≫ σ[(π : R' →+* R)]) σ[(ρ.comp π : R' →+* k)] := by
    rw [hcomp]
    exact HodgeLean.Foundations.BundleThom.i1_isPullback_postcompose_mono P.square _
  have hm₀ : P.generator.left ≫ P.reduction = P.reduction ≫ j := P.reduces
  let K₀ := AbelianDeformClosedFibreProofs.preimageOrderedAffineCover P.reduction hAffine K
  let F₀ := AbelianDeformClosedFibreProofs.preimageMorphismCover P.reduction P.reduction hm₀
    hAffine hAffine F
  let ref : AbelianDeformCohomology.CechPullback (𝟙 (fibreGroup[P.fibre, P.group, hcomm]).X)
      K₀ F₀.cover :=
    AbelianDeformCohomology.cechPullbackOfCharts _ K₀ F₀.cover F₀.source.index fun i => by
      change F₀.cover.U i ≤ (𝟙 P.fibre.left) ⁻¹ᵁ K₀.U (F₀.source.index i)
      rw [Scheme.Hom.id_preimage]
      exact F₀.source.le_open i
  let gen : AbelianDeformCohomology.CechPullback
      (Over.homMk P.generator.left (Over.w P.generator) :
        (fibreGroup[P.fibre, P.group, hcomm]).X ⟶ (fibreGroup[P.fibre, P.group, hcomm]).X)
      K₀ F₀.cover :=
    AbelianDeformCohomology.cechPullbackOfCharts _ K₀ F₀.cover F₀.target F₀.le_preimage
  let incl : AbelianDeformCohomology.CechPullback (𝟙 (fibreGroup[P.fibre, P.group, hcomm]).X)
      P.cover K₀ :=
    AbelianDeformCohomology.cechPullbackOfCharts _ P.cover K₀ P.index.symm fun i =>
      ((P.preimage _).trans (congrArg (fun c => P.reduction ⁻¹ᵁ K.U c)
        (P.index.apply_symm_apply i))).symm.le
  obtain ⟨eC, eD, hsource, htarget⟩ :=
    AbelianDeformGeneratorComparisonSteps.exists_closedFibre_generator_cochain_comparison
      (ρ.comp π) (RingHom.ker (π : R' →+* R)) hsmall (fibreGroup[P.fibre, P.group, hcomm])
      (f ≫ σ[(π : R' →+* R)]) P.reduction hφ j _
      (Over.homMk P.generator.left (Over.w P.generator)) hm₀ F hAffine T ref gen rfl rfl hU ε
      hunit coordinates τ hτ
  -- (4a) degree-one homology of the coefficient complexes
  obtain ⟨α, β, hαs, hαt⟩ := homology_coefficient_comparison
    ((ρ.comp π : R' →ₐ[k] k) : R' →+* k) coordinates.coefficients τ ref.cochain gen.cochain
    T.source T.target eC eD hsource htarget
  -- (4b) the refinement identifications and the generator operator `P.U`
  let a := LinearEquiv.ofBijective (incl.onH 1)
    (AbelianDeformCohomology.structureCech_affineRefinement_bijective _ incl 1 one_pos)
  let b := LinearEquiv.ofBijective (ref.onH 1)
    (AbelianDeformCohomology.structureCech_affineRefinement_bijective _ ref 1 one_pos)
  have hB : ∀ w, gen.onH 1 (incl.onH 1 w) = ref.onH 1 (incl.onH 1 (P.U w)) :=
    onH_generator_eq_refinement_onH (X := (fibreGroup[P.fibre, P.group, hcomm]).X)
      P.pullIdentity P.pullGenerator P.U P.U_on_refinement incl ref gen
  -- (4c) assembly with `c`, `hc`, the associator and statement 3
  obtain ⟨e₃, he₃⟩ := exists_tensor_addEquiv_of_module_eq
    (N := (AbelianDeformCohomology.structureCech P.fibre P.cover).homology 1 ⊗[k]
      Lie P.fibre P.group)
    (J := RingHom.ker (π : R' →+* R)) inferInstance (Module.compHom _ (algebraMap k R'))
    (ideal_module_compHom_algebraMap_eq_aux (k := k) (RingHom.ker (π : R' →+* R))).symm
  let ψ₁ := (TensorProduct.congr a.symm c.toLinearEquiv).trans
    (TensorProduct.assoc k ((AbelianDeformCohomology.structureCech P.fibre P.cover).homology 1)
      (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm
  let ψ₂ := (TensorProduct.congr (a.trans b).symm c.toLinearEquiv).trans
    (TensorProduct.assoc k ((AbelianDeformCohomology.structureCech P.fibre P.cover).homology 1)
      (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm
  have keyU : ∀ (h : (AbelianDeformCohomology.structureCech P.fibre P.cover).homology 1)
      (s : Lie P.fibre P.group ⊗[k] RingHom.ker (π : R' →+* R)),
      (TensorProduct.assoc k ((AbelianDeformCohomology.structureCech P.fibre P.cover).homology 1)
        (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm (P.U h ⊗ₜ[k] s) =
        TensorProduct.map (TensorProduct.map P.U LinearMap.id) LinearMap.id
          ((TensorProduct.assoc k
            ((AbelianDeformCohomology.structureCech P.fibre P.cover).homology 1)
            (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm (h ⊗ₜ[k] s)) := by
    intro h s
    induction s using TensorProduct.inductionOn with
    | tmul l x =>
      simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    | add s s' hs hs' => simp only [TensorProduct.tmul_add, map_add, hs, hs']
  have keyD : ∀ (h : (AbelianDeformCohomology.structureCech P.fibre P.cover).homology 1)
      (s : Lie P.fibre P.group ⊗[k] RingHom.ker (π : R' →+* R)),
      (TensorProduct.assoc k ((AbelianDeformCohomology.structureCech P.fibre P.cover).homology 1)
        (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm
          (h ⊗ₜ[k] LinearMap.rTensor (RingHom.ker (π : R' →+* R)) P.D s) =
        TensorProduct.map (TensorProduct.map LinearMap.id P.D) LinearMap.id
          ((TensorProduct.assoc k
            ((AbelianDeformCohomology.structureCech P.fibre P.cover).homology 1)
            (Lie P.fibre P.group) (RingHom.ker (π : R' →+* R))).symm (h ⊗ₜ[k] s)) := by
    intro h s
    induction s using TensorProduct.inductionOn with
    | tmul l x =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply]
    | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, hs, hs']
  have hct : ∀ t, c.toLinearEquiv (τ.hom t) =
      LinearMap.rTensor (RingHom.ker (π : R' →+* R)) P.D (c.toLinearEquiv t) :=
    fun t => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) t
  have mainT : ∀ y, ψ₂ (TensorProduct.map (HomologicalComplex.homologyMap gen.cochain 1).hom
      LinearMap.id y) = TensorProduct.map (TensorProduct.map P.U LinearMap.id) LinearMap.id
        (ψ₁ y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul v t =>
      have hv : (a.trans b).symm ((HomologicalComplex.homologyMap gen.cochain 1).hom v) =
          P.U (a.symm v) := by
        rw [LinearEquiv.symm_apply_eq]
        have h := hB (a.symm v)
        rw [show incl.onH 1 (a.symm v) = v from a.apply_symm_apply v] at h
        exact h
      simp only [ψ₁, ψ₂, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, hv]
      exact keyU (a.symm v) (c.toLinearEquiv t)
    | add y y' hy hy' => simp only [map_add, hy, hy']
  have mainS : ∀ y, ψ₂ (TensorProduct.map (HomologicalComplex.homologyMap ref.cochain 1).hom
      τ.hom y) = TensorProduct.map (TensorProduct.map LinearMap.id P.D) LinearMap.id
        (ψ₁ y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul v t =>
      have hv : (a.trans b).symm ((HomologicalComplex.homologyMap ref.cochain 1).hom v) =
          a.symm v := by
        rw [LinearEquiv.symm_apply_eq]
        exact (congrArg (ref.onH 1) (a.apply_symm_apply v)).symm
      simp only [ψ₁, ψ₂, TensorProduct.map_tmul, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, hv, hct]
      exact keyD (a.symm v) (c.toLinearEquiv t)
    | add y y' hy hy' => simp only [map_add, hy, hy']
  refine ⟨{
    twist := (α.trans (ψ₁.toAddEquiv.trans e₃)).toIntLinearEquiv
    comparison := (β.trans (ψ₂.toAddEquiv.trans e₃)).toIntLinearEquiv
    target_commutes := fun ξ => ?_
    source_commutes := fun ξ => ?_ }⟩
  · refine (congrArg e₃ (?_ : ψ₂ (β _) = TensorProduct.map (TensorProduct.map P.U LinearMap.id)
      LinearMap.id (ψ₁ (α _)))).trans (he₃ (TensorProduct.map P.U LinearMap.id) _)
    exact (congrArg ψ₂ (hαt _)).trans (mainT _)
  · refine (congrArg e₃ (?_ : ψ₂ (β _) = TensorProduct.map (TensorProduct.map LinearMap.id P.D)
      LinearMap.id (ψ₁ (α _)))).trans (he₃ (TensorProduct.map LinearMap.id P.D) _)
    exact (congrArg ψ₂ (hαs _)).trans (mainS _)

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorPackagingSteps
