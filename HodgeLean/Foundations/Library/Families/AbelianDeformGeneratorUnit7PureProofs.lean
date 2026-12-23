module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Tangent
public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationFormulaProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Defs
public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinates
import HodgeLean.Foundations.Library.Families.AbelianDeformClosedFibreProofs
import HodgeLean.Foundations.Library.BundleThom.SubcomplexChainIntersectionPullbackHelpers
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationStepsProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationChartProofs

/-! # Translated chart coordinates of pure invariant derivations along an endomorphism

For an endomorphism `m₀` of a commutative group over a field, a derivation on a target chart
whose value is a section times the epsilon coefficient of the reduced map translated by the
dual-number point of `v`, tensored with a coefficient `i`, lifts to the product of the base
point with the dual-number point of `v` pushed along `ε ↦ a ⊗ i`. Dividing by the base point
leaves the unit lift of `x ↦ a ⊗ v(x) i`, which is therefore its translated chart coordinate.
This is the along-endomorphism form of `chartTranslationIdentity`
(`AbelianDeformTwistNormalizationChartProofs`).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7PureProofs

open AbelianDeformMorphism (pullSections)
open AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs
open AbelianDeformPolarisation (Lie tangentPoint)
open AbelianDeformGeneratorUnit7Tangent (groupLaw)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])

/-- A morphism that maps all of its source into an open maps every precomposite into it. -/
private theorem top_le_comp_preimage {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {V : Z.Opens} (h : ⊤ ≤ g ⁻¹ᵁ V) : ⊤ ≤ (f ≫ g) ⁻¹ᵁ V := by
  intro x _
  exact h (show f.base x ∈ (⊤ : Y.Opens) from trivial)

/-- A point of an affine open is the spectrum of its section map followed by the chart. -/
private theorem specMap_appLE_gammaSpecIso_fromSpec {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (P : Spec R ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V) (h : ⊤ ≤ P ⁻¹ᵁ V) :
    Spec.map (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso R).hom) ≫ hV.fromSpec = P := by
  rw [Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec P hV (isAffineOpen_top (Spec R)) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id, Category.id_comp]

/-- Sections pulled back along equal morphisms agree. -/
private theorem appLE_apply_congr {X Y : Scheme.{u}} {P P' : X ⟶ Y} (hP : P = P')
    {V : Y.Opens} {W : X.Opens} (h : W ≤ P ⁻¹ᵁ V) (h' : W ≤ P' ⁻¹ᵁ V) (y : Γ(Y, V)) :
    (P.appLE V W h).hom y = (P'.appLE V W h').hom y := by
  subst hP
  rfl

-- measured: above the 200000 default, within 400000
set_option maxHeartbeats 400000 in
/-- Translated chart coordinates of pure invariant derivations along an endomorphism `m₀`:
`d` on the target chart `V₀` sends `f` to `a` times the epsilon coefficient of the reduced map
`W₀ → V₀` translated by the dual-number point of `v`, tensored with `i`, exactly when its translated
identity-chart coordinate sends `x` to `a ⊗ v(x) i`. Used by
`AbelianDeformGeneratorUnit7Body4MulCoordinates`.
Source: `AbelianDeformTwistNormalizationChartProofs.chartTranslationIdentity` (along-endomorphism
form), U2c. -/
theorem translatedAffineChartCoordinates_eq_iff_pure
    {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k))))
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (m₀ : X₀.X ⟶ X₀.X) {W₀ V₀ : X₀.X.left.Opens} (hW₀ : IsAffineOpen W₀)
    (hV₀ : IsAffineOpen V₀) (h₀ : W₀ ≤ m₀.left ⁻¹ᵁ V₀)
    (a : Γ(X₀.X.left, W₀)) (v : Lie X₀.X (groupLaw X₀.X)) (i : I)
    (hpv : ⊤ ≤ (tangentPoint X₀.X (groupLaw X₀.X) v).val ⁻¹ᵁ U) :
    letI := sectionAlg X₀.X.hom U
    letI := sectionAlg X₀.X.hom W₀
    letI := sectionAlg X₀.X.hom V₀
    letI : Algebra Γ(X₀.X.left, V₀) Γ(X₀.X.left, W₀) :=
      (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
    letI : IsScalarTower k Γ(X₀.X.left, V₀) Γ(X₀.X.left, W₀) :=
      IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
    let A := Γ(X₀.X.left, W₀)
    let r : DualNumber k →ₐ[k] DualNumber A := DualNumber.lift
      ⟨(Algebra.ofId k (DualNumber A), DualNumber.eps),
        DualNumber.eps_mul_eps, fun _ => mul_comm _ _⟩
    let b := σ[(TrivSqZeroExt.inlHom A A)] ≫ hW₀.fromSpec ≫ m₀.left
    let t := σ[r.toRingHom] ≫ (tangentPoint X₀.X (groupLaw X₀.X) v).val
    ∀ (h : t ≫ X₀.X.hom = b ≫ X₀.X.hom),
      let b' : Over.mk (b ≫ X₀.X.hom) ⟶ X₀.X := Over.homMk b rfl
      let t' : Over.mk (b ≫ X₀.X.hom) ⟶ X₀.X := Over.homMk t h
      ∀ (hV : ⊤ ≤ (b' * t').left ⁻¹ᵁ V₀) (d : Derivation k Γ(X₀.X.left, V₀) (A ⊗[k] I)),
        (∀ x, translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A)
            (affineOpenOver X₀.X hV₀) d x =
          a ⊗ₜ[k] (((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
            (((tangentPoint X₀.X (groupLaw X₀.X) v).val.appLE U ⊤ hpv).hom x)).snd • i)) ↔
        ∀ f, d f = (a * ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom.hom
          (((b' * t').left.appLE V₀ ⊤ hV).hom f)).snd) ⊗ₜ[k] i := by
  let _ := sectionAlg X₀.X.hom U
  let _ := sectionAlg X₀.X.hom W₀
  let _ := sectionAlg X₀.X.hom V₀
  let _ : Algebra Γ(X₀.X.left, V₀) Γ(X₀.X.left, W₀) :=
    (pullSections m₀.left m₀.w h₀).toRingHom.toAlgebra
  let _ : IsScalarTower k Γ(X₀.X.left, V₀) Γ(X₀.X.left, W₀) :=
    IsScalarTower.of_algHom (pullSections m₀.left m₀.w h₀)
  intro A r b t h b' t' hV d
  let C := Γ(X₀.X.left, V₀)
  let B := Γ(X₀.X.left, U)
  let M := A ⊗[k] I
  have hbase : b ≫ X₀.X.hom = σ[algebraMap k (DualNumber A)] := by
    have h1 : m₀.left ≫ X₀.X.hom = X₀.X.hom := Over.w m₀
    have h2 : hW₀.fromSpec ≫ X₀.X.hom = σ[algebraMap k A] := Over.w (affineOpenOver X₀.X hW₀)
    have h3 : σ[TrivSqZeroExt.inlHom A A] ≫ σ[algebraMap k A] =
        σ[algebraMap k (DualNumber A)] :=
      Over.w (affineOverMap (TrivSqZeroExt.inlAlgHom k A A))
    simp only [b, Category.assoc, h1, h2, h3]
  have hq : hW₀.fromSpec ≫ m₀.left =
      σ[(IsScalarTower.toAlgHom k C A).toRingHom] ≫ hV₀.fromSpec :=
    congrArg CommaMorphism.left (affineOpenOver_comp m₀ hW₀ hV₀ h₀)
  -- the reduction of the translated point is the reduced map
  have hfst : ∀ f : C, ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom.hom
      (((b' * t').left.appLE V₀ ⊤ hV).hom f)).fst = algebraMap C A f := by
    let fs : DualNumber A →ₐ[k] A := TrivSqZeroExt.fstHom k A A
    let τ₀ : affineOver k A ⟶ Over.mk (b ≫ X₀.X.hom) := Over.homMk σ[fs.toRingHom] (by
      change σ[fs.toRingHom] ≫ b ≫ X₀.X.hom = σ[algebraMap k A]
      rw [hbase]
      exact Over.w (affineOverMap fs))
    have hcomp : fs.comp r = (Algebra.ofId k A).comp (TrivSqZeroExt.fstHom k k k) := by
      refine DualNumber.algHom_ext ?_
      rw [AlgHom.comp_apply, DualNumber.lift_apply_eps]
      exact (map_zero (Algebra.ofId k A)).symm
    have hsq : σ[fs.toRingHom] ≫ σ[r.toRingHom] =
        σ[algebraMap k A] ≫ SquareZero.basePoint k k := by
      rw [SquareZero.basePoint, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun g : TrivSqZeroExt k k →ₐ[k] A => Spec.map (CommRingCat.ofHom g.toRingHom))
        hcomp
    have hone : ((groupLaw X₀.X).one (𝟙 _)).val =
        (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X₀.X).left :=
      NeronModelInfra.overHomToSchemeHomOver_coe _
    have h1 : τ₀ ≫ t' = (1 : affineOver k A ⟶ X₀.X) := by
      apply Over.OverMorphism.ext
      change σ[fs.toRingHom] ≫ σ[r.toRingHom] ≫ (tangentPoint X₀.X (groupLaw X₀.X) v).val =
        (1 : affineOver k A ⟶ X₀.X).left
      rw [← Category.assoc, hsq, Category.assoc, (tangentPoint X₀.X (groupLaw X₀.X) v).property.2,
        hone]
      exact congrArg CommaMorphism.left (MonObj.comp_one (M := X₀.X)
        (Over.homMk (V := Over.mk (𝟙 (Spec (CommRingCat.of k)))) σ[algebraMap k A]
          (Category.comp_id _) : affineOver k A ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))))
    have h2 : σ[fs.toRingHom] ≫ (b' * t').left =
        (affineOverMap (IsScalarTower.toAlgHom k C A) ≫ affineOpenOver X₀.X hV₀).left := by
      have h3 : τ₀ ≫ (b' * t') = τ₀ ≫ b' := by
        rw [MonObj.comp_mul, h1, mul_one]
      refine (congrArg CommaMorphism.left h3).trans ?_
      change σ[fs.toRingHom] ≫ σ[TrivSqZeroExt.inlHom A A] ≫ hW₀.fromSpec ≫ m₀.left =
        σ[(IsScalarTower.toAlgHom k C A).toRingHom] ≫ hV₀.fromSpec
      rw [← Category.assoc, ← Spec.map_comp,
        show CommRingCat.ofHom (TrivSqZeroExt.inlHom A A) ≫ CommRingCat.ofHom fs.toRingHom =
          𝟙 _ from CommRingCat.hom_ext (RingHom.ext fun _ => rfl), Spec.map_id, Category.id_comp,
        hq]
    intro f
    have hPV₀ : ⊤ ≤ (σ[fs.toRingHom] ≫ (b' * t').left) ⁻¹ᵁ V₀ := top_le_comp_preimage _ _ hV
    have e1 := AbelianDeformUnpolarized.AbelianDeformTwistNormalizationChartProofs.gammaSpecIso_specMap_comp_appLE
      (CommRingCat.ofHom fs.toRingHom) (b' * t').left hV hPV₀ f
    obtain ⟨_, hval⟩ := AbelianDeformUnpolarized.AbelianDeformTwistNormalization.appLE_chartPoint
      X₀.X hV₀ (IsScalarTower.toAlgHom k C A) (σ[fs.toRingHom] ≫ (b' * t').left) h2
    exact e1.symm.trans (hval hPV₀ f)
  have hpure : ∀ d : Derivation k C M, (∀ f, d f = (a * ((Scheme.ΓSpecIso
      (CommRingCat.of (DualNumber A))).hom.hom (((b' * t').left.appLE V₀ ⊤ hV).hom f)).snd) ⊗ₜ[k] i) →
      ∀ x, translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A)
          (affineOpenOver X₀.X hV₀) d x =
        a ⊗ₜ[k] (((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
          (((tangentPoint X₀.X (groupLaw X₀.X) v).val.appLE U ⊤ hpv).hom x)).snd • i) := by
    intro d hd x
    -- the instances of `translatedAffineChartCoordinates` at `A = Γ(W₀)`, `B = Γ(U)`, `C = Γ(V₀)`
    let e := (Algebra.ofId k A).comp ε
    let _ : Algebra B A := e.toRingHom.toAlgebra
    let _ : IsScalarTower k B A := IsScalarTower.of_algHom e
    let bModule : Module B M := Module.compHom M e.toRingHom
    let _ : SMul B M := bModule.toDistribMulAction.toMulAction.toSMul
    let _ : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let _ : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
    let opModule : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
    let _ : SMul Aᵐᵒᵖ M := opModule.toDistribMulAction.toMulAction.toSMul
    let _ : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
    let _ : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
      change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
      exact smul_assoc r (MulOpposite.unop a) x⟩
    let D := translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A)
      (affineOpenOver X₀.X hV₀) d
    have hDdef : D = translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A)
        (affineOpenOver X₀.X hV₀) d := rfl
    show D x = _
    clear_value D
    let T := TrivSqZeroExt A M
    let m : M := a ⊗ₜ[k] i
    -- the dual-number point of `v`, pushed along `ε ↦ a ⊗ i`
    let ψ : TrivSqZeroExt k k →ₐ[k] T :=
      splitSquareZeroMap (Algebra.ofId k A) (LinearMap.toSpanSingleton k M m) (fun c y => by
        rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul,
          mul_smul, Algebra.ofId_apply, algebraMap_smul])
    let Ψ : affineOver k T ⟶ X₀.X :=
      affineOverMap ψ ≫ Over.homMk (U := affineOver k (TrivSqZeroExt k k)) (V := X₀.X)
        (tangentPoint X₀.X (groupLaw X₀.X) v).val (tangentPoint X₀.X (groupLaw X₀.X) v).property.1
    -- the base point and the lift of `d`
    let rb : affineOver k T ⟶ X₀.X := affineOverMap (TrivSqZeroExt.inlAlgHom k A M) ≫
      affineOverMap (IsScalarTower.toAlgHom k C A) ≫ affineOpenOver X₀.X hV₀
    let p₂ : affineOver k T ⟶ X₀.X :=
      affineOverMap (derivationToSquareZero (A := A) d) ≫ affineOpenOver X₀.X hV₀
    -- the dual-number ring of `A` maps to `A ⊕ M` by `ε ↦ a ⊗ i`
    let χ : DualNumber A →ₐ[k] T :=
      splitSquareZeroMap (AlgHom.id k A) ((LinearMap.toSpanSingleton A M m).restrictScalars k)
        (fun c y => by
          rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
            LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_smul,
            AlgHom.id_apply])
    have hχr : χ.comp r = ψ := by
      refine DualNumber.algHom_ext ?_
      rw [AlgHom.comp_apply, DualNumber.lift_apply_eps]
      exact TrivSqZeroExt.ext ((map_zero (AlgHom.id k A)).trans (map_zero (Algebra.ofId k A)).symm)
        ((one_smul A m).trans (one_smul k m).symm)
    let τ : affineOver k T ⟶ Over.mk (b ≫ X₀.X.hom) := Over.homMk σ[χ.toRingHom] (by
      change σ[χ.toRingHom] ≫ b ≫ X₀.X.hom = σ[algebraMap k T]
      rw [hbase]
      exact Over.w (affineOverMap χ))
    have hτb : τ ≫ b' = rb := by
      apply Over.OverMorphism.ext
      change σ[χ.toRingHom] ≫ σ[TrivSqZeroExt.inlHom A A] ≫ hW₀.fromSpec ≫ m₀.left =
        σ[(TrivSqZeroExt.inlAlgHom k A M).toRingHom] ≫
          σ[(IsScalarTower.toAlgHom k C A).toRingHom] ≫ hV₀.fromSpec
      have hinl : σ[χ.toRingHom] ≫ σ[TrivSqZeroExt.inlHom A A] =
          σ[(TrivSqZeroExt.inlAlgHom k A M).toRingHom] := by
        rw [← Spec.map_comp]
        refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
          TrivSqZeroExt.ext rfl ?_))
        exact map_zero ((LinearMap.toSpanSingleton A M m).restrictScalars k)
      rw [hq, ← Category.assoc, hinl]
    have hτt : τ ≫ t' = Ψ := by
      apply Over.OverMorphism.ext
      change σ[χ.toRingHom] ≫ σ[r.toRingHom] ≫ (tangentPoint X₀.X (groupLaw X₀.X) v).val =
        σ[ψ.toRingHom] ≫ (tangentPoint X₀.X (groupLaw X₀.X) v).val
      rw [← Category.assoc, ← Spec.map_comp, ← hχr]
      rfl
    -- the translated point, after `ε ↦ a ⊗ i`, is the lift of `d`
    have hτp : τ ≫ (b' * t') = p₂ := by
      apply Over.OverMorphism.ext
      have hPV : ⊤ ≤ (σ[χ.toRingHom] ≫ (b' * t').left) ⁻¹ᵁ V₀ := top_le_comp_preimage _ _ hV
      refine (specMap_appLE_gammaSpecIso_fromSpec (σ[χ.toRingHom] ≫ (b' * t').left) hV₀ hPV).symm.trans
        ?_
      refine congrArg (fun g => Spec.map g ≫ hV₀.fromSpec)
        (CommRingCat.hom_ext (RingHom.ext fun f => ?_))
      show (Scheme.ΓSpecIso (CommRingCat.of T)).hom.hom
          (((σ[χ.toRingHom] ≫ (b' * t').left).appLE V₀ ⊤ hPV).hom f) = _
      rw [AbelianDeformUnpolarized.AbelianDeformTwistNormalizationChartProofs.gammaSpecIso_specMap_comp_appLE
        (CommRingCat.ofHom χ.toRingHom) (b' * t').left hV hPV f]
      refine TrivSqZeroExt.ext (hfst f) ((TensorProduct.smul_tmul' _ a i).trans ?_)
      refine Eq.trans ?_ (hd f).symm
      exact congrArg (· ⊗ₜ[k] i) ((smul_eq_mul _ _).trans (mul_comm _ _))
    let _ := commGroupOfPoints (affineOver k T) X₀
    have hmain : rb * Ψ = p₂ := by
      rw [← hτb, ← hτt]
      exact (MonObj.comp_mul τ b' t').symm.trans hτp
    -- cancel the base point, then read the unit lift on sections over `U`
    have hcancel : affineOverMap (derivationToSquareZero (A := A) D) ≫ affineOpenOver X₀.X hU = Ψ :=
      AbelianDeformUnpolarized.AbelianDeformTwistNormalizationChartProofs.translatedAffineChartCoordinates_lift_eq_of_mul
        X₀ (affineOpenOver X₀.X hU) ε (hunit A) (affineOpenOver X₀.X hV₀) d D hDdef Ψ hmain
    have hX : Ψ.left =
        (affineOverMap (derivationToSquareZero (A := A) D) ≫ affineOpenOver X₀.X hU).left :=
      congrArg (fun a => a.left) hcancel.symm
    obtain ⟨hpvU, hval⟩ := AbelianDeformUnpolarized.AbelianDeformTwistNormalization.appLE_chartPoint
      X₀.X hU (derivationToSquareZero (A := A) D) Ψ.left hX
    have h1 := hval hpvU x
    have h2 := AbelianDeformUnpolarized.AbelianDeformTwistNormalizationChartProofs.gammaSpecIso_specMap_comp_appLE
      (CommRingCat.ofHom ψ.toRingHom) (tangentPoint X₀.X (groupLaw X₀.X) v).val hpv hpvU x
    exact (congrArg TrivSqZeroExt.snd (h1.symm.trans h2)).trans (TensorProduct.tmul_smul _ _ _).symm
  refine ⟨fun htr => ?_, hpure d⟩
  -- the pure derivation read off the translated point
  let ev : C →+* DualNumber A := ((b' * t').left.appLE V₀ ⊤ hV ≫
    (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom).hom
  have hfe : ∀ f, (ev f).fst = algebraMap C A f := hfst
  have hw : (b' * t').left ≫ X₀.X.hom = σ[algebraMap k (DualNumber A)] :=
    (Over.w (b' * t')).trans hbase
  have hevk : ∀ c : k, ev (algebraMap k C c) = algebraMap k (DualNumber A) c := by
    intro c
    have hT : (⊤ : (Spec (CommRingCat.of (DualNumber A))).Opens) ≤
        ((b' * t').left ≫ X₀.X.hom) ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have hT' : (⊤ : (Spec (CommRingCat.of (DualNumber A))).Opens) ≤
        σ[algebraMap k (DualNumber A)] ⁻¹ᵁ ⊤ := fun _ _ => trivial
    change (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom.hom
      (((b' * t').left.appLE V₀ ⊤ hV).hom ((X₀.X.hom.appLE ⊤ V₀ le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) = _
    rw [AbelianDeformUnpolarized.AbelianDeformTwistNormalizationChartProofs.appLE_appLE_apply
        (b' * t').left X₀.X.hom le_top hV hT,
      appLE_apply_congr hw hT hT',
      show σ[algebraMap k (DualNumber A)].appLE ⊤ ⊤ hT' = σ[algebraMap k (DualNumber A)].appTop from
        Scheme.Hom.appLE_eq_app _]
    exact (congrArg (fun g => g.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k (DualNumber A))))).trans
      (congrArg (algebraMap k (DualNumber A))
        (congrArg (fun g => g.hom c) (Scheme.ΓSpecIso (CommRingCat.of k)).inv_hom_id))
  let l : C →ₗ[k] M :=
    { toFun := fun f => (a * (ev f).snd) ⊗ₜ[k] i
      map_add' := fun f g => by
        simp only [map_add, TrivSqZeroExt.snd_add, mul_add, TensorProduct.add_tmul]
      map_smul' := fun c f => by
        simp only [Algebra.smul_def, map_mul, hevk, RingHom.id_apply]
        rw [← Algebra.smul_def, TrivSqZeroExt.snd_smul, mul_smul_comm, ← TensorProduct.smul_tmul'] }
  let dp : Derivation k C M := Derivation.mk' l (fun f g => by
    change (a * (ev (f * g)).snd) ⊗ₜ[k] i =
      f • ((a * (ev g).snd) ⊗ₜ[k] i) + g • ((a * (ev f).snd) ⊗ₜ[k] i)
    rw [map_mul, TrivSqZeroExt.snd_mul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      ← TensorProduct.add_tmul]
    refine congrArg (· ⊗ₜ[k] i) ?_
    rw [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      hfe f, hfe g,
      Algebra.smul_def, Algebra.smul_def]
    ring)
  have hdp := hpure dp (fun _ => rfl)
  let _ : Module B M := Module.compHom M ((Algebra.ofId k A).comp ε).toRingHom
  have hdd : d = dp := (translatedAffineChartCoordinates_bijective (M := M) X₀
    (affineOpenOver X₀.X hU) ε (hunit A) (affineOpenOver X₀.X hV₀)).1
      (Derivation.ext fun x => (htr x).trans (hdp x).symm)
  intro f
  exact DFunLike.congr_fun hdd f

#print axioms translatedAffineChartCoordinates_eq_iff_pure

/-- The dual-number point of `v` lies over the same base as the base point, and the translated
product sends all of `Spec Γ(W₀)[ε]` into `V₀`: its reduction is the reduced map. -/
private theorem exists_translate_top_le
    {k : Type u} [Field k] (X₀ : CommGrp (Over (Spec (CommRingCat.of k))))
    (m₀ : X₀.X ⟶ X₀.X) {W₀ V₀ : X₀.X.left.Opens} (hW₀ : IsAffineOpen W₀)
    (h₀ : W₀ ≤ m₀.left ⁻¹ᵁ V₀) (v : Lie X₀.X (groupLaw X₀.X)) :
    letI := sectionAlg X₀.X.hom W₀
    let A := Γ(X₀.X.left, W₀)
    let r : DualNumber k →ₐ[k] DualNumber A := DualNumber.lift
      ⟨(Algebra.ofId k (DualNumber A), DualNumber.eps),
        DualNumber.eps_mul_eps, fun _ => mul_comm _ _⟩
    let b := σ[(TrivSqZeroExt.inlHom A A)] ≫ hW₀.fromSpec ≫ m₀.left
    let t := σ[r.toRingHom] ≫ (tangentPoint X₀.X (groupLaw X₀.X) v).val
    ∃ h : t ≫ X₀.X.hom = b ≫ X₀.X.hom,
      let b' : Over.mk (b ≫ X₀.X.hom) ⟶ X₀.X := Over.homMk b rfl
      let t' : Over.mk (b ≫ X₀.X.hom) ⟶ X₀.X := Over.homMk t h
      ⊤ ≤ (b' * t').left ⁻¹ᵁ V₀ := by
  let _ := sectionAlg X₀.X.hom W₀
  intro A r b t
  have hbase : b ≫ X₀.X.hom = σ[algebraMap k (DualNumber A)] := by
    have h1 : m₀.left ≫ X₀.X.hom = X₀.X.hom := Over.w m₀
    have h2 : hW₀.fromSpec ≫ X₀.X.hom = σ[algebraMap k A] := Over.w (affineOpenOver X₀.X hW₀)
    have h3 : σ[TrivSqZeroExt.inlHom A A] ≫ σ[algebraMap k A] =
        σ[algebraMap k (DualNumber A)] :=
      Over.w (affineOverMap (TrivSqZeroExt.inlAlgHom k A A))
    simp only [b, Category.assoc, h1, h2, h3]
  have ht : t ≫ X₀.X.hom = σ[algebraMap k (DualNumber A)] := by
    change σ[r.toRingHom] ≫ (tangentPoint X₀.X (groupLaw X₀.X) v).val ≫ X₀.X.hom = _
    rw [(tangentPoint X₀.X (groupLaw X₀.X) v).property.1]
    exact Over.w (affineOverMap r)
  refine ⟨ht.trans hbase.symm, ?_⟩
  intro b' t'
  let fs : DualNumber A →ₐ[k] A := TrivSqZeroExt.fstHom k A A
  let τ₀ : affineOver k A ⟶ Over.mk (b ≫ X₀.X.hom) := Over.homMk σ[fs.toRingHom] (by
    change σ[fs.toRingHom] ≫ b ≫ X₀.X.hom = σ[algebraMap k A]
    rw [hbase]
    exact Over.w (affineOverMap fs))
  have hcomp : fs.comp r = (Algebra.ofId k A).comp (TrivSqZeroExt.fstHom k k k) := by
    refine DualNumber.algHom_ext ?_
    rw [AlgHom.comp_apply, DualNumber.lift_apply_eps]
    exact (map_zero (Algebra.ofId k A)).symm
  have hsq : σ[fs.toRingHom] ≫ σ[r.toRingHom] =
      σ[algebraMap k A] ≫ SquareZero.basePoint k k := by
    rw [SquareZero.basePoint, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun g : TrivSqZeroExt k k →ₐ[k] A => Spec.map (CommRingCat.ofHom g.toRingHom))
      hcomp
  have hone : ((groupLaw X₀.X).one (𝟙 _)).val =
      (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X₀.X).left :=
    NeronModelInfra.overHomToSchemeHomOver_coe _
  have h1 : τ₀ ≫ t' = (1 : affineOver k A ⟶ X₀.X) := by
    apply Over.OverMorphism.ext
    change σ[fs.toRingHom] ≫ σ[r.toRingHom] ≫ (tangentPoint X₀.X (groupLaw X₀.X) v).val =
      (1 : affineOver k A ⟶ X₀.X).left
    rw [← Category.assoc, hsq, Category.assoc, (tangentPoint X₀.X (groupLaw X₀.X) v).property.2,
      hone]
    exact congrArg CommaMorphism.left (MonObj.comp_one (M := X₀.X)
      (Over.homMk (V := Over.mk (𝟙 (Spec (CommRingCat.of k)))) σ[algebraMap k A]
        (Category.comp_id _) : affineOver k A ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))))
  have h2 : σ[fs.toRingHom] ≫ (b' * t').left = hW₀.fromSpec ≫ m₀.left := by
    have h3 : τ₀ ≫ (b' * t') = τ₀ ≫ b' := by
      rw [MonObj.comp_mul, h1, mul_one]
    refine (congrArg CommaMorphism.left h3).trans ?_
    change σ[fs.toRingHom] ≫ σ[TrivSqZeroExt.inlHom A A] ≫ hW₀.fromSpec ≫ m₀.left = _
    rw [← Category.assoc, ← Spec.map_comp,
      show CommRingCat.ofHom (TrivSqZeroExt.inlHom A A) ≫ CommRingCat.ofHom fs.toRingHom =
        𝟙 _ from CommRingCat.hom_ext (RingHom.ext fun _ => rfl), Spec.map_id, Category.id_comp]
  intro x _
  obtain ⟨y, rfl⟩ := (specSquareZero_restriction_surjective A A).surj x
  have hy : hW₀.fromSpec y ∈ W₀ := by
    rw [← SetLike.mem_coe, ← hW₀.range_fromSpec]
    exact ⟨y, rfl⟩
  have hm : (hW₀.fromSpec ≫ m₀.left) y ∈ V₀ := h₀ hy
  rw [← h2] at hm
  exact hm

/-- Along-endomorphism coordinates and pure invariant derivations: on an affine pair `P`, the
restriction to `φ⁻¹ P.source` of the coordinate of a derivation `D` along `j` is
`a ⊗ eL (v ⊗ i)` exactly when `D` is pure invariant on `P` with data `a`, `v`, `i`.
Used by `AbelianDeformGeneratorUnit7SplitProofs` and `AbelianDeformGeneratorUnit7Proofs`. -/
theorem alongCoordinates_restrict_eq_iff_pure
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X] :
    letI : GrpObj (BC[ρ].obj X) := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj (BC[ρ].obj X) := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let X₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := BC[ρ].obj X }
    let φ : X₀.X.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    let p := X.hom ≫ σ[(π : R' →+* R)]
    let I := RingHom.ker (π : R' →+* R)
    let ρ' : R' →ₐ[k] k := ρ.comp π
    ∀ {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
      (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
      (hunit : letI := sectionAlg X₀.X.hom U
        ∀ (A : Type u) [CommRing A] [Algebra k A],
          letI := commGroupOfPoints (affineOver k A) X₀
          affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
      (coordinates : letI := sectionAlg X₀.X.hom U
        AbelianDeformUnpolarized.AugmentationDerivationCoordinates (I := I) ε)
      (eL : letI := sectionAlg X₀.X.hom U
        (Lie X₀.X (groupLaw X₀.X) ⊗[k] I) ≃ₗ[k] coordinates.coefficients)
      (heL : letI := sectionAlg X₀.X.hom U
        ∀ (v : Lie X₀.X (groupLaw X₀.X)) (i : I) (x : Γ(X₀.X.left, U)),
          ∃ hx : ⊤ ≤ (tangentPoint X₀.X (groupLaw X₀.X) v).1 ⁻¹ᵁ U,
            coordinates.evaluate x (eL (v ⊗ₜ i)) =
              ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
                (((tangentPoint X₀.X (groupLaw X₀.X) v).1.appLE U ⊤ hx).hom x)).snd • i)
      (j : X ⟶ X)
      (e' : letI := sectionAlg X₀.X.hom U
        AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.AlongCoordinateFamily
          (ρ' : R' →+* k) coordinates.coefficients X₀.X p I φ j.left)
      (he' : AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.IsAlongTensorCoordinates
        ρ' I X₀ p φ j.left (BC[ρ].map j) hU ε hunit coordinates e')
      (W : X.left.Opens × X.left.Opens) (hW : W.1 ≤ j.left ⁻¹ᵁ W.2)
      (hW₀ : IsAffineOpen (φ ⁻¹ᵁ W.1)) (P : AbelianDeformMorphism.AffinePair j.left W)
      (D : AbelianDeformMorphism.derivationsAlongOn (p := p) (q := p) j.left I W)
      (a : Γ(X₀.X.left, φ ⁻¹ᵁ P.source)) (v : Lie X₀.X (groupLaw X₀.X)) (i : I),
      letI := sectionAlg X₀.X.hom U
      letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
      ((AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.coefficientFunctor
          (ρ' : R' →+* k) coordinates.coefficients).map
          ((AbelianDeformCohomology.structureSections X₀.X).map
            (homOfLE (φ.preimage_mono P.le_source)).op)).hom ((e' W hW hW₀).hom.hom D) =
        (show (Γ(X₀.X.left, φ ⁻¹ᵁ P.source) ⊗[k] coordinates.coefficients : Type u) from
          a ⊗ₜ[k] eL (v ⊗ₜ i)) ↔
      AbelianDeformGenerator.IsPureInvariantDerivation π ρ X j P a v i (D.val P) := by
  letI : GrpObj (BC[ρ].obj X) := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj (BC[ρ].obj X) := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro X₀ φ p I ρ' U hU ε hunit coordinates eL heL j e' he' W hW hW₀ P D a v i
  let _ := sectionAlg X₀.X.hom U
  let _ := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.source)
  have : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
    (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
  have hAs : IsAffineOpen (φ ⁻¹ᵁ P.source) := P.affine_source.preimage φ
  have hAt : IsAffineOpen (φ ⁻¹ᵁ P.target) := P.affine_target.preimage φ
  have hm₀ : (BC[ρ].map j).left ≫ φ = φ ≫ j.left := pullback.lift_fst _ _ _
  have h₀ : φ ⁻¹ᵁ P.source ≤ (BC[ρ].map j).left ⁻¹ᵁ (φ ⁻¹ᵁ P.target) := by
    rw [← Scheme.Hom.comp_preimage, hm₀, Scheme.Hom.comp_preimage]
    exact φ.preimage_mono P.le_preimage
  have hm : j.left ≫ p = p := by
    change j.left ≫ X.hom ≫ σ[(π : R' →+* R)] = X.hom ≫ σ[(π : R' →+* R)]
    rw [← Category.assoc, Over.w j]
  haveI : IsClosedImmersion σ[(π : R' →+* R)] := IsClosedImmersion.spec_of_surjective _ hπ
  have hcomp : σ[(ρ' : R' →+* k)] = σ[(ρ : R →+* k)] ≫ σ[(π : R' →+* R)] :=
    Spec.map_comp (CommRingCat.ofHom (π : R' →+* R)) (CommRingCat.ofHom (ρ : R →+* k))
  have hφ : IsPullback φ X₀.X.hom p σ[(ρ' : R' →+* k)] := by
    rw [hcomp]
    exact HodgeLean.Foundations.BundleThom.i1_isPullback_postcompose_mono
      (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]) _
  obtain ⟨c, hc, hdesc⟩ :=
    AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.exists_closedFibre_derivations_on_sections
      j.left (BC[ρ].map j).left φ φ hm (BC[ρ].map j).w hm₀ P.affine_source P.affine_target
      P.le_preimage h₀ ρ' I hsmall hφ hφ
  obtain ⟨d₀, hd₀⟩ := hdesc (D.val P)
  let _ := sectionAlg p P.source
  let _ := sectionAlg p P.target
  let _ := sectionAlg X₀.X.hom (φ ⁻¹ᵁ P.target)
  let _ : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
    (pullSections (BC[ρ].map j).left (BC[ρ].map j).w h₀).toRingHom.toAlgebra
  let _ : IsScalarTower k Γ(X₀.X.left, φ ⁻¹ᵁ P.target) Γ(X₀.X.left, φ ⁻¹ᵁ P.source) :=
    IsScalarTower.of_algHom (pullSections (BC[ρ].map j).left (BC[ρ].map j).w h₀)
  have hchart := he'.chart W hW hW₀ P hAt h₀ c.toAddMonoidHom hc D d₀ hd₀
  obtain ⟨hpv, -⟩ := heL v i 0
  have hiff := translatedAffineChartCoordinates_eq_iff_pure (I := I) X₀ hU ε hunit
    (BC[ρ].map j) hAs hAt h₀ a v i hpv
  have hpt : ∀ x, coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source) (a ⊗ₜ[k] eL (v ⊗ₜ i)) x =
      a ⊗ₜ[k] (((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
        (((tangentPoint X₀.X (groupLaw X₀.X) v).val.appLE U ⊤ hpv).hom x)).snd • i) := by
    intro x
    rw [coordinates.equiv_tmul]
    obtain ⟨hx, hx'⟩ := heL v i x
    exact congrArg (a ⊗ₜ[k] ·) hx'
  constructor
  · intro hy
    obtain ⟨h, hV⟩ := exists_translate_top_le X₀ (BC[ρ].map j) hAs h₀ v
    have htr : ∀ x, translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε
        (hunit Γ(X₀.X.left, φ ⁻¹ᵁ P.source)) (affineOpenOver X₀.X hAt) d₀ x =
        a ⊗ₜ[k] (((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom
          (((tangentPoint X₀.X (groupLaw X₀.X) v).val.appLE U ⊤ hpv).hom x)).snd • i) := by
      intro x
      refine (DFunLike.congr_fun hchart x).symm.trans ?_
      refine Eq.trans ?_ (hpt x)
      exact congrArg (fun y => coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source) y x) hy
    have hd := (hiff h hV d₀).1 htr
    exact ⟨h, c, hc, hV, fun s => (hd₀ s).symm.trans (hd _)⟩
  · rintro ⟨h, c', hc', hV, hs⟩
    have hcc : ∀ y, c' y = c y := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => exact (AddEquiv.map_zero c').trans (AddEquiv.map_zero c).symm
      | tmul s i' => exact (hc' s i').trans (hc s i').symm
      | add y z hy hz =>
        exact (AddEquiv.map_add c' y z).trans
          ((congrArg₂ (· + ·) hy hz).trans (AddEquiv.map_add c y z).symm)
    have hsurj := AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.closedFibre_appLE_surjective
      p X₀.X.hom φ ρ' hφ P.target P.affine_target
    have hd₁ : ∀ s : Γ(X.left, P.target),
        d₀ ((φ.appLE P.target (φ ⁻¹ᵁ P.target) le_rfl).hom s) = c' ((D.val P).val s) :=
      fun s => (hd₀ s).trans (hcc _).symm
    have hiff' := (hiff h hV d₀).2
    have hs' := fun s => (hd₁ s).trans (hs s)
    have htr := hiff' (hsurj.forall.2 hs')
    let _ : Module Γ(X₀.X.left, U) (Γ(X₀.X.left, φ ⁻¹ᵁ P.source) ⊗[k] I) :=
      Module.compHom _ ((Algebra.ofId k Γ(X₀.X.left, φ ⁻¹ᵁ P.source)).comp ε).toRingHom
    refine (coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ P.source)).injective (Derivation.ext fun x => ?_)
    exact ((DFunLike.congr_fun hchart x).trans (htr x)).trans (hpt x).symm

#print axioms alongCoordinates_restrict_eq_iff_pure

end HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7PureProofs
