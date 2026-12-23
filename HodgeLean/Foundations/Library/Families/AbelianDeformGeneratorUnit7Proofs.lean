module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Defs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorRefinement
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Tangent
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Body4Identity
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Body4Steps
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Split
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7TransportProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7TransportSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7PureProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesIsoChecks
import HodgeLean.Foundations.Library.Families.AbelianDeformDoublingComparison
import HodgeLean.Foundations.Library.BundleThom.SubcomplexChainIntersectionPullbackHelpers
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7CompositeSteps

/-! Degree-one operator and defect comparisons. -/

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

section Transport

open CategoryTheory.Limits Opposite
open AbelianDeformCohomology (CechPullback cechPullbackOfCharts structureSections)
open AbelianDeformPolarisation (tangentPoint)
open AbelianDeformGeneratorUnit7Tangent (groupLaw tangentDifferential tangentPoint_tangentDifferential)
open AbelianDeformUnpolarized
open AbelianDeformAffineCoordinatesProofs (affineOpenOver affineOver affineOverMap commGroupOfPoints
  exists_affineOpenOver_unit specMap_surjective_of_squareZero_kernel)
open AbelianDeformClosedFibreProofs (preimageOrderedAffineCover preimageMorphismCover
  exists_closedFibre_derivations_on_sections)
open AbelianDeformTangentCoordinates (coefficientFunctor AlongCoordinateFamily IsAlongTensorCoordinates
  preimage_inter_opens_fst inter_opens_le_preimage derivationCechIso morphismCechIso
  exists_closedFibre_derivationsOn_tensorCoordinates exists_closedFibre_derivationsAlongOn_tensorCoordinates)
open AbelianDeformTangentCoordinatesIsoChecks (morphismCechIso_hom_f_comp_π)
open AbelianDeformGeneratorUnit7TransportProofs (coverTransport coverTransport_eq_onH
  coverTransport_self coverTransport_trans onH_eq_coverTransport_pullbackOperator)
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)
open HomologicalComplex (homologyFunctor cyclesMap)

attribute [local instance 1100] Preorder.smallCategory

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

/-- A cycle tensored with one coefficient remains a cycle after restricting scalars. -/
private theorem exists_coefficient_cycle
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (T : ModuleCat.{u} k)
    (C : CochainComplex (ModuleCat.{u} k) ℕ) (w : C.cycles 1) (t : T) :
    let N := ((coefficientFunctor ρ T).mapHomologicalComplex (ComplexShape.up ℕ)).obj C
    ∃ z : N.cycles 1, (N.iCycles 1).hom z =
      (show (N.X 1 : Type u) from (C.iCycles 1).hom w ⊗ₜ[k] t) := by
  intro N
  let F := coefficientFunctor ρ T
  have : PreservesFiniteColimits (MonoidalCategory.tensorRight T) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight T)
  have : PreservesFiniteColimits F := comp_preservesFiniteColimits
    (MonoidalCategory.tensorRight T) (ModuleCat.restrictScalars ρ)
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  let a := (C.sc 1).mapCyclesIso F
  let x : F.obj (C.cycles 1) := w ⊗ₜ[k] t
  have h : a.inv ≫ N.iCycles 1 = F.map (C.iCycles 1) := by
    change a.inv ≫ ((C.sc 1).map F).iCycles = F.map (C.sc 1).iCycles
    rw [← (C.sc 1).mapCyclesIso_hom_iCycles F]
    exact a.inv_hom_id_assoc _
  exact ⟨a.inv.hom x, ConcreteCategory.congr_hom h x⟩

set_option maxHeartbeats 400000 in
/-- Local normalization of a cochain whose along-coordinate is a pure tensor. -/
private theorem transport_pure_cochain
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X] [X.left.IsSeparated]
    {K : X.left.OrderedAffineCover} (j : X ⟶ X) (F : MorphismCover j.left K K) :
    let X₀ := BC[ρ].obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
    let p := X.hom ≫ σ[(π : R' →+* R)]
    let I := RingHom.ker (π : R' →+* R)
    let ρ' := ρ.comp π
    let j₀ := BC[ρ].map j
    letI : HasProducts.{u} (ModuleCat.{u} k) :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := k)
    letI : HasProducts.{u} (ModuleCat.{u} R') :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := R')
    ∀ [X₀.left.IsSeparated]
      (hφ : IsPullback φ X₀.hom p σ[(ρ' : R' →+* k)])
      (hsmall : I * RingHom.ker (ρ' : R' →+* k) = ⊥)
      (hj₀ : j₀.left ≫ φ = φ ≫ j.left)
      (hAffine : ∀ W : X.left.Opens, IsAffineOpen W → IsAffineOpen (φ ⁻¹ᵁ W))
      {U : X₀.left.Opens} (hU : IsAffineOpen U),
    letI := sectionAlg X₀.hom U
    ∀ (ε : Γ(X₀.left, U) →ₐ[k] k)
      (hunit : ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) G₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀ hU = 1)
      (coordinates : AugmentationDerivationCoordinates (I := I) ε)
      (e : AlongCoordinateFamily (ρ' : R' →+* k) coordinates.coefficients X₀ p I φ j.left)
      (he : IsAlongTensorCoordinates ρ' I G₀ p φ j.left j₀ hU ε hunit coordinates e),
    let J := preimageOrderedAffineCover φ hAffine F.cover
    let C := structureCech X₀ J
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    let E := coefficientFunctor (ρ' : R' →+* k) coordinates.coefficients
    let Q := morphismCechIso (ρ' : R' →+* k) coordinates.coefficients X₀ p I φ hAffine
      j.left F e he.natural
    ∀ (w : C.X 1) (z : M.X 1) (v : Lie X₀ (groupLaw X₀)) (i : I)
      (t : coordinates.coefficients)
      (ht : ∀ x : Γ(X₀.left, U), ∃ hx : ⊤ ≤ (tangentPoint X₀ (groupLaw X₀) v).val ⁻¹ᵁ U,
        coordinates.evaluate x t =
          ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
            (((tangentPoint X₀ (groupLaw X₀) v).val.appLE U ⊤ hx).hom x)).snd • i)
      (hz : (Q.hom.f 1).hom z = (show (E.obj (C.X 1) : Type u) from w ⊗ₜ[k] t))
      (s : Fin 2 → F.cover.ι) (P : AffinePair j.left (inter F.opens s)),
      ∃ hS : φ ⁻¹ᵁ P.source ≤ inter J.U s,
        IsPureInvariantDerivation π ρ X j P
          (sectionRes X₀.hom hS ((cechπ J.U (structureSections X₀) 1 s).hom w)) v i
          (((cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) j.left I) 1 s).hom z).val P) := by
  intro X₀ φ
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro G₀ p I ρ' j₀
  letI : HasProducts.{u} (ModuleCat.{u} k) :=
    fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := k)
  letI : HasProducts.{u} (ModuleCat.{u} R') :=
    fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := R')
  intro hSep hφ hsmall hj₀ hAffine U hU
  letI := sectionAlg X₀.hom U
  intro ε hunit coordinates e he J C M E Q w z v i t ht hz s P
  have hj : j.left ≫ p = p := by
    dsimp only [p]
    rw [← Category.assoc, Over.w]
  let W := φ ⁻¹ᵁ P.source
  let V := φ ⁻¹ᵁ P.target
  let A := Γ(X₀.left, W)
  letI := sectionAlg X₀.hom W
  letI := sectionAlg X₀.hom V
  letI := sectionAlg p P.source
  letI := sectionAlg p P.target
  let hW := hAffine _ P.affine_source
  let hV := hAffine _ P.affine_target
  have h₀ : W ≤ j₀.left ⁻¹ᵁ V := by
    change φ ⁻¹ᵁ P.source ≤ j₀.left ⁻¹ᵁ (φ ⁻¹ᵁ P.target)
    rw [← Scheme.Hom.comp_preimage, hj₀, Scheme.Hom.comp_preimage]
    exact φ.preimage_mono P.le_preimage
  let q := pullSections j₀.left j₀.w h₀
  letI : Algebra Γ(X₀.left, V) A := q.toRingHom.toAlgebra
  letI : IsScalarTower k Γ(X₀.left, V) A := IsScalarTower.of_algHom q
  have descent := exists_closedFibre_derivations_on_sections
    (p := p) (q := p) (p₀ := X₀.hom) (q₀ := X₀.hom) j.left j₀.left φ φ
    hj j₀.w hj₀ P.affine_source P.affine_target P.le_preimage h₀ ρ' I hsmall hφ hφ
  let D := (cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) j.left I) 1 s).hom z
  let c := descent.choose
  have hc := descent.choose_spec.1
  have hder := descent.choose_spec.2 (D.val P)
  let d := hder.choose
  have hd := hder.choose_spec
  have hTuple : IsAffineOpen (φ ⁻¹ᵁ (inter F.opens s).1) := hAffine _ (by
    rw [inter_eq_iInf, Prod.fst_iInf]
    exact IsAffineOpen.iInf fun l => F.cover.isAffineOpen (s l))
  have hS : W ≤ inter J.U s :=
    (φ.preimage_mono P.le_source).trans (preimage_inter_opens_fst φ F s).le
  refine ⟨hS, ?_⟩
  let a : A := sectionRes X₀.hom hS ((cechπ J.U (structureSections X₀) 1 s).hom w)
  let S := structureSections X₀
  let f₁ := (eqToHom (preimage_inter_opens_fst φ F s).symm).op
  let f₂ := (homOfLE hS).op
  let f₃ := (homOfLE (φ.preimage_mono P.le_source)).op
  let R₁ := S.map f₁
  let R₂ := S.map f₂
  let R₃ := S.map f₃
  have hRes : E.map R₁ ≫ E.map R₂ = E.map R₃ := by
    have hf : f₁ ≫ f₂ = f₃ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact (E.map_comp R₁ R₂).symm.trans
      ((congrArg (fun f => E.map f) (S.map_comp f₁ f₂).symm).trans
        (congrArg (fun f => E.map (S.map f)) hf))
  have hπ := ConcreteCategory.congr_hom
    (morphismCechIso_hom_f_comp_π (ρ' : R' →+* k) coordinates.coefficients X₀ p I φ hAffine
      j.left F e he.natural 1 s hTuple) z
  have hT : (E.map R₃).hom ((e _ (inter_opens_le_preimage F s) hTuple).hom.hom D) =
      (show (E.obj (ModuleCat.of k A) : Type u) from a ⊗ₜ[k] t) := by
    let y := (e _ (inter_opens_le_preimage F s) hTuple).hom.hom D
    change (E.map (cechπ J.U S 1 s)).hom ((Q.hom.f 1).hom z) = (E.map R₁).hom y at hπ
    rw [hz] at hπ
    have h := ConcreteCategory.congr_hom hRes y
    change (E.map R₂).hom ((E.map R₁).hom y) = (E.map R₃).hom y at h
    rw [← h, ← hπ]
    change TensorProduct.map R₂.hom LinearMap.id
      (TensorProduct.map (cechπ J.U S 1 s).hom LinearMap.id (w ⊗ₜ[k] t)) = _
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
    rfl
  have hchart := he.chart _ (inter_opens_le_preimage F s) hTuple P hV h₀ c.toAddMonoidHom hc D d hd
  change coordinates.equiv A ((E.map R₃).hom
    ((e _ (inter_opens_le_preimage F s) hTuple).hom.hom D)) = _ at hchart
  rw [hT] at hchart
  let r : DualNumber k →ₐ[k] DualNumber A := DualNumber.lift
    ⟨(Algebra.ofId k (DualNumber A), DualNumber.eps),
      DualNumber.eps_mul_eps, fun _ => mul_comm _ _⟩
  let point := tangentPoint X₀ (groupLaw X₀) v
  let b := σ[(TrivSqZeroExt.inlHom A A)] ≫ hW.fromSpec ≫ j₀.left
  let τ := σ[r.toRingHom] ≫ point.val
  have hBase : b ≫ X₀.hom = σ[algebraMap k (DualNumber A)] :=
    Over.w (affineOverMap (TrivSqZeroExt.inlAlgHom k A A) ≫ affineOpenOver X₀ hW ≫ j₀)
  have hτ : τ ≫ X₀.hom = σ[algebraMap k (DualNumber A)] :=
    Over.w (affineOverMap r ≫ Over.homMk (U := affineOver k (DualNumber k)) (V := X₀)
      point.val point.property.1)
  let b' : Over.mk (b ≫ X₀.hom) ⟶ X₀ := Over.homMk b rfl
  let τ' : Over.mk (b ≫ X₀.hom) ⟶ X₀ := Over.homMk τ (hτ.trans hBase.symm)
  let fs := TrivSqZeroExt.fstHom k A A
  let inc : affineOver k A ⟶ Over.mk (b ≫ X₀.hom) :=
    Over.homMk σ[fs.toRingHom] (by
      change σ[fs.toRingHom] ≫ (b ≫ X₀.hom) = σ[algebraMap k A]
      rw [hBase]
      exact Over.w (affineOverMap fs))
  have hfsr : fs.comp r = (Algebra.ofId k A).comp (TrivSqZeroExt.fstHom k k k) := by
    apply DualNumber.algHom_ext
    rw [AlgHom.comp_apply, DualNumber.lift_apply_eps]
    exact (map_zero (Algebra.ofId k A)).symm
  have hIncτ : inc ≫ τ' = 1 := by
    apply Over.OverMorphism.ext
    change σ[fs.toRingHom] ≫ σ[r.toRingHom] ≫ point.val = _
    have hSquare : σ[fs.toRingHom] ≫ σ[r.toRingHom] =
        σ[algebraMap k A] ≫ SquareZero.basePoint k k := by
      rw [SquareZero.basePoint, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun g : DualNumber k →ₐ[k] A => σ[g.toRingHom]) hfsr
    have hone : ((groupLaw X₀).one (𝟙 _)).val =
        (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X₀).left :=
      NeronModelInfra.overHomToSchemeHomOver_coe _
    rw [← Category.assoc, hSquare, Category.assoc, point.property.2, hone]
    exact congrArg CommaMorphism.left (MonObj.comp_one (M := X₀)
      (Over.homMk (V := Over.mk (𝟙 (Spec (CommRingCat.of k)))) σ[algebraMap k A]
        (Category.comp_id _) : affineOver k A ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))))
  have hInc : inc.left ≫ (b' * τ').left = hW.fromSpec ≫ j₀.left := by
    have h := (MonObj.comp_mul inc b' τ').trans (by rw [hIncτ, mul_one])
    refine (congrArg CommaMorphism.left h).trans ?_
    change σ[fs.toRingHom] ≫ σ[(TrivSqZeroExt.inlHom A A)] ≫ hW.fromSpec ≫ j₀.left = _
    rw [← Category.assoc, ← Spec.map_comp,
      show CommRingCat.ofHom (TrivSqZeroExt.inlHom A A) ≫ CommRingCat.ofHom fs.toRingHom =
        𝟙 _ from CommRingCat.hom_ext (RingHom.ext fun _ => rfl), Spec.map_id, Category.id_comp]
  have hIncSurj : Surjective inc.left :=
    specMap_surjective_of_squareZero_kernel fs.toRingHom TrivSqZeroExt.fst_surjective
      ((pow_two (TrivSqZeroExt.kerIdeal A A)) ▸ TrivSqZeroExt.kerIdeal_sq A A)
  have hInto : ⊤ ≤ (b' * τ').left ⁻¹ᵁ V := by
    intro x _
    obtain ⟨y, rfl⟩ := hIncSurj.surj x
    change y ∈ (inc.left ≫ (b' * τ').left) ⁻¹ᵁ V
    rw [hInc, Scheme.Hom.comp_preimage]
    apply h₀
    change y ∈ hW.fromSpec ⁻¹ᵁ W
    rw [hW.fromSpec_preimage_self]
    trivial
  refine ⟨hτ.trans hBase.symm, c, hc, hInto, fun x => ?_⟩
  have hp := (ht (0 : Γ(X₀.left, U))).choose
  have hEval := (AbelianDeformGeneratorUnit7PureProofs.translatedAffineChartCoordinates_eq_iff_pure
    (I := I) G₀ hU ε hunit j₀ hW hV h₀ a v i hp (hτ.trans hBase.symm) hInto d).1 (by
      intro f
      have heval := (ht f).choose_spec
      rw [← hchart, coordinates.equiv_tmul, heval])
  exact (hd x).symm.trans (hEval ((φ.appLE P.target V le_rfl).hom x))

set_option maxHeartbeats 400000 in
theorem invariant_degreeOne_cech_transport_aux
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
          TensorProduct.map (TensorProduct.map LinearMap.id (ops.lie j)) LinearMap.id (eC x) := by
  intro X₀ G E C
  letI : HasProducts.{u} (ModuleCat.{u} k) :=
    fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := k)
  letI : HasProducts.{u} (ModuleCat.{u} R') :=
    fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := R')
  letI : GrpObj X₀ := Functor.grpObjObj (F := BC[ρ]) (G := X)
  letI : IsCommMonObj X₀ := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  let G₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := X₀ }
  let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
  let p := X.hom ≫ σ[(π : R' →+* R)]
  let I := RingHom.ker (π : R' →+* R)
  let ρ' := ρ.comp π
  letI : IsClosedImmersion σ[(π : R' →+* R)] := IsClosedImmersion.spec_of_surjective _ hπ
  have hφ : IsPullback φ X₀.hom p σ[(ρ' : R' →+* k)] := by
    rw [show σ[(ρ' : R' →+* k)] = σ[(ρ : R →+* k)] ≫ σ[(π : R' →+* R)] from
      Spec.map_comp (CommRingCat.ofHom (π : R' →+* R)) (CommRingCat.ofHom (ρ : R →+* k))]
    exact HodgeLean.Foundations.BundleThom.i1_isPullback_postcompose_mono
      (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]) _
  letI : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
    (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
  letI : IsSeparated X₀.hom :=
    inferInstanceAs (IsSeparated (pullback.snd X.hom σ[(ρ : R →+* k)]))
  letI : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  letI : X₀.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X₀.hom]
    infer_instance⟩
  letI : LocallyOfFiniteType X₀.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom σ[(ρ : R →+* k)]))
  have hAffine (W : X.left.Opens) (hW : IsAffineOpen W) : IsAffineOpen (φ ⁻¹ᵁ W) := hW.preimage φ
  have hBaseMap (j : X ⟶ X) : j.left ≫ p = p := by
    dsimp only [p]
    rw [← Category.assoc, Over.w]
  have hFibreMap (j : X ⟶ X) : (BC[ρ].map j).left ≫ φ = φ ≫ j.left := by
    let f := σ[(ρ : R →+* k)]
    have h : (φ ≫ j.left) ≫ X.hom = pullback.snd X.hom f ≫ f :=
      (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) j.w).trans pullback.condition)
    exact pullback.lift_fst (φ ≫ j.left) (pullback.snd X.hom f) h
  have chart := exists_affineOpenOver_unit G₀
  let U := chart.choose
  have hU : IsAffineOpen U := chart.choose_spec.choose
  let ε := chart.choose_spec.choose_spec.choose
  have hunit := chart.choose_spec.choose_spec.choose_spec
  letI := sectionAlg X₀.hom U
  letI : Algebra.FiniteType k Γ(X₀.left, U) :=
    (X₀.hom.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  let coordinates := (exists_augmentation_derivation_tensorCoordinates (I := I) ε).some
  have hL := exists_lie_coefficients_equiv I G₀ hU ε hunit coordinates
  let eL := hL.choose
  have heL := hL.choose_spec
  have hDer := exists_closedFibre_derivationsOn_tensorCoordinates
    ρ' I hsmall G₀ p φ hφ hU ε hunit coordinates
  let e := hDer.choose
  have he := hDer.choose_spec
  have along (j : X ⟶ X) :=
    exists_closedFibre_derivationsAlongOn_tensorCoordinates ρ' I hsmall G₀ p φ hφ j.left
      (hBaseMap j) (BC[ρ].map j) (hFibreMap j) hU ε hunit coordinates
  let eAlong (j : X ⟶ X) := (along j).choose
  have heAlong (j : X ⟶ X) := (along j).choose_spec
  have hH := exists_homology_coefficientFunctor_equiv (ρ' : R' →+* k) coordinates.coefficients 1
  let eH := hH.choose
  have heCycle := hH.choose_spec.1
  have heMap := hH.choose_spec.2.1
  have heCoeff := hH.choose_spec.2.2
  let Kf := preimageOrderedAffineCover φ hAffine K
  let H (J : X₀.left.OrderedAffineCover) : CochainComplex (ModuleCat.{u} k) ℕ :=
    structureCech X₀ J
  let Z := (coefficientFunctor (ρ' : R' →+* k) coordinates.coefficients).mapHomologicalComplex
    (ComplexShape.up ℕ)
  let hIso {A B : CochainComplex (ModuleCat.{u} R') ℕ} (q : A ≅ B) :
      A.homology 1 ≃+ B.homology 1 :=
    ((homologyFunctor (ModuleCat R') (ComplexShape.up ℕ) 1).mapIso q).toLinearEquiv.toAddEquiv
  let qC : C ≅ Z.obj (H Kf) := derivationCechIso (ρ' : R' →+* k) coordinates.coefficients
    X₀ p I φ hAffine K e he.natural
  let qD (j : X ⟶ X) (F : MorphismCover j.left K K) :
      CM[X.hom; (π : R' →+* R); j.left; F] ≅ Z.obj (H (preimageOrderedAffineCover φ hAffine F.cover)) :=
    morphismCechIso (ρ' : R' →+* k) coordinates.coefficients X₀ p I φ hAffine
      j.left F (eAlong j) (heAlong j).natural
  let jCoords (j : X ⟶ X) (F : MorphismCover j.left K K) (J : X₀.left.OrderedAffineCover) :
      (CM[X.hom; (π : R' →+* R); j.left; F]).homology 1 ≃+
        (((H J).homology 1 ⊗[k] Lie X₀ G) ⊗[k] I) :=
    ((hIso (qD j F)).trans (eH (H (preimageOrderedAffineCover φ hAffine F.cover)))).trans
      (transportCoordinates (coverTransport (X := X₀)
        (preimageOrderedAffineCover φ hAffine F.cover) J) eL).toAddEquiv
  let eC : C.homology 1 ≃+ E := ((hIso qC).trans (eH (H Kf))).trans
    (transportCoordinates (coverTransport (X := X₀) Kf K₀) eL).toAddEquiv
  refine ⟨eC, { equiv := jCoords, refine_coherent := ?_, pure_cycle := ?_ }, ?_⟩
  · intro _ j F J J' Q x
    let Jf := preimageOrderedAffineCover φ hAffine F.cover
    let y := eH (H Jf) (hIso (qD j F) x)
    change transportCoordinates (coverTransport Jf J') eL y =
      TensorProduct.map (TensorProduct.map (Q.onH 1) LinearMap.id) LinearMap.id
        (transportCoordinates (coverTransport Jf J) eL y)
    have h := transportCoordinates_natural (coverTransport Jf J) (coverTransport Jf J') eL
      LinearMap.id (Q.onH 1) LinearMap.id LinearMap.id (fun w => by
        change coverTransport Jf J' w = Q.onH 1 (coverTransport Jf J w)
        rw [← coverTransport_eq_onH Q, coverTransport_trans])
      (fun w => by simp only [LinearMap.rTensor_id, LinearMap.id_apply]) y
    simpa only [TensorProduct.map_id, LinearMap.id_apply] using h
  · intro _ _ _ _ _ j F _ _ _ w v i
    let Jf := preimageOrderedAffineCover φ hAffine F.cover
    let N := Z.obj (H Jf)
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    let Q := qD j F
    let t := eL (v ⊗ₜ[k] i)
    have hN := exists_coefficient_cycle (ρ' : R' →+* k) coordinates.coefficients (H Jf) w t
    let zN := hN.choose
    have hzN := hN.choose_spec
    let z : M.cycles 1 := (cyclesMap Q.inv 1).hom zN
    have hz : (cyclesMap Q.hom 1).hom z = zN := by
      change (cyclesMap Q.hom 1).hom ((cyclesMap Q.inv 1).hom zN) = zN
      have h := ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_comp (i := 1) Q.inv Q.hom) zN
      rw [Iso.inv_hom_id, HomologicalComplex.cyclesMap_id] at h
      exact h.symm
    have hzH : hIso Q ((M.homologyπ 1).hom z) = (N.homologyπ 1).hom zN :=
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality Q.hom 1) z).trans
        (congrArg (N.homologyπ 1).hom hz)
    refine ⟨z, ?_, ?_⟩
    · change transportCoordinates (coverTransport Jf Jf) eL
        (eH (H Jf) (hIso Q ((M.homologyπ 1).hom z))) =
          (((H Jf).homologyπ 1).hom w ⊗ₜ[k] v) ⊗ₜ[k] i
      rw [hzH, heCycle (H Jf) zN w t hzN]
      change (TensorProduct.assoc k ((H Jf).homology 1) (Lie X₀ G) I).symm
        (TensorProduct.congr (coverTransport Jf Jf) eL.symm
          (((H Jf).homologyπ 1).hom w ⊗ₜ[k] t)) =
          (((H Jf).homologyπ 1).hom w ⊗ₜ[k] v) ⊗ₜ[k] i
      have ht : eL.symm t = v ⊗ₜ[k] i := eL.symm_apply_apply _
      rw [TensorProduct.congr_tmul, coverTransport_self, ht, TensorProduct.assoc_symm_tmul]
    · have hzX : (Q.hom.f 1).hom ((M.iCycles 1).hom z) =
          (show (N.X 1 : Type u) from ((H Jf).iCycles 1).hom w ⊗ₜ[k] t) :=
        (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i Q.hom 1) z).symm.trans
          ((congrArg (N.iCycles 1).hom hz).trans hzN)
      exact transport_pure_cochain π ρ X j F hφ hsmall (hFibreMap j) hAffine hU ε hunit
        coordinates (eAlong j) (heAlong j) (((H Jf).iCycles 1).hom w) ((M.iCycles 1).hom z)
        v i t (heL v i) hzX
  · intro j hMon F hj T x
    let j₀ := BC[ρ].map j
    letI : IsMonHom j₀ := inferInstanceAs (IsMonHom (BC[ρ].map j))
    let Jf := preimageOrderedAffineCover φ hAffine F.cover
    let Ff := preimageMorphismCover φ φ (hFibreMap j) hAffine hAffine F
    let ref : CechPullback (𝟙 X₀) Kf Jf :=
      cechPullbackOfCharts _ Kf Jf F.source.index fun l => by
        change Jf.U l ≤ (𝟙 X₀.left) ⁻¹ᵁ Kf.U (F.source.index l)
        rw [Scheme.Hom.id_preimage]
        exact Ff.source.le_open l
    let pb : CechPullback j₀ Kf Jf := cechPullbackOfCharts _ Kf Jf F.target Ff.le_preimage
    let Dj : Lie X₀ G →ₗ[k] Lie X₀ G := tangentDifferential j₀ (MonObj.one_comp j₀)
    have hDj : Dj = ops.lie j := by
      apply LinearMap.ext
      intro v
      apply (tangentPoint X₀ G).injective
      exact TangentPoints.ext ((tangentPoint_tangentDifferential j₀ (MonObj.one_comp j₀) v).trans
        (ops.lie_tangentPoint j v).symm)
    let D : coordinates.coefficients ⟶ coordinates.coefficients :=
      ModuleCat.ofHom (eL.toLinearMap ∘ₗ (Dj.rTensor I) ∘ₗ eL.symm.toLinearMap)
    let τ := NatTrans.mapHomologicalComplex (Functor.whiskerRight
      ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map D)
      (ModuleCat.restrictScalars (ρ' : R' →+* k))) (ComplexShape.up ℕ)
    have hFaces := closedFibreCech_endomorphism_faces ρ' I hsmall G₀ p φ hφ j.left hj
      j₀ (hFibreMap j) F hAffine T ref pb rfl rfl hU ε hunit coordinates e he (eAlong j)
      (heAlong j) eL heL
    refine transportCoordinates_faces Z qC (qD j F) (eH (H Kf)) (eH (H Jf))
      (coverTransport Kf K₀) (coverTransport Jf K₀) eL (ops.coherent j) (ops.lie j)
      T.source T.target ref.cochain pb.cochain D (τ.app (H Jf)) hFaces.1 hFaces.2
      (heMap (H Kf) (H Jf)) (heCoeff D (H Jf)) ?_ ?_ ?_ x
    · intro w
      change coverTransport Jf K₀ (ref.onH 1 w) = _
      rw [← coverTransport_eq_onH ref, coverTransport_trans]
    · intro w
      have hOp : AbelianDeformGeneratorUnit7Coherent.IsPullbackOperator K₀ j₀ (ops.coherent j) :=
        fun _ P Q a => ops.coherent_pullback j P Q a
      change coverTransport Jf K₀ (pb.onH 1 w) = _
      rw [onH_eq_coverTransport_pullbackOperator hOp pb, coverTransport_trans, coverTransport_self]
    · intro w
      change eL.symm (eL (Dj.rTensor I (eL.symm w))) = _
      rw [LinearEquiv.symm_apply_apply, hDj]

end Transport

set_option maxHeartbeats 1600000 in
theorem invariant_degreeOne_composite_defect_aux
    (hcharts : CompositionSummandsAgreeOnRefinement.{u})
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
          TensorProduct.map (TensorProduct.map LinearMap.id (ops.lie j)) LinearMap.id o := by
  intro J M N m z hz m' z' hz'
  letI : IsSeparated X.hom := inferInstance
  have hj : j.left ≫ (X.hom ≫ σ[(π : R' →+* R)]) = X.hom ≫ σ[(π : R' →+* R)] :=
    (Category.assoc j.left X.hom σ[(π : R' →+* R)]).symm.trans
      (congrArg (· ≫ σ[(π : R' →+* R)]) (Over.w j))
  have hKer : RingHom.ker (π : R' →+* R) ≤ RingHom.ker (ρ.comp π : R' →+* k) := by
    intro x hx
    change ρ (π x) = 0
    rw [show π x = 0 from hx, map_zero]
  have hI : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥ :=
    le_bot_iff.mp ((Ideal.mul_mono_right hKer).trans hsmall.le)
  have hsplit := composite_defect_class_summands (π : R' →+* R) hπ hI X j
    (K := K) F H A e he L hL hj m z (by exact hz) m' z' (by exact hz')
  obtain ⟨v, w, hsum, hlocal⟩ := hsplit
  refine composite_summands_coordinate_sum π ρ hπ hsmall X K₀ ops j (K := K)
    F H coord hj z z' v w ?_ ?_
  · exact hsum
  · intro s P U hU Q a
    exact hlocal s P U hU Q a

set_option maxHeartbeats 400000 in
private theorem exists_defect_coordinate_function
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
    ∃ c : (X ⟶ X) → E,
      (∀ j l, c (j * l) = c j + c l) ∧ c (𝟙 X) = 0 ∧
      ∀ (j : X ⟶ X) (F : MorphismCover j.left K K),
        let M := CM[X.hom; (π : R' →+* R); j.left; F]
        ∀ (m : LocalMaps j.left F A A) (z : M.cycles 1),
          m.RepresentsDefect e e ((M.iCycles 1).hom z) →
          c j = coord.equiv j F K₀ ((M.homologyπ 1).hom z) := by
  intro X₀ G₀ E
  letI : IsSeparated X.hom := inferInstance
  have hKer : RingHom.ker (π : R' →+* R) ≤ RingHom.ker (ρ.comp π : R' →+* k) := by
    intro x hx
    change ρ (π x) = 0
    rw [show π x = 0 from hx, map_zero]
  have hI : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥ :=
    le_bot_iff.mp ((Ideal.mul_mono_right hKer).trans hsmall.le)
  let F (j : X ⟶ X) : MorphismCover j.left K K :=
    Classical.choice (nonempty_morphismCover j.left K K)
  let C (j : X ⟶ X) := CM[X.hom; (π : R' →+* R); j.left; F j]
  have data (j : X ⟶ X) : ∃ (m : LocalMaps j.left (F j) A A) (z : (C j).cycles 1),
      m.RepresentsDefect e e (((C j).iCycles 1).hom z) := by
    obtain ⟨⟨m⟩, _, hClass, _⟩ :=
      morphism_lift_obstruction_eq_zero_iff (π : R' →+* R) hπ hI X.hom X.hom j.left
        (Over.w j) (F j) A A e e he he L L hL hL
    obtain ⟨z, hz⟩ := (hClass m).1
    exact ⟨m, z, hz⟩
  choose m z hz using data
  let c (j : X ⟶ X) : E := coord.equiv j (F j) K₀ (((C j).homologyπ 1).hom (z j))
  have compare (j : X ⟶ X) (J : MorphismCover j.left K K)
      (a : LocalMaps j.left J A A)
      (b : (CM[X.hom; (π : R' →+* R); j.left; J]).cycles 1)
      (hb : a.RepresentsDefect e e (((CM[X.hom; (π : R' →+* R); j.left; J]).iCycles 1).hom b)) :
      c j = coord.equiv j J K₀ (((CM[X.hom; (π : R' →+* R); j.left; J]).homologyπ 1).hom b) :=
    invariant_degreeOne_defect_coord_indep π ρ hπ hsmall X K₀ coord A e he L hL j
      (F j) J (m j) (z j) a b (hz j) hb
  obtain ⟨G', hG'⟩ := exists_markedLift_relativeGroupLaw π ρ hπ hsmall X L
  have hAdd (j l : X ⟶ X) : c (j * l) = c j + c l := by
    obtain ⟨F₁, F₂, F₃, m₁, m₂, m₃, z₁, z₂, z₃, h₁, h₂, h₃, hsum⟩ :=
      invariant_degreeOne_defect_coord_mul π ρ hπ hsmall X K₀ coord A e he L hL G' hG' j l
    exact (compare (j * l) F₃ m₃ z₃ h₃).trans
      (hsum.trans (congrArg₂ (· + ·) (compare j F₁ m₁ z₁ h₁).symm (compare l F₂ m₂ z₂ h₂).symm))
  refine ⟨c, hAdd, ?_, ?_⟩
  · exact invariant_degreeOne_defect_coord_id π ρ hπ hI X K₀ coord A e he L hL
      (𝟙 X) rfl (F (𝟙 X)) (m (𝟙 X)) (z (𝟙 X)) (hz (𝟙 X))
  · exact compare

set_option maxHeartbeats 400000 in
theorem invariant_degreeOne_defect_additive_aux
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
          o (Additive.ofMul j) = coord.equiv j F K₀ ((M.homologyπ 1).hom z) := by
  intro X₀ G₀ E
  obtain ⟨c, hAdd, hId, hCompare⟩ :=
    exists_defect_coordinate_function π ρ hπ hsmall X K₀ coord A e he L hL
  let o : Additive (X ⟶ X) →+ E :=
    AddMonoidHom.mk' (fun a => c a.toMul) (fun a b => hAdd a.toMul b.toMul)
  have eval (j : X ⟶ X) : o (Additive.ofMul j) = c j := rfl
  refine ⟨o, (eval (𝟙 X)).trans hId, ?_⟩
  intro j F M m z hz
  rw [eval]
  exact hCompare j F m z hz

#print axioms invariant_degreeOne_cech_transport_aux
#print axioms invariant_degreeOne_composite_defect_aux
#print axioms invariant_degreeOne_defect_additive_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
