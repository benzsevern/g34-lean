module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupProofs
import HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilber
import all HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberModelEquations
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyRefinement
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyTensorProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback
import HodgeLean.Foundations.Motives.CorrespondenceUpNatTensorSigns
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Cohomological input statements for the affine Čech comparison. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeLean.Foundations.Library.Cosimplicial
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interMap π lift lift_comp_π d_comp_π)
open scoped MonoidalCategory CategoryTheory.MonObj DirectSum TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

open CategoryTheory.CartesianMonoidalCategory (fst snd lift_fst lift_snd)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

section GridComparison

variable {X : Over (Spec (CommRingCat.of k))} {K : X.left.OrderedAffineCover}

private theorem selfProduct_isPullback (X : Over B) :
    IsPullback (fst X X).left (snd X X).left X.hom X.hom :=
  IsPullback.of_hasPullback X.hom X.hom

private def productGrid (X : Over B) (K : X.left.OrderedAffineCover) :
    (X ⊗ X).left.OrderedAffineCover where
  «ι» := Lex (K.ι × K.ι)
  instFintype := inferInstanceAs (Fintype (K.ι × K.ι))
  instLinearOrder := inferInstance
  U i := (fst X X).left ⁻¹ᵁ K.U (ofLex i).1 ⊓ (snd X X).left ⁻¹ᵁ K.U (ofLex i).2
  isAffineOpen i :=
    (Scheme.isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback X.hom X.hom
      (fst X X).left (snd X X).left (selfProduct_isPullback X)
      (K.U (ofLex i).1) (K.isAffineOpen _) (K.U (ofLex i).2) (K.isAffineOpen _)).1
  iSup_eq_top := by
    apply le_antisymm le_top
    intro z _
    have hf : (fst X X).left z ∈ (⊤ : X.left.Opens) := trivial
    have hg : (snd X X).left z ∈ (⊤ : X.left.Opens) := trivial
    rw [← K.iSup_eq_top] at hf hg
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hf
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hg
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨toLex (i, j), ⟨hi, hj⟩⟩

private def gridFirst (X : Over B) (K : X.left.OrderedAffineCover) :
    CechPullback (fst X X) K (productGrid X K) :=
  cechPullbackOfCharts (fst X X) K (productGrid X K) (fun i => (ofLex i).1)
    (fun _ => inf_le_left)

private def gridSecond (X : Over B) (K : X.left.OrderedAffineCover) :
    CechPullback (snd X X) K (productGrid X K) :=
  cechPullbackOfCharts (snd X X) K (productGrid X K) (fun i => (ofLex i).2)
    (fun _ => inf_le_right)

open HomologicalComplex CategoryTheory.MonoidalCategory in
private def structureCechTensorCupComponent {a b n : ℕ} (h : a + b = n) :
    (structureCech X K).X a ⊗ (structureCech X K).X b ⟶ (structureCech X K).X n :=
  ModuleCat.ofHom (TensorProduct.lift (cochainCupTo (X := X) (K := K) h))

open HomologicalComplex CategoryTheory.MonoidalCategory in
private def structureCechTensorCup (X : Over B) (K : X.left.OrderedAffineCover) :
    HomologicalComplex.tensorObj (structureCech X K) (structureCech X K) ⟶ structureCech X K where
  f n := mapBifunctorDesc (fun _ _ h => structureCechTensorCupComponent (X := X) (K := K) h)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    apply mapBifunctor.hom_ext
    intro a b h
    change a + b = i at h
    subst i
    symm
    rw [← Category.assoc, cochainTensor_d, Preadditive.add_comp, Preadditive.zsmul_comp]
    simp only [Category.assoc, ι_mapBifunctorDesc, ι_mapBifunctorDesc_assoc]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add,
      LinearMap.add_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
      ModuleCat.hom_whiskerLeft, LinearMap.lTensor_tmul,
      ModuleCat.hom_whiskerRight, LinearMap.rTensor_tmul,
      structureCechTensorCupComponent, ModuleCat.hom_ofHom, TensorProduct.lift.tmul]
    exact (structureCech_frontBackCup_leibniz (X := X) (K := K) x y).symm

open HomologicalComplex in
private def gridTensorCup (X : Over B) (K : X.left.OrderedAffineCover) :
    HomologicalComplex.tensorObj (structureCech X K) (structureCech X K) ⟶
      structureCech (X ⊗ X) (productGrid X K) :=
  HomologicalComplex.tensorHom (gridFirst X K).cochain (gridSecond X K).cochain ≫
    structureCechTensorCup (X ⊗ X) (productGrid X K)

open HomologicalComplex CategoryTheory.MonoidalCategory in
private theorem gridTensorCup_on_tmul (X : Over B) (K : X.left.OrderedAffineCover)
    {a b n : ℕ} (h : a + b = n)
    (x : (structureCech X K).X a) (y : (structureCech X K).X b) :
    ((gridTensorCup X K).f n).hom
        ((ιTensorObj (structureCech X K) (structureCech X K) a b n h).hom (x ⊗ₜ[k] y)) =
      cochainCupTo (X := X ⊗ X) (K := productGrid X K) h
        (((gridFirst X K).cochain.f a).hom x) (((gridSecond X K).cochain.f b).hom y) := by
  let C := structureCech X K
  let D := structureCech (X ⊗ X) (productGrid X K)
  let f : C ⟶ D := (gridFirst X K).cochain
  let g : C ⟶ D := (gridSecond X K).cochain
  have hh : ιTensorObj C C a b n h ≫ (HomologicalComplex.tensorHom f g).f n =
      (f.f a ⊗ₘ g.f b) ≫ ιTensorObj D D a b n h := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    exact ι_mapBifunctorMap f g (curriedTensor (ModuleCat k)) (ComplexShape.up ℕ) a b n h
  have he : ιTensorObj C C a b n h ≫ (gridTensorCup X K).f n =
      (f.f a ⊗ₘ g.f b) ≫ structureCechTensorCupComponent (X := X ⊗ X) (K := productGrid X K) h := by
    change ιTensorObj C C a b n h ≫ (HomologicalComplex.tensorHom f g).f n ≫ _ = _
    rw [← Category.assoc, hh, Category.assoc]
    dsimp only [structureCechTensorCup]
    rw [ι_mapBifunctorDesc]
  change (ιTensorObj C C a b n h ≫ (gridTensorCup X K).f n).hom (x ⊗ₜ[k] y) = _
  rw [he]
  change TensorProduct.lift (cochainCupTo (X := X ⊗ X) (K := productGrid X K) h)
    (TensorProduct.map (f.f a).hom (g.f b).hom (x ⊗ₜ[k] y)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lift.tmul]

open HomologicalComplex in
private theorem gridTensorCup_class_on_tmul (X : Over B) (K : X.left.OrderedAffineCover)
    (E : CechCup (X ⊗ X) (productGrid X K)) {a b : ℕ}
    (x : (structureCech X K).cycles a) (y : (structureCech X K).cycles b) :
    (homologyMap (gridTensorCup X K) (a + b)).hom
        (((HomologicalComplex.tensorObj (structureCech X K) (structureCech X K)).homologyπ (a + b)).hom
          ((tensorCochainCycles (structureCech X K) (structureCech X K) a b).hom (x ⊗ₜ[k] y))) =
      structureCechOrderedExternalCup X K (productGrid X K) (gridFirst X K) (gridSecond X K) E (a + b)
        (DirectSum.lof k _ _ ⟨(a, b), rfl⟩
          (((structureCech X K).homologyπ a).hom x ⊗ₜ[k] ((structureCech X K).homologyπ b).hom y)) := by
  let C := structureCech X K
  let T := HomologicalComplex.tensorObj C C
  let D := structureCech (X ⊗ X) (productGrid X K)
  let g := gridTensorCup X K
  let z := (tensorCochainCycles C C a b).hom (x ⊗ₜ[k] y)
  let u := (cyclesMap (gridFirst X K).cochain a).hom x
  let v := (cyclesMap (gridSecond X K).cochain b).hom y
  have hclass : (homologyMap g (a + b)).hom ((T.homologyπ (a + b)).hom z) =
      (D.homologyπ (a + b)).hom ((cyclesMap g (a + b)).hom z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (homologyπ_naturality g (a + b))) z
  have hcycle : (cyclesMap g (a + b)).hom z = cycleCup (X := X ⊗ X) (K := productGrid X K) u v := by
    apply (ModuleCat.mono_iff_injective (D.iCycles (a + b))).mp inferInstance
    have hi : (D.iCycles (a + b)).hom ((cyclesMap g (a + b)).hom z) =
        (g.f (a + b)).hom ((T.iCycles (a + b)).hom z) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i g (a + b))) z
    change _ = (D.iCycles (a + b)).hom (cycleCup (X := X ⊗ X) (K := productGrid X K) u v)
    rw [hi, tensorCochainCycles_val, gridTensorCup_on_tmul, cycleCup_val]
    rw [show (D.iCycles a).hom u = ((gridFirst X K).cochain.f a).hom ((C.iCycles a).hom x) from
      pullbackCycles_val (gridFirst X K) x,
      show (D.iCycles b).hom v = ((gridSecond X K).cochain.f b).hom ((C.iCycles b).hom y) from
        pullbackCycles_val (gridSecond X K) y] <;> rfl
  rw [hclass, hcycle, structureCechOrderedExternalCup_on_tensor]
  change _ = E.cup a b ((gridFirst X K).onH a ((C.homologyπ a).hom x))
    ((gridSecond X K).onH b ((C.homologyπ b).hom y))
  rw [pullbackHomology_class, pullbackHomology_class, cup_on_representatives]

open HomologicalComplex in
private theorem gridExternalCup_bijective_of_quasiIso (X : Over B) (K : X.left.OrderedAffineCover)
    (E : CechCup (X ⊗ X) (productGrid X K)) (n : ℕ) [QuasiIsoAt (gridTensorCup X K) n] :
    Function.Bijective (structureCechOrderedExternalCup X K (productGrid X K)
      (gridFirst X K) (gridSecond X K) E n) := by
  let C := structureCech X K
  let e := (fieldTensorCohomologyIso C C n).symm ≪≫ asIso (homologyMap (gridTensorCup X K) n)
  have he : e.hom.hom = structureCechOrderedExternalCup X K (productGrid X K)
      (gridFirst X K) (gridSecond X K) E n := by
    apply DirectSum.linearMap_ext
    rintro ⟨⟨a, b⟩, hab⟩
    change a + b = n at hab
    subst n
    apply TensorProduct.ext'
    intro u v
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ a)).mp inferInstance u
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ b)).mp inferInstance v
    let i := fieldTensorCohomologyIso C C (a + b)
    let z := ((HomologicalComplex.tensorObj C C).homologyπ (a + b)).hom
      ((tensorCochainCycles C C a b).hom (x ⊗ₜ[k] y))
    change (homologyMap (gridTensorCup X K) (a + b)).hom
      (i.inv.hom (cohomologyBidegreeLof C C a b (a + b) rfl
        ((C.homologyπ a).hom x ⊗ₜ[k] (C.homologyπ b).hom y))) = _
    rw [← fieldTensorCohomologyIso_on_tmul C C a b x y]
    have hz : i.inv.hom (i.hom.hom z) = z :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom i.hom_inv_id) z
    change (homologyMap (gridTensorCup X K) (a + b)).hom (i.inv.hom (i.hom.hom z)) = _
    rw [hz]
    exact gridTensorCup_class_on_tmul X K E x y
  rw [← he]
  exact ⟨(ModuleCat.mono_iff_injective e.hom).mp inferInstance,
    (ModuleCat.epi_iff_surjective e.hom).mp inferInstance⟩

private def gridRefinement {P : (X ⊗ X).left.OrderedAffineCover}
    (F : CechPullback (fst X X) K P) (G : CechPullback (snd X X) K P) :
    CechPullback (𝟙 (X ⊗ X)) (productGrid X K) P :=
  cechPullbackOfCharts (𝟙 (X ⊗ X)) (productGrid X K) P (fun i => toLex (F.chart i, G.chart i))
    (fun i => by
      rw [Over.id_left]
      exact le_inf (F.mapsTo i) (G.mapsTo i))

private theorem gridRefinement_zero_bijective {P : (X ⊗ X).left.OrderedAffineCover}
    (F : CechPullback (fst X X) K P) (G : CechPullback (snd X X) K P) :
    Function.Bijective ((gridRefinement F G).onH 0) :=
  structureZero_refinement_bijective (gridRefinement F G)

private theorem grid_intersection (X : Over B) (K : X.left.OrderedAffineCover)
    {n : ℕ} (s : Fin (n + 1) → (productGrid X K).ι) :
    inter (productGrid X K).U s =
      (fst X X).left ⁻¹ᵁ inter K.U ((gridFirst X K).chart ∘ s) ⊓
      (snd X X).left ⁻¹ᵁ inter K.U ((gridSecond X K).chart ∘ s) := by
  simp only [inter_eq_iInf]
  ext z
  change z ∈ ((⨅ i, (fst X X).left ⁻¹ᵁ K.U (ofLex (s i)).1 ⊓
      (snd X X).left ⁻¹ᵁ K.U (ofLex (s i)).2 : (X ⊗ X).left.Opens) : Set (X ⊗ X).left) ↔
    (fst X X).left z ∈ ((⨅ i, K.U (ofLex (s i)).1 : X.left.Opens) : Set X.left) ∧
    (snd X X).left z ∈ ((⨅ i, K.U (ofLex (s i)).2 : X.left.Opens) : Set X.left)
  simp only [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  exact @forall_and (Fin (n + 1))
    (fun i => (fst X X).left z ∈ K.U (ofLex (s i)).1)
    (fun i => (snd X X).left z ∈ K.U (ofLex (s i)).2)

private theorem grid_tuple_sections (X : Over B) [IsSeparated X.hom]
    (K : X.left.OrderedAffineCover) {n : ℕ} (s : Fin (n + 1) → (productGrid X K).ι) :
    let U := inter K.U ((gridFirst X K).chart ∘ s)
    let V := inter K.U ((gridSecond X K).chart ∘ s)
    let W := inter (productGrid X K).U s
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom V
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (X ⊗ X).hom W
    IsAffineOpen W ∧ ∃ e : Γ(X.left, U) ⊗[k] Γ(X.left, V) ≃ₗ[k] Γ((X ⊗ X).left, W),
      ∀ a b, e (a ⊗ₜ[k] b) =
        ((fst X X).left.appLE U W ((gridFirst X K).tupleMapsTo n s)).hom a *
        ((snd X X).left.appLE V W ((gridSecond X K).tupleMapsTo n s)).hom b := by
  haveI : X.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from X.hom]
    infer_instance
  have hAff (t : Fin (n + 1) → K.ι) : IsAffineOpen (inter K.U t) := by
    rw [inter_eq_iInf]
    exact IsAffineOpen.iInf fun i => K.isAffineOpen (t i)
  let U := inter K.U ((gridFirst X K).chart ∘ s)
  let V := inter K.U ((gridSecond X K).chart ∘ s)
  suffices ∀ W : (X ⊗ X).left.Opens,
      W = (fst X X).left ⁻¹ᵁ U ⊓ (snd X X).left ⁻¹ᵁ V →
      ∀ (hU : W ≤ (fst X X).left ⁻¹ᵁ U) (hV : W ≤ (snd X X).left ⁻¹ᵁ V),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom U
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom V
      letI := Scheme.TwoAffineOpenCover.algebraOfHom (X ⊗ X).hom W
      IsAffineOpen W ∧ ∃ e : Γ(X.left, U) ⊗[k] Γ(X.left, V) ≃ₗ[k] Γ((X ⊗ X).left, W),
        ∀ a b, e (a ⊗ₜ[k] b) =
          ((fst X X).left.appLE U W hU).hom a * ((snd X X).left.appLE V W hV).hom b from
    this _ (grid_intersection X K s) ((gridFirst X K).tupleMapsTo n s)
      ((gridSecond X K).tupleMapsTo n s)
  intro W hW hU hV
  subst W
  exact Scheme.isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback X.hom X.hom
    (fst X X).left (snd X X).left (selfProduct_isPullback X) _ (hAff _) _ (hAff _)

private def structureCechTermEquiv (X : Over B) (K : X.left.OrderedAffineCover) (n : ℕ) :
    (structureCech X K).X n ≃ₗ[k]
      (∀ s : Fin (n + 1) → K.ι, (structureSections X).obj (op (inter K.U s))) :=
  LinearEquiv.ofBijective (LinearMap.pi fun s => (π K.U (structureSections X) n s).hom)
    ⟨fun _ _ h => cochain_ext (X := X) (K := K) (congrFun h), fun f =>
      ⟨cochainOf (X := X) (K := K) f, funext (cochainOf_apply (X := X) (K := K) f)⟩⟩

private def gridTupleEquiv (X : Over B) (K : X.left.OrderedAffineCover) (n : ℕ) :
    (Fin (n + 1) → (productGrid X K).ι) ≃
      Σ _ : Fin (n + 1) → K.ι, Fin (n + 1) → K.ι where
  toFun s := ⟨(gridFirst X K).chart ∘ s, (gridSecond X K).chart ∘ s⟩
  invFun p i := toLex (p.1 i, p.2 i)
  left_inv s := by
    funext i
    exact Prod.mk.eta
  right_inv := by
    rintro ⟨s, t⟩
    rfl

private theorem grid_diagonal_sections (X : Over B) [IsSeparated X.hom]
    (K : X.left.OrderedAffineCover) (n : ℕ) :
    ∃ e : (structureCech X K).X n ⊗[k] (structureCech X K).X n ≃ₗ[k]
        (structureCech (X ⊗ X) (productGrid X K)).X n,
      ∀ x y (s : Fin (n + 1) → (productGrid X K).ι),
        (π (productGrid X K).U (structureSections (X ⊗ X)) n s).hom (e (x ⊗ₜ[k] y)) =
          @Mul.mul Γ((X ⊗ X).left, inter (productGrid X K).U s) inferInstance
            ((π (productGrid X K).U (structureSections (X ⊗ X)) n s).hom
              (((gridFirst X K).cochain.f n).hom x))
            ((π (productGrid X K).U (structureSections (X ⊗ X)) n s).hom
              (((gridSecond X K).cochain.f n).hom y)) := by
  classical
  let T := Fin (n + 1) → K.ι
  let M (s : T) := (structureSections X).obj (op (inter K.U s))
  let P (p : Σ _ : T, T) := M p.1 ⊗[k] M p.2
  let t := structureCechTermEquiv X K n
  let g := structureCechTermEquiv (X ⊗ X) (productGrid X K) n
  let e (s : Fin (n + 1) → (productGrid X K).ι) :
      P (gridTupleEquiv X K n s) ≃ₗ[k]
        (structureSections (X ⊗ X)).obj (op (inter (productGrid X K).U s)) :=
    (grid_tuple_sections X K s).2.choose
  refine ⟨TensorProduct.congr t t ≪≫ₗ
    TensorProduct.piLeft k (∀ s, M s) (fun s => M s) ≪≫ₗ
    LinearEquiv.piCongrRight (fun s => TensorProduct.piRight k k (M s) (fun t => M t)) ≪≫ₗ
    (LinearEquiv.piCurry (R := k) (fun s t => M s ⊗[k] M t)).symm ≪≫ₗ
    LinearEquiv.piCongrLeft' k P (gridTupleEquiv X K n).symm ≪≫ₗ
    LinearEquiv.piCongrRight e ≪≫ₗ g.symm, ?_⟩
  intro x y s
  rw [(gridFirst X K).component_apply, (gridSecond X K).component_apply]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  change g (g.symm _) s = _
  rw [LinearEquiv.apply_symm_apply]
  change e s
    ((TensorProduct.piRight k k (M _) (fun t => M t))
      (TensorProduct.piLeft k (∀ s, M s) (fun s => M s) (t x ⊗ₜ[k] t y)
        ((gridFirst X K).chart ∘ s)) ((gridSecond X K).chart ∘ s)) = _
  simp only [TensorProduct.piLeft, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply]
  exact (grid_tuple_sections X K s).2.choose_spec _ _

open scoped Simplicial in
private abbrev structureCechCosimplicial (X : Over B) (K : X.left.OrderedAffineCover) :
    CosimplicialObject (ModuleCat.{u} k) :=
  (FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ K.U).cech).obj
    (structureSections X)

open scoped Simplicial in
private theorem structureCechCosimplicial_map_apply (X : Over B) (K : X.left.OrderedAffineCover)
    {n m : ℕ} (r : ⦋n⦌ ⟶ ⦋m⦌) (x : (structureCech X K).X n)
    (s : Fin (m + 1) → K.ι) :
    (π K.U (structureSections X) m s).hom (((structureCechCosimplicial X K).map r).hom x) =
      restrictedValue (X := X) (K := K) s r.toOrderHom x := by
  let P := structureSections X
  have h : (structureCechCosimplicial X K).map r ≫ π K.U P m s =
      π K.U P n (s ∘ r.toOrderHom) ≫ P.map (interMap K.U s r.toOrderHom).op := by
    rw [FormalCoproduct.cosimplicialObjectFunctor_obj_map]
    exact Pi.lift_comp_π _ _
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

open scoped Simplicial in
private theorem structureCechCosimplicial_pullback {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover} (F : CechPullback f K L)
    {n m : ℕ} (r : ⦋n⦌ ⟶ ⦋m⦌) (x : (structureCech X K).X n)
    (s : Fin (m + 1) → L.ι) :
    (π L.U (structureSections Y) m s).hom
        ((F.cochain.f m).hom (((structureCechCosimplicial X K).map r).hom x)) =
      restrictedValue (X := Y) (K := L) s r.toOrderHom ((F.cochain.f n).hom x) := by
  let pull := (f.left.appLE (inter K.U (F.chart ∘ s)) (inter L.U s) (F.tupleMapsTo m s)).hom
  exact (F.component_apply m s (((structureCechCosimplicial X K).map r).hom x)).trans
    ((congrArg pull (structureCechCosimplicial_map_apply X K r x (F.chart ∘ s))).trans
      (restrictedValue_pullback F s r.toOrderHom x).symm)

open scoped Simplicial in
private def gridCosimplicialIso (X : Over B) [IsSeparated X.hom]
    (K : X.left.OrderedAffineCover) :
    (structureCechCosimplicial X K ⊗ structureCechCosimplicial X K) ≅
      structureCechCosimplicial (X ⊗ X) (productGrid X K) := by
  let C := structureCechCosimplicial X K
  let D := structureCechCosimplicial (X ⊗ X) (productGrid X K)
  let L := productGrid X K
  let e (n : ℕ) := (grid_diagonal_sections X K n).choose
  refine NatIso.ofComponents (fun n => (e n.len).toModuleIso) ?_
  rintro ⟨n⟩ ⟨m⟩ r
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change (e m) ((C.map r).hom x ⊗ₜ[k] (C.map r).hom y) =
    (D.map r).hom ((e n) (x ⊗ₜ[k] y))
  apply cochain_ext (X := X ⊗ X) (K := L)
  intro s
  let ρ := restrictTuple (X := X ⊗ X) (K := L) s r.toOrderHom
  let p : Γ((X ⊗ X).left, inter L.U (s ∘ r.toOrderHom)) :=
    (π L.U (structureSections (X ⊗ X)) n (s ∘ r.toOrderHom)).hom
      (((gridFirst X K).cochain.f n).hom x)
  let q : Γ((X ⊗ X).left, inter L.U (s ∘ r.toOrderHom)) :=
    (π L.U (structureSections (X ⊗ X)) n (s ∘ r.toOrderHom)).hom
      (((gridSecond X K).cochain.f n).hom y)
  have hPull := congrArg₂ (fun p q : Γ((X ⊗ X).left, inter L.U s) => p * q)
    (structureCechCosimplicial_pullback (gridFirst X K) r x s)
    (structureCechCosimplicial_pullback (gridSecond X K) r y s)
  have hMap := structureCechCosimplicial_map_apply (X ⊗ X) L r (e n (x ⊗ₜ[k] y)) s
  have hSource := (grid_diagonal_sections X K m).choose_spec ((C.map r).hom x) ((C.map r).hom y) s
  have hTarget := (grid_diagonal_sections X K n).choose_spec x y (s ∘ r.toOrderHom)
  exact hSource.trans (hPull.trans ((map_mul ρ p q).symm.trans
    ((congrArg ρ hTarget.symm).trans hMap.symm)))

open HomologicalComplex CategoryTheory.MonoidalCategory in
open scoped Simplicial in
/-- The ordered grid cup is the front/back simplex map followed by the
degreewise multiplication isomorphism. -/
private theorem gridTensorCup_on_bidegree (X : Over B) [IsSeparated X.hom]
    (K : X.left.OrderedAffineCover) (a b : ℕ) :
    ιTensorObj (structureCech X K) (structureCech X K) a b (a + b) rfl ≫
        (gridTensorCup X K).f (a + b) =
      ((structureCechCosimplicial X K).map (frontSimplexMap a b) ⊗ₘ
          (structureCechCosimplicial X K).map (backSimplexMap a b)) ≫
        (gridCosimplicialIso X K).hom.app ⦋a + b⦌ := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  let L := productGrid X K
  let f := (structureCechCosimplicial X K).map (frontSimplexMap a b)
  let g := (structureCechCosimplicial X K).map (backSimplexMap a b)
  have hApp (z : (structureCech X K).X (a + b) ⊗[k] (structureCech X K).X (a + b)) :
      ((gridCosimplicialIso X K).hom.app ⦋a + b⦌).hom z =
        (grid_diagonal_sections X K (a + b)).choose z := by
    simp only [gridCosimplicialIso, NatIso.ofComponents, LinearEquiv.toModuleIso]
    exact DFunLike.congr_fun
      (ModuleCat.hom_ofHom (grid_diagonal_sections X K (a + b)).choose.toLinearMap) z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    TensorProduct.map_tmul, hApp]
  rw [gridTensorCup_on_tmul]
  change cochainCup (X := X ⊗ X) (K := L) a b
    (((gridFirst X K).cochain.f a).hom x) (((gridSecond X K).cochain.f b).hom y) = _
  apply cochain_ext (X := X ⊗ X) (K := L)
  intro s
  exact (cochainCup_apply (X := X ⊗ X) (K := L) _ _ s).trans
    ((congrArg₂ (fun p q : Γ((X ⊗ X).left, inter L.U s) => p * q)
      (structureCechCosimplicial_pullback (gridFirst X K) (frontSimplexMap a b) x s).symm
      (structureCechCosimplicial_pullback (gridSecond X K) (backSimplexMap a b) y s).symm).trans
      ((grid_diagonal_sections X K (a + b)).choose_spec (f.hom x) (g.hom y) s).symm)

private theorem externalCup_respects_refinement
    (P Q : (X ⊗ X).left.OrderedAffineCover)
    (F : CechPullback (fst X X) K P) (G : CechPullback (snd X X) K P)
    (F' : CechPullback (fst X X) K Q) (G' : CechPullback (snd X X) K Q)
    (R : CechPullback (𝟙 (X ⊗ X)) P Q)
    (D : CechCup (X ⊗ X) P) (E : CechCup (X ⊗ X) Q)
    (hF : F'.cochain = F.cochain ≫ R.cochain) (hG : G'.cochain = G.cochain ≫ R.cochain)
    (n : ℕ) :
    (R.onH n).comp (structureCechOrderedExternalCup X K P F G D n) =
      structureCechOrderedExternalCup X K Q F' G' E n := by
  have hf (a : ℕ) (x : (structureCech (k := k) X K).homology a) :
      F'.onH a x = R.onH a (F.onH a x) := by
    change (HomologicalComplex.homologyMap F'.cochain a).hom x = _
    rw [hF, HomologicalComplex.homologyMap_comp] <;> rfl
  have hg (b : ℕ) (y : (structureCech (k := k) X K).homology b) :
      G'.onH b y = R.onH b (G.onH b y) := by
    change (HomologicalComplex.homologyMap G'.cochain b).hom y = _
    rw [hG, HomologicalComplex.homologyMap_comp] <;> rfl
  apply DirectSum.linearMap_ext
  rintro ⟨⟨a, b⟩, hab⟩
  change a + b = n at hab
  subst n
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply]
  have hl := structureCechOrderedExternalCup_on_tensor X K P F G D (a + b) ⟨(a, b), rfl⟩ x y
  have hr := structureCechOrderedExternalCup_on_tensor X K Q F' G' E (a + b) ⟨(a, b), rfl⟩ x y
  change _ = D.cup a b (F.onH a x) (G.onH b y) at hl
  change _ = E.cup a b (F'.onH a x) (G'.onH b y) at hr
  exact (congrArg (R.onH (a + b)) hl).trans
    ((AbelianDeformCohomologyCupProofs.cup_pullback R D E a b (F.onH a x) (G.onH b y)).trans
      ((congrArg₂ (fun u v => E.cup a b u v) (hf a x).symm (hg b y).symm).trans hr.symm))

private theorem externalCup_bijective_of_grid
    (P : (X ⊗ X).left.OrderedAffineCover)
    (F : CechPullback (fst X X) K P) (G : CechPullback (snd X X) K P)
    (D : CechCup (X ⊗ X) P) (n : ℕ)
    (E : CechCup (X ⊗ X) (productGrid X K))
    (hGrid : Function.Bijective (structureCechOrderedExternalCup X K (productGrid X K)
      (gridFirst X K) (gridSecond X K) E n))
    (hR : Function.Bijective ((gridRefinement F G).onH n)) :
    Function.Bijective (structureCechOrderedExternalCup X K P F G D n) := by
  let R := gridRefinement F G
  have hF := cechPullback_comp_of_chart (gridFirst X K) R F (Category.id_comp _).symm rfl
  have hG := cechPullback_comp_of_chart (gridSecond X K) R G (Category.id_comp _).symm rfl
  rw [← externalCup_respects_refinement (productGrid X K) P (gridFirst X K) (gridSecond X K)
    F G R E D hF hG n]
  exact hR.comp hGrid

#print axioms gridTensorCup_on_tmul
#print axioms gridTensorCup_class_on_tmul
#print axioms gridExternalCup_bijective_of_quasiIso
#print axioms grid_tuple_sections
#print axioms grid_diagonal_sections
#print axioms gridCosimplicialIso
#print axioms gridTensorCup_on_bidegree
#print axioms externalCup_bijective_of_grid
#print axioms gridRefinement_zero_bijective

end GridComparison

open HomologicalComplex in
open scoped Simplicial in
private theorem gridTensorCup_on_simplexModelFrontBack (X : Over B) [IsSeparated X.hom]
    (K : X.left.OrderedAffineCover) (a b : ℕ) :
    ιTensorObj (structureCech X K) (structureCech X K) a b (a + b) rfl ≫
        (gridTensorCup X K).f (a + b) =
      ModuleCat.ofHom (simplexModelTensorEval (structureCechCosimplicial X K)
        (structureCechCosimplicial X K) (a + b) (a + b) a b
        (Finsupp.single (frontSimplexMap a b).toOrderHom 1 ⊗ₜ[k]
          Finsupp.single (backSimplexMap a b).toOrderHom 1)) ≫
        (gridCosimplicialIso X K).hom.app ⦋a + b⦌ := by
  rw [simplexModelTensorEval_frontBack]
  exact gridTensorCup_on_bidegree X K a b

#print axioms gridTensorCup_on_simplexModelFrontBack

theorem structureCech_cup_exists_aux (X : Over B) (K : X.left.OrderedAffineCover) :
    Nonempty (CechCup X K) := by
  exact ⟨structureCech_frontBackCup_descends (X := X) (K := K)⟩

theorem structureCech_orderedExternalCup_bijective_aux
    (A : Over B) [IsSeparated A.hom] (K : A.left.OrderedAffineCover)
    (P : (A ⊗ A).left.OrderedAffineCover) (first : CechPullback (fst A A) K P)
    (second : CechPullback (snd A A) K P) (productCup : CechCup (A ⊗ A) P) (n : ℕ) :
    Function.Bijective (structureCechOrderedExternalCup A K P first second productCup n) := by
  let C := structureCechCosimplicial A K
  obtain ⟨e, he⟩ := cosimplicial_alexanderWhitney_homotopyEquiv C C
    (simplexModel_diagonal_nullHomotopic k) (simplexModel_tensor_nullHomotopic k)
  let i := (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat k)).mapIso
    (gridCosimplicialIso A K)
  have hGridMap : e.hom ≫ i.hom = gridTensorCup A K := by
    apply HomologicalComplex.hom_ext
    intro p
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro a b hab
    change a + b = p at hab
    subst p
    let j := HomologicalComplex.ιTensorObj (structureCech A K) (structureCech A K)
      a b (a + b) rfl
    let α := C.map (frontSimplexMap a b) ⊗ₘ C.map (backSimplexMap a b)
    have hComponent : (j ≫ e.hom.f (a + b)) ≫ i.hom.f (a + b) = α ≫ i.hom.f (a + b) :=
      congrArg (fun f => f ≫ i.hom.f (a + b)) (he a b)
    have hCup : α ≫ i.hom.f (a + b) = j ≫ (gridTensorCup A K).f (a + b) :=
      (gridTensorCup_on_bidegree A K a b).symm
    exact (Category.assoc j (e.hom.f (a + b)) (i.hom.f (a + b))).symm.trans
      (hComponent.trans hCup)
  haveI : QuasiIso (gridTensorCup A K) := by
    rw [← hGridMap]
    letI : IsIso i.hom := i.isIso_hom
    exact quasiIso_comp e.hom i.hom (hφ := e.quasiIso_hom)
      (hφ' := quasiIso_of_isIso i.hom)
  let E := structureCech_frontBackCup_descends (X := A ⊗ A) (K := productGrid A K)
  apply externalCup_bijective_of_grid P first second productCup n E
    (gridExternalCup_bijective_of_quasiIso A K E n)
  cases n with
  | zero => exact gridRefinement_zero_bijective first second
  | succ n =>
    haveI : IsSeparated (A ⊗ A).hom := by
      change IsSeparated (pullback.fst A.hom A.hom ≫ A.hom)
      infer_instance
    exact structureCech_affineRefinement_bijective (A ⊗ A)
      (gridRefinement first second) (n + 1) (Nat.zero_lt_succ n)

theorem structureCech_cup_degreeOne_laws_aux {X Y : Over B} {f : Y ⟶ X}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    (F : CechPullback f K L) (C : CechCup X K) (E : CechCup Y L) :
    (∀ x y : H[X; K; 1], F.onH 2 (C.cup 1 1 x y) = E.cup 1 1 (F.onH 1 x) (F.onH 1 y)) ∧
    (∀ x y : H[X; K; 1], C.cup 1 1 x y = -C.cup 1 1 y x) ∧
    (∀ x y : H[Y; L; 1], E.cup 1 1 x y = -E.cup 1 1 y x) := by
  exact ⟨AbelianDeformCohomologyCupProofs.cup_pullback F C E 1 1, cup_degreeOne_swap C, cup_degreeOne_swap E⟩

set_option maxHeartbeats 400000 in
private theorem cechPullback_double_of_addition (A : Over B) [GrpObj A] [IsSeparated A.hom]
    {K L : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (d : CechPullback (double A) K L) (r : CechPullback (𝟙 A) K L)
    (hm : ∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x)
    (x : H[A; K; 1]) : d.onH 1 x = (2 : k) • r.onH 1 x := by
  let δ : A ⟶ A ⊗ A := CategoryTheory.CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A)
  let W (ij : L.ι × P.ι) := L.U ij.1 ⊓ δ.left ⁻¹ᵁ P.U ij.2
  have hW (z : A.left) : ∃ ij, z ∈ W ij := by
    obtain ⟨i, hi⟩ := orderedAffineCover_chart_at L z
    obtain ⟨j, hj⟩ := orderedAffineCover_chart_at P (δ.left z)
    exact ⟨(i, j), hi, hj⟩
  obtain ⟨M, hM⟩ := exists_orderedAffineCover_subordinate L W hW
  choose chart hchart using hM
  let R : CechPullback (𝟙 A) L M := cechPullbackOfCharts (𝟙 A) L M (fun i => (chart i).1) fun i => by
    rw [Over.id_left]
    exact (hchart i).trans inf_le_left
  let Q : CechPullback δ P M := cechPullbackOfCharts δ P M (fun i => (chart i).2)
    (fun i => (hchart i).trans inf_le_right)
  have hmul : (𝟙 A) ≫ double A = δ ≫ μ[A] := Category.id_comp _
  have hfst : (𝟙 A) ≫ (𝟙 A) = δ ≫ fst A A := by
    exact (Category.id_comp _).trans (lift_fst (𝟙 A) (𝟙 A)).symm
  have hsnd : (𝟙 A) ≫ (𝟙 A) = δ ≫ snd A A := by
    exact (Category.id_comp _).trans (lift_snd (𝟙 A) (𝟙 A)).symm
  apply (structureCech_affineRefinement_bijective A R 1 Nat.one_pos).1
  have hDouble : R.onH 1 (d.onH 1 x) = Q.onH 1 (m.onH 1 x) := by
    let T : CechPullback ((𝟙 A) ≫ double A) K M := cechPullback_comp d R
    exact (cechPullback_onH_comp d R T rfl 1 x).symm.trans
      (cechPullback_onH_comp m Q T hmul 1 x)
  let T : CechPullback ((𝟙 A) ≫ (𝟙 A)) K M := cechPullback_comp r R
  have hFirst : R.onH 1 (r.onH 1 x) = Q.onH 1 (D.first.onH 1 x) :=
    (cechPullback_onH_comp r R T rfl 1 x).symm.trans
      (cechPullback_onH_comp D.first Q T hfst 1 x)
  have hSecond : R.onH 1 (r.onH 1 x) = Q.onH 1 (D.second.onH 1 x) :=
    (cechPullback_onH_comp r R T rfl 1 x).symm.trans
      (cechPullback_onH_comp D.second Q T hsnd 1 x)
  rw [hDouble, hm x, map_add, ← hFirst, ← hSecond, map_smul]
  exact (two_smul k _).symm

theorem abelian_Cech_degreeOne_pullbacks_aux
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K L : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (d : CechPullback (double A) K L) (r : CechPullback (𝟙 A) K L) :
    (∀ x : H[A; K; 1], m.onH 1 x = D.first.onH 1 x + D.second.onH 1 x) ∧
    (∀ x : H[A; K; 1], d.onH 1 x = (2 : k) • r.onH 1 x) := by
  have hm := abelian_Cech_addition_degreeOne A D m
  exact ⟨hm, cechPullback_double_of_addition A D m d r hm⟩

theorem abelian_Cech_degreeTwo_cup_equiv_aux
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (K : A.left.OrderedAffineCover) (C : CechCup A K) :
    ∃ e : (⋀[k]^2 H[A; K; 1]) ≃ₗ[k] H[A; K; 2],
      ∀ x y : H[A; K; 1], e (exteriorPower.ιMulti k 2 ![x, y]) = C.cup 1 1 x y := by
  let f := fst A A
  let g := snd A A
  let m : A ⊗ A ⟶ A := μ[A]
  let W (ijl : K.ι × K.ι × K.ι) := f.left ⁻¹ᵁ K.U ijl.1 ⊓
    (g.left ⁻¹ᵁ K.U ijl.2.1 ⊓ m.left ⁻¹ᵁ K.U ijl.2.2)
  have hW (z : (A ⊗ A).left) : ∃ ijl, z ∈ W ijl := by
    obtain ⟨i, hi⟩ := orderedAffineCover_chart_at K (f.left z)
    obtain ⟨j, hj⟩ := orderedAffineCover_chart_at K (g.left z)
    obtain ⟨l, hl⟩ := orderedAffineCover_chart_at K (m.left z)
    exact ⟨(i, j, l), hi, hj, hl⟩
  obtain ⟨P, hP⟩ := exists_orderedAffineCover_subordinate (productGrid A K) W hW
  choose chart hchart using hP
  let F := cechPullbackOfCharts f K P (fun i => (chart i).1)
    (fun i => (hchart i).trans inf_le_left)
  let G := cechPullbackOfCharts g K P (fun i => (chart i).2.1)
    (fun i => (hchart i).trans (inf_le_right.trans inf_le_left))
  let M := cechPullbackOfCharts m K P (fun i => (chart i).2.2)
    (fun i => (hchart i).trans (inf_le_right.trans inf_le_right))
  let E := structureCech_frontBackCup_descends (X := A ⊗ A) (K := P)
  let D : CechKunneth A K P :=
    ⟨F, G, C, E, fun n => LinearEquiv.ofBijective
      (structureCechOrderedExternalCup A K P F G E n)
      (structureCech_orderedExternalCup_bijective_aux A K P F G E n),
      structureCechOrderedExternalCup_on_tensor A K P F G E⟩
  exact abelian_Cech_exteriorSquare_of_orderedKunneth A D M (abelian_Cech_addition_degreeOne A D M)

#print axioms structureCech_cup_exists_aux
#print axioms structureCech_orderedExternalCup_bijective_aux
#print axioms structureCech_cup_degreeOne_laws_aux
#print axioms abelian_Cech_degreeOne_pullbacks_aux
#print axioms abelian_Cech_degreeTwo_cup_equiv_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
