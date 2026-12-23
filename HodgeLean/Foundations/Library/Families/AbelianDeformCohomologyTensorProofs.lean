module

import HodgeLean.Foundations.Motives.CorrespondenceTensorHomotopyEquivalence
import HodgeLean.Foundations.Motives.CorrespondenceUpNatTensorSigns
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The splitting of the total tensor cohomology over the base field. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped DirectSum MonoidalCategory TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

private abbrev FieldCochain := CochainComplex (ModuleCat.{u} k) ℕ

private def fieldSection {M N : ModuleCat.{u} k} (f : M →ₗ[k] N)
    (hf : f.range = ⊤) : N →ₗ[k] M :=
  Classical.choose (f.exists_rightInverse_of_surjective hf)

private theorem fieldSection_spec {M N : ModuleCat.{u} k} (f : M →ₗ[k] N)
    (hf : f.range = ⊤) (y : N) : f (fieldSection f hf y) = y :=
  LinearMap.congr_fun (Classical.choose_spec (f.exists_rightInverse_of_surjective hf)) y

private def fieldBoundarySection (C : FieldCochain (k := k)) (i j : ℕ) :
    (C.toCycles i j).hom.range →ₗ[k] C.X i :=
  fieldSection (M := C.X i) (N := ModuleCat.of k (C.toCycles i j).hom.range)
    (C.toCycles i j).hom.rangeRestrict (LinearMap.range_rangeRestrict _)

private theorem fieldBoundarySection_spec (C : FieldCochain (k := k)) (i j : ℕ)
    (y : (C.toCycles i j).hom.range) :
    (C.toCycles i j).hom (fieldBoundarySection C i j y) = y.val :=
  congrArg Subtype.val (fieldSection_spec (M := C.X i)
    (N := ModuleCat.of k (C.toCycles i j).hom.range)
    (C.toCycles i j).hom.rangeRestrict (LinearMap.range_rangeRestrict _) y)

private theorem toCycles_val (C : FieldCochain (k := k)) (i j : ℕ) (x : C.X i) :
    (C.iCycles j).hom ((C.toCycles i j).hom x) = (C.d i j).hom x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.toCycles_i i j)) x

private def fieldCycleProjection (C : FieldCochain (k := k)) (i : ℕ) :
    C.X i →ₗ[k] C.X i :=
  LinearMap.id - (fieldBoundarySection C i (i + 1)).comp (C.toCycles i (i + 1)).hom.rangeRestrict

private def fieldCycleRetract (C : FieldCochain (k := k)) (i : ℕ) : C.X i ⟶ C.cycles i :=
  C.liftCycles (ModuleCat.ofHom (fieldCycleProjection C i)) (i + 1) (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)) (by
    apply ModuleCat.hom_ext
    ext x
    change (C.d i (i + 1)).hom
      (x - fieldBoundarySection C i (i + 1) ((C.toCycles i (i + 1)).hom.rangeRestrict x)) = 0
    rw [map_sub, ← toCycles_val C i (i + 1) (fieldBoundarySection C i (i + 1) _),
      fieldBoundarySection_spec]
    change (C.d i (i + 1)).hom x - (C.iCycles (i + 1)).hom ((C.toCycles i (i + 1)).hom x) = 0
    rw [toCycles_val, sub_self])

private theorem fieldCycleRetract_val (C : FieldCochain (k := k)) (i : ℕ) (x : C.X i) :
    (C.iCycles i).hom ((fieldCycleRetract C i).hom x) = fieldCycleProjection C i x :=
  have h : fieldCycleRetract C i ≫ C.iCycles i = ModuleCat.ofHom (fieldCycleProjection C i) := by
    rw [fieldCycleRetract, liftCycles_i]
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

private theorem fieldCycleRetract_iCycles (C : FieldCochain (k := k)) (i : ℕ) :
    C.iCycles i ≫ fieldCycleRetract C i = 𝟙 _ := by
  apply (cancel_mono (C.iCycles i)).mp
  apply ModuleCat.hom_ext
  ext x
  change (C.iCycles i).hom ((fieldCycleRetract C i).hom ((C.iCycles i).hom x)) =
    (C.iCycles i).hom x
  have h : (C.toCycles i (i + 1)).hom.rangeRestrict ((C.iCycles i).hom x) = 0 := by
    apply Subtype.ext
    apply (ModuleCat.mono_iff_injective (C.iCycles (i + 1))).mp inferInstance
    change (C.iCycles (i + 1)).hom ((C.toCycles i (i + 1)).hom ((C.iCycles i).hom x)) =
      (C.iCycles (i + 1)).hom 0
    rw [toCycles_val, map_zero]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.iCycles_d i (i + 1))) x
  rw [fieldCycleRetract_val]
  change (C.iCycles i).hom x - fieldBoundarySection C i (i + 1)
    ((C.toCycles i (i + 1)).hom.rangeRestrict ((C.iCycles i).hom x)) = _
  rw [h, map_zero, sub_zero]

private def fieldClassSection (C : FieldCochain (k := k)) (i : ℕ) : C.homology i ⟶ C.cycles i :=
  ModuleCat.ofHom (fieldSection (C.homologyπ i).hom
    ((ModuleCat.epi_iff_range_eq_top (C.homologyπ i)).mp inferInstance))

private theorem fieldClassSection_π (C : FieldCochain (k := k)) (i : ℕ) :
    fieldClassSection C i ≫ C.homologyπ i = 𝟙 _ := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => fieldSection_spec (C.homologyπ i).hom
    ((ModuleCat.epi_iff_range_eq_top (C.homologyπ i)).mp inferInstance) x

private abbrev fieldHomologyComplex (C : FieldCochain (k := k)) : FieldCochain (k := k) where
  X i := C.homology i
  d _ _ := 0
  shape _ _ _ := rfl

private def fieldHomologyProjection (C : FieldCochain (k := k)) : C ⟶ fieldHomologyComplex C where
  f i := fieldCycleRetract C i ≫ C.homologyπ i
  comm' i j _ := by
    change _ ≫ (0 : C.homology i ⟶ C.homology j) =
      C.d i j ≫ fieldCycleRetract C j ≫ C.homologyπ j
    rw [comp_zero, ← C.toCycles_i i j, Category.assoc, ← Category.assoc (C.iCycles j),
      fieldCycleRetract_iCycles, Category.id_comp, C.toCycles_comp_homologyπ]

private def fieldHomologyInclusion (C : FieldCochain (k := k)) : fieldHomologyComplex C ⟶ C where
  f i := fieldClassSection C i ≫ C.iCycles i
  comm' i j _ := by
    change (fieldClassSection C i ≫ C.iCycles i) ≫ C.d i j = (0 : C.homology i ⟶ C.homology j) ≫ _
    rw [Category.assoc, C.iCycles_d, comp_zero, zero_comp]

private theorem fieldBoundary_range (C : FieldCochain (k := k)) (j i : ℕ)
    (hj : (ComplexShape.up ℕ).prev i = j) :
    (C.toCycles j i).hom.range = (C.homologyπ i).hom.ker := by
  let S := ShortComplex.mk _ _ (C.toCycles_comp_homologyπ j i)
  exact (S.moduleCat_exact_iff_range_eq_ker).mp
    (S.exact_of_g_is_cokernel (C.homologyIsCokernel j i hj))

private def fieldBoundaryPart (C : FieldCochain (k := k)) (j i : ℕ)
    (hj : (ComplexShape.up ℕ).prev i = j) :
    C.cycles i →ₗ[k] (C.toCycles j i).hom.range :=
  (LinearMap.id - (fieldClassSection C i).hom.comp (C.homologyπ i).hom).codRestrict _ (fun x => by
    rw [fieldBoundary_range C j i hj, LinearMap.mem_ker]
    change (C.homologyπ i).hom (x - (fieldClassSection C i).hom ((C.homologyπ i).hom x)) = 0
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (fieldClassSection_π C i))
      ((C.homologyπ i).hom x)
    change (C.homologyπ i).hom ((fieldClassSection C i).hom ((C.homologyπ i).hom x)) =
      (C.homologyπ i).hom x at h
    rw [map_sub, h, sub_self])

private def fieldContraction (C : FieldCochain (k := k)) (j i : ℕ)
    (hj : (ComplexShape.up ℕ).prev i = j) : C.X i ⟶ C.X j :=
  ModuleCat.ofHom ((fieldBoundarySection C j i).comp
    ((fieldBoundaryPart C j i hj).comp (fieldCycleRetract C i).hom))

private theorem fieldContraction_prevD (C : FieldCochain (k := k)) (j i : ℕ)
    (hj : (ComplexShape.up ℕ).prev i = j) (x : C.X i) :
    (C.d j i).hom ((fieldContraction C j i hj).hom x) =
      fieldCycleProjection C i x -
        (C.iCycles i).hom ((fieldClassSection C i).hom
          ((C.homologyπ i).hom ((fieldCycleRetract C i).hom x))) := by
  rw [← toCycles_val C]
  change (C.iCycles i).hom ((C.toCycles j i).hom
    (fieldBoundarySection C j i (fieldBoundaryPart C j i hj ((fieldCycleRetract C i).hom x)))) = _
  rw [fieldBoundarySection_spec]
  change (C.iCycles i).hom ((fieldCycleRetract C i).hom x -
    (fieldClassSection C i).hom ((C.homologyπ i).hom ((fieldCycleRetract C i).hom x))) = _
  rw [map_sub, fieldCycleRetract_val]

private theorem fieldContraction_dNext (C : FieldCochain (k := k)) (i : ℕ) (x : C.X i) :
    (fieldContraction C i (i + 1) (ComplexShape.prev_eq' _ (ComplexShape.up_mk _ _ rfl))).hom ((C.d i (i + 1)).hom x) =
      fieldBoundarySection C i (i + 1) ((C.toCycles i (i + 1)).hom.rangeRestrict x) := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (fieldCycleRetract_iCycles C (i + 1))) ((C.toCycles i (i + 1)).hom x)
  change (fieldCycleRetract C (i + 1)).hom
    ((C.iCycles (i + 1)).hom ((C.toCycles i (i + 1)).hom x)) = _ at h
  rw [toCycles_val] at h
  change fieldBoundarySection C i (i + 1)
      (fieldBoundaryPart C i (i + 1) (ComplexShape.prev_eq' _ (ComplexShape.up_mk _ _ rfl))
        ((fieldCycleRetract C (i + 1)).hom ((C.d i (i + 1)).hom x))) = _
  rw [h]
  congr 1
  apply Subtype.ext
  have hz := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.toCycles_comp_homologyπ i (i + 1))) x
  change (C.homologyπ (i + 1)).hom ((C.toCycles i (i + 1)).hom x) = 0 at hz
  change (C.toCycles i (i + 1)).hom x -
    (fieldClassSection C (i + 1)).hom ((C.homologyπ (i + 1)).hom ((C.toCycles i (i + 1)).hom x)) = _
  rw [hz, map_zero, sub_zero]
  rfl

private def fieldHomologyHomotopy (C : FieldCochain (k := k)) :
    Homotopy (𝟙 C) (fieldHomologyProjection C ≫ fieldHomologyInclusion C) where
  hom i j := if h : j + 1 = i then by
    subst i
    exact fieldContraction C j (j + 1) (ComplexShape.prev_eq' _ (ComplexShape.up_mk _ _ rfl))
    else 0
  zero i j hij := dif_neg hij
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl)]
    cases i with
    | zero =>
      have hrel (j : ℕ) : ¬ (ComplexShape.up ℕ).Rel j 0 := Nat.succ_ne_zero j
      rw [prevD_eq_zero _ 0 (hrel _), dif_pos rfl]
      apply ModuleCat.hom_ext
      ext x
      have h := fieldContraction_prevD C 0 0 (ComplexShape.prev_eq_self' _ 0 hrel) x
      rw [C.shape 0 0 (hrel 0)] at h
      change (0 : C.X 0) = _ at h
      let hj := ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl)
      change x = (fieldContraction C 0 1 hj).hom ((C.d 0 1).hom x) + 0 +
        (C.iCycles 0).hom ((fieldClassSection C 0).hom
          ((C.homologyπ 0).hom ((fieldCycleRetract C 0).hom x)))
      rw [add_zero]
      calc
        x = fieldBoundarySection C 0 1 ((C.toCycles 0 1).hom.rangeRestrict x) +
            fieldCycleProjection C 0 x := by
          let y := fieldBoundarySection C 0 1 ((C.toCycles 0 1).hom.rangeRestrict x)
          change x = y + (x - y)
          rw [add_comm y, sub_add_cancel]
        _ = _ := congrArg₂ (· + ·) (fieldContraction_dNext C 0 x).symm (sub_eq_zero.mp h.symm)
    | succ i =>
      rw [prevD_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl),
        dif_pos rfl, dif_pos rfl]
      apply ModuleCat.hom_ext
      ext x
      let hi := ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk i (i + 1) rfl)
      let hj := ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk (i + 1) (i + 2) rfl)
      let repr := (C.iCycles (i + 1)).hom ((fieldClassSection C (i + 1)).hom
        ((C.homologyπ (i + 1)).hom ((fieldCycleRetract C (i + 1)).hom x)))
      change x = (fieldContraction C (i + 1) (i + 2) hj).hom ((C.d (i + 1) (i + 2)).hom x) +
        (C.d i (i + 1)).hom ((fieldContraction C i (i + 1) hi).hom x) + repr
      calc
        x = fieldBoundarySection C (i + 1) (i + 2) ((C.toCycles (i + 1) (i + 2)).hom.rangeRestrict x) +
            (fieldCycleProjection C (i + 1) x - repr) + repr := by
          let y := fieldBoundarySection C (i + 1) (i + 2) ((C.toCycles (i + 1) (i + 2)).hom.rangeRestrict x)
          change x = y + (x - y - repr) + repr
          rw [add_assoc y, sub_add_cancel, add_comm y, sub_add_cancel]
        _ = _ := congrArg (· + repr) (congrArg₂ (· + ·)
          (fieldContraction_dNext C (i + 1) x).symm (fieldContraction_prevD C i (i + 1) hi x).symm)

private def fieldHomologyHomotopyEquiv (C : FieldCochain (k := k)) :
    HomotopyEquiv C (fieldHomologyComplex C) where
  hom := fieldHomologyProjection C
  inv := fieldHomologyInclusion C
  homotopyHomInvId := (fieldHomologyHomotopy C).symm
  homotopyInvHomId := Homotopy.ofEq (by
    apply HomologicalComplex.hom_ext
    intro i
    change (fieldClassSection C i ≫ C.iCycles i) ≫ fieldCycleRetract C i ≫ C.homologyπ i = 𝟙 _
    rw [Category.assoc, ← Category.assoc (C.iCycles i), fieldCycleRetract_iCycles,
      Category.id_comp, fieldClassSection_π])

open HomologicalComplex CategoryTheory.MonoidalCategory in
private theorem cochainTensor_d (C D : CochainComplex (ModuleCat.{u} k) ℕ) (a b : ℕ) :
    ιTensorObj C D a b (a + b) rfl ≫ (HomologicalComplex.tensorObj C D).d (a + b) (a + b + 1) =
      (C.d a (a + 1) ▷ D.X b) ≫ ιTensorObj C D (a + 1) b (a + b + 1) (by omega) +
        ((-1 : ℤ) ^ a) •
          (C.X a ◁ D.d b (b + 1) ≫ ιTensorObj C D a (b + 1) (a + b + 1) (by omega)) := by
  have ha : (ComplexShape.up ℕ).Rel a (a + 1) := rfl
  have hb : (ComplexShape.up ℕ).Rel b (b + 1) := rfl
  have hl : (a + 1) + b = a + b + 1 := by omega
  have hr : a + (b + 1) = a + b + 1 := by omega
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ ha b _ hl, mapBifunctor.d₂_eq _ _ _ _ a hb _ hr]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ) ^ a) • _ = _
  simp only [one_smul, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] <;> rfl

open HomologicalComplex CategoryTheory.MonoidalCategory in
private def tensorCochainCycles (C D : CochainComplex (ModuleCat.{u} k) ℕ) (a b : ℕ) :
    C.cycles a ⊗ D.cycles b ⟶ (HomologicalComplex.tensorObj C D).cycles (a + b) :=
  (HomologicalComplex.tensorObj C D).liftCycles
    ((C.iCycles a ⊗ₘ D.iCycles b) ≫ ιTensorObj C D a b (a + b) rfl)
    (a + b + 1) (ComplexShape.next_eq' (c := ComplexShape.up ℕ) rfl) (by
      rw [Category.assoc, cochainTensor_d]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      have hx : (C.d a (a + 1)).hom ((C.iCycles a).hom x) = 0 :=
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (C.iCycles_d a (a + 1))) x
      have hy : (D.d b (b + 1)).hom ((D.iCycles b).hom y) = 0 :=
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (D.iCycles_d b (b + 1))) y
      change
        (ιTensorObj C D (a + 1) b (a + b + 1) (by omega)).hom
            ((C.d a (a + 1)).hom ((C.iCycles a).hom x) ⊗ₜ[k] (D.iCycles b).hom y) +
          ((-1 : ℤ) ^ a) • (ιTensorObj C D a (b + 1) (a + b + 1) (by omega)).hom
            ((C.iCycles a).hom x ⊗ₜ[k] (D.d b (b + 1)).hom ((D.iCycles b).hom y)) = 0
      simp only [hx, hy, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero,
        smul_zero, add_zero])

open HomologicalComplex CategoryTheory.MonoidalCategory in
private theorem tensorCochainCycles_val (C D : CochainComplex (ModuleCat.{u} k) ℕ) (a b : ℕ)
    (x : C.cycles a) (y : D.cycles b) :
    ((HomologicalComplex.tensorObj C D).iCycles (a + b)).hom
        ((tensorCochainCycles C D a b).hom (x ⊗ₜ[k] y)) =
      (ιTensorObj C D a b (a + b) rfl).hom ((C.iCycles a).hom x ⊗ₜ[k] (D.iCycles b).hom y) := by
  change (tensorCochainCycles C D a b ≫ _).hom (x ⊗ₜ[k] y) = _
  rw [tensorCochainCycles, liftCycles_i] <;> rfl

private theorem fieldHomologyProjection_on_cycles (C : FieldCochain (k := k)) (i : ℕ) :
    C.iCycles i ≫ (fieldHomologyProjection C).f i = C.homologyπ i := by
  change C.iCycles i ≫ fieldCycleRetract C i ≫ C.homologyπ i = C.homologyπ i
  rw [← Category.assoc, fieldCycleRetract_iCycles, Category.id_comp]

open CategoryTheory.MonoidalCategory in
private abbrev fieldTensorModel (C D : FieldCochain (k := k)) :=
  HomologicalComplex.tensorObj (fieldHomologyComplex C) (fieldHomologyComplex D)

open CategoryTheory.MonoidalCategory in
private def fieldTensorHomotopyEquiv (C D : FieldCochain (k := k)) :
    HomotopyEquiv (HomologicalComplex.tensorObj C D) (fieldTensorModel C D) :=
  HodgeLean.Foundations.Motives.tensorComplexHomotopyEquiv
    (curriedTensor (ModuleCat k)) (ComplexShape.up ℕ)
      (fieldHomologyHomotopyEquiv C) (fieldHomologyHomotopyEquiv D)

open CategoryTheory.MonoidalCategory in
private theorem fieldTensorModel_d (C D : FieldCochain (k := k)) (i j : ℕ) :
    (fieldTensorModel C D).d i j = 0 := by
  by_cases h : (ComplexShape.up ℕ).Rel i j
  · obtain rfl : i + 1 = j := h
    apply mapBifunctor.hom_ext
    intro a b hab
    change a + b = i at hab
    subst i
    rw [cochainTensor_d, comp_zero]
    simp only [fieldHomologyComplex, MonoidalPreadditive.zero_whiskerRight,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, smul_zero, add_zero]
  · exact (fieldTensorModel C D).shape i j h

private def zeroDifferentialHomologyIso (C : FieldCochain (k := k)) (h : ∀ i j, C.d i j = 0)
    (n : ℕ) : C.homology n ≅ C.X n :=
  (C.isoHomologyπ _ n rfl (h _ _)).symm ≪≫ C.iCyclesIso n _ rfl (h _ _)

@[reassoc]
private theorem zeroDifferentialHomologyIso_π (C : FieldCochain (k := k))
    (h : ∀ i j, C.d i j = 0) (n : ℕ) :
    C.homologyπ n ≫ (zeroDifferentialHomologyIso C h n).hom = C.iCycles n := by
  change C.homologyπ n ≫ (C.isoHomologyπ _ n rfl (h _ _)).inv ≫ C.iCycles n = _
  rw [C.isoHomologyπ_hom_inv_id_assoc]

private abbrev cohomologyBidegrees (C D : FieldCochain (k := k)) (n : ℕ) :=
  ModuleCat.of k (⨁ ij : {p : ℕ × ℕ // p.1 + p.2 = n},
    C.homology ij.val.1 ⊗[k] D.homology ij.val.2)

private abbrev cohomologyBidegreeLof (C D : FieldCochain (k := k)) (a b n : ℕ) (h : a + b = n) :=
  DirectSum.lof k {p : ℕ × ℕ // p.1 + p.2 = n}
    (fun ij => C.homology ij.val.1 ⊗[k] D.homology ij.val.2) ⟨(a, b), h⟩

open CategoryTheory.MonoidalCategory in
private def fieldTensorModelToBidegrees (C D : FieldCochain (k := k)) (n : ℕ) :
    (fieldTensorModel C D).X n ⟶ cohomologyBidegrees C D n :=
  mapBifunctorDesc fun a b h => ModuleCat.ofHom (cohomologyBidegreeLof C D a b n h)

open CategoryTheory.MonoidalCategory in
@[reassoc]
private theorem fieldTensorModelToBidegrees_ι (C D : FieldCochain (k := k))
    (a b n : ℕ) (h : a + b = n) :
    ιTensorObj (fieldHomologyComplex C) (fieldHomologyComplex D) a b n h ≫
      fieldTensorModelToBidegrees C D n = ModuleCat.ofHom (cohomologyBidegreeLof C D a b n h) :=
  ι_mapBifunctorDesc _ a b h

open CategoryTheory.MonoidalCategory in
private def bidegreesToFieldTensorModel (C D : FieldCochain (k := k)) (n : ℕ) :
    cohomologyBidegrees C D n ⟶ (fieldTensorModel C D).X n :=
  ModuleCat.ofHom (DirectSum.toModule k _ _ fun ij =>
    (ιTensorObj (fieldHomologyComplex C) (fieldHomologyComplex D)
      ij.val.1 ij.val.2 n ij.property).hom)

open CategoryTheory.MonoidalCategory in
@[reassoc]
private theorem bidegreesToFieldTensorModel_lof (C D : FieldCochain (k := k))
    (a b n : ℕ) (h : a + b = n) :
    ModuleCat.ofHom (cohomologyBidegreeLof C D a b n h) ≫ bidegreesToFieldTensorModel C D n =
      ιTensorObj (fieldHomologyComplex C) (fieldHomologyComplex D) a b n h := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let f (ij : {p : ℕ × ℕ // p.1 + p.2 = n}) :
      C.homology ij.val.1 ⊗[k] D.homology ij.val.2 →ₗ[k] (fieldTensorModel C D).X n :=
    (ιTensorObj (fieldHomologyComplex C) (fieldHomologyComplex D)
      ij.val.1 ij.val.2 n ij.property).hom
  exact DirectSum.toModule_lof k (φ := f) ⟨(a, b), h⟩ x

open CategoryTheory.MonoidalCategory in
private def fieldTensorModelIso (C D : FieldCochain (k := k)) (n : ℕ) :
    (fieldTensorModel C D).X n ≅ cohomologyBidegrees C D n where
  hom := fieldTensorModelToBidegrees C D n
  inv := bidegreesToFieldTensorModel C D n
  hom_inv_id := by
    apply mapBifunctor.hom_ext
    intro a b h
    rw [fieldTensorModelToBidegrees_ι_assoc, bidegreesToFieldTensorModel_lof, Category.comp_id]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    rintro ⟨⟨a, b⟩, h⟩
    exact congrArg ModuleCat.Hom.hom (show ModuleCat.ofHom (cohomologyBidegreeLof C D a b n h) ≫
        bidegreesToFieldTensorModel C D n ≫ fieldTensorModelToBidegrees C D n =
        ModuleCat.ofHom (cohomologyBidegreeLof C D a b n h) ≫ 𝟙 _ from by
      rw [bidegreesToFieldTensorModel_lof_assoc, fieldTensorModelToBidegrees_ι, Category.comp_id])

private def fieldTensorCohomologyIso (C D : FieldCochain (k := k)) (n : ℕ) :
    (HomologicalComplex.tensorObj C D).homology n ≅ cohomologyBidegrees C D n :=
  (fieldTensorHomotopyEquiv C D).toHomologyIso n ≪≫
    zeroDifferentialHomologyIso (fieldTensorModel C D) (fieldTensorModel_d C D) n ≪≫
    fieldTensorModelIso C D n

open CategoryTheory.MonoidalCategory in
private theorem fieldTensorCohomologyIso_on_tmul (C D : FieldCochain (k := k)) (a b : ℕ)
    (x : C.cycles a) (y : D.cycles b) :
    (fieldTensorCohomologyIso C D (a + b)).hom.hom
      (((HomologicalComplex.tensorObj C D).homologyπ (a + b)).hom
        ((tensorCochainCycles C D a b).hom (x ⊗ₜ[k] y))) =
      cohomologyBidegreeLof C D a b (a + b) rfl ((C.homologyπ a).hom x ⊗ₜ[k] (D.homologyπ b).hom y) := by
  let F := (fieldTensorHomotopyEquiv C D).hom
  let n := a + b
  let z := (tensorCochainCycles C D a b).hom (x ⊗ₜ[k] y)
  have h :
      (HomologicalComplex.tensorObj C D).homologyπ n ≫ (fieldTensorCohomologyIso C D n).hom =
      (HomologicalComplex.tensorObj C D).iCycles n ≫ F.f n ≫ fieldTensorModelToBidegrees C D n := by
    change _ ≫ homologyMap F n ≫ (zeroDifferentialHomologyIso _ _ n).hom ≫
      fieldTensorModelToBidegrees C D n = _
    rw [homologyπ_naturality_assoc, zeroDifferentialHomologyIso_π_assoc, cyclesMap_i_assoc]
  change ((_ ≫ (fieldTensorCohomologyIso C D n).hom).hom z) = _
  rw [h]
  change (F.f n ≫ fieldTensorModelToBidegrees C D n).hom
    (((HomologicalComplex.tensorObj C D).iCycles n).hom z) = _
  rw [show ((HomologicalComplex.tensorObj C D).iCycles n).hom z =
    (ιTensorObj C D a b n rfl).hom ((C.iCycles a).hom x ⊗ₜ[k] (D.iCycles b).hom y) from
      tensorCochainCycles_val C D a b x y]
  change (ιTensorObj C D a b n rfl ≫ F.f n ≫ fieldTensorModelToBidegrees C D n).hom
    ((C.iCycles a).hom x ⊗ₜ[k] (D.iCycles b).hom y) = _
  change (ιTensorObj C D a b n rfl ≫
    (mapBifunctorMap (fieldHomologyProjection C) (fieldHomologyProjection D)
      (curriedTensor (ModuleCat k)) (ComplexShape.up ℕ)).f n ≫ _).hom _ = _
  rw [ι_mapBifunctorMap_assoc, fieldTensorModelToBidegrees_ι]
  change cohomologyBidegreeLof C D a b (a + b) rfl
    (LinearMap.lTensor _ ((fieldHomologyProjection D).f b).hom
      (LinearMap.rTensor _ ((fieldHomologyProjection C).f a).hom
        ((C.iCycles a).hom x ⊗ₜ[k] (D.iCycles b).hom y))) = _
  rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  change cohomologyBidegreeLof C D a b (a + b) rfl
      (((C.iCycles a ≫ (fieldHomologyProjection C).f a).hom x) ⊗ₜ[k]
        ((D.iCycles b ≫ (fieldHomologyProjection D).f b).hom y)) = _
  rw [fieldHomologyProjection_on_cycles, fieldHomologyProjection_on_cycles]

#print axioms fieldHomologyHomotopyEquiv
#print axioms fieldTensorCohomologyIso_on_tmul

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
