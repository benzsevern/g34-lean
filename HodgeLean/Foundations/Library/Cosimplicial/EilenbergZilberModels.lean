module

import HodgeLean.Foundations.Motives.CorrespondenceTensorHomotopyEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Chains on posets and the standard simplex models for Eilenberg–Zilber. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped DirectSum MonoidalCategory TensorProduct

namespace HodgeLean.Foundations.Library.Cosimplicial

universe u v

variable {k : Type u} [Field k]

variable {S : Type v} [PartialOrder S]

@[expose] public abbrev simplexModelChains (R : Type u) [Zero R] (S : Type v) [PartialOrder S] (n : ℕ) :=
  (Fin (n + 1) →o S) →₀ R

private def simplexModelFace {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 2) →o S) :
    Fin (n + 1) →o S :=
  x.comp (Fin.succAboveOrderEmb i).toOrderHom

private def simplexModelPrepend [OrderBot S] {n : ℕ} (x : Fin (n + 1) →o S) :
    Fin (n + 2) →o S where
  toFun := Fin.cons ⊥ x
  monotone' := by
    intro i j hij
    revert hij
    refine Fin.cases (fun _ => ?_) (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact bot_le
    · refine Fin.cases (fun hij => ?_) (fun j hij => ?_) j
      · have h : i.val + 1 ≤ 0 := hij
        omega
      · exact x.monotone (Fin.succ_le_succ_iff.mp hij)

private theorem simplexModelFace_zero_prepend [OrderBot S] {n : ℕ}
    (x : Fin (n + 1) →o S) :
    simplexModelFace 0 (simplexModelPrepend x) = x := by
  ext j
  change Fin.cons (α := fun _ => S) ⊥ x (Fin.succAbove 0 j) = x j
  simp only [Fin.succAbove_zero, Fin.cons_succ]

private theorem simplexModelFace_succAbove_succ {n : ℕ} (i : Fin (n + 2))
    (j : Fin (n + 1)) :
    i.succ.succAbove j.succ = (i.succAbove j).succ := by
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt i j h,
      Fin.succAbove_of_castSucc_lt i.succ j.succ (Fin.succ_lt_succ_iff.mpr h)]
    rfl
  · have hi := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc i j hi,
      Fin.succAbove_of_le_castSucc i.succ j.succ (Fin.succ_le_succ_iff.mpr hi)]

private theorem simplexModelFace_prepend_succ [OrderBot S] {n : ℕ}
    (i : Fin (n + 2)) (x : Fin (n + 2) →o S) :
    simplexModelFace i.succ (simplexModelPrepend x) =
      simplexModelPrepend (simplexModelFace i x) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · change Fin.cons (α := fun _ => S) ⊥ x (i.succ.succAbove 0) =
      Fin.cons (α := fun _ => S) ⊥ (simplexModelFace i x) 0
    simp only [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i), Fin.cons_zero]
  · change Fin.cons (α := fun _ => S) ⊥ x (i.succ.succAbove j.succ) =
      Fin.cons (α := fun _ => S) ⊥ (simplexModelFace i x) j.succ
    rw [simplexModelFace_succAbove_succ, Fin.cons_succ, Fin.cons_succ]
    rfl

private def simplexModelBoundary (n : ℕ) :
    simplexModelChains k S (n + 1) →ₗ[k] simplexModelChains k S n :=
  ∑ i : Fin (n + 2), (-1 : k) ^ i.val • Finsupp.lmapDomain k k (simplexModelFace i)

private def simplexModelPushforward {S' : Type*} [PartialOrder S']
    (f : S →o S') (n : ℕ) : simplexModelChains k S n →ₗ[k] simplexModelChains k S' n :=
  Finsupp.lmapDomain k k (fun x => f.comp x)

private theorem simplexModelPushforward_single {S' : Type*} [PartialOrder S']
    (f : S →o S') {n : ℕ} (x : Fin (n + 1) →o S) (a : k) :
    simplexModelPushforward f n (Finsupp.single x a) = Finsupp.single (f.comp x) a :=
  Finsupp.mapDomain_single

/-- Postcomposition by a monotone map commutes with the alternating boundary
because each face is given by precomposition. -/
private theorem simplexModelPushforward_boundary {S' : Type*} [PartialOrder S']
    (f : S →o S') (n : ℕ) :
    (simplexModelBoundary (k := k) n).comp (simplexModelPushforward f (n + 1)) =
      (simplexModelPushforward f n).comp (simplexModelBoundary n) := by
  apply Finsupp.lhom_ext
  intro x a
  simp only [LinearMap.comp_apply, simplexModelBoundary, LinearMap.sum_apply,
    LinearMap.smul_apply, simplexModelPushforward_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, map_sum, map_smul] <;> rfl

private def simplexModelContraction [OrderBot S] (n : ℕ) :
    simplexModelChains k S n →ₗ[k] simplexModelChains k S (n + 1) :=
  Finsupp.lmapDomain k k simplexModelPrepend

/-- Prepending the least vertex contracts the free alternating chains in positive
degrees. Taking the vertex poset to be a product gives the two-simplex models. -/
private theorem simplexModel_contraction [OrderBot S] (n : ℕ) :
    (simplexModelBoundary (k := k) (S := S) (n + 1)).comp (simplexModelContraction (n + 1)) +
      (simplexModelContraction n).comp (simplexModelBoundary n) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro x a
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    simplexModelBoundary, simplexModelContraction, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, simplexModelFace_zero_prepend]
  have hs :
      (∑ i : Fin (n + 2), (-1 : k) ^ i.succ.val •
          Finsupp.single (simplexModelFace i.succ (simplexModelPrepend x)) a) =
        ∑ i : Fin (n + 2), -((-1 : k) ^ i.val •
          Finsupp.single (simplexModelPrepend (simplexModelFace i x)) a) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, simplexModelFace_prepend_succ]
  rw [hs, Finset.sum_neg_distrib, add_assoc, neg_add_cancel, add_zero]

private def simplexModelAugmentation : simplexModelChains k S 0 →ₗ[k] k :=
  Finsupp.lsum k (fun _ => LinearMap.id)

private def simplexModelBaseVertex [OrderBot S] : Fin 1 →o S :=
  ⟨fun _ => ⊥, monotone_const⟩

/-- In degree zero the contraction leaves the augmentation at the least vertex. -/
private theorem simplexModel_contraction_zero [OrderBot S] :
    (simplexModelBoundary (k := k) (S := S) 0).comp (simplexModelContraction 0) +
      (Finsupp.lsingle simplexModelBaseVertex).comp simplexModelAugmentation = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro x a
  have hLast : simplexModelFace (1 : Fin (0 + 2)) (simplexModelPrepend x) =
      simplexModelBaseVertex := by
    ext j
    have hj : j = 0 := Fin.ext (by
      have hj' : j.val < 1 := j.isLt
      omega)
    subst j
    rfl
  have hOne : (1 : Fin (0 + 2)).val = 1 := rfl
  have hSum (f : Fin (0 + 2) → simplexModelChains k S 0) :
      ∑ i, f i = f 0 + f 1 :=
    Fin.sum_univ_two f
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    simplexModelBoundary, simplexModelContraction, simplexModelAugmentation, LinearMap.sum_apply,
    LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.lsum_single,
    Finsupp.lsingle_apply, hSum, Fin.val_zero, pow_zero, one_smul,
    simplexModelFace_zero_prepend, hLast, hOne, pow_one, neg_one_smul, add_assoc,
    neg_add_cancel, add_zero]

@[expose] public def simplexModelSimplicial (k : Type u) [Field k] (S : Type v) [PartialOrder S] :
    SimplicialObject (ModuleCat.{max u v} k) where
  obj n := ModuleCat.of k (simplexModelChains k S n.unop.len)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain k k (fun x => x.comp f.unop.toOrderHom))
  map_id n := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x a
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_id, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, LinearMap.id_apply]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x a
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

@[expose] public abbrev simplexModelComplex (k : Type u) [Field k] (S : Type v) [PartialOrder S] :
    ChainComplex (ModuleCat.{max u v} k) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (simplexModelSimplicial k S)

private theorem simplexModelComplex_d (n : ℕ) :
    ((simplexModelComplex k S).d (n + 1) n).hom = simplexModelBoundary n := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  simp only [AlgebraicTopology.AlternatingFaceMapComplex.objD, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, simplexModelBoundary]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

public def simplexModelChainMap {S' : Type v} [PartialOrder S'] (f : S →o S') :
    simplexModelComplex k S ⟶ simplexModelComplex k S' where
  f n := ModuleCat.ofHom (simplexModelPushforward f n)
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    apply ModuleCat.hom_ext
    change (((simplexModelComplex k S').d (j + 1) j).hom).comp
        (simplexModelPushforward f (j + 1)) =
      (simplexModelPushforward f j).comp (((simplexModelComplex k S).d (j + 1) j).hom)
    rw [simplexModelComplex_d, simplexModelComplex_d]
    exact simplexModelPushforward_boundary f j

private theorem simplexModelBoundary_aug :
    (simplexModelAugmentation (k := k) (S := S)).comp (simplexModelBoundary 0) = 0 := by
  apply Finsupp.lhom_ext
  intro x a
  have hSum (f : Fin (0 + 2) → k) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
  have hOne : (1 : Fin (0 + 2)).val = 1 := rfl
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, simplexModelBoundary,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, simplexModelAugmentation, Finsupp.lsum_single,
    LinearMap.id_apply, hSum, Fin.val_zero, hOne, pow_zero, pow_one, one_smul,
    neg_one_smul, add_neg_cancel]

variable {T : Type} [PartialOrder T]

private def simplexModelChainAugmentation :
    simplexModelComplex k T ⟶ (ChainComplex.single₀ _).obj (ModuleCat.of k k) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom simplexModelAugmentation, by
      apply ModuleCat.hom_ext
      change simplexModelAugmentation.comp (((simplexModelComplex k T).d (0 + 1) 0).hom) = 0
      rw [simplexModelComplex_d]
      exact simplexModelBoundary_aug⟩

private def simplexModelChainBaseVertex [OrderBot T] :
    (ChainComplex.single₀ _).obj (ModuleCat.of k k) ⟶ simplexModelComplex k T :=
  (ChainComplex.fromSingle₀Equiv _ _).symm (ModuleCat.ofHom (Finsupp.lsingle simplexModelBaseVertex))

private theorem simplexModelChainAugmentation_f_zero :
    (simplexModelChainAugmentation (k := k) (T := T)).f 0 =
      ModuleCat.ofHom (simplexModelAugmentation (k := k) (S := T)) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private theorem simplexModelChainBaseVertex_f_zero [OrderBot T] :
    (simplexModelChainBaseVertex (k := k) (T := T)).f 0 =
      ModuleCat.ofHom (Finsupp.lsingle (simplexModelBaseVertex (S := T))) :=
  ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _

private theorem simplexModelChainBaseVertex_f_succ [OrderBot T] (n : ℕ) :
    (simplexModelChainBaseVertex (k := k) (T := T)).f (n + 1) = 0 :=
  ChainComplex.fromSingle₀Equiv_symm_apply_f_succ _ n

private def simplexModelChainContraction [OrderBot T] (i j : ℕ) :
    (simplexModelComplex k T).X i ⟶ (simplexModelComplex k T).X j :=
  if h : i + 1 = j then by
    subst j
    exact ModuleCat.ofHom (simplexModelContraction i)
  else 0

private theorem simplexModelChainContraction_succ [OrderBot T] (i : ℕ) :
    simplexModelChainContraction (k := k) (T := T) i (i + 1) =
      ModuleCat.ofHom (simplexModelContraction (k := k) (S := T) i) := by
  unfold simplexModelChainContraction
  rw [dif_pos (rfl : i + 1 = i + 1)]

set_option maxHeartbeats 400000 in
private def simplexModelChainHomotopy [OrderBot T] :
    Homotopy (𝟙 (simplexModelComplex k T))
      (simplexModelChainAugmentation ≫ simplexModelChainBaseVertex) where
  hom := simplexModelChainContraction
  zero := fun i j h => dif_neg h
  comm := by
    intro i
    rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl),
      simplexModelChainContraction_succ, HomologicalComplex.id_f, HomologicalComplex.comp_f]
    cases i with
    | zero =>
      have hNext : ¬(ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
        intro h
        change (ComplexShape.down ℕ).next 0 + 1 = 0 at h
        omega
      rw [dNext_eq_zero _ _ hNext, zero_add,
        simplexModelChainAugmentation_f_zero, simplexModelChainBaseVertex_f_zero]
      apply ModuleCat.hom_ext
      change LinearMap.id =
        (((simplexModelComplex k T).d (0 + 1) 0).hom).comp (simplexModelContraction 0) +
          (Finsupp.lsingle simplexModelBaseVertex).comp simplexModelAugmentation
      rw [simplexModelComplex_d]
      exact (simplexModel_contraction_zero (k := k) (S := T)).symm
    | succ n =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
        simplexModelChainContraction_succ, simplexModelChainBaseVertex_f_succ, comp_zero, add_zero]
      apply ModuleCat.hom_ext
      let lower : simplexModelChains k T (n + 1) →ₗ[k] simplexModelChains k T n :=
        ((simplexModelComplex k T).d (n + 1) n).hom
      let upper : simplexModelChains k T (n + 1 + 1) →ₗ[k] simplexModelChains k T (n + 1) :=
        ((simplexModelComplex k T).d (n + 1 + 1) (n + 1)).hom
      change LinearMap.id = (simplexModelContraction n).comp lower +
        upper.comp (simplexModelContraction (n + 1))
      have hl : lower = simplexModelBoundary n := simplexModelComplex_d n
      have hu : upper = simplexModelBoundary (n + 1) := simplexModelComplex_d (n + 1)
      rw [hl, hu]
      exact (simplexModel_contraction n).symm.trans (add_comm _ _)

private theorem simplexModelChainBaseVertex_augmentation [OrderBot T] :
    simplexModelChainBaseVertex (k := k) (T := T) ≫ simplexModelChainAugmentation = 𝟙 _ := by
  apply (ChainComplex.fromSingle₀Equiv _ _).injective
  change (simplexModelChainBaseVertex (k := k) (T := T)).f 0 ≫
    (simplexModelChainAugmentation (k := k) (T := T)).f 0 = 𝟙 _
  rw [simplexModelChainBaseVertex_f_zero, simplexModelChainAugmentation_f_zero]
  apply ModuleCat.hom_ext
  exact Finsupp.lsum_comp_lsingle k
    (fun _ : Fin 1 →o T => (LinearMap.id : k →ₗ[k] k)) simplexModelBaseVertex

/-- The augmented chain complex of monotone simplices on a poset with a least vertex
retracts up to chain homotopy onto the chain complex of that vertex. -/
private def simplexModelChainHomotopyEquiv [OrderBot T] :
    HomotopyEquiv (simplexModelComplex k T)
      ((ChainComplex.single₀ _).obj (ModuleCat.of k k)) where
  hom := simplexModelChainAugmentation
  inv := simplexModelChainBaseVertex
  homotopyHomInvId := simplexModelChainHomotopy.symm
  homotopyInvHomId := Homotopy.ofEq simplexModelChainBaseVertex_augmentation

open CategoryTheory.MonoidalCategory in
/-- The total complex of two standard simplex models is homotopy equivalent to
the coefficient field in degree zero. -/
private def simplexModelTensorHomotopyEquiv
    (T₁ T₂ : Type) [PartialOrder T₁] [OrderBot T₁] [PartialOrder T₂] [OrderBot T₂] :
    HomotopyEquiv (HomologicalComplex.tensorObj (simplexModelComplex k T₁)
      (simplexModelComplex k T₂)) ((ChainComplex.single₀ _).obj (ModuleCat.of k k)) :=
  (HodgeLean.Foundations.Motives.tensorComplexHomotopyEquiv
    (curriedTensor (ModuleCat k)) (ComplexShape.down ℕ)
    (simplexModelChainHomotopyEquiv (T := T₁)) (simplexModelChainHomotopyEquiv (T := T₂))).trans
    (HomotopyEquiv.ofIso (HomologicalComplex.leftUnitor _))

private theorem simplexModelChain_exactAt [OrderBot T] (n : ℕ) :
    (simplexModelComplex k T).ExactAt (n + 1) :=
  (exactAt_iff_of_quasiIsoAt (simplexModelChainHomotopyEquiv (k := k) (T := T)).hom (n + 1)).mpr
    (ChainComplex.exactAt_succ_single_obj _ n)

private theorem simplexModelTensor_exactAt
    (T₁ T₂ : Type) [PartialOrder T₁] [OrderBot T₁] [PartialOrder T₂] [OrderBot T₂] (n : ℕ) :
    (HomologicalComplex.tensorObj (simplexModelComplex k T₁)
      (simplexModelComplex k T₂)).ExactAt (n + 1) :=
  (exactAt_iff_of_quasiIsoAt (simplexModelTensorHomotopyEquiv (k := k) T₁ T₂).hom (n + 1)).mpr
    (ChainComplex.exactAt_succ_single_obj _ n)

/-- In degree zero a homotopy retraction fills elements killed by its forward map.
There is no outgoing differential, so only the incoming boundary contributes. -/
private theorem simplexModel_fillAugmentationKernel
    {C D : ChainComplex (ModuleCat.{u} k) ℕ} (e : HomotopyEquiv C D)
    (z : C.X 0) (hz : e.hom.f 0 z = 0) :
    ∃ c : C.X 1, C.d 1 0 c = z := by
  let h := e.homotopyHomInvId.symm
  have hNext : ¬(ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
    intro hRel
    change (ComplexShape.down ℕ).next 0 + 1 = 0 at hRel
    omega
  have heq := h.comm 0
  rw [dNext_eq_zero _ _ hNext, prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
    zero_add, HomologicalComplex.id_f, HomologicalComplex.comp_f] at heq
  refine ⟨h.hom 0 1 z, ?_⟩
  have hz' : (e.hom.f 0).hom z = 0 := hz
  have hEval := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom heq) z
  simpa only [ModuleCat.hom_id, ModuleCat.hom_add, ModuleCat.hom_comp,
    LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, hz', map_zero, add_zero]
    using hEval.symm

/-- Exactness in a positive degree of a chain complex of vector spaces fills a cycle by
an element of the next degree. -/
private theorem simplexModel_fillCycle (C : ChainComplex (ModuleCat.{u} k) ℕ)
    (n : ℕ) (hex : C.ExactAt (n + 1)) (z : C.X (n + 1))
    (hz : C.d (n + 1) n z = 0) :
    ∃ c : C.X (n + 1 + 1), C.d (n + 1 + 1) (n + 1) c = z := by
  have hPrev : (ComplexShape.down ℕ).prev (n + 1) = n + 1 + 1 :=
    (ComplexShape.down ℕ).prev_eq'
      (show (ComplexShape.down ℕ).Rel (n + 1 + 1) (n + 1) from rfl)
  have hNext : (ComplexShape.down ℕ).next (n + 1) = n :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)
  have h := (C.sc (n + 1)).moduleCat_exact_iff.mp hex
  change ∀ z : C.X (n + 1), C.d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) z = 0 →
    ∃ c : C.X ((ComplexShape.down ℕ).prev (n + 1)),
      C.d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) c = z at h
  rw [hPrev, hNext] at h
  exact h z hz

private def simplexModelLinearize {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ}
    (f : (Fin (n + 1) →o S) → M) : simplexModelChains k S n →ₗ[k] M :=
  Finsupp.lsum k (fun x => LinearMap.id.smulRight (f x))

private theorem simplexModelLinearize_single {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ}
    (f : (Fin (n + 1) →o S) → M) (x : Fin (n + 1) →o S) (a : k) :
    simplexModelLinearize f (Finsupp.single x a) = a • f x := by
  rw [simplexModelLinearize, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]

open HomologicalComplex in
public def simplexModelTensorMap
    {P Q S₁ S₂ : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder S₁] [PartialOrder S₂]
    (f : P →o S₁) (g : Q →o S₂) :
    tensorObj (simplexModelComplex k P) (simplexModelComplex k Q) ⟶
      tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂) :=
  tensorHom (K₁ := simplexModelComplex k P) (K₂ := simplexModelComplex k Q)
    (L₁ := simplexModelComplex k S₁) (L₂ := simplexModelComplex k S₂)
    (simplexModelChainMap (k := k) f) (simplexModelChainMap (k := k) g)

open HomologicalComplex in
set_option maxHeartbeats 400000 in
/-- A tensor chain on the pair of standard simplices specifies a linear operator
on diagonal chains by pushing it forward along each pair of simplices. -/
private def simplexModelDiagonalToTensor {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂]
    {n m : ℕ}
    (c : (tensorObj (simplexModelComplex k (Fin (n + 1)))
      (simplexModelComplex k (Fin (n + 1)))).X m) :
    simplexModelChains k (S₁ × S₂) n →ₗ[k]
      (tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).X m :=
  simplexModelLinearize (k := k) (n := n) fun x =>
    ((simplexModelTensorMap (k := k) (OrderHom.fst.comp x) (OrderHom.snd.comp x)).f m).hom c

open HomologicalComplex in
set_option maxHeartbeats 400000 in
private theorem simplexModelDiagonalToTensor_boundary
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {n m j : ℕ}
    (c : (tensorObj (simplexModelComplex k (Fin (n + 1)))
      (simplexModelComplex k (Fin (n + 1)))).X m) :
    ((tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).d m j).hom.comp
        (simplexModelDiagonalToTensor (n := n) (m := m) c) =
      simplexModelDiagonalToTensor (n := n) (m := j)
        ((tensorObj (simplexModelComplex k (Fin (n + 1)))
          (simplexModelComplex k (Fin (n + 1)))).d m j c) := by
  apply Finsupp.lhom_ext
  intro x a
  simp only [LinearMap.comp_apply, simplexModelDiagonalToTensor,
    simplexModelLinearize_single, map_smul]
  have h := (simplexModelTensorMap (k := k) (OrderHom.fst.comp x) (OrderHom.snd.comp x)).comm m j
  exact congrArg (a • ·) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) c)

set_option maxHeartbeats 400000 in
/-- A positive-degree cycle on the pair of standard simplices gives a boundary
operator on every pair of vertex posets. One universal filler serves all pairs. -/
private theorem simplexModelDiagonalToTensor_lift {p n : ℕ}
    (z : (HomologicalComplex.tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (p + 1)))).X (n + 1))
    (hz : (HomologicalComplex.tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (p + 1)))).d (n + 1) n z = 0) :
    ∃ c : (HomologicalComplex.tensorObj (simplexModelComplex k (Fin (p + 1)))
        (simplexModelComplex k (Fin (p + 1)))).X (n + 1 + 1),
      ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
        ((HomologicalComplex.tensorObj (simplexModelComplex k S₁)
          (simplexModelComplex k S₂)).d (n + 1 + 1) (n + 1)).hom.comp
            (simplexModelDiagonalToTensor (n := p) (m := n + 1 + 1) c) =
          simplexModelDiagonalToTensor (n := p) (m := n + 1) z := by
  obtain ⟨c, hc⟩ := simplexModel_fillCycle _ n
    (simplexModelTensor_exactAt (k := k) (Fin (p + 1)) (Fin (p + 1)) n) z hz
  refine ⟨c, fun S₁ S₂ _ _ => ?_⟩
  rw [simplexModelDiagonalToTensor_boundary, hc]

open HomologicalComplex in
set_option maxHeartbeats 400000 in
/-- The initial homotopy equation for two model operators follows when their
degree-zero chains have the same augmentation. -/
private theorem simplexModelDiagonalToTensor_initial {p : ℕ}
    (x y : (tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (p + 1)))).X 0)
    (hAug : (simplexModelTensorHomotopyEquiv (k := k)
      (Fin (p + 1)) (Fin (p + 1))).hom.f 0 x =
      (simplexModelTensorHomotopyEquiv (k := k)
        (Fin (p + 1)) (Fin (p + 1))).hom.f 0 y) :
    ∃ c : (tensorObj (simplexModelComplex k (Fin (p + 1)))
        (simplexModelComplex k (Fin (p + 1)))).X 1,
      ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
        ((tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).d 1 0).hom.comp
            (simplexModelDiagonalToTensor (n := p) (m := 1) c) =
          simplexModelDiagonalToTensor (n := p) (m := 0) x -
            simplexModelDiagonalToTensor (n := p) (m := 0) y := by
  let e := simplexModelTensorHomotopyEquiv (k := k) (Fin (p + 1)) (Fin (p + 1))
  have hz : e.hom.f 0 (x - y) = 0 := by
    change (e.hom.f 0).hom (x - y) = 0
    rw [map_sub, sub_eq_zero]
    exact hAug
  obtain ⟨c, hc⟩ := simplexModel_fillAugmentationKernel e (x - y) hz
  refine ⟨c, fun S₁ S₂ _ _ => ?_⟩
  rw [simplexModelDiagonalToTensor_boundary, hc]
  apply Finsupp.lhom_ext
  intro s a
  simp only [simplexModelDiagonalToTensor, simplexModelLinearize_single, LinearMap.sub_apply,
    map_sub, smul_sub]

/-- A diagonal chain on the two standard simplices specifies an operator on
one tensor bidegree by pushing it forward along each pair of generators. -/
private def simplexModelTensorToDiagonalBidegree
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {a b m : ℕ}
    (c : simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m) :
    simplexModelChains k S₁ a ⊗[k] simplexModelChains k S₂ b →ₗ[k]
      simplexModelChains k (S₁ × S₂) m :=
  TensorProduct.lift (simplexModelLinearize fun s =>
    simplexModelLinearize fun t => simplexModelPushforward (OrderHom.prodMap s t) m c)

private theorem simplexModelTensorToDiagonalBidegree_single
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {a b m : ℕ}
    (c : simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m)
    (s : Fin (a + 1) →o S₁) (t : Fin (b + 1) →o S₂) (x y : k) :
    simplexModelTensorToDiagonalBidegree c (Finsupp.single s x ⊗ₜ[k] Finsupp.single t y) =
      x • y • simplexModelPushforward (OrderHom.prodMap s t) m c := by
  simp only [simplexModelTensorToDiagonalBidegree, TensorProduct.lift.tmul,
    simplexModelLinearize_single, LinearMap.smul_apply]

open HomologicalComplex in
set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonalBidegree_boundary
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {a b m j : ℕ}
    (c : simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m) :
    ((simplexModelComplex k (S₁ × S₂)).d m j).hom.comp
        (simplexModelTensorToDiagonalBidegree c) =
      simplexModelTensorToDiagonalBidegree
        ((simplexModelComplex k (Fin (a + 1) × Fin (b + 1))).d m j c) := by
  apply TensorProduct.ext
  apply Finsupp.lhom_ext
  intro s x
  apply Finsupp.lhom_ext
  intro t y
  let d : simplexModelChains k (S₁ × S₂) m →ₗ[k] simplexModelChains k (S₁ × S₂) j :=
    ((simplexModelComplex k (S₁ × S₂)).d m j).hom
  let dc : simplexModelChains k (Fin (a + 1) × Fin (b + 1)) j :=
    (simplexModelComplex k (Fin (a + 1) × Fin (b + 1))).d m j c
  change d (simplexModelTensorToDiagonalBidegree c (Finsupp.single s x ⊗ₜ[k] Finsupp.single t y)) =
    simplexModelTensorToDiagonalBidegree dc (Finsupp.single s x ⊗ₜ[k] Finsupp.single t y)
  simp only [simplexModelTensorToDiagonalBidegree_single]
  let z := simplexModelPushforward (OrderHom.prodMap s t) m c
  have h := (simplexModelChainMap (k := k) (OrderHom.prodMap s t)).comm m j
  have hEval : d z = simplexModelPushforward (OrderHom.prodMap s t) j dc :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) c
  calc
    d (x • y • z) = x • d (y • z) := d.map_smul x (y • z)
    _ = x • y • d z := congrArg (x • ·) (d.map_smul y z)
    _ = _ := congrArg (fun w => x • y • w) hEval

open HomologicalComplex CategoryTheory.MonoidalCategory in
set_option maxHeartbeats 400000 in
/-- Diagonal chains on the standard simplex pairs for all bidegrees of total
degree `n` define an operator on the entire tensor chain group in degree `n`. -/
private def simplexModelTensorToDiagonal
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {n m : ℕ}
    (c : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m) :
    (HomologicalComplex.tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).X n ⟶
      (simplexModelComplex k (S₁ × S₂)).X m :=
  mapBifunctorDesc (K₁ := simplexModelComplex k S₁) (K₂ := simplexModelComplex k S₂)
    (F := curriedTensor (ModuleCat k)) (c := ComplexShape.down ℕ)
    (fun a b h => ModuleCat.ofHom (simplexModelTensorToDiagonalBidegree (c a b h)))

open HomologicalComplex in
set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonal_on_bidegree
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {n m : ℕ}
    (c : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m)
    (a b : ℕ) (h : a + b = n) :
    ιTensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂) a b n h ≫
        simplexModelTensorToDiagonal c =
      ModuleCat.ofHom (simplexModelTensorToDiagonalBidegree (c a b h)) := by
  exact ι_mapBifunctorDesc _ _ _ h

open HomologicalComplex in
set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonal_boundary
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {n m j : ℕ}
    (c : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m) :
    simplexModelTensorToDiagonal c ≫ (simplexModelComplex k (S₁ × S₂)).d m j =
      simplexModelTensorToDiagonal (fun a b h =>
        (simplexModelComplex k (Fin (a + 1) × Fin (b + 1))).d m j (c a b h)) := by
  apply mapBifunctor.hom_ext
  intro a b h
  let inclusion := ιTensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂) a b n h
  let d := (simplexModelComplex k (S₁ × S₂)).d m j
  let dc (a b : ℕ) (h : a + b = n) : simplexModelChains k (Fin (a + 1) × Fin (b + 1)) j :=
    (simplexModelComplex k (Fin (a + 1) × Fin (b + 1))).d m j (c a b h)
  change inclusion ≫ (simplexModelTensorToDiagonal c ≫ d) =
    inclusion ≫ simplexModelTensorToDiagonal dc
  have hc := simplexModelTensorToDiagonal_on_bidegree (S₁ := S₁) (S₂ := S₂) c a b h
  have hdc := simplexModelTensorToDiagonal_on_bidegree (S₁ := S₁) (S₂ := S₂) dc a b h
  have hBoundary :
      ModuleCat.ofHom (simplexModelTensorToDiagonalBidegree (S₁ := S₁) (S₂ := S₂) (c a b h)) ≫ d =
        ModuleCat.ofHom (simplexModelTensorToDiagonalBidegree (S₁ := S₁) (S₂ := S₂) (dc a b h)) := by
    apply ModuleCat.hom_ext
    exact simplexModelTensorToDiagonalBidegree_boundary (c a b h)
  exact (Category.assoc inclusion (simplexModelTensorToDiagonal c) d).symm.trans
    ((congrArg (· ≫ d) hc).trans (hBoundary.trans hdc.symm))

set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonal_liftOfBoundaries {n m j : ℕ}
    (z : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) j)
    (hz : ∀ (a b : ℕ) (h : a + b = n),
      ∃ c : simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m,
        (simplexModelComplex k (Fin (a + 1) × Fin (b + 1))).d m j c = z a b h) :
    ∃ c : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m,
      ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
        simplexModelTensorToDiagonal c ≫ (simplexModelComplex k (S₁ × S₂)).d m j =
          simplexModelTensorToDiagonal z := by
  choose c hc using hz
  have hBoundary : (fun a b h =>
      (simplexModelComplex k (Fin (a + 1) × Fin (b + 1))).d m j (c a b h)) = z :=
    funext fun a => funext fun b => funext (hc a b)
  refine ⟨c, fun S₁ S₂ _ _ => ?_⟩
  rw [simplexModelTensorToDiagonal_boundary, hBoundary]

set_option maxHeartbeats 400000 in
/-- Fill a positive-degree cycle on each pair of standard simplices. The resulting
family specifies a boundary operator on every tensor chain group of degree `n`. -/
private theorem simplexModelTensorToDiagonal_lift {n m : ℕ}
    (z : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) (m + 1))
    (hz : ∀ (a b : ℕ) (h : a + b = n),
      (simplexModelComplex k (Fin (a + 1) × Fin (b + 1))).d (m + 1) m (z a b h) = 0) :
    ∃ c : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) (m + 1 + 1),
      ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
        simplexModelTensorToDiagonal c ≫
            (simplexModelComplex k (S₁ × S₂)).d (m + 1 + 1) (m + 1) =
          simplexModelTensorToDiagonal z := by
  apply simplexModelTensorToDiagonal_liftOfBoundaries z
  intro a b h
  exact simplexModel_fillCycle _ m (simplexModelChain_exactAt (T := Fin (a + 1) × Fin (b + 1)) m)
    (z a b h) (hz a b h)

set_option maxHeartbeats 400000 in
/-- In degree zero the model augmentation detects the chains that have fillers. -/
private theorem simplexModelTensorToDiagonal_initial {n : ℕ}
    (z : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) 0)
    (hz : ∀ (a b : ℕ) (h : a + b = n),
      (simplexModelChainHomotopyEquiv (T := Fin (a + 1) × Fin (b + 1))).hom.f 0 (z a b h) = 0) :
    ∃ c : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) 1,
      ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
        simplexModelTensorToDiagonal c ≫ (simplexModelComplex k (S₁ × S₂)).d 1 0 =
          simplexModelTensorToDiagonal z := by
  apply simplexModelTensorToDiagonal_liftOfBoundaries z
  intro a b h
  exact simplexModel_fillAugmentationKernel
    (simplexModelChainHomotopyEquiv (T := Fin (a + 1) × Fin (b + 1))) (z a b h) (hz a b h)

open HomologicalComplex in
private def simplexModelTensorGenerator
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {a b n : ℕ}
    (h : a + b = n) (s : Fin (a + 1) →o S₁) (t : Fin (b + 1) →o S₂) :
    (tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).X n :=
  (ιTensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂) a b n h).hom
    (Finsupp.single s 1 ⊗ₜ[k] Finsupp.single t 1)

open HomologicalComplex CategoryTheory.MonoidalCategory in
set_option maxHeartbeats 400000 in
private theorem simplexModelTensorMap_generator
    {P Q S₁ S₂ : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder S₁] [PartialOrder S₂]
    {a b n : ℕ} (f : P →o S₁) (g : Q →o S₂) (h : a + b = n)
    (s : Fin (a + 1) →o P) (t : Fin (b + 1) →o Q) :
    ((simplexModelTensorMap (k := k) f g).f n).hom (simplexModelTensorGenerator h s t) =
      simplexModelTensorGenerator h (f.comp s) (g.comp t) := by
  let C := simplexModelComplex k P
  let D := simplexModelComplex k Q
  let C' := simplexModelComplex k S₁
  let D' := simplexModelComplex k S₂
  let F : C ⟶ C' := simplexModelChainMap f
  let G : D ⟶ D' := simplexModelChainMap g
  have hi : ιTensorObj C D a b n h ≫ (HomologicalComplex.tensorHom F G).f n =
      (F.f a ⊗ₘ G.f b) ≫ ιTensorObj C' D' a b n h := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    exact ι_mapBifunctorMap F G (curriedTensor (ModuleCat k)) (ComplexShape.down ℕ) a b n h
  change (ιTensorObj C D a b n h ≫ (HomologicalComplex.tensorHom F G).f n).hom
    (Finsupp.single s 1 ⊗ₜ[k] Finsupp.single t 1) = _
  rw [hi]
  change (ιTensorObj C' D' a b n h).hom
    (TensorProduct.map (simplexModelPushforward f a) (simplexModelPushforward g b)
      (Finsupp.single s 1 ⊗ₜ[k] Finsupp.single t 1)) = _
  simp only [TensorProduct.map_tmul, simplexModelPushforward_single] <;> rfl

open HomologicalComplex in
set_option maxHeartbeats 400000 in
private theorem simplexModelTensorGenerator_hom_ext
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {n : ℕ} {M : ModuleCat.{u} k}
    {f g : (tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).X n ⟶ M}
    (he : ∀ a b (h : a + b = n) (s : Fin (a + 1) →o S₁) (t : Fin (b + 1) →o S₂),
      f.hom (simplexModelTensorGenerator h s t) = g.hom (simplexModelTensorGenerator h s t)) :
    f = g := by
  apply mapBifunctor.hom_ext
  intro a b h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  exact he a b h s t

open HomologicalComplex in
set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonal_generator
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {n m a b : ℕ}
    (c : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m)
    (h : a + b = n) (s : Fin (a + 1) →o S₁) (t : Fin (b + 1) →o S₂) :
    (simplexModelTensorToDiagonal c).hom (simplexModelTensorGenerator h s t) =
      simplexModelPushforward (OrderHom.prodMap s t) m (c a b h) := by
  change (ιTensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂) a b n h ≫
    simplexModelTensorToDiagonal c).hom (Finsupp.single s 1 ⊗ₜ[k] Finsupp.single t 1) = _
  rw [simplexModelTensorToDiagonal_on_bidegree]
  change simplexModelTensorToDiagonalBidegree (c a b h)
    (Finsupp.single s 1 ⊗ₜ[k] Finsupp.single t 1) = _
  simp only [simplexModelTensorToDiagonalBidegree_single, one_smul]

open HomologicalComplex in
set_option maxHeartbeats 400000 in
/-- A natural tensor-to-diagonal operator is recovered from its values on the
identity simplices in each bidegree. -/
private theorem simplexModelTensorToDiagonal_of_naturality {n m : ℕ}
    (A : ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      (tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).X n ⟶
        (simplexModelComplex k (S₁ × S₂)).X m)
    (hA : ∀ (P Q S₁ S₂ : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder S₁] [PartialOrder S₂] (f : P →o S₁) (g : Q →o S₂),
      (simplexModelTensorMap f g).f n ≫ A S₁ S₂ =
        A P Q ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f m) :
    ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      simplexModelTensorToDiagonal (fun a b h =>
        (A (Fin (a + 1)) (Fin (b + 1))).hom
          (simplexModelTensorGenerator h OrderHom.id OrderHom.id)) = A S₁ S₂ := by
  intro S₁ S₂ _ _
  apply simplexModelTensorGenerator_hom_ext
  intro a b h s t
  let c (a b : ℕ) (h : a + b = n) : simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m :=
    (A (Fin (a + 1)) (Fin (b + 1))).hom (simplexModelTensorGenerator h OrderHom.id OrderHom.id)
  let z := simplexModelTensorGenerator (k := k) h OrderHom.id OrderHom.id
  have he := DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (hA (Fin (a + 1)) (Fin (b + 1)) S₁ S₂ s t)) z
  change (A S₁ S₂).hom (((simplexModelTensorMap (k := k) s t).f n).hom z) =
    simplexModelPushforward (OrderHom.prodMap s t) m
      ((A (Fin (a + 1)) (Fin (b + 1))).hom z) at he
  rw [show ((simplexModelTensorMap (k := k) s t).f n).hom z =
    simplexModelTensorGenerator h s t by
      simp only [z, simplexModelTensorMap_generator, OrderHom.comp_id]] at he
  exact (simplexModelTensorToDiagonal_generator c h s t).trans he.symm

open HomologicalComplex in
set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonal_naturality
    {P Q S₁ S₂ : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder S₁] [PartialOrder S₂]
    {n m : ℕ}
    (c : ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m)
    (f : P →o S₁) (g : Q →o S₂) :
    (simplexModelTensorMap (k := k) f g).f n ≫ simplexModelTensorToDiagonal c =
      simplexModelTensorToDiagonal c ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f m := by
  apply simplexModelTensorGenerator_hom_ext
  intro a b h s t
  change (simplexModelTensorToDiagonal c).hom
      (((simplexModelTensorMap (k := k) f g).f n).hom (simplexModelTensorGenerator h s t)) =
    simplexModelPushforward (OrderHom.prodMap f g) m
      ((simplexModelTensorToDiagonal c).hom (simplexModelTensorGenerator h s t))
  rw [simplexModelTensorMap_generator, simplexModelTensorToDiagonal_generator,
    simplexModelTensorToDiagonal_generator]
  let F := simplexModelPushforward (k := k) (OrderHom.prodMap (f.comp s) (g.comp t)) m
  let G := (simplexModelPushforward (k := k) (OrderHom.prodMap f g) m).comp
    (simplexModelPushforward (OrderHom.prodMap s t) m)
  have he : F = G := by
    apply Finsupp.lhom_ext
    intro x r
    simp only [F, G, LinearMap.comp_apply, simplexModelPushforward_single]
    rfl
  exact DFunLike.congr_fun he (c a b h)

open HomologicalComplex in
set_option maxHeartbeats 400000 in
/-- The source boundary followed by a model operator is represented by the
images of the boundaries of the standard tensor generators. -/
private theorem simplexModelTensorToDiagonal_source_boundary {n j m : ℕ}
    (c : ∀ a b : ℕ, a + b = j → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m) :
    ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      simplexModelTensorToDiagonal (fun a b (h : a + b = n) =>
        (simplexModelTensorToDiagonal (S₁ := Fin (a + 1)) (S₂ := Fin (b + 1)) c).hom
          (((tensorObj (simplexModelComplex k (Fin (a + 1)))
            (simplexModelComplex k (Fin (b + 1)))).d n j).hom
              (simplexModelTensorGenerator h OrderHom.id OrderHom.id))) =
        (tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).d n j ≫
          simplexModelTensorToDiagonal c := by
  let A (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂] :
      (tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).X n ⟶
        (simplexModelComplex k (S₁ × S₂)).X m :=
    (tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).d n j ≫
      simplexModelTensorToDiagonal c
  have hA (P Q S₁ S₂ : Type) [PartialOrder P] [PartialOrder Q]
      [PartialOrder S₁] [PartialOrder S₂] (f : P →o S₁) (g : Q →o S₂) :
      (simplexModelTensorMap f g).f n ≫ A S₁ S₂ =
        A P Q ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f m := by
    let F := simplexModelTensorMap (k := k) f g
    let T := tensorObj (simplexModelComplex k P) (simplexModelComplex k Q)
    let T' := tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)
    let op := simplexModelTensorToDiagonal (S₁ := P) (S₂ := Q) c
    let op' := simplexModelTensorToDiagonal (S₁ := S₁) (S₂ := S₂) c
    let G := (simplexModelChainMap (k := k) (OrderHom.prodMap f g)).f m
    change F.f n ≫ (T'.d n j ≫ op') = (T.d n j ≫ op) ≫ G
    calc
      _ = (F.f n ≫ T'.d n j) ≫ op' := (Category.assoc _ _ _).symm
      _ = (T.d n j ≫ F.f j) ≫ op' := congrArg (· ≫ op') (F.comm n j)
      _ = T.d n j ≫ (F.f j ≫ op') := Category.assoc _ _ _
      _ = T.d n j ≫ (op ≫ G) :=
        congrArg (T.d n j ≫ ·) (simplexModelTensorToDiagonal_naturality c f g)
      _ = _ := (Category.assoc _ _ _).symm
  exact simplexModelTensorToDiagonal_of_naturality A hA

private abbrev simplexModelTensorToDiagonalFamily (k : Type u) [Field k] (n m : ℕ) :=
  ∀ a b : ℕ, a + b = n → simplexModelChains k (Fin (a + 1) × Fin (b + 1)) m

private def simplexModelTensorToDiagonalVertices : simplexModelTensorToDiagonalFamily k 0 0 :=
  fun _ _ _ => Finsupp.single simplexModelBaseVertex 1

open HomologicalComplex in
private def simplexModelTensorToDiagonalComm {n : ℕ}
    (c : simplexModelTensorToDiagonalFamily k n n)
    (e : simplexModelTensorToDiagonalFamily k (n + 1) (n + 1)) : Prop :=
  ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
    simplexModelTensorToDiagonal e ≫ (simplexModelComplex k (S₁ × S₂)).d (n + 1) n =
      (tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).d (n + 1) n ≫
        simplexModelTensorToDiagonal c

open HomologicalComplex in
private def simplexModelTensorToDiagonalBoundaryFamily {n j m : ℕ}
    (c : simplexModelTensorToDiagonalFamily k j m) : simplexModelTensorToDiagonalFamily k n m :=
  fun a b h =>
    (simplexModelTensorToDiagonal (S₁ := Fin (a + 1)) (S₂ := Fin (b + 1)) c).hom
      (((tensorObj (simplexModelComplex k (Fin (a + 1)))
        (simplexModelComplex k (Fin (b + 1)))).d n j).hom
          (simplexModelTensorGenerator h OrderHom.id OrderHom.id))

set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonalVertices_augmentation
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂]
    (x : simplexModelChains k S₁ 0) (y : simplexModelChains k S₂ 0) :
    simplexModelAugmentation
      (simplexModelTensorToDiagonalBidegree (simplexModelTensorToDiagonalVertices (k := k) 0 0 rfl)
        (x ⊗ₜ[k] y)) = simplexModelAugmentation x * simplexModelAugmentation y := by
  let B := simplexModelTensorToDiagonalBidegree (S₁ := S₁) (S₂ := S₂)
    (simplexModelTensorToDiagonalVertices (k := k) 0 0 rfl)
  let ax := simplexModelAugmentation (k := k) (S := S₁)
  let ay := simplexModelAugmentation (k := k) (S := S₂)
  let az := simplexModelAugmentation (k := k) (S := S₁ × S₂)
  have he : az.comp B = (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map ax ay) := by
    apply TensorProduct.ext
    apply Finsupp.lhom_ext
    intro s r
    apply Finsupp.lhom_ext
    intro t q
    change az (B (Finsupp.single s r ⊗ₜ[k] Finsupp.single t q)) =
      (TensorProduct.lid k k) (TensorProduct.map ax ay
        (Finsupp.single s r ⊗ₜ[k] Finsupp.single t q))
    simp only [B, ax, ay, az, simplexModelTensorToDiagonalBidegree_single, map_smul,
      simplexModelTensorToDiagonalVertices, simplexModelPushforward_single, simplexModelAugmentation,
      Finsupp.lsum_single, LinearMap.id_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      smul_eq_mul, mul_one]
  exact (DFunLike.congr_fun he (x ⊗ₜ[k] y)).trans
    (by
      change (TensorProduct.lid k k) (TensorProduct.map ax ay (x ⊗ₜ[k] y)) = ax x * ay y
      rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul])

open HomologicalComplex CategoryTheory.MonoidalCategory in
set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonalVertices_boundary
    (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂] :
    (HomologicalComplex.tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).d 1 0 ≫
        simplexModelTensorToDiagonal (simplexModelTensorToDiagonalVertices (k := k)) ≫
        (simplexModelChainAugmentation (T := S₁ × S₂)).f 0 = 0 := by
  let C := simplexModelComplex k S₁
  let D := simplexModelComplex k S₂
  let F := curriedTensor (ModuleCat k)
  let shape := ComplexShape.down ℕ
  let V := simplexModelTensorToDiagonal (S₁ := S₁) (S₂ := S₂)
    (simplexModelTensorToDiagonalVertices (k := k))
  let A := (simplexModelChainAugmentation (k := k) (T := S₁ × S₂)).f 0
  have hNext : ¬ shape.Rel 0 (shape.next 0) := by
    intro h
    change shape.next 0 + 1 = 0 at h
    omega
  have h₁ (x : simplexModelChains k S₁ 1) :
      simplexModelAugmentation (C.d 1 0 x) = 0 := by
    change simplexModelAugmentation ((C.d 1 0).hom x) = 0
    rw [show (C.d 1 0).hom = simplexModelBoundary 0 from simplexModelComplex_d 0]
    exact DFunLike.congr_fun (simplexModelBoundary_aug (k := k) (S := S₁)) x
  have h₂ (y : simplexModelChains k S₂ 1) :
      simplexModelAugmentation (D.d 1 0 y) = 0 := by
    change simplexModelAugmentation ((D.d 1 0).hom y) = 0
    rw [show (D.d 1 0).hom = simplexModelBoundary 0 from simplexModelComplex_d 0]
    exact DFunLike.congr_fun (simplexModelBoundary_aug (k := k) (S := S₂)) y
  have hv := simplexModelTensorToDiagonal_on_bidegree (S₁ := S₁) (S₂ := S₂)
    (simplexModelTensorToDiagonalVertices (k := k)) 0 0 rfl
  apply mapBifunctor.hom_ext
  intro a b h
  change a + b = 1 at h
  change ιTensorObj C D a b 1 h ≫ (HomologicalComplex.tensorObj C D).d 1 0 ≫ V ≫ A =
    ιTensorObj C D a b 1 h ≫ 0
  rw [← Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
    mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, comp_zero]
  rcases (show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hSign : (ComplexShape.down ℕ).ε₁ (ComplexShape.down ℕ) shape (1, 0) = 1 := rfl
    rw [mapBifunctor.d₁_eq C D F shape (show shape.Rel 1 0 from rfl) 0 0 rfl,
      mapBifunctor.d₂_eq_zero C D F shape 1 0 0 hNext, add_zero,
      hSign, one_smul, Category.assoc,
      ← Category.assoc (ιTensorObj C D 0 0 0 rfl) V A, hv]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    dsimp only [A]
    rw [simplexModelChainAugmentation_f_zero]
    let dx : simplexModelChains k S₁ 0 := (C.d 1 0).hom x
    change simplexModelAugmentation (simplexModelTensorToDiagonalBidegree
      (simplexModelTensorToDiagonalVertices (k := k) 0 0 rfl) (dx ⊗ₜ[k] y)) = 0
    exact (simplexModelTensorToDiagonalVertices_augmentation (S₁ := S₁) (S₂ := S₂) dx y).trans
      ((congrArg (· * simplexModelAugmentation y) (h₁ x)).trans (zero_mul _))
  · have hSign : (ComplexShape.down ℕ).ε₂ (ComplexShape.down ℕ) shape (0, 1) = 1 :=
      ComplexShape.ε_zero (ComplexShape.down ℕ)
    rw [mapBifunctor.d₁_eq_zero C D F shape 0 1 0 hNext,
      mapBifunctor.d₂_eq C D F shape 0 (show shape.Rel 1 0 from rfl) 0 rfl, zero_add,
      hSign, one_smul, Category.assoc,
      ← Category.assoc (ιTensorObj C D 0 0 0 rfl) V A, hv]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    dsimp only [A]
    rw [simplexModelChainAugmentation_f_zero]
    let dy : simplexModelChains k S₂ 0 := (D.d 1 0).hom y
    change simplexModelAugmentation (simplexModelTensorToDiagonalBidegree
      (simplexModelTensorToDiagonalVertices (k := k) 0 0 rfl) (x ⊗ₜ[k] dy)) = 0
    exact (simplexModelTensorToDiagonalVertices_augmentation (S₁ := S₁) (S₂ := S₂) x dy).trans
      ((congrArg (simplexModelAugmentation x * ·) (h₂ y)).trans (mul_zero _))

set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonal_first :
    ∃ e : simplexModelTensorToDiagonalFamily k 1 1,
      simplexModelTensorToDiagonalComm simplexModelTensorToDiagonalVertices e := by
  let v := simplexModelTensorToDiagonalVertices (k := k)
  let z := simplexModelTensorToDiagonalBoundaryFamily (n := 1) v
  obtain ⟨e, he⟩ := simplexModelTensorToDiagonal_initial z (by
    intro a b h
    let w := simplexModelTensorGenerator (k := k) h OrderHom.id OrderHom.id
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (simplexModelTensorToDiagonalVertices_boundary (k := k) (Fin (a + 1)) (Fin (b + 1)))) w)
  refine ⟨e, fun S₁ S₂ _ _ => (he S₁ S₂).trans ?_⟩
  exact simplexModelTensorToDiagonal_source_boundary v S₁ S₂

open HomologicalComplex in
set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonal_step {n : ℕ}
    (c : simplexModelTensorToDiagonalFamily k n n)
    (e : simplexModelTensorToDiagonalFamily k (n + 1) (n + 1))
    (he : simplexModelTensorToDiagonalComm c e) :
    ∃ f : simplexModelTensorToDiagonalFamily k (n + 1 + 1) (n + 1 + 1),
      simplexModelTensorToDiagonalComm e f := by
  let z := simplexModelTensorToDiagonalBoundaryFamily (n := n + 1 + 1) e
  have hz (a b : ℕ) (h : a + b = n + 1 + 1) :
      (simplexModelComplex k (Fin (a + 1) × Fin (b + 1))).d (n + 1) n (z a b h) = 0 := by
    let L := simplexModelComplex k (Fin (a + 1) × Fin (b + 1))
    let T := tensorObj (simplexModelComplex k (Fin (a + 1))) (simplexModelComplex k (Fin (b + 1)))
    let E := simplexModelTensorToDiagonal (S₁ := Fin (a + 1)) (S₂ := Fin (b + 1)) e
    let C := simplexModelTensorToDiagonal (S₁ := Fin (a + 1)) (S₂ := Fin (b + 1)) c
    have hComm : E ≫ L.d (n + 1) n = T.d (n + 1) n ≫ C := he _ _
    have hZero : T.d (n + 1 + 1) (n + 1) ≫ E ≫ L.d (n + 1) n = 0 := by
      rw [hComm, ← Category.assoc, d_comp_d, zero_comp]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hZero)
      (simplexModelTensorGenerator h OrderHom.id OrderHom.id)
  obtain ⟨f, hf⟩ := simplexModelTensorToDiagonal_lift z hz
  refine ⟨f, fun S₁ S₂ _ _ => (hf S₁ S₂).trans ?_⟩
  exact simplexModelTensorToDiagonal_source_boundary e S₁ S₂

set_option maxHeartbeats 400000 in
/-- Models for a natural chain map from the tensor total complex to the diagonal.
In degree zero the model sends pairs of vertices to their product vertex. -/
private theorem simplexModelTensorToDiagonal_chainFamily :
    ∃ c : ∀ n, simplexModelTensorToDiagonalFamily k n n,
      c 0 = simplexModelTensorToDiagonalVertices ∧
        ∀ n, simplexModelTensorToDiagonalComm (c n) (c (n + 1)) := by
  let Stage (n : ℕ) := Σ c : simplexModelTensorToDiagonalFamily k n n,
    {e : simplexModelTensorToDiagonalFamily k (n + 1) (n + 1) // simplexModelTensorToDiagonalComm c e}
  let first := simplexModelTensorToDiagonal_first (k := k)
  let stage : ∀ n, Stage n := Nat.rec
    ⟨simplexModelTensorToDiagonalVertices, ⟨first.choose, first.choose_spec⟩⟩
    (fun _ p =>
      let next := simplexModelTensorToDiagonal_step p.1 p.2.1 p.2.2
      ⟨p.2.1, ⟨next.choose, next.choose_spec⟩⟩)
  exact ⟨fun n => (stage n).1, rfl, fun n => (stage n).2.2⟩

open HomologicalComplex in
private def simplexModelTensorToDiagonal_chainMap
    (c : ∀ n, simplexModelTensorToDiagonalFamily k n n)
    (hc : ∀ n, simplexModelTensorToDiagonalComm (c n) (c (n + 1)))
    (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂] :
    tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂) ⟶
      simplexModelComplex k (S₁ × S₂) where
  f n := simplexModelTensorToDiagonal (c n)
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    exact hc j S₁ S₂

open HomologicalComplex in
set_option maxHeartbeats 400000 in
private theorem simplexModelTensorToDiagonal_chainMap_naturality
    (c : ∀ n, simplexModelTensorToDiagonalFamily k n n)
    (hc : ∀ n, simplexModelTensorToDiagonalComm (c n) (c (n + 1)))
    {P Q S₁ S₂ : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder S₁] [PartialOrder S₂]
    (f : P →o S₁) (g : Q →o S₂) :
    simplexModelTensorMap f g ≫ simplexModelTensorToDiagonal_chainMap c hc S₁ S₂ =
      simplexModelTensorToDiagonal_chainMap c hc P Q ≫ simplexModelChainMap (OrderHom.prodMap f g) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact simplexModelTensorToDiagonal_naturality (c n) f g

#print axioms simplexModelChains
#print axioms simplexModelSimplicial
#print axioms simplexModelTensorMap
#print axioms simplexModel_contraction
#print axioms simplexModel_contraction_zero
#print axioms simplexModelPushforward_boundary
#print axioms simplexModelChainMap
#print axioms simplexModelComplex_d
#print axioms simplexModelChainHomotopyEquiv
#print axioms simplexModelTensorHomotopyEquiv
#print axioms simplexModelChain_exactAt
#print axioms simplexModelTensor_exactAt
#print axioms simplexModel_fillAugmentationKernel
#print axioms simplexModel_fillCycle
#print axioms simplexModelDiagonalToTensor_boundary
#print axioms simplexModelDiagonalToTensor_lift
#print axioms simplexModelDiagonalToTensor_initial
#print axioms simplexModelTensorToDiagonalBidegree_single
#print axioms simplexModelTensorToDiagonalBidegree_boundary
#print axioms simplexModelTensorToDiagonal_on_bidegree
#print axioms simplexModelTensorToDiagonal_boundary
#print axioms simplexModelTensorToDiagonal_liftOfBoundaries
#print axioms simplexModelTensorToDiagonal_lift
#print axioms simplexModelTensorToDiagonal_initial
#print axioms simplexModelTensorMap_generator
#print axioms simplexModelTensorGenerator_hom_ext
#print axioms simplexModelTensorToDiagonal_generator
#print axioms simplexModelTensorToDiagonal_of_naturality
#print axioms simplexModelTensorToDiagonal_naturality
#print axioms simplexModelTensorToDiagonal_source_boundary
#print axioms simplexModelTensorToDiagonalVertices_augmentation
#print axioms simplexModelTensorToDiagonalVertices_boundary
#print axioms simplexModelTensorToDiagonal_first
#print axioms simplexModelTensorToDiagonal_step
#print axioms simplexModelTensorToDiagonal_chainFamily
#print axioms simplexModelTensorToDiagonal_chainMap
#print axioms simplexModelTensorToDiagonal_chainMap_naturality

end HodgeLean.Foundations.Library.Cosimplicial
