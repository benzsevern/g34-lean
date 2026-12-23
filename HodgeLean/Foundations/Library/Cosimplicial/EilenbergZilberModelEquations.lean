module

public import HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberModels
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import all HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberModels

/-! Standard simplex boundary equations and their evaluation on cosimplicial modules. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped DirectSum MonoidalCategory TensorProduct

namespace HodgeLean.Foundations.Library.Cosimplicial

universe u v

variable {k : Type u} [Field k]
variable {S : Type v} [PartialOrder S]

open scoped Simplicial in
/-- The inclusion of the front face used by Alexander–Whitney.
Source: Weibel, *An Introduction to Homological Algebra* (1994), §8.5.4
(checked against source). -/
public def frontSimplexMap (a b : ℕ) : ⦋a⦌ ⟶ ⦋a + b⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.castLE (Nat.succ_le_succ (Nat.le_add_right a b)), fun _ _ h => h⟩

open scoped Simplicial in
/-- The inclusion of the back face, sharing vertex `a` with the front face.
Source: Weibel, *An Introduction to Homological Algebra* (1994), §8.5.4
(checked against source). -/
public def backSimplexMap (a b : ℕ) : ⦋b⦌ ⟶ ⦋a + b⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.natAdd a, fun _ _ h => Nat.add_le_add_left h a⟩

private def simplexModelDiagonalGenerator (n : ℕ) :
    Fin (n + 1) →o Fin (n + 1) × Fin (n + 1) :=
  ⟨fun i => (i, i), fun _ _ h => ⟨h, h⟩⟩

/-- A chain on the pair of standard simplices determines an operator on
diagonal chains by postcomposition with the projections of each generator. -/
private def simplexModelDiagonalEnd {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂]
    {n m : ℕ} (c : simplexModelChains k (Fin (n + 1) × Fin (n + 1)) m) :
    (simplexModelComplex k (S₁ × S₂)).X n ⟶ (simplexModelComplex k (S₁ × S₂)).X m :=
  ModuleCat.ofHom (simplexModelLinearize fun x =>
    simplexModelPushforward (OrderHom.prodMap (OrderHom.fst.comp x) (OrderHom.snd.comp x)) m c)

private theorem simplexModelDiagonalEnd_single
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {n m : ℕ}
    (c : simplexModelChains k (Fin (n + 1) × Fin (n + 1)) m)
    (x : Fin (n + 1) →o S₁ × S₂) (a : k) :
    (simplexModelDiagonalEnd c).hom (Finsupp.single x a) = a •
      simplexModelPushforward (OrderHom.prodMap (OrderHom.fst.comp x) (OrderHom.snd.comp x)) m c :=
  simplexModelLinearize_single _ x a

private theorem simplexModelDiagonalEnd_naturality
    {P Q S₁ S₂ : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder S₁] [PartialOrder S₂]
    {n m : ℕ} (c : simplexModelChains k (Fin (n + 1) × Fin (n + 1)) m)
    (f : P →o S₁) (g : Q →o S₂) :
    (simplexModelChainMap (OrderHom.prodMap f g)).f n ≫ simplexModelDiagonalEnd c =
      simplexModelDiagonalEnd c ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f m := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro x a
  let F := OrderHom.prodMap f g
  let G := OrderHom.prodMap (OrderHom.fst.comp x) (OrderHom.snd.comp x)
  change (simplexModelDiagonalEnd c).hom (simplexModelPushforward F n (Finsupp.single x a)) =
    simplexModelPushforward F m ((simplexModelDiagonalEnd c).hom (Finsupp.single x a))
  simp only [simplexModelPushforward_single, simplexModelDiagonalEnd_single, map_smul]
  have hPush :
      simplexModelPushforward (k := k)
          (OrderHom.prodMap (OrderHom.fst.comp (F.comp x)) (OrderHom.snd.comp (F.comp x))) m =
        (simplexModelPushforward F m).comp (simplexModelPushforward G m) := by
    apply Finsupp.lhom_ext
    intro y b
    simp only [LinearMap.comp_apply, simplexModelPushforward_single] <;> rfl
  exact congrArg (a • ·) (DFunLike.congr_fun hPush c)

/-- Evaluate a natural diagonal operator on the diagonal of the standard
simplices to recover its value on every generator. -/
private theorem simplexModelDiagonalEnd_of_naturality {n m : ℕ}
    (A : ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      (simplexModelComplex k (S₁ × S₂)).X n ⟶ (simplexModelComplex k (S₁ × S₂)).X m)
    (hA : ∀ (P Q S₁ S₂ : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder S₁] [PartialOrder S₂] (f : P →o S₁) (g : Q →o S₂),
      (simplexModelChainMap (OrderHom.prodMap f g)).f n ≫ A S₁ S₂ =
        A P Q ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f m) :
    ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      simplexModelDiagonalEnd ((A (Fin (n + 1)) (Fin (n + 1))).hom
        (Finsupp.single (simplexModelDiagonalGenerator n) 1)) = A S₁ S₂ := by
  intro S₁ S₂ _ _
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro x
  change Fin (n + 1) →o S₁ × S₂ at x
  apply LinearMap.ext_ring
  let F := OrderHom.prodMap (OrderHom.fst.comp x) (OrderHom.snd.comp x)
  let z := Finsupp.single (simplexModelDiagonalGenerator n) (1 : k)
  let c : simplexModelChains k (Fin (n + 1) × Fin (n + 1)) m :=
    (A (Fin (n + 1)) (Fin (n + 1))).hom z
  change (simplexModelDiagonalEnd (S₁ := S₁) (S₂ := S₂) c).hom (Finsupp.single x 1) =
    (A S₁ S₂).hom (Finsupp.single x 1)
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (hA (Fin (n + 1)) (Fin (n + 1)) S₁ S₂ (OrderHom.fst.comp x) (OrderHom.snd.comp x))) z
  change (A S₁ S₂).hom (simplexModelPushforward F n z) =
    simplexModelPushforward F m ((A (Fin (n + 1)) (Fin (n + 1))).hom z) at he
  have hz : simplexModelPushforward F n z = Finsupp.single x 1 :=
    simplexModelPushforward_single F (simplexModelDiagonalGenerator n) 1
  have hSingle := simplexModelDiagonalEnd_single c x (1 : k)
  rw [one_smul] at hSingle
  exact hSingle.trans (he.symm.trans (congrArg (A S₁ S₂).hom hz))

private theorem simplexModelDiagonalEnd_boundary
    {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {n m j : ℕ}
    (c : simplexModelChains k (Fin (n + 1) × Fin (n + 1)) m) :
    simplexModelDiagonalEnd (S₁ := S₁) (S₂ := S₂) c ≫ (simplexModelComplex k (S₁ × S₂)).d m j =
      simplexModelDiagonalEnd (((simplexModelComplex k (Fin (n + 1) × Fin (n + 1))).d m j).hom c) := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro x a
  change Fin (n + 1) →o S₁ × S₂ at x
  let F := simplexModelChainMap (k := k)
    (OrderHom.prodMap (OrderHom.fst.comp x) (OrderHom.snd.comp x))
  let d : simplexModelChains k (S₁ × S₂) m →ₗ[k] simplexModelChains k (S₁ × S₂) j :=
    ((simplexModelComplex k (S₁ × S₂)).d m j).hom
  let b : simplexModelChains k (Fin (n + 1) × Fin (n + 1)) j :=
    ((simplexModelComplex k (Fin (n + 1) × Fin (n + 1))).d m j).hom c
  change d ((simplexModelDiagonalEnd c).hom (Finsupp.single x a)) =
    (simplexModelDiagonalEnd b).hom (Finsupp.single x a)
  rw [simplexModelDiagonalEnd_single c x a, simplexModelDiagonalEnd_single b x a]
  have he : d ((F.f m).hom c) = (F.f j).hom b :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (F.comm m j)) c
  exact (d.map_smul a _).trans (congrArg (a • ·) he)

private def simplexModelDiagonalResidual {n j : ℕ}
    (A : ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      (simplexModelComplex k (S₁ × S₂)).X n ⟶ (simplexModelComplex k (S₁ × S₂)).X n)
    (c : simplexModelChains k (Fin (j + 1) × Fin (j + 1)) n)
    (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂] :
    (simplexModelComplex k (S₁ × S₂)).X n ⟶ (simplexModelComplex k (S₁ × S₂)).X n :=
  A S₁ S₂ - (simplexModelComplex k (S₁ × S₂)).d n j ≫ simplexModelDiagonalEnd c

set_option maxHeartbeats 400000 in
/-- Represent the degreewise difference of two natural operators after
subtracting the homotopy already applied to the source boundary. -/
private theorem simplexModelDiagonalEnd_residual {n j : ℕ}
    (A : ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      (simplexModelComplex k (S₁ × S₂)).X n ⟶ (simplexModelComplex k (S₁ × S₂)).X n)
    (hA : ∀ (P Q S₁ S₂ : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder S₁] [PartialOrder S₂] (f : P →o S₁) (g : Q →o S₂),
      (simplexModelChainMap (OrderHom.prodMap f g)).f n ≫ A S₁ S₂ =
        A P Q ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f n)
    (c : simplexModelChains k (Fin (j + 1) × Fin (j + 1)) n) :
    ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      simplexModelDiagonalEnd ((simplexModelDiagonalResidual A c (Fin (n + 1)) (Fin (n + 1))).hom
        (Finsupp.single (simplexModelDiagonalGenerator n) 1)) = simplexModelDiagonalResidual A c S₁ S₂ := by
  have hR (P Q S₁ S₂ : Type) [PartialOrder P] [PartialOrder Q]
      [PartialOrder S₁] [PartialOrder S₂] (f : P →o S₁) (g : Q →o S₂) :
      (simplexModelChainMap (OrderHom.prodMap f g)).f n ≫ simplexModelDiagonalResidual A c S₁ S₂ =
        simplexModelDiagonalResidual A c P Q ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f n := by
    let F := simplexModelChainMap (k := k) (OrderHom.prodMap f g)
    change F.f n ≫ (A S₁ S₂ - (simplexModelComplex k (S₁ × S₂)).d n j ≫
        simplexModelDiagonalEnd c) =
      (A P Q - (simplexModelComplex k (P × Q)).d n j ≫ simplexModelDiagonalEnd c) ≫ F.f n
    rw [Preadditive.comp_sub, Preadditive.sub_comp,
      show F.f n ≫ A S₁ S₂ = A P Q ≫ F.f n from hA P Q S₁ S₂ f g, ← Category.assoc,
      F.comm n j, Category.assoc, simplexModelDiagonalEnd_naturality c f g, Category.assoc]
  exact simplexModelDiagonalEnd_of_naturality (simplexModelDiagonalResidual A c) hR

/-- A homotopy equation in degree `n` makes the residual in degree `n + 1`
land in cycles. -/
private theorem simplexModelResidual_comp_boundary
    {C : ChainComplex (ModuleCat.{u} k) ℕ} (A : C ⟶ C) {n j : ℕ}
    (s : C.X j ⟶ C.X n) (t : C.X n ⟶ C.X (n + 1))
    (h : A.f n = C.d n j ≫ s + t ≫ C.d (n + 1) n) :
    (A.f (n + 1) - C.d (n + 1) n ≫ t) ≫ C.d (n + 1) n = 0 := by
  rw [Preadditive.sub_comp, A.comm, Category.assoc, ← Preadditive.comp_sub,
    h, add_sub_cancel_right, ← Category.assoc, C.d_comp_d, zero_comp]

set_option maxHeartbeats 400000 in
/-- Fill the residual on the standard pair of simplices to obtain the next
homotopy component on every pair of vertex posets. -/
private theorem simplexModelDiagonalEnd_homotopyStep {n j : ℕ}
    (A : ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      simplexModelComplex k (S₁ × S₂) ⟶ simplexModelComplex k (S₁ × S₂))
    (hA : ∀ (P Q S₁ S₂ : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder S₁] [PartialOrder S₂] (f : P →o S₁) (g : Q →o S₂),
      (simplexModelChainMap (OrderHom.prodMap f g)).f (n + 1) ≫ (A S₁ S₂).f (n + 1) =
        (A P Q).f (n + 1) ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f (n + 1))
    (c : simplexModelChains k (Fin (n + 1) × Fin (n + 1)) (n + 1))
    (hPrev : ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      ∃ s : (simplexModelComplex k (S₁ × S₂)).X j ⟶ (simplexModelComplex k (S₁ × S₂)).X n,
        (A S₁ S₂).f n = (simplexModelComplex k (S₁ × S₂)).d n j ≫ s +
          simplexModelDiagonalEnd c ≫ (simplexModelComplex k (S₁ × S₂)).d (n + 1) n) :
    ∃ b : simplexModelChains k (Fin (n + 2) × Fin (n + 2)) (n + 2),
      ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
        (A S₁ S₂).f (n + 1) =
          (simplexModelComplex k (S₁ × S₂)).d (n + 1) n ≫ simplexModelDiagonalEnd c +
            simplexModelDiagonalEnd b ≫ (simplexModelComplex k (S₁ × S₂)).d (n + 2) (n + 1) := by
  let T := Fin (n + 2)
  let C := simplexModelComplex k (T × T)
  let R := simplexModelDiagonalResidual (fun S₁ S₂ => (A S₁ S₂).f (n + 1)) c
  let x : simplexModelChains k (T × T) (n + 1) :=
    Finsupp.single (simplexModelDiagonalGenerator (n + 1)) 1
  let z : simplexModelChains k (T × T) (n + 1) := (R T T).hom x
  obtain ⟨s, hs⟩ := hPrev T T
  have hZero : R T T ≫ C.d (n + 1) n = 0 :=
    simplexModelResidual_comp_boundary (A T T) s (simplexModelDiagonalEnd c) hs
  have hz : C.d (n + 1) n z = 0 := by
    change (R T T ≫ C.d (n + 1) n).hom x = 0
    calc
      _ = (0 : C.X (n + 1) ⟶ C.X n).hom x :=
        congrArg (fun f : C.X (n + 1) ⟶ C.X n => f.hom x) hZero
      _ = 0 := LinearMap.zero_apply x
  obtain ⟨b, hb⟩ := simplexModel_fillCycle C n
    (simplexModelChain_exactAt (T := T × T) n) z hz
  refine ⟨b, fun S₁ S₂ _ _ => ?_⟩
  have hResidual : simplexModelDiagonalEnd z = R S₁ S₂ :=
    simplexModelDiagonalEnd_residual (fun P Q => (A P Q).f (n + 1)) hA c S₁ S₂
  have hBoundary : simplexModelDiagonalEnd b ≫ (simplexModelComplex k (S₁ × S₂)).d
      (n + 2) (n + 1) = R S₁ S₂ :=
    (simplexModelDiagonalEnd_boundary b).trans
      ((congrArg (simplexModelDiagonalEnd (S₁ := S₁) (S₂ := S₂))
        (show (C.d (n + 2) (n + 1)).hom b = z from hb)).trans hResidual)
  exact (sub_eq_iff_eq_add.mp hBoundary.symm).trans (add_comm _ _)

set_option maxHeartbeats 400000 in
/-- An augmentation-zero value at the standard vertex gives the initial
homotopy component on all diagonal simplex models. -/
private theorem simplexModelDiagonalEnd_homotopyZero
    (A : ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      (simplexModelComplex k (S₁ × S₂)).X 0 ⟶ (simplexModelComplex k (S₁ × S₂)).X 0)
    (hA : ∀ (P Q S₁ S₂ : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder S₁] [PartialOrder S₂] (f : P →o S₁) (g : Q →o S₂),
      (simplexModelChainMap (OrderHom.prodMap f g)).f 0 ≫ A S₁ S₂ =
        A P Q ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f 0)
    (hAug : simplexModelAugmentation ((A (Fin 1) (Fin 1)).hom
      (Finsupp.single (simplexModelDiagonalGenerator 0) 1)) = 0) :
    ∃ c : simplexModelChains k (Fin 1 × Fin 1) 1,
      ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
        A S₁ S₂ = simplexModelDiagonalEnd c ≫ (simplexModelComplex k (S₁ × S₂)).d 1 0 := by
  let e := simplexModelChainHomotopyEquiv (k := k) (T := Fin 1 × Fin 1)
  let z : simplexModelChains k (Fin 1 × Fin 1) 0 :=
    (A (Fin 1) (Fin 1)).hom (Finsupp.single (simplexModelDiagonalGenerator 0) 1)
  have hz : e.hom.f 0 z = 0 := by
    change (simplexModelChainAugmentation (T := Fin 1 × Fin 1)).f 0 z = 0
    rw [simplexModelChainAugmentation_f_zero]
    exact hAug
  obtain ⟨c, hc⟩ := simplexModel_fillAugmentationKernel e z hz
  refine ⟨c, fun S₁ S₂ _ _ => ?_⟩
  have hBoundary := simplexModelDiagonalEnd_boundary (S₁ := S₁) (S₂ := S₂) (j := 0) c
  have hc' : ((simplexModelComplex k (Fin 1 × Fin 1)).d 1 0).hom c = z := hc
  rw [hBoundary, hc']
  exact (simplexModelDiagonalEnd_of_naturality A hA S₁ S₂).symm

set_option maxHeartbeats 400000 in
/-- The degree-zero filler and the successor construction give compatible
homotopy components, represented uniformly over all pairs of posets. -/
private theorem simplexModelDiagonalEnd_homotopyFamily
    (A : ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      simplexModelComplex k (S₁ × S₂) ⟶ simplexModelComplex k (S₁ × S₂))
    (hA : ∀ (n : ℕ) (P Q S₁ S₂ : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder S₁] [PartialOrder S₂] (f : P →o S₁) (g : Q →o S₂),
      (simplexModelChainMap (OrderHom.prodMap f g)).f n ≫ (A S₁ S₂).f n =
        (A P Q).f n ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f n)
    (hAug : simplexModelAugmentation (((A (Fin 1) (Fin 1)).f 0).hom
      (Finsupp.single (simplexModelDiagonalGenerator 0) 1)) = 0) :
    ∃ c : ∀ n, simplexModelChains k (Fin (n + 1) × Fin (n + 1)) (n + 1),
      (∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
        (A S₁ S₂).f 0 =
          simplexModelDiagonalEnd (c 0) ≫ (simplexModelComplex k (S₁ × S₂)).d 1 0) ∧
      ∀ (n : ℕ) (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
        (A S₁ S₂).f (n + 1) =
          (simplexModelComplex k (S₁ × S₂)).d (n + 1) n ≫ simplexModelDiagonalEnd (c n) +
            simplexModelDiagonalEnd (c (n + 1)) ≫ (simplexModelComplex k (S₁ × S₂)).d (n + 2) (n + 1) := by
  obtain ⟨a, ha⟩ := simplexModelDiagonalEnd_homotopyZero (fun S₁ S₂ => (A S₁ S₂).f 0) (hA 0) hAug
  let Model (n : ℕ) := simplexModelChains k (Fin (n + 1) × Fin (n + 1)) (n + 1)
  let Equation {n : ℕ} (c : Model n) (b : Model (n + 1)) :=
    ∀ (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂],
      (A S₁ S₂).f (n + 1) =
        (simplexModelComplex k (S₁ × S₂)).d (n + 1) n ≫ simplexModelDiagonalEnd c +
          simplexModelDiagonalEnd b ≫ (simplexModelComplex k (S₁ × S₂)).d (n + 2) (n + 1)
  have hFirst : ∃ b : Model 1, Equation a b :=
    simplexModelDiagonalEnd_homotopyStep (j := 0) A (hA 1) a fun S₁ S₂ _ _ =>
      ⟨0, by simpa only [comp_zero, zero_add] using ha S₁ S₂⟩
  let Stage (n : ℕ) := Σ c : Model n, {b : Model (n + 1) // Equation c b}
  let stage : ∀ n, Stage n := Nat.rec
    ⟨a, ⟨hFirst.choose, hFirst.choose_spec⟩⟩
    (fun n p =>
      let hNext := simplexModelDiagonalEnd_homotopyStep A (hA (n + 2)) p.2.1 fun S₁ S₂ _ _ =>
        ⟨simplexModelDiagonalEnd p.1, p.2.2 S₁ S₂⟩
      ⟨p.2.1, ⟨hNext.choose, hNext.choose_spec⟩⟩)
  exact ⟨fun n => (stage n).1, ha, fun n => (stage n).2.2⟩

private theorem simplexModelLinearize_boundary {M N : Type*}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {n : ℕ}
    (f : (Fin (n + 1) →o S) → M) (g : (Fin (n + 2) →o S) → N)
    (d : Fin (n + 2) → N →ₗ[k] M)
    (h : ∀ i x, f (simplexModelFace i x) = d i (g x)) (c : simplexModelChains k S (n + 1)) :
    simplexModelLinearize f (simplexModelBoundary n c) =
      ∑ i, (-1 : k) ^ i.val • d i (simplexModelLinearize g c) := by
  suffices heq : (simplexModelLinearize f).comp (simplexModelBoundary n) =
      ∑ i, (-1 : k) ^ i.val • (d i).comp (simplexModelLinearize g) by
    simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using
      DFunLike.congr_fun heq c
  apply Finsupp.lhom_ext
  intro x a
  simp only [LinearMap.comp_apply, simplexModelBoundary, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    simplexModelLinearize_single, h]

open scoped Simplicial in
/-- A formal chain of simplex maps acts contravariantly in the source degree
of the cosimplicial cochains. -/
private def simplexModelEval (F : CosimplicialObject (ModuleCat.{u} k)) (p n : ℕ) :
    simplexModelChains k (Fin (p + 1)) n →ₗ[k] (F.obj ⦋n⦌ →ₗ[k] F.obj ⦋p⦌) :=
  simplexModelLinearize (fun x => (F.map (SimplexCategory.Hom.mk x)).hom)

open scoped Simplicial in
private theorem simplexModelEval_boundary (F : CosimplicialObject (ModuleCat.{u} k)) (p n : ℕ)
    (c : simplexModelChains k (Fin (p + 1)) (n + 1)) :
    simplexModelEval F p n (simplexModelBoundary n c) =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val •
        (simplexModelEval F p (n + 1) c).comp (F.map (SimplexCategory.δ i)).hom := by
  exact simplexModelLinearize_boundary
    (fun x => (F.map (SimplexCategory.Hom.mk x : ⦋n⦌ ⟶ ⦋p⦌)).hom)
    (fun x => (F.map (SimplexCategory.Hom.mk x : ⦋n + 1⦌ ⟶ ⦋p⦌)).hom)
    (fun i => LinearMap.lcomp k (F.obj ⦋p⦌) (F.map (SimplexCategory.δ i)).hom)
    (fun i x => by
      change (F.map (SimplexCategory.δ i ≫ SimplexCategory.Hom.mk x)).hom = _
      rw [F.map_comp] <;> rfl) c

open scoped Simplicial in
/-- A simplex in the product of two standard simplices acts through the two
projections on the degreewise tensor product. -/
private def simplexModelDiagonalMap (F G : CosimplicialObject (ModuleCat.{u} k))
    {p q n : ℕ} (x : Fin (n + 1) →o Fin (p + 1) × Fin (q + 1)) :
    (F.obj ⦋n⦌ ⊗[k] G.obj ⦋n⦌) →ₗ[k] (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌) :=
  TensorProduct.map (F.map (SimplexCategory.Hom.mk (OrderHom.fst.comp x))).hom
    (G.map (SimplexCategory.Hom.mk (OrderHom.snd.comp x))).hom

open scoped Simplicial in
private theorem simplexModelDiagonalMap_face (F G : CosimplicialObject (ModuleCat.{u} k))
    {p q n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 2) →o Fin (p + 1) × Fin (q + 1)) :
    simplexModelDiagonalMap F G (simplexModelFace i x) =
      (simplexModelDiagonalMap F G x).comp
        (TensorProduct.map (F.map (SimplexCategory.δ i)).hom (G.map (SimplexCategory.δ i)).hom) := by
  change TensorProduct.map
    (F.map (SimplexCategory.δ i ≫ SimplexCategory.Hom.mk (OrderHom.fst.comp x))).hom
    (G.map (SimplexCategory.δ i ≫ SimplexCategory.Hom.mk (OrderHom.snd.comp x))).hom = _
  simp only [Functor.map_comp, ModuleCat.hom_comp, TensorProduct.map_comp, simplexModelDiagonalMap]

open scoped Simplicial in
private def simplexModelDiagonalEval (F G : CosimplicialObject (ModuleCat.{u} k)) (p q n : ℕ) :
    simplexModelChains k (Fin (p + 1) × Fin (q + 1)) n →ₗ[k]
      ((F.obj ⦋n⦌ ⊗[k] G.obj ⦋n⦌) →ₗ[k] (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌)) :=
  simplexModelLinearize (simplexModelDiagonalMap F G)

open scoped Simplicial in
private theorem simplexModelDiagonalEval_boundary (F G : CosimplicialObject (ModuleCat.{u} k))
    (p q n : ℕ) (c : simplexModelChains k (Fin (p + 1) × Fin (q + 1)) (n + 1)) :
    simplexModelDiagonalEval F G p q n (simplexModelBoundary n c) =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val •
        (simplexModelDiagonalEval F G p q (n + 1) c).comp
          (TensorProduct.map (F.map (SimplexCategory.δ i)).hom
            (G.map (SimplexCategory.δ i)).hom) :=
  simplexModelLinearize_boundary
    (simplexModelDiagonalMap F G (p := p) (q := q) (n := n))
    (simplexModelDiagonalMap F G (p := p) (q := q) (n := n + 1))
    (fun i => LinearMap.lcomp k (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌)
      (TensorProduct.map (F.map (SimplexCategory.δ i)).hom (G.map (SimplexCategory.δ i)).hom))
    (simplexModelDiagonalMap_face F G) c

open scoped Simplicial in
/-- Evaluation in a single tensor bidegree acts independently on each factor. -/
private def simplexModelTensorEval (F G : CosimplicialObject (ModuleCat.{u} k)) (p q a b : ℕ) :
    simplexModelChains k (Fin (p + 1)) a ⊗[k] simplexModelChains k (Fin (q + 1)) b →ₗ[k]
      ((F.obj ⦋a⦌ ⊗[k] G.obj ⦋b⦌) →ₗ[k] (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌)) :=
  TensorProduct.map₂ (simplexModelEval F p a) (simplexModelEval G q b)

open scoped Simplicial in
private theorem simplexModelTensorEval_tmul (F G : CosimplicialObject (ModuleCat.{u} k))
    (p q a b : ℕ) (c : simplexModelChains k (Fin (p + 1)) a)
    (e : simplexModelChains k (Fin (q + 1)) b) :
    simplexModelTensorEval F G p q a b (c ⊗ₜ[k] e) =
      TensorProduct.map (simplexModelEval F p a c) (simplexModelEval G q b e) :=
  TensorProduct.map₂_apply_tmul (simplexModelEval F p a) (simplexModelEval G q b) c e

open AlgebraicTopology.AlternatingCofaceMapComplex in
open scoped Simplicial in
private theorem simplexModelEval_boundary_eq_comp (F : CosimplicialObject (ModuleCat.{u} k))
    (p n : ℕ) (c : simplexModelChains k (Fin (p + 1)) (n + 1)) :
    simplexModelEval F p n (simplexModelBoundary n c) =
      (simplexModelEval F p (n + 1) c).comp (objD F n).hom := by
  rw [simplexModelEval_boundary]
  simp only [objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul, CosimplicialObject.δ]
  apply LinearMap.ext
  intro x
  simp only [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one,
    LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul]

open AlgebraicTopology.AlternatingCofaceMapComplex in
open scoped Simplicial in
private theorem simplexModelTensorEval_boundary_fst (F G : CosimplicialObject (ModuleCat.{u} k))
    (p q a b : ℕ) :
    (simplexModelTensorEval F G p q a b).comp
        (TensorProduct.map (simplexModelBoundary a) LinearMap.id) =
      (LinearMap.lcomp k (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌)
        (TensorProduct.map (objD F a).hom LinearMap.id)).comp
        (simplexModelTensorEval F G p q (a + 1) b) := by
  apply TensorProduct.ext'
  intro c e
  change simplexModelTensorEval F G p q a b
      (TensorProduct.map (simplexModelBoundary a) LinearMap.id (c ⊗ₜ[k] e)) =
    (simplexModelTensorEval F G p q (a + 1) b (c ⊗ₜ[k] e)).comp
      (TensorProduct.map (objD F a).hom LinearMap.id)
  simp only [TensorProduct.map_tmul, LinearMap.id_apply,
    simplexModelTensorEval_tmul, simplexModelEval_boundary_eq_comp,
    ← TensorProduct.map_comp, LinearMap.comp_id]

open AlgebraicTopology.AlternatingCofaceMapComplex in
open scoped Simplicial in
private theorem simplexModelTensorEval_boundary_snd (F G : CosimplicialObject (ModuleCat.{u} k))
    (p q a b : ℕ) :
    (simplexModelTensorEval F G p q a b).comp
        (TensorProduct.map LinearMap.id (simplexModelBoundary b)) =
      (LinearMap.lcomp k (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌)
        (TensorProduct.map LinearMap.id (objD G b).hom)).comp
        (simplexModelTensorEval F G p q a (b + 1)) := by
  apply TensorProduct.ext'
  intro c e
  change simplexModelTensorEval F G p q a b
      (TensorProduct.map LinearMap.id (simplexModelBoundary b) (c ⊗ₜ[k] e)) =
    (simplexModelTensorEval F G p q a (b + 1) (c ⊗ₜ[k] e)).comp
      (TensorProduct.map LinearMap.id (objD G b).hom)
  simp only [TensorProduct.map_tmul, LinearMap.id_apply,
    simplexModelTensorEval_tmul, simplexModelEval_boundary_eq_comp,
    ← TensorProduct.map_comp, LinearMap.comp_id]

open AlgebraicTopology.AlternatingCofaceMapComplex in
open scoped Simplicial in
/-- The two incoming chain boundaries at a bidegree evaluate by precomposition
with the corresponding cochain differentials, with the totalization sign on the second. -/
private theorem simplexModelTensorEval_boundary (F G : CosimplicialObject (ModuleCat.{u} k))
    (p q a b : ℕ)
    (c : simplexModelChains k (Fin (p + 1)) (a + 1) ⊗[k] simplexModelChains k (Fin (q + 1)) b)
    (e : simplexModelChains k (Fin (p + 1)) a ⊗[k] simplexModelChains k (Fin (q + 1)) (b + 1)) :
    simplexModelTensorEval F G p q a b
        (TensorProduct.map (simplexModelBoundary a) LinearMap.id c +
          (-1 : k) ^ a • TensorProduct.map LinearMap.id (simplexModelBoundary b) e) =
      (simplexModelTensorEval F G p q (a + 1) b c).comp
          (TensorProduct.map (objD F a).hom LinearMap.id) +
        (-1 : k) ^ a • (simplexModelTensorEval F G p q a (b + 1) e).comp
          (TensorProduct.map LinearMap.id (objD G b).hom) := by
  have hf := DFunLike.congr_fun (simplexModelTensorEval_boundary_fst F G p q a b) c
  have hg := DFunLike.congr_fun (simplexModelTensorEval_boundary_snd F G p q a b) e
  rw [map_add, map_smul]
  exact congrArg₂ (fun f g => f + (-1 : k) ^ a • g) hf hg

open scoped Simplicial in
private theorem simplexModelTensorEval_frontBack
    (F G : CosimplicialObject (ModuleCat.{u} k)) (a b : ℕ) :
    simplexModelTensorEval F G (a + b) (a + b) a b
      (Finsupp.single (frontSimplexMap a b).toOrderHom 1 ⊗ₜ[k]
        Finsupp.single (backSimplexMap a b).toOrderHom 1) =
      (F.map (frontSimplexMap a b) ⊗ₘ G.map (backSimplexMap a b)).hom := by
  change simplexModelTensorEval F G (a + b) (a + b) a b (_ ⊗ₜ[k] _) =
    TensorProduct.map (F.map (frontSimplexMap a b)).hom (G.map (backSimplexMap a b)).hom
  simp only [simplexModelTensorEval_tmul, simplexModelEval,
    simplexModelLinearize_single, one_smul, SimplexCategory.Hom.mk_toOrderHom]

#print axioms frontSimplexMap
#print axioms backSimplexMap
#print axioms simplexModelTensorEval_frontBack
#print axioms simplexModelDiagonalEnd_single
#print axioms simplexModelDiagonalEnd_naturality
#print axioms simplexModelDiagonalEnd_of_naturality
#print axioms simplexModelDiagonalEnd_boundary
#print axioms simplexModelDiagonalEnd_residual
#print axioms simplexModelResidual_comp_boundary
#print axioms simplexModelDiagonalEnd_homotopyStep
#print axioms simplexModelDiagonalEnd_homotopyZero
#print axioms simplexModelDiagonalEnd_homotopyFamily
#print axioms simplexModelEval_boundary
#print axioms simplexModelDiagonalEval_boundary
#print axioms simplexModelTensorEval_boundary

end HodgeLean.Foundations.Library.Cosimplicial
