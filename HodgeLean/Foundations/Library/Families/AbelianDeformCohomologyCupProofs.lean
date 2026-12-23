module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupLawsDefs
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The front/back cup on all-tuples Čech cochains, its descent, and the degree-zero augmentation. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interMap π lift lift_comp_π d_comp_π)
open scoped MonoidalCategory CategoryTheory.MonObj DirectSum TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

private theorem cechFamily_ext {X : Over B} {I : Type u} (U : I → X.left.Opens)
    {n : ℕ} {x y : ((cechComplexFunctor U).obj (structureSections X)).X n}
    (h : ∀ s : Fin (n + 1) → I,
      (π U (structureSections (k := k) X) n s).hom x =
        (π U (structureSections (k := k) X) n s).hom y) : x = y := by
  let P := structureSections (k := k) X
  let C := (cechComplexFunctor U).obj P
  let L (z : C.X n) : ModuleCat.of k k ⟶ C.X n :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k (↑(C.X n)) z)
  have hL : L x = L y := by
    apply Stacks.CategoryTheory.CechComplex.hom_ext U P (n := n)
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (π U P n s).hom (r • x) = (π U P n s).hom (r • y)
    rw [map_smul, map_smul]
    exact congrArg (r • ·) (h s)
  have hOne (z : C.X n) : (L z).hom 1 = z := by
    change (1 : k) • z = z
    exact one_smul k z
  exact (hOne x).symm.trans ((congrArg (fun f : ModuleCat.of k k ⟶ C.X n => f.hom 1) hL).trans
    (hOne y))

section CochainCup

variable {X : Over (Spec (CommRingCat.of k))}
variable {K : X.left.OrderedAffineCover}

local notation "front[" a "," b "]" =>
  Fin.castLE (Nat.succ_le_succ (Nat.le_add_right a b))
local notation "back[" a "," b "]" =>
  fun i : Fin (b + 1) => Fin.natAdd a i

private theorem cochain_ext {n : ℕ} {x y : (structureCech (k := k) X K).X n}
    (h : ∀ s : Fin (n + 1) → K.ι,
      (π K.U (structureSections (k := k) X) n s).hom x =
        (π K.U (structureSections (k := k) X) n s).hom y) : x = y :=
  cechFamily_ext K.U h

private noncomputable def sectionOfScalar {V : X.left.Opens} (z : Γ(X.left, V)) :
    ModuleCat.of k k ⟶ (structureSections (k := k) X).obj (op V) := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom V
  exact ModuleCat.ofHom (LinearMap.toSpanSingleton k (↑Γ(X.left, V)) z)

private theorem sectionOfScalar_one {V : X.left.Opens} (z : Γ(X.left, V)) :
    (sectionOfScalar (X := X) z).hom 1 = z := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom V
  change (1 : k) • z = z
  exact one_smul k z

private def cochainOf {n : ℕ}
    (f : ∀ s : Fin (n + 1) → K.ι, Γ(X.left, inter K.U s)) :
    (structureCech (k := k) X K).X n :=
  (lift K.U (structureSections (k := k) X)
    (fun s => sectionOfScalar (X := X) (f s))).hom 1

private theorem cochainOf_apply {n : ℕ}
    (f : ∀ s : Fin (n + 1) → K.ι, Γ(X.left, inter K.U s)) (s : Fin (n + 1) → K.ι) :
    (π K.U (structureSections (k := k) X) n s).hom (cochainOf (X := X) (K := K) f) = f s := by
  let P := structureSections (k := k) X
  have h := congrArg (fun g : ModuleCat.of k k ⟶ P.obj (op (inter K.U s)) => g.hom 1)
    (lift_comp_π K.U P (fun t => sectionOfScalar (X := X) (f t)) s)
  exact h.trans (sectionOfScalar_one (X := X) (f s))

private noncomputable def restrictTuple {m n : ℕ} (s : Fin m → K.ι) (r : Fin n → Fin m) :
    Γ(X.left, inter K.U (s ∘ r)) →+* Γ(X.left, inter K.U s) :=
  (X.left.presheaf.map (interMap K.U s r).op).hom

private noncomputable abbrev restrictedValue {m n : ℕ} (s : Fin m → K.ι)
    (r : Fin (n + 1) → Fin m) (x : (structureCech (k := k) X K).X n) :
    Γ(X.left, inter K.U s) :=
  restrictTuple (X := X) (K := K) s r
    ((π K.U (structureSections (k := k) X) n (s ∘ r)).hom x)

private theorem restrictedValue_add {m n : ℕ} (s : Fin m → K.ι)
    (r : Fin (n + 1) → Fin m) (x y : (structureCech (k := k) X K).X n) :
    restrictedValue (X := X) (K := K) s r (x + y) =
      restrictedValue (X := X) (K := K) s r x + restrictedValue (X := X) (K := K) s r y := by
  let f : inter K.U s ⟶ inter K.U (s ∘ r) := interMap K.U s r
  let P := structureSections (k := k) X
  let g := ((P.map f.op).hom).comp (π K.U P n (s ∘ r)).hom
  exact g.map_add x y

private theorem restrictedValue_smul {m n : ℕ} (s : Fin m → K.ι)
    (r : Fin (n + 1) → Fin m) (a : k) (x : (structureCech (k := k) X K).X n) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom (inter K.U s)
    restrictedValue (X := X) (K := K) s r (a • x) =
      a • restrictedValue (X := X) (K := K) s r x := by
  let f : inter K.U s ⟶ inter K.U (s ∘ r) := interMap K.U s r
  let P := structureSections (k := k) X
  let g := ((P.map f.op).hom).comp (π K.U P n (s ∘ r)).hom
  exact g.map_smul a x

private theorem restrictTuple_comp {m n l : ℕ} (s : Fin m → K.ι)
    (r : Fin n → Fin m) (t : Fin l → Fin n) (x : Γ(X.left, inter K.U (s ∘ r ∘ t))) :
    restrictTuple (X := X) (K := K) s r (restrictTuple (X := X) (K := K) (s ∘ r) t x) =
      restrictTuple (X := X) (K := K) s (r ∘ t) x := by
  unfold restrictTuple
  rw [Stacks.CategoryTheory.CechComplex.interMap_comp, op_comp, Functor.map_comp, CommRingCat.comp_apply]

private def cochainCup (a b : ℕ) : (structureCech (k := k) X K).X a →ₗ[k] (structureCech (k := k) X K).X b →ₗ[k] (structureCech (k := k) X K).X (a + b) :=
  LinearMap.mk₂ k
    (fun x y => cochainOf (X := X) (K := K) fun s =>
      restrictedValue (X := X) (K := K) s front[a, b] x * restrictedValue (X := X) (K := K) s back[a, b] y)
    (fun x x' y => cochain_ext (X := X) (K := K) fun s => by
      simp only [cochainOf_apply (X := X) (K := K), map_add,
        restrictedValue_add (X := X) (K := K), add_mul]
      rfl)
    (fun r x y => cochain_ext (X := X) (K := K) fun s => by
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom (inter K.U s)
      simp only [cochainOf_apply (X := X) (K := K), map_smul,
        restrictedValue_smul (X := X) (K := K), smul_mul_assoc]
      rfl)
    (fun x y y' => cochain_ext (X := X) (K := K) fun s => by
      simp only [cochainOf_apply (X := X) (K := K), map_add,
        restrictedValue_add (X := X) (K := K), mul_add]
      rfl)
    (fun r x y => cochain_ext (X := X) (K := K) fun s => by
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom (inter K.U s)
      simp only [cochainOf_apply (X := X) (K := K), map_smul,
        restrictedValue_smul (X := X) (K := K), mul_smul_comm]
      rfl)

private theorem cochainCup_apply {a b : ℕ} (x : (structureCech (k := k) X K).X a) (y : (structureCech (k := k) X K).X b)
    (s : Fin (a + b + 1) → K.ι) :
    (π K.U (structureSections (k := k) X) (a + b) s).hom (cochainCup (X := X) (K := K) a b x y) =
      restrictedValue (X := X) (K := K) s front[a, b] x * restrictedValue (X := X) (K := K) s back[a, b] y :=
  cochainOf_apply (X := X) (K := K) _ s

private theorem restrict_homOfLE {m n : ℕ} (s : Fin m → K.ι) (r : Fin n → Fin m)
    (h : inter K.U s ≤ inter K.U (s ∘ r)) (z : Γ(X.left, inter K.U (s ∘ r))) :
    (X.left.presheaf.map (homOfLE h).op).hom z = restrictTuple (X := X) (K := K) s r z := by
  change (X.left.presheaf.map (homOfLE h).op).hom z =
    (X.left.presheaf.map (interMap K.U s r).op).hom z
  rw [show homOfLE h = interMap K.U s r from Subsingleton.elim _ _]

private theorem restrictCupComponent {m a b : ℕ} (s : Fin m → K.ι)
    (r : Fin (a + b + 1) → Fin m)
    (x : Γ(X.left, inter K.U ((s ∘ r) ∘ front[a, b])))
    (y : Γ(X.left, inter K.U ((s ∘ r) ∘ back[a, b]))) :
    restrictTuple (X := X) (K := K) s r
        (cupComponent (X := X) (K := K) (a := a) (b := b) (s ∘ r) x y) =
      restrictTuple (X := X) (K := K) s (r ∘ front[a, b]) x *
        restrictTuple (X := X) (K := K) s (r ∘ back[a, b]) y := by
  simp only [cupComponent, restrict_homOfLE (X := X) (K := K), map_mul,
    restrictTuple_comp (X := X) (K := K)]
  rfl

private theorem structureCech_frontBackCup_components {a b : ℕ} (x : (structureCech (k := k) X K).X a) (y : (structureCech (k := k) X K).X b)
    (s : Fin (a + b + 1) → K.ι) :
    (π K.U (structureSections (k := k) X) (a + b) s).hom (cochainCup (X := X) (K := K) a b x y) =
      cupComponent (X := X) (K := K) (a := a) (b := b) s
        ((π K.U (structureSections (k := k) X) a (s ∘ front[a, b])).hom x)
        ((π K.U (structureSections (k := k) X) b (s ∘ back[a, b])).hom y) := by
  rw [cochainCup_apply (X := X) (K := K)]
  let P := structureSections (k := k) X
  let xFront : Γ(X.left, inter K.U (s ∘ front[a, b])) := (π K.U P a (s ∘ front[a, b])).hom x
  let yBack : Γ(X.left, inter K.U (s ∘ back[a, b])) := (π K.U P b (s ∘ back[a, b])).hom y
  change restrictTuple (X := X) (K := K) s front[a, b] xFront *
      restrictTuple (X := X) (K := K) s back[a, b] yBack =
    cupComponent (X := X) (K := K) (a := a) (b := b) s xFront yBack
  unfold cupComponent
  exact congrArg₂ (· * ·)
    (restrict_homOfLE (X := X) (K := K) s front[a, b] _ xFront).symm
    (restrict_homOfLE (X := X) (K := K) s back[a, b] _ yBack).symm

private theorem differential_restrictedValue {m n : ℕ} (s : Fin m → K.ι)
    (r : Fin (n + 2) → Fin m) (x : (structureCech (k := k) X K).X n) :
    restrictedValue (X := X) (K := K) s r (((structureCech (k := k) X K).d n (n + 1)).hom x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • restrictedValue (X := X) (K := K) s (r ∘ i.succAbove) x := by
  have h := congrArg
    (fun f : (structureCech (k := k) X K).X n ⟶ (structureSections (k := k) X).obj (op (inter K.U (s ∘ r))) => f.hom x)
    (d_comp_π K.U (structureSections (k := k) X) n (s ∘ r))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply] at h
  let P := structureSections (k := k) X
  let C := structureCech (k := k) X K
  let ρ := restrictTuple (X := X) (K := K) s r
  let term (i : Fin (n + 2)) : Γ(X.left, inter K.U (s ∘ r)) :=
    (-1 : ℤ) ^ (i : ℕ) • restrictedValue (X := X) (K := K) (s ∘ r) i.succAbove x
  have hd : (π K.U P (n + 1) (s ∘ r)).hom ((C.d n (n + 1)).hom x) = ∑ i, term i := h
  change ρ ((π K.U P (n + 1) (s ∘ r)).hom ((C.d n (n + 1)).hom x)) = _
  calc
    _ = ρ (∑ i, term i) := congrArg ρ hd
    _ = ∑ i, ρ (term i) := map_sum ρ term Finset.univ
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ρ ((-1 : ℤ) ^ (i : ℕ) •
        restrictedValue (X := X) (K := K) (s ∘ r) i.succAbove x) = _
      rw [map_zsmul ρ]
      exact congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·)
        (restrictTuple_comp (X := X) (K := K) s r i.succAbove
          ((π K.U P n ((s ∘ r) ∘ i.succAbove)).hom x))

private def cochainCupTo {a b n : ℕ} (h : a + b = n) :
    (structureCech (k := k) X K).X a →ₗ[k] (structureCech (k := k) X K).X b →ₗ[k] (structureCech (k := k) X K).X n :=
  h ▸ cochainCup (X := X) (K := K) a b

private theorem restrictedValue_cochainCupTo {a b n m : ℕ} (h : a + b = n)
    (s : Fin m → K.ι) (r : Fin (n + 1) → Fin m) (x : (structureCech (k := k) X K).X a) (y : (structureCech (k := k) X K).X b) :
    restrictedValue (X := X) (K := K) s r (cochainCupTo (X := X) (K := K) h x y) =
      restrictedValue (X := X) (K := K) s (r ∘ Fin.cast (congrArg (· + 1) h) ∘ front[a, b]) x *
        restrictedValue (X := X) (K := K) s (r ∘ Fin.cast (congrArg (· + 1) h) ∘ back[a, b]) y := by
  subst n
  change restrictTuple (X := X) (K := K) s r ((π K.U (structureSections (k := k) X) (a + b) (s ∘ r)).hom (cochainCup (X := X) (K := K) a b x y)) = _
  rw [structureCech_frontBackCup_components (X := X) (K := K)]
  exact restrictCupComponent (X := X) (K := K) s r _ _


private theorem restrictedValue_id {n : ℕ} (s : Fin (n + 1) → K.ι) (x : (structureCech (k := k) X K).X n) :
    restrictedValue (X := X) (K := K) s id x = (π K.U (structureSections (k := k) X) n s).hom x := by
  let z : Γ(X.left, inter K.U s) := (π K.U (structureSections (k := k) X) n s).hom x
  change restrictTuple (X := X) (K := K) s id z = z
  unfold restrictTuple
  rw [Stacks.CategoryTheory.CechComplex.interMap_id, op_id]
  exact congrArg (fun f : Γ(X.left, inter K.U s) ⟶ Γ(X.left, inter K.U s) => f.hom z)
    (X.left.presheaf.map_id (op (inter K.U s)))

private theorem val_skip {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  by_cases h : j.val < i.val
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt h)]
    rfl

private abbrev leftOfPivot (a b : ℕ) : Fin (a + 2) → Fin (a + b + 2) :=
  Fin.cast (by omega) ∘ front[a + 1, b]

private abbrev rightOfPivot (a b : ℕ) : Fin (b + 2) → Fin (a + b + 2) :=
  back[a, b + 1]

private abbrev leftFaceIndex (a b : ℕ) : Fin (a + 1) → Fin (a + b + 2) :=
  Fin.cast (by omega) ∘ Fin.castAdd (b + 1)

private abbrev rightFaceIndex (a b : ℕ) : Fin (b + 1) → Fin (a + b + 2) :=
  Fin.cast (by omega) ∘ Fin.natAdd (a + 1)

private theorem front_skip_left (a b : ℕ) (i : Fin (a + 1)) :
    (leftFaceIndex a b i).succAbove ∘ front[a, b] =
      leftOfPivot a b ∘ i.castSucc.succAbove := by
  funext j
  apply Fin.ext
  simp only [Function.comp_apply, val_skip, leftFaceIndex, leftOfPivot, Fin.val_cast,
    Fin.val_castAdd, Fin.val_castSucc, Fin.coe_castLE]

private theorem back_skip_left (a b : ℕ) (i : Fin (a + 1)) :
    (leftFaceIndex a b i).succAbove ∘ back[a, b] =
      Fin.cast (by omega) ∘ back[a + 1, b] := by
  funext j
  apply Fin.ext
  simp only [Function.comp_apply, val_skip, leftFaceIndex, Fin.val_cast, Fin.val_castAdd,
    Fin.val_natAdd]
  split <;> omega

private theorem front_skip_right (a b : ℕ) (i : Fin (b + 1)) :
    (rightFaceIndex a b i).succAbove ∘ front[a, b] = front[a, b + 1] := by
  funext j
  apply Fin.ext
  simp only [Function.comp_apply, val_skip, rightFaceIndex, Fin.val_cast, Fin.coe_castLE,
    Fin.val_natAdd]
  split <;> omega

private theorem back_skip_right (a b : ℕ) (i : Fin (b + 1)) :
    (rightFaceIndex a b i).succAbove ∘ back[a, b] =
      rightOfPivot a b ∘ i.succ.succAbove := by
  funext j
  apply Fin.ext
  simp only [Function.comp_apply, val_skip, rightFaceIndex, rightOfPivot, Fin.val_cast,
    Fin.val_natAdd, Fin.val_succ]
  split <;> split <;> omega

private theorem front_skip_pivot (a b : ℕ) :
    leftOfPivot a b ∘ (Fin.last (a + 1)).succAbove = front[a, b + 1] := by
  funext j
  apply Fin.ext
  simp only [Function.comp_apply, val_skip, leftOfPivot, Fin.val_cast, Fin.coe_castLE,
    Fin.val_last]
  split <;> omega

private theorem back_skip_pivot (a b : ℕ) :
    rightOfPivot a b ∘ (0 : Fin (b + 2)).succAbove =
      Fin.cast (by omega) ∘ back[a + 1, b] := by
  funext j
  apply Fin.ext
  simp only [Function.comp_apply, val_skip, rightOfPivot, Fin.val_cast, Fin.val_natAdd,
    Fin.val_zero, Nat.not_lt_zero, if_false]
  omega

private theorem sum_over_pivot {M : Type*} [AddCommMonoid M] (a b : ℕ)
    (f : Fin (a + b + 2) → M) :
    ∑ i, f i = (∑ i, f (leftFaceIndex a b i)) + ∑ j, f (rightFaceIndex a b j) := by
  let e : Fin ((a + 1) + (b + 1)) ≃ Fin (a + b + 2) := finCongr (by omega)
  rw [← e.sum_comp f]
  exact Fin.sum_univ_add (f ∘ e)

private theorem signed_face_sums {R : Type*} [Ring R] (a b : ℕ) (x₀ y₀ : R)
    (u : Fin (a + 1) → R) (v : Fin (b + 1) → R) :
    (∑ i : Fin (a + 1), (-1 : ℤ) ^ (i : ℕ) • (u i * y₀)) +
        (∑ j : Fin (b + 1), (-1 : ℤ) ^ (a + 1 + (j : ℕ)) • (x₀ * v j)) =
      ((∑ i : Fin (a + 1), (-1 : ℤ) ^ (i : ℕ) • u i) + (-1 : ℤ) ^ (a + 1) • x₀) * y₀ +
        (-1 : ℤ) ^ a • (x₀ * (y₀ + ∑ j : Fin (b + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • v j)) := by
  simp only [add_mul, mul_add, smul_add, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Nat.add_assoc, Nat.add_comm 1]
  rw [pow_succ' (-1 : ℤ) a, neg_mul, one_mul, neg_zsmul]
  abel

private theorem structureCech_frontBackCup_leibniz {a b : ℕ} (x : (structureCech (k := k) X K).X a) (y : (structureCech (k := k) X K).X b) :
    ((structureCech (k := k) X K).d (a + b) (a + b + 1)).hom (cochainCup (X := X) (K := K) a b x y) =
      cochainCupTo (X := X) (K := K) (show (a + 1) + b = a + b + 1 by omega) (((structureCech (k := k) X K).d a (a + 1)).hom x) y +
        ((-1 : ℤ) ^ a) • cochainCupTo (X := X) (K := K) (show a + (b + 1) = a + b + 1 by omega)
          x (((structureCech (k := k) X K).d b (b + 1)).hom y) := by
  apply cochain_ext (X := X) (K := K)
  intro s
  rw [← restrictedValue_id (X := X) (K := K), differential_restrictedValue (X := X) (K := K)]
  simp only [map_add, map_zsmul]
  rw [← restrictedValue_id (X := X) (K := K) s (cochainCupTo (X := X) (K := K) _ _ y), restrictedValue_cochainCupTo (X := X) (K := K),
    ← restrictedValue_id (X := X) (K := K) s (cochainCupTo (X := X) (K := K) _ x _), restrictedValue_cochainCupTo (X := X) (K := K)]
  simp only [Function.id_comp]
  change (∑ i : Fin (a + b + 2), (-1 : ℤ) ^ (i : ℕ) •
      restrictedValue (X := X) (K := K) s i.succAbove (cochainCup (X := X) (K := K) a b x y)) =
    restrictedValue (X := X) (K := K) s (leftOfPivot a b) (((structureCech (k := k) X K).d a (a + 1)).hom x) *
        restrictedValue (X := X) (K := K) s (Fin.cast (by omega) ∘ back[a + 1, b]) y +
      ((-1 : ℤ) ^ a) • (restrictedValue (X := X) (K := K) s front[a, b + 1] x *
        restrictedValue (X := X) (K := K) s (rightOfPivot a b) (((structureCech (k := k) X K).d b (b + 1)).hom y))
  have hv (r : Fin (a + b + 1) → Fin (a + b + 2)) :=
    restrictedValue_cochainCupTo (X := X) (K := K) rfl s r x y
  change ∀ r, (restrictedValue (X := X) (K := K) s r (cochainCup (X := X) (K := K) a b x y)) = _ at hv
  simp only [Fin.cast_refl, Function.id_comp, Function.comp_id, id_eq] at hv
  simp only [hv, differential_restrictedValue (X := X) (K := K)]
  let leftTerm (i : Fin (a + 2)) :=
    (-1 : ℤ) ^ (i : ℕ) • restrictedValue (X := X) (K := K) s (leftOfPivot a b ∘ i.succAbove) x
  let rightTerm (i : Fin (b + 2)) :=
    (-1 : ℤ) ^ (i : ℕ) • restrictedValue (X := X) (K := K) s (rightOfPivot a b ∘ i.succAbove) y
  rw [sum_over_pivot a b, Fin.sum_univ_castSucc leftTerm, Fin.sum_univ_succ rightTerm]
  simp only [leftTerm, rightTerm, front_skip_left, back_skip_left, front_skip_right,
    back_skip_right, front_skip_pivot, back_skip_pivot]
  simp only [leftFaceIndex, rightFaceIndex, Function.comp_apply, Fin.val_cast, Fin.val_castAdd,
    Fin.val_natAdd, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero, one_smul]
  exact signed_face_sums a b
    (restrictedValue (X := X) (K := K) s front[a, b + 1] x)
    (restrictedValue (X := X) (K := K) s (Fin.cast (by omega) ∘ back[a + 1, b]) y)
    (fun i => restrictedValue (X := X) (K := K) s (leftOfPivot a b ∘ i.castSucc.succAbove) x)
    (fun j => restrictedValue (X := X) (K := K) s (rightOfPivot a b ∘ j.succ.succAbove) y)


private theorem cycle_d {n : ℕ} (x : (structureCech (k := k) X K).cycles n) :
    ((structureCech (k := k) X K).d n (n + 1)).hom (((structureCech (k := k) X K).iCycles n).hom x) = 0 := by
  exact congrArg (fun f : (structureCech (k := k) X K).cycles n ⟶ (structureCech (k := k) X K).X (n + 1) => f.hom x) ((structureCech (k := k) X K).iCycles_d n (n + 1))

private def cochainFromScalar {n : ℕ} (x : (structureCech (k := k) X K).X n) :
    ModuleCat.of k k ⟶ (structureCech (k := k) X K).X n :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k (↑((structureCech (k := k) X K).X n)) x)

private theorem cochainFromScalar_d {n : ℕ} (x : (structureCech (k := k) X K).X n)
    (hx : ((structureCech (k := k) X K).d n (n + 1)).hom x = 0) :
    cochainFromScalar (X := X) (K := K) x ≫ (structureCech (k := k) X K).d n (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ((structureCech (k := k) X K).d n (n + 1)).hom (r • x) = 0
  rw [map_smul, hx, smul_zero]

private def cycleOf {n : ℕ} (x : (structureCech (k := k) X K).X n)
    (hx : ((structureCech (k := k) X K).d n (n + 1)).hom x = 0) :
    (structureCech (k := k) X K).cycles n :=
  ((structureCech (k := k) X K).liftCycles' (i := n)
    (cochainFromScalar (X := X) (K := K) x) (n + 1) (ComplexShape.up_mk (α := ℕ) n (n + 1) rfl)
    (cochainFromScalar_d (X := X) (K := K) x hx)).hom 1

private theorem cycleOf_val {n : ℕ} (x : (structureCech (k := k) X K).X n)
    (hx : ((structureCech (k := k) X K).d n (n + 1)).hom x = 0) :
    ((structureCech (k := k) X K).iCycles n).hom (cycleOf (X := X) (K := K) x hx) = x := by
  let C := structureCech (k := k) X K
  have hnext : (ComplexShape.up ℕ).next n = n + 1 :=
    (ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk (α := ℕ) n (n + 1) rfl)
  have h := congrArg (fun f : ModuleCat.of k k ⟶ C.X n => f.hom 1)
    (C.liftCycles_i (i := n) (cochainFromScalar (X := X) (K := K) x) (n + 1) hnext
      (cochainFromScalar_d (X := X) (K := K) x hx))
  change (C.iCycles n).hom (cycleOf (X := X) (K := K) x hx) = (1 : k) • x at h
  exact h.trans (one_smul k x)

private theorem toCycles_val {i n : ℕ} (x : (structureCech (k := k) X K).X i) :
    ((structureCech (k := k) X K).iCycles n).hom (((structureCech (k := k) X K).toCycles i n).hom x) = ((structureCech (k := k) X K).d i n).hom x :=
  congrArg (fun f : (structureCech (k := k) X K).X i ⟶ (structureCech (k := k) X K).X n => f.hom x) ((structureCech (k := k) X K).toCycles_i i n)

private theorem toCycles_class {i n : ℕ} (x : (structureCech (k := k) X K).X i) :
    ((structureCech (k := k) X K).homologyπ n).hom (((structureCech (k := k) X K).toCycles i n).hom x) = 0 :=
  congrArg (fun f : (structureCech (k := k) X K).X i ⟶ (structureCech (k := k) X K).homology n => f.hom x) ((structureCech (k := k) X K).toCycles_comp_homologyπ i n)

private def cycleCup {a b : ℕ} (x : (structureCech (k := k) X K).cycles a) (y : (structureCech (k := k) X K).cycles b) : (structureCech (k := k) X K).cycles (a + b) :=
  cycleOf (X := X) (K := K) (cochainCup (X := X) (K := K) a b (((structureCech (k := k) X K).iCycles a).hom x) (((structureCech (k := k) X K).iCycles b).hom y)) (by
    rw [structureCech_frontBackCup_leibniz (X := X) (K := K), cycle_d (X := X) (K := K), cycle_d (X := X) (K := K), map_zero, LinearMap.zero_apply,
      map_zero, smul_zero, add_zero])

private theorem cycleCup_val {a b : ℕ} (x : (structureCech (k := k) X K).cycles a) (y : (structureCech (k := k) X K).cycles b) :
    ((structureCech (k := k) X K).iCycles (a + b)).hom (cycleCup (X := X) (K := K) x y) =
      cochainCup (X := X) (K := K) a b (((structureCech (k := k) X K).iCycles a).hom x) (((structureCech (k := k) X K).iCycles b).hom y) :=
  cycleOf_val (X := X) (K := K) _ _

private def cycleCupClass (a b : ℕ) :
    (structureCech (k := k) X K).cycles a →ₗ[k] (structureCech (k := k) X K).cycles b →ₗ[k] (structureCech (k := k) X K).homology (a + b) :=
  let inject := (ModuleCat.mono_iff_injective ((structureCech (k := k) X K).iCycles (a + b))).mp inferInstance
  LinearMap.mk₂ k (fun x y => ((structureCech (k := k) X K).homologyπ (a + b)).hom (cycleCup (X := X) (K := K) x y))
    (fun x x' y => by
      rw [← map_add]
      congr 1
      apply inject
      simp only [cycleCup_val (X := X) (K := K), map_add, LinearMap.add_apply])
    (fun r x y => by
      rw [← map_smul]
      congr 1
      apply inject
      simp only [cycleCup_val (X := X) (K := K), map_smul, LinearMap.smul_apply])
    (fun x y y' => by
      rw [← map_add]
      congr 1
      apply inject
      simp only [cycleCup_val (X := X) (K := K), map_add])
    (fun r x y => by
      rw [← map_smul]
      congr 1
      apply inject
      simp only [cycleCup_val (X := X) (K := K), map_smul])

private theorem cochainCupTo_cancel {a b n : ℕ} (h : a + b = n) (x : (structureCech (k := k) X K).X a) (y : (structureCech (k := k) X K).X b) :
    (h.symm ▸ cochainCupTo (X := X) (K := K) h x y : (structureCech (k := k) X K).X (a + b)) = cochainCup (X := X) (K := K) a b x y := by
  subst n
  rfl

private theorem differential_cast {i j j' : ℕ} (h : j = j') (z : (structureCech (k := k) X K).X i) :
    ((structureCech (k := k) X K).d i j').hom z = h ▸ ((structureCech (k := k) X K).d i j).hom z := by
  subst j'
  rfl

private theorem cup_boundary_left {a b : ℕ} (i : ℕ)
    (x : (structureCech (k := k) X K).X i) (y : (structureCech (k := k) X K).cycles b) :
    cycleCupClass (X := X) (K := K) a b (((structureCech (k := k) X K).toCycles i a).hom x) y = 0 := by
  by_cases h : (ComplexShape.up ℕ).Rel i a
  · change i + 1 = a at h
    subst a
    have hdeg : i + b + 1 = (i + 1) + b := by omega
    have hl := structureCech_frontBackCup_leibniz (X := X) (K := K) x (((structureCech (k := k) X K).iCycles b).hom y)
    rw [cycle_d (X := X) (K := K), map_zero, smul_zero, add_zero] at hl
    have hv : ((structureCech (k := k) X K).d (i + b) ((i + 1) + b)).hom
        (cochainCup (X := X) (K := K) i b x (((structureCech (k := k) X K).iCycles b).hom y)) =
        cochainCup (X := X) (K := K) (i + 1) b (((structureCech (k := k) X K).d i (i + 1)).hom x) (((structureCech (k := k) X K).iCycles b).hom y) := by
      rw [differential_cast (X := X) (K := K) hdeg, hl]
      exact cochainCupTo_cancel (X := X) (K := K) hdeg.symm _ _
    change ((structureCech (k := k) X K).homologyπ _).hom (cycleCup (X := X) (K := K) (((structureCech (k := k) X K).toCycles i (i + 1)).hom x) y) = 0
    rw [← toCycles_class (X := X) (K := K) (i := i + b) (n := (i + 1) + b)
      (cochainCup (X := X) (K := K) i b x (((structureCech (k := k) X K).iCycles b).hom y))]
    congr 1
    apply (ModuleCat.mono_iff_injective ((structureCech (k := k) X K).iCycles _)).mp inferInstance
    rw [cycleCup_val (X := X) (K := K), toCycles_val (X := X) (K := K), toCycles_val (X := X) (K := K), hv]
  · rw [(structureCech (k := k) X K).toCycles_eq_zero h]
    change cycleCupClass (X := X) (K := K) a b 0 y = 0
    rw [map_zero, LinearMap.zero_apply]

private theorem cup_boundary_right {a b : ℕ} (j : ℕ)
    (x : (structureCech (k := k) X K).cycles a) (y : (structureCech (k := k) X K).X j) :
    cycleCupClass (X := X) (K := K) a b x (((structureCech (k := k) X K).toCycles j b).hom y) = 0 := by
  by_cases h : (ComplexShape.up ℕ).Rel j b
  · change j + 1 = b at h
    subst b
    have hl := structureCech_frontBackCup_leibniz (X := X) (K := K) (((structureCech (k := k) X K).iCycles a).hom x) y
    rw [cycle_d (X := X) (K := K), map_zero, LinearMap.zero_apply, zero_add] at hl
    have hsign : (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := by
      rw [← mul_pow]
      simp
    change ((structureCech (k := k) X K).homologyπ _).hom (cycleCup (X := X) (K := K) x (((structureCech (k := k) X K).toCycles j (j + 1)).hom y)) = 0
    rw [← toCycles_class (X := X) (K := K) (i := a + j) (n := a + (j + 1))
      (((-1 : ℤ) ^ a) • cochainCup (X := X) (K := K) a j (((structureCech (k := k) X K).iCycles a).hom x) y)]
    congr 1
    apply (ModuleCat.mono_iff_injective ((structureCech (k := k) X K).iCycles _)).mp inferInstance
    rw [cycleCup_val (X := X) (K := K), toCycles_val (X := X) (K := K),
      toCycles_val (X := X) (K := K), map_zsmul]
    let C := structureCech (k := k) X K
    let xx := (C.iCycles a).hom x
    let p := cochainCup (X := X) (K := K) a (j + 1) xx ((C.d j (j + 1)).hom y)
    have hd : (C.d (a + j) (a + (j + 1))).hom
        (cochainCup (X := X) (K := K) a j xx y) = (-1 : ℤ) ^ a • p := hl
    change p = (-1 : ℤ) ^ a • (C.d (a + j) (a + (j + 1))).hom
      (cochainCup (X := X) (K := K) a j xx y)
    exact ((congrArg (((-1 : ℤ) ^ a) • ·) hd).trans (by rw [smul_smul, hsign, one_smul])).symm
  · rw [(structureCech (k := k) X K).toCycles_eq_zero h]
    change cycleCupClass (X := X) (K := K) a b x 0 = 0
    exact map_zero _

private def descendCycles {n : ℕ} {T : ModuleCat.{u} k}
    (f : (structureCech (k := k) X K).cycles n →ₗ[k] T)
    (hf : ∀ x, f (((structureCech (k := k) X K).toCycles ((ComplexShape.up ℕ).prev n) n).hom x) = 0) :
    (structureCech (k := k) X K).homology n →ₗ[k] T :=
  (((structureCech (k := k) X K).homologyIsCokernel ((ComplexShape.up ℕ).prev n) (j := n) rfl).desc
    (CokernelCofork.ofπ (ModuleCat.ofHom f) (ModuleCat.hom_ext (LinearMap.ext hf)))).hom

private theorem descendCycles_apply {n : ℕ} {T : ModuleCat.{u} k}
    (f : (structureCech (k := k) X K).cycles n →ₗ[k] T)
    (hf : ∀ x, f (((structureCech (k := k) X K).toCycles ((ComplexShape.up ℕ).prev n) n).hom x) = 0)
    (x : (structureCech (k := k) X K).cycles n) :
    descendCycles (X := X) (K := K) f hf (((structureCech (k := k) X K).homologyπ n).hom x) = f x :=
  congrArg (fun g : (structureCech (k := k) X K).cycles n ⟶ T => g.hom x)
    (((structureCech (k := k) X K).homologyIsCokernel ((ComplexShape.up ℕ).prev n) (j := n) rfl).fac
      (CokernelCofork.ofπ (ModuleCat.ofHom f) (ModuleCat.hom_ext (LinearMap.ext hf)))
      WalkingParallelPair.one)

private def cupOnLeft {a b : ℕ} (y : (structureCech (k := k) X K).cycles b) : (structureCech (k := k) X K).homology a →ₗ[k] (structureCech (k := k) X K).homology (a + b) :=
  descendCycles (X := X) (K := K) ((cycleCupClass (X := X) (K := K) a b).flip y)
    (fun x => cup_boundary_left (X := X) (K := K) _ x y)

private theorem cupOnLeft_apply {a b : ℕ} (x : (structureCech (k := k) X K).cycles a) (y : (structureCech (k := k) X K).cycles b) :
    cupOnLeft (X := X) (K := K) y (((structureCech (k := k) X K).homologyπ a).hom x) = cycleCupClass (X := X) (K := K) a b x y :=
  descendCycles_apply (X := X) (K := K) _ _ x

private def cupOnRight {a b : ℕ} (x : (structureCech (k := k) X K).homology a) : (structureCech (k := k) X K).cycles b →ₗ[k] (structureCech (k := k) X K).homology (a + b) where
  toFun y := cupOnLeft (X := X) (K := K) y x
  map_add' y y' := by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((structureCech (k := k) X K).homologyπ a)).mp inferInstance x
    simp only [cupOnLeft_apply (X := X) (K := K), map_add]
  map_smul' r y := by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((structureCech (k := k) X K).homologyπ a)).mp inferInstance x
    simp only [cupOnLeft_apply (X := X) (K := K), map_smul, RingHom.id_apply]

private theorem cupOnRight_boundary {a b : ℕ} (x : (structureCech (k := k) X K).homology a)
    (y : (structureCech (k := k) X K).X ((ComplexShape.up ℕ).prev b)) :
    cupOnRight (X := X) (K := K) (b := b) x
      (((structureCech (k := k) X K).toCycles ((ComplexShape.up ℕ).prev b) b).hom y) = 0 := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((structureCech (k := k) X K).homologyπ a)).mp
    inferInstance x
  change cupOnLeft (X := X) (K := K)
    (((structureCech (k := k) X K).toCycles ((ComplexShape.up ℕ).prev b) b).hom y)
    (((structureCech (k := k) X K).homologyπ a).hom z) = 0
  rw [cupOnLeft_apply (X := X) (K := K)]
  exact cup_boundary_right (X := X) (K := K) _ z y

private def cupOnHomology (a b : ℕ) :
    (structureCech (k := k) X K).homology a →ₗ[k] (structureCech (k := k) X K).homology b →ₗ[k] (structureCech (k := k) X K).homology (a + b) where
  toFun x := descendCycles (X := X) (K := K) (cupOnRight (X := X) (K := K) x)
    (cupOnRight_boundary (X := X) (K := K) x)
  map_add' x x' := by
    apply LinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective ((structureCech (k := k) X K).homologyπ b)).mp inferInstance y
    simp only [descendCycles_apply (X := X) (K := K), LinearMap.add_apply, cupOnRight, LinearMap.coe_mk,
      AddHom.coe_mk, map_add]
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective ((structureCech (k := k) X K).homologyπ b)).mp inferInstance y
    simp only [descendCycles_apply (X := X) (K := K), LinearMap.smul_apply, cupOnRight, LinearMap.coe_mk,
      AddHom.coe_mk, RingHom.id_apply, map_smul]

private theorem cupOnHomology_apply {a b : ℕ} (x : (structureCech (k := k) X K).cycles a) (y : (structureCech (k := k) X K).cycles b) :
    cupOnHomology (X := X) (K := K) a b (((structureCech (k := k) X K).homologyπ a).hom x) (((structureCech (k := k) X K).homologyπ b).hom y) =
      ((structureCech (k := k) X K).homologyπ (a + b)).hom (cycleCup (X := X) (K := K) x y) :=
  let xClass := ((structureCech (k := k) X K).homologyπ a).hom x
  (descendCycles_apply (X := X) (K := K) (cupOnRight (X := X) (K := K) xClass)
    (cupOnRight_boundary (X := X) (K := K) xClass) y).trans (cupOnLeft_apply (X := X) (K := K) x y)

private def structureCech_frontBackCup_descends : CechCup (k := k) X K := by
  refine ⟨cupOnHomology (X := X) (K := K), ?_⟩
  intro a b x y
  refine ⟨cycleCup (X := X) (K := K) x y, ?_, (cupOnHomology_apply (X := X) (K := K) x y).symm⟩
  intro s
  rw [cycleCup_val (X := X) (K := K)]
  exact structureCech_frontBackCup_components (X := X) (K := K) _ _ s

private theorem cup_on_representatives (D : CechCup (k := k) X K) {a b : ℕ}
    (x : (structureCech (k := k) X K).cycles a) (y : (structureCech (k := k) X K).cycles b) :
    D.cup a b (((structureCech (k := k) X K).homologyπ a).hom x)
        (((structureCech (k := k) X K).homologyπ b).hom y) =
      ((structureCech (k := k) X K).homologyπ (a + b)).hom (cycleCup (X := X) (K := K) x y) := by
  obtain ⟨z, hcomp, hclass⟩ := D.represents x y
  let C := structureCech (k := k) X K
  have hz : z = cycleCup (X := X) (K := K) x y := by
    apply (ModuleCat.mono_iff_injective (C.iCycles (a + b))).mp inferInstance
    apply cochain_ext (X := X) (K := K)
    intro s
    rw [cycleCup_val (X := X) (K := K), structureCech_frontBackCup_components (X := X) (K := K)]
    exact hcomp s
  exact hclass.symm.trans (congrArg (C.homologyπ (a + b)).hom hz)

section Pullback

variable {Y : Over (Spec (CommRingCat.of k))}
variable {L : Y.left.OrderedAffineCover} {f : Y ⟶ X} (F : CechPullback f K L)

private theorem restrictTuple_pullback {m n : ℕ} (s : Fin (m + 1) → L.ι)
    (r : Fin (n + 1) → Fin (m + 1))
    (z : Γ(X.left, inter K.U ((F.chart ∘ s) ∘ r))) :
    restrictTuple (X := Y) (K := L) s r
        ((f.left.appLE (inter K.U ((F.chart ∘ s) ∘ r)) (inter L.U (s ∘ r))
          (F.tupleMapsTo n (s ∘ r))).hom z) =
      (f.left.appLE (inter K.U (F.chart ∘ s)) (inter L.U s) (F.tupleMapsTo m s)).hom
        (restrictTuple (X := X) (K := K) (F.chart ∘ s) r z) := by
  change ((f.left.appLE _ _ (F.tupleMapsTo n (s ∘ r)) ≫
      Y.left.presheaf.map (interMap L.U s r).op).hom z) =
    ((X.left.presheaf.map (interMap K.U (F.chart ∘ s) r).op ≫
      f.left.appLE _ _ (F.tupleMapsTo m s)).hom z)
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  rfl

private theorem restrictedValue_pullback {m n : ℕ} (s : Fin (m + 1) → L.ι)
    (r : Fin (n + 1) → Fin (m + 1)) (z : (structureCech (k := k) X K).X n) :
    restrictedValue (X := Y) (K := L) s r ((F.cochain.f n).hom z) =
      (f.left.appLE (inter K.U (F.chart ∘ s)) (inter L.U s) (F.tupleMapsTo m s)).hom
        (restrictedValue (X := X) (K := K) (F.chart ∘ s) r z) := by
  exact (congrArg (restrictTuple (X := Y) (K := L) s r)
    (F.component_apply n (s ∘ r) z)).trans (restrictTuple_pullback F s r _)

private theorem cochainCup_pullback {a b : ℕ} (x : (structureCech (k := k) X K).X a)
    (y : (structureCech (k := k) X K).X b) :
    (F.cochain.f (a + b)).hom (cochainCup (X := X) (K := K) a b x y) =
      cochainCup (X := Y) (K := L) a b ((F.cochain.f a).hom x) ((F.cochain.f b).hom y) := by
  apply cochain_ext (X := Y) (K := L)
  intro s
  let P := structureSections (k := k) Y
  let e := (f.left.appLE (inter K.U (F.chart ∘ s)) (inter L.U s) (F.tupleMapsTo (a + b) s)).hom
  let xFront := restrictedValue (X := X) (K := K) (F.chart ∘ s) front[a, b] x
  let yBack := restrictedValue (X := X) (K := K) (F.chart ∘ s) back[a, b] y
  have hl : (π L.U P (a + b) s).hom
      ((F.cochain.f (a + b)).hom (cochainCup (X := X) (K := K) a b x y)) = e (xFront * yBack) :=
    (F.component_apply (a + b) s _).trans
      (congrArg e (cochainCup_apply (X := X) (K := K) x y (F.chart ∘ s)))
  have hr : (π L.U P (a + b) s).hom
      (cochainCup (X := Y) (K := L) a b ((F.cochain.f a).hom x) ((F.cochain.f b).hom y)) =
      e xFront * e yBack :=
    (cochainCup_apply (X := Y) (K := L) _ _ s).trans
      (congrArg₂ (fun u v : Γ(Y.left, inter L.U s) => u * v)
        (restrictedValue_pullback F s front[a, b] x) (restrictedValue_pullback F s back[a, b] y))
  exact hl.trans ((map_mul e xFront yBack).trans hr.symm)

private theorem pullbackHomology_class {n : ℕ} (x : (structureCech (k := k) X K).cycles n) :
    F.onH n (((structureCech (k := k) X K).homologyπ n).hom x) =
      ((structureCech (k := k) Y L).homologyπ n).hom
        ((HomologicalComplex.cyclesMap F.cochain n).hom x) :=
  congrArg (fun t : (structureCech (k := k) X K).cycles n ⟶
    (structureCech (k := k) Y L).homology n => t.hom x)
    (HomologicalComplex.homologyπ_naturality F.cochain n)

private theorem pullbackCycles_val {n : ℕ} (x : (structureCech (k := k) X K).cycles n) :
    ((structureCech (k := k) Y L).iCycles n).hom ((HomologicalComplex.cyclesMap F.cochain n).hom x) =
      (F.cochain.f n).hom (((structureCech (k := k) X K).iCycles n).hom x) :=
  congrArg (fun t : (structureCech (k := k) X K).cycles n ⟶
    (structureCech (k := k) Y L).X n => t.hom x)
    (HomologicalComplex.cyclesMap_i F.cochain n)

/-- Čech pullback is multiplicative for any two cup products on the source and target covers.
Source: The Stacks Project (2026), §20.25, Eq. (20.25.3.2), Tag 07MB (checked against source). -/
public theorem AbelianDeformCohomologyCupProofs.cup_pullback (D : CechCup (k := k) X K) (E : CechCup (k := k) Y L)
    (a b : ℕ) (x : (structureCech (k := k) X K).homology a)
    (y : (structureCech (k := k) X K).homology b) :
    F.onH (a + b) (D.cup a b x y) = E.cup a b (F.onH a x) (F.onH b y) := by
  let C := structureCech (k := k) X K
  let T := structureCech (k := k) Y L
  obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ a)).mp inferInstance x
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ b)).mp inferInstance y
  change F.onH (a + b) (D.cup a b ((C.homologyπ a).hom u) ((C.homologyπ b).hom v)) =
    E.cup a b (F.onH a ((C.homologyπ a).hom u)) (F.onH b ((C.homologyπ b).hom v))
  rw [cup_on_representatives D, pullbackHomology_class F, pullbackHomology_class F,
    pullbackHomology_class F, cup_on_representatives E]
  apply congrArg (T.homologyπ (a + b)).hom
  apply (ModuleCat.mono_iff_injective (T.iCycles (a + b))).mp inferInstance
  change (T.iCycles (a + b)).hom _ = (T.iCycles (a + b)).hom _
  rw [pullbackCycles_val F, cycleCup_val, cycleCup_val, pullbackCycles_val F, pullbackCycles_val F]
  exact cochainCup_pullback F _ _

end Pullback

private def pointwiseEdgeProduct (x y : (structureCech (k := k) X K).X 1) :
    (structureCech (k := k) X K).X 1 :=
  cochainOf (X := X) (K := K) fun t =>
    let P := structureSections (k := k) X
    let x' : Γ(X.left, inter K.U t) := (π K.U P 1 t).hom x
    let y' : Γ(X.left, inter K.U t) := (π K.U P 1 t).hom y
    x' * y'

private theorem restrictedValue_edgeProduct (s : Fin 3 → K.ι) (r : Fin 2 → Fin 3)
    (x y : (structureCech (k := k) X K).X 1) :
    restrictedValue (X := X) (K := K) s r (pointwiseEdgeProduct (X := X) (K := K) x y) =
      restrictedValue (X := X) (K := K) s r x * restrictedValue (X := X) (K := K) s r y := by
  let P := structureSections (k := k) X
  let ρ := restrictTuple (X := X) (K := K) s r
  let x' : Γ(X.left, inter K.U (s ∘ r)) := (π K.U P 1 (s ∘ r)).hom x
  let y' : Γ(X.left, inter K.U (s ∘ r)) := (π K.U P 1 (s ∘ r)).hom y
  change ρ ((π K.U P 1 (s ∘ r)).hom (pointwiseEdgeProduct (X := X) (K := K) x y)) = ρ x' * ρ y'
  exact (congrArg ρ (cochainOf_apply (X := X) (K := K) _ (s ∘ r))).trans (map_mul ρ x' y')

private abbrev edge12 : Fin 2 → Fin 3 := (0 : Fin 3).succAbove
private abbrev edge02 : Fin 2 → Fin 3 := (1 : Fin 3).succAbove
private abbrev edge01 : Fin 2 → Fin 3 := (2 : Fin 3).succAbove

private theorem edge01_eq_front : edge01 = (front[1, 1] : Fin 2 → Fin 3) := by decide
private theorem edge12_eq_back : edge12 = (back[1, 1] : Fin 2 → Fin 3) := by decide

private theorem differentialOnTriple (s : Fin 3 → K.ι) (z : (structureCech (k := k) X K).X 1) :
    let C := structureCech (k := k) X K
    (π K.U (structureSections (k := k) X) 2 s).hom ((C.d 1 2).hom z) =
      restrictedValue (X := X) (K := K) s edge12 z -
      restrictedValue (X := X) (K := K) s edge02 z +
      restrictedValue (X := X) (K := K) s edge01 z := by
  let term (i : Fin 3) : Γ(X.left, inter K.U s) :=
    (-1 : ℤ) ^ (i : ℕ) • restrictedValue (X := X) (K := K) s i.succAbove z
  have h := differential_restrictedValue (X := X) (K := K) (n := 1) s id z
  rw [restrictedValue_id] at h
  have ht : (π K.U (structureSections (k := k) X) 2 s).hom
      (((structureCech (k := k) X K).d 1 2).hom z) = ∑ i : Fin 3, term i := h
  refine ht.trans ?_
  have h0 : term 0 = restrictedValue (X := X) (K := K) s edge12 z := by
    change (-1 : ℤ) ^ (0 : ℕ) • restrictedValue (X := X) (K := K) s edge12 z = _
    rw [pow_zero, one_zsmul]
  have h1 : term 1 = -restrictedValue (X := X) (K := K) s edge02 z := by
    change (-1 : ℤ) ^ (1 : ℕ) • restrictedValue (X := X) (K := K) s edge02 z = _
    rw [pow_one, neg_one_zsmul]
  have h2 : term 2 = restrictedValue (X := X) (K := K) s edge01 z := by
    change (-1 : ℤ) ^ (2 : ℕ) • restrictedValue (X := X) (K := K) s edge01 z = _
    rw [show (-1 : ℤ) ^ (2 : ℕ) = 1 by decide, one_zsmul]
  rw [Fin.sum_univ_three term, h0, h1, h2, sub_eq_add_neg]

private theorem cycleOnTriple (s : Fin 3 → K.ι) (z : (structureCech (k := k) X K).cycles 1) :
    let u := ((structureCech (k := k) X K).iCycles 1).hom z
    restrictedValue (X := X) (K := K) s edge02 u =
      restrictedValue (X := X) (K := K) s edge12 u + restrictedValue (X := X) (K := K) s edge01 u := by
  have h := differentialOnTriple (X := X) (K := K) s (((structureCech (k := k) X K).iCycles 1).hom z)
  dsimp only at h
  rw [cycle_d (X := X) (K := K), map_zero, sub_add_eq_add_sub] at h
  exact (sub_eq_zero.mp h.symm).symm

private theorem cochainCup_degreeOne_swap (x y : (structureCech (k := k) X K).cycles 1) :
    let C := structureCech (k := k) X K
    let u := (C.iCycles 1).hom x
    let v := (C.iCycles 1).hom y
    cochainCup (X := X) (K := K) 1 1 u v + cochainCup (X := X) (K := K) 1 1 v u =
      (C.d 1 2).hom (-pointwiseEdgeProduct (X := X) (K := K) u v) := by
  dsimp only
  apply cochain_ext (X := X) (K := K)
  intro s
  rw [map_add, cochainCup_apply, cochainCup_apply, map_neg, map_neg,
    differentialOnTriple, restrictedValue_edgeProduct, restrictedValue_edgeProduct,
    restrictedValue_edgeProduct, cycleOnTriple (X := X) (K := K) s x,
    cycleOnTriple (X := X) (K := K) s y, ← edge01_eq_front, ← edge12_eq_back]
  let u := ((structureCech (k := k) X K).iCycles 1).hom x
  let v := ((structureCech (k := k) X K).iCycles 1).hom y
  let x01 := restrictedValue (X := X) (K := K) s edge01 u
  let x12 := restrictedValue (X := X) (K := K) s edge12 u
  let y01 := restrictedValue (X := X) (K := K) s edge01 v
  let y12 := restrictedValue (X := X) (K := K) s edge12 v
  change x01 * y12 + y01 * x12 =
    -(x12 * y12 - (x12 + x01) * (y12 + y01) + x01 * y01)
  ring

private theorem cup_degreeOne_swap (D : CechCup (k := k) X K)
    (x y : (structureCech (k := k) X K).homology 1) :
    D.cup 1 1 x y = -D.cup 1 1 y x := by
  let C := structureCech (k := k) X K
  obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance x
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance y
  change D.cup 1 1 ((C.homologyπ 1).hom u) ((C.homologyπ 1).hom v) =
    -D.cup 1 1 ((C.homologyπ 1).hom v) ((C.homologyπ 1).hom u)
  rw [cup_on_representatives D, cup_on_representatives D]
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add]
  let z := -pointwiseEdgeProduct (X := X) (K := K) ((C.iCycles 1).hom u) ((C.iCycles 1).hom v)
  have h : cycleCup (X := X) (K := K) u v + cycleCup (X := X) (K := K) v u =
      (C.toCycles 1 2).hom z := by
    apply (ModuleCat.mono_iff_injective (C.iCycles 2)).mp inferInstance
    let i := (C.iCycles 2).hom
    let xy := cycleCup (X := X) (K := K) u v
    let yx := cycleCup (X := X) (K := K) v u
    have hxy : i xy = cochainCup (X := X) (K := K) 1 1 ((C.iCycles 1).hom u) ((C.iCycles 1).hom v) :=
      cycleCup_val (X := X) (K := K) u v
    have hyx : i yx = cochainCup (X := X) (K := K) 1 1 ((C.iCycles 1).hom v) ((C.iCycles 1).hom u) :=
      cycleCup_val (X := X) (K := K) v u
    have hz : i ((C.toCycles 1 2).hom z) = (C.d 1 2).hom z :=
      toCycles_val (X := X) (K := K) z
    change i (xy + yx) = i ((C.toCycles 1 2).hom z)
    exact (i.map_add xy yx).trans
      ((congrArg₂ (fun p q : C.X 2 => p + q) hxy hyx).trans
        ((cochainCup_degreeOne_swap (X := X) (K := K) u v).trans hz.symm))
  rw [h]
  exact toCycles_class (X := X) (K := K) z

/-- The edge through the first and the last entry of an ordered `(n + 1)`-tuple. -/
private abbrev endpointEdge (n : ℕ) : Fin 2 → Fin (n + 1) := ![0, Fin.last n]

/-- The negated product of a degree-one cochain on the endpoint edge with a degree-`n`
cochain; its differential is the graded commutator of the two front/back cups. -/
private def endpointProduct {n : ℕ} (x : (structureCech (k := k) X K).X 1)
    (y : (structureCech (k := k) X K).X n) : (structureCech (k := k) X K).X n :=
  cochainOf (X := X) (K := K) fun t =>
    -(restrictedValue (X := X) (K := K) t (endpointEdge n) x *
      restrictedValue (X := X) (K := K) t id y)

private theorem restrictedValue_endpointProduct {m n : ℕ} (s : Fin m → K.ι)
    (r : Fin (n + 1) → Fin m) (x : (structureCech (k := k) X K).X 1)
    (y : (structureCech (k := k) X K).X n) :
    restrictedValue (X := X) (K := K) s r (endpointProduct (X := X) (K := K) x y) =
      -(restrictedValue (X := X) (K := K) s (r ∘ endpointEdge n) x *
        restrictedValue (X := X) (K := K) s r y) := by
  change restrictTuple (X := X) (K := K) s r
      ((π K.U (structureSections (k := k) X) n (s ∘ r)).hom
        (endpointProduct (X := X) (K := K) x y)) = _
  rw [endpointProduct, cochainOf_apply (X := X) (K := K), map_neg, map_mul]
  exact congrArg₂ (fun a b => -(a * b))
    (restrictTuple_comp (X := X) (K := K) s r (endpointEdge n) _)
    (restrictTuple_comp (X := X) (K := K) s r id _)

private theorem cycleOnTriple_restrict {m : ℕ} (s : Fin m → K.ι) (a b c : Fin m)
    (z : (structureCech (k := k) X K).cycles 1) :
    restrictedValue (X := X) (K := K) s ![a, c] (((structureCech (k := k) X K).iCycles 1).hom z) =
      restrictedValue (X := X) (K := K) s ![b, c]
          (((structureCech (k := k) X K).iCycles 1).hom z) +
        restrictedValue (X := X) (K := K) s ![a, b]
          (((structureCech (k := k) X K).iCycles 1).hom z) := by
  have h := congrArg (restrictTuple (X := X) (K := K) s ![a, b, c])
    (cycleOnTriple (X := X) (K := K) (s ∘ ![a, b, c]) z)
  rw [map_add] at h
  have h12 : (![a, b, c] ∘ edge12 : Fin 2 → Fin m) = ![b, c] := by
    funext t
    revert t
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have h02 : (![a, b, c] ∘ edge02 : Fin 2 → Fin m) = ![a, c] := by
    funext t
    revert t
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have h01 : (![a, b, c] ∘ edge01 : Fin 2 → Fin m) = ![a, b] := by
    funext t
    revert t
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [← h12, ← h02, ← h01]
  exact (restrictTuple_comp (X := X) (K := K) s ![a, b, c] edge02 _).symm.trans
    (h.trans (congrArg₂ (· + ·) (restrictTuple_comp (X := X) (K := K) s ![a, b, c] edge12 _)
      (restrictTuple_comp (X := X) (K := K) s ![a, b, c] edge01 _)))

private theorem front_one_cast {n : ℕ} (h : 1 + n = n + 1) :
    (id ∘ Fin.cast (congrArg (· + 1) h) ∘ front[1, n] : Fin (1 + 1) → Fin (n + 1 + 1)) =
      ![0, 1] := by
  funext t
  apply Fin.ext
  revert t
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

private theorem back_one_cast {n : ℕ} (h : 1 + n = n + 1) :
    (id ∘ Fin.cast (congrArg (· + 1) h) ∘ back[1, n] : Fin (n + 1) → Fin (n + 1 + 1)) =
      (0 : Fin (n + 1 + 1)).succAbove := by
  funext i
  apply Fin.ext
  refine Eq.trans ?_
    ((val_skip (0 : Fin (n + 1 + 1)) i).trans (if_neg (Nat.not_lt_zero i.val))).symm
  exact Nat.add_comm 1 i.val

private theorem back_n_one {n : ℕ} :
    (back[n, 1] : Fin (1 + 1) → Fin (n + 1 + 1)) =
      ![(Fin.last n).castSucc, Fin.last (n + 1)] := by
  funext t
  apply Fin.ext
  revert t
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

private theorem front_n_one {n : ℕ} :
    (front[n, 1] : Fin (n + 1) → Fin (n + 1 + 1)) = (Fin.last n).succ.succAbove := by
  funext i
  apply Fin.ext
  exact ((val_skip (Fin.last n).succ i).trans (if_pos i.isLt)).symm

private theorem zero_succAbove_endpointEdge {n : ℕ} :
    ((0 : Fin (n + 1 + 1)).succAbove ∘ endpointEdge n : Fin 2 → Fin (n + 1 + 1)) =
      ![1, Fin.last (n + 1)] := by
  funext t
  apply Fin.ext
  revert t
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact (val_skip 0 (endpointEdge n 0)).trans (if_neg (Nat.lt_irrefl 0))
  · exact (val_skip 0 (endpointEdge n 1)).trans (if_neg (Nat.not_lt_zero n))

private theorem mid_succAbove_endpointEdge {n : ℕ} (j : Fin n) :
    ((j.castSucc.succ).succAbove ∘ endpointEdge n : Fin 2 → Fin (n + 1 + 1)) =
      ![0, Fin.last (n + 1)] := by
  funext t
  apply Fin.ext
  revert t
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact (val_skip j.castSucc.succ (endpointEdge n 0)).trans (if_pos (Nat.succ_pos j.val))
  · exact (val_skip j.castSucc.succ (endpointEdge n 1)).trans (if_neg (Nat.not_lt.mpr j.isLt))

private theorem last_succAbove_endpointEdge {n : ℕ} :
    ((Fin.last n).succ.succAbove ∘ endpointEdge n : Fin 2 → Fin (n + 1 + 1)) =
      ![0, (Fin.last n).castSucc] := by
  funext t
  apply Fin.ext
  revert t
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact (val_skip (Fin.last n).succ (endpointEdge n 0)).trans (if_pos (Nat.succ_pos n))
  · exact (val_skip (Fin.last n).succ (endpointEdge n 1)).trans (if_pos (Nat.lt_succ_self n))

-- The ring identity behind the (1, n) sign: two cocycle relations of the degree-one
-- factor on the edges (0, 1, n + 1) and (0, n, n + 1) and the cocycle relation of the
-- degree-n factor.
private theorem degreeOne_comm_combination {R : Type*} [CommRing R] (n e₀ eₗ : ℕ)
    (he₀ : e₀ = 0) (heₗ : eₗ = n + 1) (xa xb xp xq xs y₀ yₗ M T : R)
    (hT₁ : xp = xq + xa) (hT₂ : xp = xb + xs)
    (hY : (-1 : ℤ) ^ e₀ • y₀ + (M + (-1 : ℤ) ^ eₗ • yₗ) = 0) (hT : T = -(xp * M)) :
    xa * y₀ - (-1 : ℤ) ^ n • (yₗ * xb) =
      (-1 : ℤ) ^ e₀ • -(xq * y₀) + (T + (-1 : ℤ) ^ eₗ • -(xs * yₗ)) := by
  subst he₀ heₗ hT
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hY ⊢
  linear_combination xp * hY - y₀ * hT₁ - (-1 : R) ^ (n + 1) * yₗ * hT₂

private theorem cochainCup_degreeOne_comm {n : ℕ} (h : 1 + n = n + 1)
    (x : (structureCech (k := k) X K).cycles 1) (y : (structureCech (k := k) X K).cycles n) :
    cochainCupTo (X := X) (K := K) h (((structureCech (k := k) X K).iCycles 1).hom x)
        (((structureCech (k := k) X K).iCycles n).hom y) -
      (-1 : ℤ) ^ n • cochainCup (X := X) (K := K) n 1
        (((structureCech (k := k) X K).iCycles n).hom y)
        (((structureCech (k := k) X K).iCycles 1).hom x) =
      ((structureCech (k := k) X K).d n (n + 1)).hom
        (endpointProduct (X := X) (K := K) (((structureCech (k := k) X K).iCycles 1).hom x)
          (((structureCech (k := k) X K).iCycles n).hom y)) := by
  apply cochain_ext (X := X) (K := K)
  intro s
  have hL : (π K.U (structureSections (k := k) X) (n + 1) s).hom
      (cochainCupTo (X := X) (K := K) h (((structureCech (k := k) X K).iCycles 1).hom x)
        (((structureCech (k := k) X K).iCycles n).hom y)) =
      restrictedValue (X := X) (K := K) s ![0, 1]
          (((structureCech (k := k) X K).iCycles 1).hom x) *
        restrictedValue (X := X) (K := K) s (0 : Fin (n + 1 + 1)).succAbove
          (((structureCech (k := k) X K).iCycles n).hom y) := by
    rw [← restrictedValue_id (X := X) (K := K) s, restrictedValue_cochainCupTo (X := X) (K := K)]
    exact congrArg₂ (· * ·)
      (congrArg (fun r => restrictedValue (X := X) (K := K) s r
        (((structureCech (k := k) X K).iCycles 1).hom x)) (front_one_cast h))
      (congrArg (fun r => restrictedValue (X := X) (K := K) s r
        (((structureCech (k := k) X K).iCycles n).hom y)) (back_one_cast h))
  have hR : (π K.U (structureSections (k := k) X) (n + 1) s).hom
      (cochainCup (X := X) (K := K) n 1 (((structureCech (k := k) X K).iCycles n).hom y)
        (((structureCech (k := k) X K).iCycles 1).hom x)) =
      restrictedValue (X := X) (K := K) s (Fin.last n).succ.succAbove
          (((structureCech (k := k) X K).iCycles n).hom y) *
        restrictedValue (X := X) (K := K) s ![(Fin.last n).castSucc, Fin.last (n + 1)]
          (((structureCech (k := k) X K).iCycles 1).hom x) := by
    rw [cochainCup_apply (X := X) (K := K)]
    exact congrArg₂ (· * ·)
      (congrArg (fun r => restrictedValue (X := X) (K := K) s r
        (((structureCech (k := k) X K).iCycles n).hom y)) front_n_one)
      (congrArg (fun r => restrictedValue (X := X) (K := K) s r
        (((structureCech (k := k) X K).iCycles 1).hom x)) back_n_one)
  have hD : (π K.U (structureSections (k := k) X) (n + 1) s).hom
      (((structureCech (k := k) X K).d n (n + 1)).hom
        (endpointProduct (X := X) (K := K) (((structureCech (k := k) X K).iCycles 1).hom x)
          (((structureCech (k := k) X K).iCycles n).hom y))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        -(restrictedValue (X := X) (K := K) s (i.succAbove ∘ endpointEdge n)
            (((structureCech (k := k) X K).iCycles 1).hom x) *
          restrictedValue (X := X) (K := K) s i.succAbove
            (((structureCech (k := k) X K).iCycles n).hom y)) := by
    rw [← restrictedValue_id (X := X) (K := K) s, differential_restrictedValue (X := X) (K := K)]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z)
      (restrictedValue_endpointProduct (X := X) (K := K) s (id ∘ i.succAbove) _ _)
  have hY : ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      restrictedValue (X := X) (K := K) s i.succAbove
        (((structureCech (k := k) X K).iCycles n).hom y) = 0 := by
    have h0 := differential_restrictedValue (X := X) (K := K) s id
      (((structureCech (k := k) X K).iCycles n).hom y)
    rw [cycle_d (X := X) (K := K) y] at h0
    refine h0.symm.trans ?_
    change restrictTuple (X := X) (K := K) s id
      ((π K.U (structureSections (k := k) X) (n + 1) (s ∘ id)).hom 0) = 0
    rw [map_zero]
    exact map_zero _
  rw [map_sub, map_zsmul, hL, hR, hD, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    zero_succAbove_endpointEdge, last_succAbove_endpointEdge]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hY
  refine degreeOne_comm_combination (R := Γ(X.left, inter K.U s)) n _ _ ?_ ?_ _ _ _ _ _ _ _ _ _
    (cycleOnTriple_restrict (X := X) (K := K) s 0 1 (Fin.last (n + 1)) x)
    (cycleOnTriple_restrict (X := X) (K := K) s 0 (Fin.last n).castSucc (Fin.last (n + 1)) x)
    hY ?_
  · rfl
  · rfl
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mid_succAbove_endpointEdge j, smul_neg, mul_smul_comm]

section Refinement

variable {Y Z : Over (Spec (CommRingCat.of k))}
variable {L : Y.left.OrderedAffineCover} {M : Z.left.OrderedAffineCover}

private theorem cechPullback_comp_of_chart {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    (F : CechPullback f K L) (G : CechPullback g L M) (H : CechPullback h K M) (hh : h = g ≫ f)
    (hchart : H.chart = F.chart ∘ G.chart) : H.cochain = F.cochain ≫ G.cochain := by
  subst h
  rcases H with ⟨chart, mapsTo, tupleMapsTo, cochain, component⟩
  change chart = F.chart ∘ G.chart at hchart
  subst chart
  apply HomologicalComplex.hom_ext
  intro n
  apply Stacks.CategoryTheory.CechComplex.hom_ext M.U (structureSections (k := k) Z) (n := n)
  intro s
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (π M.U (structureSections (k := k) Z) n s).hom ((cochain.f n).hom x) =
    (π M.U (structureSections (k := k) Z) n s).hom
      ((G.cochain.f n).hom ((F.cochain.f n).hom x))
  rw [component n s x, G.component_apply, F.component_apply]
  let z : Γ(X.left, inter K.U ((F.chart ∘ G.chart) ∘ s)) :=
    (π K.U (structureSections (k := k) X) n ((F.chart ∘ G.chart) ∘ s)).hom x
  change ((g ≫ f).left.appLE _ _ (tupleMapsTo n s)).hom z =
    ((f.left.appLE _ _ (F.tupleMapsTo n (G.chart ∘ s)) ≫
      g.left.appLE _ _ (G.tupleMapsTo n s)).hom z)
  rw [Scheme.Hom.appLE_comp_appLE] <;> rfl

private theorem cechPullback_onH_comp_of_chart {f : Y ⟶ X} {g : Z ⟶ Y}
    (F : CechPullback f K L) (G : CechPullback g L M) (H : CechPullback (g ≫ f) K M)
    (hchart : H.chart = F.chart ∘ G.chart) (n : ℕ) (x : (structureCech (k := k) X K).homology n) :
    H.onH n x = G.onH n (F.onH n x) := by
  change (HomologicalComplex.homologyMap H.cochain n).hom x = _
  rw [cechPullback_comp_of_chart F G H rfl hchart, HomologicalComplex.homologyMap_comp] <;> rfl

end Refinement

section DegreeZero

variable (X) (K)

local notation "cechModuleFunctor" => CategoryTheory.cechComplexFunctor (A := ModuleCat k)

private theorem zeroTuple_inter {I : Type u} (U : I → X.left.Opens)
    (s : Fin 1 → I) : inter U s = U (s 0) := by
  rw [inter_eq_iInf]
  exact le_antisymm (iInf_le _ 0) (le_iInf fun j => by rw [Fin.eq_zero j])

private theorem tuple_le_open {I : Type u} {U : I → X.left.Opens} {W : X.left.Opens}
    (hU : ∀ i, U i ≤ W) {n : ℕ} (s : Fin (n + 1) → I) : inter U s ≤ W := by
  rw [inter_eq_iInf]
  exact (iInf_le _ 0).trans (hU _)

private def structureOpenAug {I : Type u} (U : I → X.left.Opens) {W : X.left.Opens}
    (hU : ∀ i, U i ≤ W) :
    (structureSections X).obj (op W) ⟶ ((cechModuleFunctor U).obj (structureSections X)).X 0 :=
  lift U (structureSections X) fun s =>
    (structureSections X).map (homOfLE (tuple_le_open X hU s)).op

private theorem structureOpenAug_π {I : Type u} (U : I → X.left.Opens)
    {W : X.left.Opens} (hU : ∀ i, U i ≤ W) (s : Fin 1 → I) :
    structureOpenAug X U hU ≫ π U (structureSections X) 0 s =
      (structureSections X).map (homOfLE (tuple_le_open X hU s)).op :=
  lift_comp_π U (structureSections X) _ s

private theorem structureOpenAug_comp_d {I : Type u} (U : I → X.left.Opens)
    {W : X.left.Opens} (hU : ∀ i, U i ≤ W) :
    structureOpenAug X U hU ≫ ((cechModuleFunctor U).obj (structureSections X)).d 0 1 = 0 := by
  let S := structureSections X
  apply Stacks.CategoryTheory.CechComplex.hom_ext U S (n := 1)
  intro s
  rw [Category.assoc, d_comp_π, Preadditive.comp_sum, Limits.zero_comp]
  have h (i : Fin 2) :
      structureOpenAug X U hU ≫ ((-1 : ℤ) ^ (i : ℕ) •
        (π U S 0 (s ∘ i.succAbove) ≫ S.map (interMap U s i.succAbove).op)) =
        (-1 : ℤ) ^ (i : ℕ) • S.map (homOfLE (tuple_le_open X hU s)).op := by
    rw [Preadditive.comp_zsmul, ← Category.assoc, structureOpenAug_π, ← S.map_comp]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => h i), Fin.sum_univ_two]
  simp

private theorem structureOpenZero_glue {I : Type u} (U : I → X.left.Opens)
    {W : X.left.Opens} (hU : ∀ i, U i ≤ W) (cover : W ≤ ⨆ i, U i)
    (z : ((cechModuleFunctor U).obj (structureSections X)).X 0)
    (hz : (((cechModuleFunctor U).obj (structureSections X)).d 0 1).hom z = 0) :
    ∃! x : Γ(X.left, W), ∀ s : Fin 1 → I,
      (X.left.presheaf.map (homOfLE (tuple_le_open X hU s)).op).hom x =
        (π U (structureSections X) 0 s).hom z := by
  let S := structureSections X
  let V (a : Fin 1 → I) := inter U a
  let sec (a : Fin 1 → I) : Γ(X.left, V a) := (π U S 0 a).hom z
  have hcover : W ≤ ⨆ a, V a := cover.trans (iSup_le fun i =>
    (le_of_eq (zeroTuple_inter X U (fun _ => i)).symm).trans (le_iSup V (fun _ => i)))
  have compatible : TopCat.Presheaf.IsCompatible X.left.presheaf V sec := by
    intro a b
    let s : Fin 2 → I := ![a 0, b 0]
    have h₀ : s ∘ (0 : Fin 2).succAbove = b := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    have h₁ : s ∘ (1 : Fin 2).succAbove = a := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    have hW : V a ⊓ V b ≤ inter U s := by
      rw [inter_eq_iInf]
      apply le_iInf
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact inf_le_left.trans (le_of_eq (zeroTuple_inter X U a))
      · rw [Fin.eq_zero i]
        exact inf_le_right.trans (le_of_eq (zeroTuple_inter X U b))
    let face (i : Fin 2) := π U S 0 (s ∘ i.succAbove) ≫ S.map (interMap U s i.succAbove).op
    have hd : (((cechComplexFunctor U).obj S).d 0 1 ≫ π U S 1 s) = face 0 - face 1 := by
      rw [d_comp_π, Fin.sum_univ_two]
      change (-1 : ℤ) ^ (0 : ℕ) • face 0 + (-1 : ℤ) ^ (1 : ℕ) • face 1 = _
      rw [pow_zero, pow_one, one_zsmul, neg_one_zsmul, sub_eq_add_neg]
    have hfaces := congrArg (fun f => ModuleCat.Hom.hom f z) hd
    change (π U S 1 s).hom ((((cechComplexFunctor U).obj S).d 0 1).hom z) =
      (face 0).hom z - (face 1).hom z at hfaces
    rw [hz, map_zero] at hfaces
    have heq : (face 0).hom z = (face 1).hom z := sub_eq_zero.mp hfaces.symm
    have hrestrict (i : Fin 2) (t : Fin 1 → I) (hi : s ∘ i.succAbove = t)
        (ht : V a ⊓ V b ≤ V t) :
        (face i ≫ S.map (homOfLE hW).op).hom z = (S.map (homOfLE ht).op).hom (sec t) := by
      subst t
      change ((π U S 0 (s ∘ i.succAbove) ≫ S.map (interMap U s i.succAbove).op) ≫
        S.map (homOfLE hW).op).hom z = _
      rw [Category.assoc, ← S.map_comp]
      rfl
    exact (hrestrict 1 a h₁ inf_le_left).symm.trans
      ((congrArg (S.map (homOfLE hW).op).hom heq.symm).trans (hrestrict 0 b h₀ inf_le_right))
  exact X.left.sheaf.existsUnique_gluing' V W
    (fun s => homOfLE (tuple_le_open X hU s)) hcover sec compatible

private theorem structureOpenAug_apply_π {I : Type u} (U : I → X.left.Opens)
    {W : X.left.Opens} (hU : ∀ i, U i ≤ W) (x : Γ(X.left, W)) (s : Fin 1 → I) :
    (π U (structureSections X) 0 s).hom ((structureOpenAug X U hU).hom x) =
      (X.left.presheaf.map (homOfLE (tuple_le_open X hU s)).op).hom x :=
  congrArg (fun f => ModuleCat.Hom.hom f x) (structureOpenAug_π X U hU s)

private theorem structureOpenAug_injective {I : Type u} (U : I → X.left.Opens)
    {W : X.left.Opens} (hU : ∀ i, U i ≤ W) (cover : W ≤ ⨆ i, U i) :
    Function.Injective (structureOpenAug X U hU).hom := by
  intro x y hxy
  have hz := congrArg (fun f => ModuleCat.Hom.hom f x) (structureOpenAug_comp_d X U hU)
  obtain ⟨a, _, uniq⟩ := structureOpenZero_glue X U hU cover _ hz
  exact (uniq x (fun s => (structureOpenAug_apply_π X U hU x s).symm)).trans
    (uniq y (fun s => (structureOpenAug_apply_π X U hU y s).symm.trans
      (congrArg (π U (structureSections X) 0 s).hom hxy.symm))).symm

private def structureZeroCycles :
    (structureSections X).obj (op ⊤) ⟶ (structureCech X K).cycles 0 :=
  (structureCech X K).liftCycles (structureOpenAug X K.U (fun _ => le_top)) 1
    (by simp) (structureOpenAug_comp_d X K.U (fun _ => le_top))

private theorem structureZeroCycles_π (x : Γ(X.left, ⊤)) (s : Fin 1 → K.ι) :
    (π K.U (structureSections X) 0 s).hom
      (((structureCech X K).iCycles 0).hom ((structureZeroCycles X K).hom x)) =
    (X.left.presheaf.map (homOfLE (le_top : inter K.U s ≤ ⊤)).op).hom x := by
  have h : structureZeroCycles X K ≫ (structureCech X K).iCycles 0 ≫
      π K.U (structureSections X) 0 s =
      (structureSections X).map (homOfLE (le_top : inter K.U s ≤ ⊤)).op := by
    rw [← Category.assoc, structureZeroCycles, HomologicalComplex.liftCycles_i, structureOpenAug_π]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) h

private theorem structureZeroCycles_bijective : Function.Bijective (structureZeroCycles X K).hom := by
  have cover : (⊤ : X.left.Opens) ≤ ⨆ i, K.U i := K.iSup_eq_top.ge
  constructor
  · intro a b hab
    apply structureOpenAug_injective X K.U (fun _ => le_top) cover
    have h := HomologicalComplex.liftCycles_i (structureCech X K)
      (structureOpenAug X K.U (fun _ => le_top)) 1 (by simp)
      (structureOpenAug_comp_d X K.U (fun _ => le_top))
    exact (congrArg (fun f => ModuleCat.Hom.hom f a) h).symm.trans
      ((congrArg ((structureCech X K).iCycles 0).hom hab).trans
        (congrArg (fun f => ModuleCat.Hom.hom f b) h))
  · intro z
    obtain ⟨x, hx, _⟩ := structureOpenZero_glue X K.U (fun _ => le_top) cover _ (cycle_d z)
    refine ⟨x, (ModuleCat.mono_iff_injective ((structureCech X K).iCycles 0)).mp
      inferInstance ?_⟩
    exact cochain_ext (X := X) (K := K) fun s => (structureZeroCycles_π X K x s).trans (hx s)

/-- The degree-zero Čech class of a global section. -/
public def AbelianDeformCohomologyCupProofs.structureZeroClass : (structureSections X).obj (op ⊤) ⟶ H[X; K; 0] :=
  structureZeroCycles X K ≫ (CochainComplex.isoHomologyπ₀ (structureCech X K)).hom

private theorem structureZeroClass_bijective : Function.Bijective (AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom :=
  (ConcreteCategory.bijective_of_isIso (CochainComplex.isoHomologyπ₀ (structureCech X K)).hom).comp
    (structureZeroCycles_bijective X K)

variable {X K}

private theorem structureZeroClass_pullback {Y : Over B} {L : Y.left.OrderedAffineCover}
    {f : Y ⟶ X} (F : CechPullback f K L) (x : Γ(X.left, ⊤)) :
    F.onH 0 ((AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom x) =
      (AbelianDeformCohomologyCupProofs.structureZeroClass Y L).hom (f.left.appTop.hom x) := by
  have h : (HomologicalComplex.cyclesMap F.cochain 0).hom ((structureZeroCycles X K).hom x) =
      (structureZeroCycles Y L).hom (f.left.appTop.hom x) := by
    apply (ModuleCat.mono_iff_injective ((structureCech Y L).iCycles 0)).mp inferInstance
    apply cochain_ext (X := Y) (K := L)
    intro s
    rw [pullbackCycles_val, F.component_apply, structureZeroCycles_π, structureZeroCycles_π]
    change ((X.left.presheaf.map (homOfLE (le_top : inter K.U (F.chart ∘ s) ≤ ⊤)).op ≫
      f.left.appLE _ _ (F.tupleMapsTo 0 s)).hom x) =
      (f.left.appLE ⊤ (inter L.U s) le_top).hom x
    rw [Scheme.Hom.map_appLE]
  change F.onH 0 (((structureCech X K).homologyπ 0).hom ((structureZeroCycles X K).hom x)) =
    ((structureCech Y L).homologyπ 0).hom ((structureZeroCycles Y L).hom (f.left.appTop.hom x))
  rw [pullbackHomology_class, h]

private theorem structureZero_refinement_bijective {L : X.left.OrderedAffineCover}
    (F : CechPullback (𝟙 X) K L) : Function.Bijective (F.onH 0) := by
  have h (x : Γ(X.left, ⊤)) : F.onH 0 ((AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom x) =
      (AbelianDeformCohomologyCupProofs.structureZeroClass X L).hom x := by
    rw [structureZeroClass_pullback, Over.id_left, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := (structureZeroClass_bijective X K).surjective a
    obtain ⟨y, rfl⟩ := (structureZeroClass_bijective X K).surjective b
    have hxy := (h x).symm.trans (hab.trans (h y))
    exact congrArg (AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom ((structureZeroClass_bijective X L).injective hxy)
  · intro y
    obtain ⟨x, rfl⟩ := (structureZeroClass_bijective X L).surjective y
    exact ⟨(AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom x, h x⟩

end DegreeZero

#print axioms structureZeroClass_pullback

end CochainCup

local notation "front[" a "," b "]" =>
  Fin.castLE (Nat.succ_le_succ (Nat.le_add_right a b))
local notation "back[" a "," b "]" =>
  fun i : Fin (b + 1) => Fin.natAdd a i

private theorem cochainCup_associative
    {X : Over B} {K : X.left.OrderedAffineCover}
    {a b c : ℕ} (x : (structureCech X K).X a) (y : (structureCech X K).X b)
    (z : (structureCech X K).X c) :
    cochainCupTo (Nat.add_assoc a b c) (cochainCup a b x y) z =
      cochainCup a (b + c) x (cochainCup b c y z) := by
  apply cochain_ext (X := X) (K := K)
  intro s
  let d := Fin.cast (congrArg (· + 1) (Nat.add_assoc a b c))
  let p := d ∘ front[a + b, c]
  let q := back[a, b + c]
  have h₁ : p ∘ front[a, b] = front[a, b + c] := by
    funext i
    apply Fin.ext
    rfl
  have h₂ : p ∘ back[a, b] = q ∘ front[b, c] := by
    funext i
    apply Fin.ext
    rfl
  have h₃ : d ∘ back[a + b, c] = q ∘ back[b, c] := by
    funext i
    apply Fin.ext
    exact Nat.add_assoc a b i
  have hrestriction {i j : ℕ} (r : Fin (i + j + 1) → Fin (a + (b + c) + 1))
      (f : (structureCech X K).X i) (g : (structureCech X K).X j) :
      restrictedValue s r (cochainCup i j f g) =
        restrictedValue s (r ∘ front[i, j]) f * restrictedValue s (r ∘ back[i, j]) g := by
    simpa only [cochainCupTo, Fin.cast_refl, Function.id_comp] using
      restrictedValue_cochainCupTo (X := X) (K := K) (a := i) (b := j) rfl s r f g
  rw [← restrictedValue_id (X := X) (K := K) s, restrictedValue_cochainCupTo,
    cochainCup_apply (a := a) (b := b + c)]
  change restrictedValue s p (cochainCup a b x y) * restrictedValue s (d ∘ back[a+b,c]) z =
    restrictedValue s front[a,b+c] x * restrictedValue s q (cochainCup b c y z)
  rw [hrestriction, hrestriction, h₁, h₂, h₃, mul_assoc]

private theorem cast_cycleCup_val
    {X : Over B} {K : X.left.OrderedAffineCover}
    {a b n : ℕ} (h : a + b = n)
    (x : (structureCech X K).cycles a) (y : (structureCech X K).cycles b) :
    ((structureCech X K).iCycles n).hom (h ▸ cycleCup x y) =
      cochainCupTo h (((structureCech X K).iCycles a).hom x)
        (((structureCech X K).iCycles b).hom y) := by
  subst n
  exact cycleCup_val x y

private theorem cast_cup_on_representatives
    {X : Over B} {K : X.left.OrderedAffineCover} (E : CechCup X K)
    {a b n : ℕ} (h : a + b = n)
    (x : (structureCech X K).cycles a) (y : (structureCech X K).cycles b) :
    (h ▸ E.cup a b (((structureCech X K).homologyπ a).hom x)
      (((structureCech X K).homologyπ b).hom y) : H[X; K; n]) =
      ((structureCech X K).homologyπ n).hom (h ▸ cycleCup x y) := by
  subst n
  exact cup_on_representatives E x y

/-- Associativity of a Čech cup product on classes, with the degree cast on the left.
Source: The Stacks Project (2026), §20.25, Tag 07MB (checked against source). -/
public theorem AbelianDeformCohomologyCupProofs.cup_associative
    {X : Over B} {K : X.left.OrderedAffineCover} (E : CechCup X K)
    {a b c : ℕ} (x : H[X; K; a]) (y : H[X; K; b]) (z : H[X; K; c]) :
    (Nat.add_assoc a b c ▸ E.cup (a + b) c (E.cup a b x y) z : H[X; K; a + (b + c)]) =
      E.cup a (b + c) x (E.cup b c y z) := by
  let C := structureCech X K
  obtain ⟨u, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ a)).mp inferInstance x
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ b)).mp inferInstance y
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ c)).mp inferInstance z
  change (Nat.add_assoc a b c ▸ E.cup (a + b) c
    (E.cup a b ((C.homologyπ a).hom u) ((C.homologyπ b).hom v)) ((C.homologyπ c).hom w) :
      H[X; K; a + (b + c)]) =
    E.cup a (b + c) ((C.homologyπ a).hom u)
      (E.cup b c ((C.homologyπ b).hom v) ((C.homologyπ c).hom w))
  rw [cup_on_representatives E u v, cup_on_representatives E v w,
    cast_cup_on_representatives E (Nat.add_assoc a b c), cup_on_representatives E u (cycleCup v w)]
  apply congrArg (C.homologyπ (a + (b + c))).hom
  apply (ModuleCat.mono_iff_injective (C.iCycles (a + (b + c)))).mp inferInstance
  change (C.iCycles (a + (b + c))).hom (Nat.add_assoc a b c ▸ cycleCup (cycleCup u v) w) =
    (C.iCycles (a + (b + c))).hom (cycleCup u (cycleCup v w))
  rw [cast_cycleCup_val, cycleCup_val, cycleCup_val, cycleCup_val]
  exact cochainCup_associative _ _ _

/-- The class of the global section `1` is a two-sided unit for a Čech cup product.
Source: The Stacks Project (2026), §20.25, Tag 07MB (checked against source). -/
public theorem AbelianDeformCohomologyCupProofs.cup_units
    {X : Over B} {K : X.left.OrderedAffineCover} (E : CechCup X K) (n : ℕ)
    (x : H[X; K; n]) :
    (Nat.zero_add n ▸ E.cup 0 n ((AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom (1 : Γ(X.left, ⊤))) x :
      H[X; K; n]) = x ∧
    (Nat.add_zero n ▸ E.cup n 0 x ((AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom (1 : Γ(X.left, ⊤))) :
      H[X; K; n]) = x := by
  let C := structureCech X K
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance x
  let e := (structureZeroCycles X K).hom (1 : Γ(X.left, ⊤))
  have hunit {s : Fin (n + 1) → K.ι} (r : Fin 1 → Fin (n + 1)) :
      restrictedValue s r ((C.iCycles 0).hom e) = 1 := by
    change restrictTuple (X := X) (K := K) s r
      ((π K.U (structureSections X) 0 (s ∘ r)).hom ((C.iCycles 0).hom e)) = 1
    have he := structureZeroCycles_π X K (1 : Γ(X.left, ⊤)) (s ∘ r)
    exact (congrArg (restrictTuple (X := X) (K := K) s r) he).trans
      ((congrArg (restrictTuple (X := X) (K := K) s r) (map_one _)).trans (map_one _))
  change ((Nat.zero_add n ▸ E.cup 0 n ((C.homologyπ 0).hom e) ((C.homologyπ n).hom z) :
    H[X; K; n]) = (C.homologyπ n).hom z) ∧
    ((Nat.add_zero n ▸ E.cup n 0 ((C.homologyπ n).hom z) ((C.homologyπ 0).hom e) :
      H[X; K; n]) = (C.homologyπ n).hom z)
  constructor
  · rw [cast_cup_on_representatives E (Nat.zero_add n)]
    apply congrArg (C.homologyπ n).hom
    apply (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance
    change (C.iCycles n).hom (Nat.zero_add n ▸ cycleCup e z) = (C.iCycles n).hom z
    rw [cast_cycleCup_val (Nat.zero_add n) e z]
    apply cochain_ext (X := X) (K := K)
    intro s
    rw [← restrictedValue_id (X := X) (K := K) s, restrictedValue_cochainCupTo, hunit, one_mul]
    have hid : Fin.cast (congrArg (· + 1) (Nat.zero_add n)) ∘ back[0, n] = id := by
      funext i
      apply Fin.ext
      exact Nat.zero_add i
    rw [Function.id_comp, hid, restrictedValue_id]
  · rw [cast_cup_on_representatives E (Nat.add_zero n)]
    apply congrArg (C.homologyπ n).hom
    apply (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance
    change (C.iCycles n).hom (Nat.add_zero n ▸ cycleCup z e) = (C.iCycles n).hom z
    rw [cast_cycleCup_val (Nat.add_zero n) z e]
    apply cochain_ext (X := X) (K := K)
    intro s
    rw [← restrictedValue_id (X := X) (K := K) s, restrictedValue_cochainCupTo, hunit, mul_one]
    have hid : Fin.cast (congrArg (· + 1) (Nat.add_zero n)) ∘ front[n, 0] = id := by
      funext i
      apply Fin.ext
      rfl
    rw [Function.id_comp, hid, restrictedValue_id]

private theorem cycleCup_degreeOne_comm_class {X : Over B} {K : X.left.OrderedAffineCover}
    {n N : ℕ} (h₁ : 1 + n = N) (h₂ : n + 1 = N)
    (x : (structureCech X K).cycles 1) (y : (structureCech X K).cycles n) :
    ((structureCech X K).homologyπ N).hom
      ((h₁ ▸ cycleCup x y : (structureCech X K).cycles N) -
        (-1 : ℤ) ^ n • (h₂ ▸ cycleCup y x : (structureCech X K).cycles N)) = 0 := by
  subst h₂
  have key : ((h₁ ▸ cycleCup x y : (structureCech X K).cycles (n + 1)) -
      (-1 : ℤ) ^ n • cycleCup y x) =
      ((structureCech X K).toCycles n (n + 1)).hom
        (endpointProduct (((structureCech X K).iCycles 1).hom x)
          (((structureCech X K).iCycles n).hom y)) := by
    apply (ModuleCat.mono_iff_injective ((structureCech X K).iCycles (n + 1))).mp inferInstance
    rw [map_sub, map_zsmul, cast_cycleCup_val h₁ x y, cycleCup_val, toCycles_val]
    exact cochainCup_degreeOne_comm h₁ x y
  exact (congrArg ((structureCech X K).homologyπ (n + 1)).hom key).trans (toCycles_class _)

/-- Graded commutativity of a Čech cup product when the first factor has degree one:
`x ∪ y = (-1)^n (y ∪ x)` for `x` of degree one and `y` of degree `n`.
Source: The Stacks Project (2026), §20.25, Tag 07MB, the graded commutativity paragraph
after Eq. (20.25.3.2) (checked against source). -/
public theorem AbelianDeformCohomologyCupProofs.cup_degreeOne_comm
    {X : Over B} {K : X.left.OrderedAffineCover} (E : CechCup X K) (n : ℕ)
    (x : (structureCech X K).homology 1) (y : (structureCech X K).homology n) :
    E.cup 1 n x y = (-1 : k) ^ n • (Nat.add_comm n 1) ▸ E.cup n 1 y x := by
  obtain ⟨u, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((structureCech X K).homologyπ 1)).mp inferInstance x
  obtain ⟨v, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((structureCech X K).homologyπ n)).mp inferInstance y
  rw [cup_on_representatives E u v, cast_cup_on_representatives E (Nat.add_comm n 1) v u,
    show (-1 : k) ^ n = (((-1 : ℤ) ^ n : ℤ) : k) by rw [Int.cast_pow, Int.cast_neg, Int.cast_one],
    Int.cast_smul_eq_zsmul, ← map_zsmul, ← sub_eq_zero, ← map_sub]
  exact cycleCup_degreeOne_comm_class rfl (Nat.add_comm n 1) u v

/-- The degree-zero class of the global section `1` is the class of `constantOneCycle`.
Source: The Stacks Project (2026), §20.25, Tag 07MB (checked against source). -/
public theorem AbelianDeformCohomologyCupProofs.structureZeroClass_one
    (X : Over B) (K : X.left.OrderedAffineCover) :
    (AbelianDeformCohomologyCupProofs.structureZeroClass X K).hom (1 : Γ(X.left, ⊤)) =
      ((structureCech X K).homologyπ 0).hom (constantOneCycle X K) := by
  change ((structureCech X K).homologyπ 0).hom
      ((structureZeroCycles X K).hom (1 : Γ(X.left, ⊤))) = _
  apply congrArg ((structureCech X K).homologyπ 0).hom
  apply (ModuleCat.mono_iff_injective ((structureCech X K).iCycles 0)).mp inferInstance
  apply cochain_ext (X := X) (K := K)
  intro s
  rw [structureZeroCycles_π X K, map_one]
  have h : (structureCech X K).liftCycles
        (Stacks.Cohomology.CechZero.aug K.U (structureSections X) Limits.isTerminalTop) 1
        (by simp)
        (Stacks.Cohomology.CechZero.aug_comp_d K.U (structureSections X)
          Limits.isTerminalTop) ≫
      (structureCech X K).iCycles 0 ≫ π K.U (structureSections X) 0 s =
      (structureSections X).map (Limits.isTerminalTop.from (inter K.U s)).op := by
    rw [← Category.assoc, HomologicalComplex.liftCycles_i,
      Stacks.Cohomology.CechZero.aug_comp_π]
  refine Eq.symm ((congrArg (fun f => ModuleCat.Hom.hom f (1 : Γ(X.left, ⊤))) h).trans ?_)
  change (X.left.presheaf.map _).hom (1 : Γ(X.left, ⊤)) = 1
  exact map_one _

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
