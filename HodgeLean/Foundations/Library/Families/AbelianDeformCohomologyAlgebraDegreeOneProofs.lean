module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyAlgebraDegreeOneDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupLaws
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyRefinement
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinatesProofs
import Mathlib.LinearAlgebra.Dual.Lemmas
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_ringKrullDim_stalk_eq_of_isClosed
import HodgeLean.Ported.Hironaka.Scheme.Smooth.AdaptedCoordinates

public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

open AbelianDeformCohomology (CechCup CechKunneth CechPullback structureCech)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

section CupSteps

open AbelianDeformCohomology
open CategoryTheory.CartesianMonoidalCategory (fst snd lift toUnit)
open scoped DirectSum

set_option quotPrecheck false

local notation "V[" A ";" K ";" N "]" =>
  DirectSum {p : ℕ × ℕ // p.1 + p.2 = N} (fun ij => H[A; K; ij.val.1] ⊗[k] H[A; K; ij.val.2])
local notation "lofV[" A ";" K ";" N "]" =>
  DirectSum.lof k {p : ℕ × ℕ // p.1 + p.2 = N} (fun ij => H[A; K; ij.val.1] ⊗[k] H[A; K; ij.val.2])
local notation "compV[" A ";" K ";" N "]" =>
  DirectSum.component k {p : ℕ × ℕ // p.1 + p.2 = N}
    (fun ij => H[A; K; ij.val.1] ⊗[k] H[A; K; ij.val.2])

private theorem degCast_add
    {X : Over B} {K : X.left.OrderedAffineCover} {a b : ℕ} (h : a = b) (u v : H[X; K; a]) :
    (h ▸ (u + v) : H[X; K; b]) = (h ▸ u : H[X; K; b]) + (h ▸ v : H[X; K; b]) := by
  subst h; rfl

private theorem degCast_zero {X : Over B} {K : X.left.OrderedAffineCover} {a b : ℕ} (h : a = b) :
    (h ▸ (0 : H[X; K; a]) : H[X; K; b]) = 0 := by
  subst h; rfl

private theorem degCast_smul
    {X : Over B} {K : X.left.OrderedAffineCover} {a b : ℕ} (h : a = b) (r : k) (u : H[X; K; a]) :
    (h ▸ (r • u) : H[X; K; b]) = r • (h ▸ u : H[X; K; b]) := by
  subst h; rfl

private theorem degCast_trans
    {X : Over B} {K : X.left.OrderedAffineCover}
    {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (u : H[X; K; a]) :
    (h₂ ▸ (h₁ ▸ u : H[X; K; b]) : H[X; K; c]) = ((h₁.trans h₂) ▸ u : H[X; K; c]) := by
  subst h₁; subst h₂; rfl

private theorem degCast_eq_symm
    {X : Over B} {K : X.left.OrderedAffineCover}
    {a b : ℕ} (h : a = b) (u : H[X; K; a]) (v : H[X; K; b])
    (huv : (h ▸ u : H[X; K; b]) = v) : u = (h.symm ▸ v : H[X; K; a]) := by
  subst h; exact huv

/-- The degree cast as a linear map. -/
private def degCastL
    {X : Over B} {K : X.left.OrderedAffineCover}
    {a b : ℕ} (h : a = b) : H[X; K; a] →ₗ[k] H[X; K; b] where
  toFun u := (h ▸ u : H[X; K; b])
  map_add' u v := degCast_add h u v
  map_smul' r u := degCast_smul h r u

private theorem degCastL_apply
    {X : Over B} {K : X.left.OrderedAffineCover} {a b : ℕ} (h : a = b) (u : H[X; K; a]) :
    degCastL h u = (h ▸ u : H[X; K; b]) := rfl

private theorem onH_degCast
    {X : Over B} {K : X.left.OrderedAffineCover}
    {Y : Over B} {f : Y ⟶ X} {L : Y.left.OrderedAffineCover}
    (F : CechPullback f K L) {a b : ℕ} (h : a = b) (u : H[X; K; a]) :
    F.onH b (h ▸ u : H[X; K; b]) = (h ▸ F.onH a u : H[Y; L; b]) := by
  subst h; rfl

private theorem cup_degCast_left
    {X : Over B} {K : X.left.OrderedAffineCover} (E : CechCup X K) {a a' : ℕ} (h : a = a') (d : ℕ)
    (u : H[X; K; a]) (z : H[X; K; d]) :
    E.cup a' d (h ▸ u : H[X; K; a']) z =
      ((show a + d = a' + d by omega) ▸ E.cup a d u z : H[X; K; a' + d]) := by
  subst h; rfl

private theorem component_lof_of_fst_ne {N : ℕ} {M : {p : ℕ × ℕ // p.1 + p.2 = N} → Type u}
    [∀ ij, AddCommGroup (M ij)] [∀ ij, Module k (M ij)] (p q : {p : ℕ × ℕ // p.1 + p.2 = N})
    (hpq : p.val.1 ≠ q.val.1) (t : M p) :
    DirectSum.component k _ M q (DirectSum.lof k _ M p t) = 0 := by
  classical
  rw [DirectSum.component.of, dif_neg (fun e => hpq (congrArg (fun r => r.val.1) e))]

/-- Contraction of the `(1, N)` component of total degree `N + 1` with a functional. -/
private noncomputable def contractOne
    {X : Over B} {K : X.left.OrderedAffineCover} (φ : H[X; K; 1] →ₗ[k] k) (N : ℕ) :
    V[X; K; N + 1] →ₗ[k] H[X; K; N] :=
  (TensorProduct.lid k _).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id ∘ₗ
    compV[X; K; N + 1] ⟨(1, N), by omega⟩

private theorem contractOne_lof_eq
    {X : Over B} {K : X.left.OrderedAffineCover}
    (φ : H[X; K; 1] →ₗ[k] k) {N i j : ℕ} (h : i + j = N + 1)
    (hi : i = 1) (hj : j = N) (a : H[X; K; i]) (c : H[X; K; j]) :
    contractOne φ N (lofV[X; K; N + 1] ⟨(i, j), h⟩ (a ⊗ₜ[k] c)) =
      φ (hi ▸ a : H[X; K; 1]) • (hj ▸ c : H[X; K; N]) := by
  subst hi; subst hj
  simp only [contractOne, LinearMap.comp_apply, DirectSum.component.lof_self,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]

private theorem contractOne_lof_ne
    {X : Over B} {K : X.left.OrderedAffineCover}
    (φ : H[X; K; 1] →ₗ[k] k) {N i j : ℕ} (h : i + j = N + 1)
    (hi : i ≠ 1) (t : H[X; K; i] ⊗[k] H[X; K; j]) :
    contractOne φ N (lofV[X; K; N + 1] ⟨(i, j), h⟩ t) = 0 := by
  simp only [contractOne, LinearMap.comp_apply]
  rw [component_lof_of_fst_ne _ _ hi, map_zero, map_zero]

/-- Left multiplication by a degree-one class on the bigraded Künneth source:
`x · (a ⊗ b) = (x ∪ a) ⊗ b + (-1)^{deg a} a ⊗ (x ∪ b)`. -/
private noncomputable def leftMul
    {X : Over B} {K : X.left.OrderedAffineCover} (C : CechCup X K) (x : H[X; K; 1]) (N : ℕ) :
    V[X; K; N] →ₗ[k] V[X; K; N + 1] :=
  DirectSum.toModule k _ _ fun ij =>
    lofV[X; K; N + 1] ⟨(1 + ij.val.1, ij.val.2), by have := ij.property; omega⟩ ∘ₗ
        TensorProduct.map (C.cup 1 ij.val.1 x) LinearMap.id +
      (-1 : k) ^ ij.val.1 • lofV[X; K; N + 1]
        ⟨(ij.val.1, 1 + ij.val.2), by have := ij.property; omega⟩ ∘ₗ
        TensorProduct.map LinearMap.id (C.cup 1 ij.val.2 x)

private theorem leftMul_lof
    {X : Over B} {K : X.left.OrderedAffineCover}
    (C : CechCup X K) (x : H[X; K; 1]) {N i j : ℕ} (h : i + j = N)
    (a : H[X; K; i]) (b : H[X; K; j]) :
    leftMul C x N (lofV[X; K; N] ⟨(i, j), h⟩ (a ⊗ₜ[k] b)) =
      lofV[X; K; N + 1] ⟨(1 + i, j), by omega⟩ (C.cup 1 i x a ⊗ₜ[k] b) +
        (-1 : k) ^ i • lofV[X; K; N + 1] ⟨(i, 1 + j), by omega⟩ (a ⊗ₜ[k] C.cup 1 j x b) := by
  simp only [leftMul, DirectSum.toModule_lof, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]

/-- The `(1, n + 1)` contraction of a left multiple: the odd derivation rule on the bigraded
source. -/
private theorem contractOne_leftMul
    {X : Over B} {K : X.left.OrderedAffineCover} (C : CechCup X K) (φ : H[X; K; 1] →ₗ[k] k)
    (x : H[X; K; 1]) (n : ℕ) (w : V[X; K; n + 1]) :
    contractOne φ (n + 1) (leftMul C x (n + 1) w) =
      TensorProduct.lid k _ (TensorProduct.map (φ ∘ₗ C.cup 1 0 x) LinearMap.id
        (compV[X; K; n + 1] ⟨(0, n + 1), by omega⟩ w)) -
        ((show 1 + n = n + 1 by omega) ▸ C.cup 1 n x (contractOne φ n w) : H[X; K; n + 1]) := by
  have key : contractOne φ (n + 1) ∘ₗ leftMul C x (n + 1) =
      (TensorProduct.lid k _).toLinearMap ∘ₗ TensorProduct.map (φ ∘ₗ C.cup 1 0 x) LinearMap.id ∘ₗ
          compV[X; K; n + 1] ⟨(0, n + 1), by omega⟩ -
        degCastL (show 1 + n = n + 1 by omega) ∘ₗ C.cup 1 n x ∘ₗ contractOne φ n := by
    apply DirectSum.linearMap_ext
    rintro ⟨⟨i, j⟩, hij⟩
    apply TensorProduct.ext'
    intro a b
    change i + j = n + 1 at hij
    simp only [LinearMap.comp_apply, LinearMap.sub_apply]
    rw [leftMul_lof, map_add, map_smul]
    rcases i with _ | _ | i
    · obtain rfl : j = n + 1 := by omega
      rw [contractOne_lof_eq φ _ rfl rfl, contractOne_lof_ne φ _ (by omega),
        contractOne_lof_ne φ _ (by omega), map_zero, map_zero, smul_zero, add_zero, sub_zero,
        DirectSum.component.lof_self]
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    · obtain rfl : j = n := by omega
      rw [contractOne_lof_ne φ _ (by omega), contractOne_lof_eq φ _ rfl (by omega),
        contractOne_lof_eq φ _ rfl rfl, component_lof_of_fst_ne _ _ (by simp), map_zero,
        map_zero, zero_add, zero_sub, map_smul, map_smul, pow_one, neg_one_smul]
      rfl
    · rw [contractOne_lof_ne φ _ (by omega), contractOne_lof_ne φ _ (by omega),
        contractOne_lof_ne φ _ (by omega), component_lof_of_fst_ne _ _ (by simp), map_zero,
        map_zero, map_zero, map_zero, smul_zero, add_zero, sub_zero]
  exact LinearMap.congr_fun key w

end CupSteps

section KunnethSteps

open AbelianDeformCohomology
open AbelianDeformCohomology.AbelianDeformCohomologyCupProofs
  (cup_associative cup_units structureZeroClass)
open CategoryTheory.CartesianMonoidalCategory (fst snd lift toUnit)
open scoped DirectSum

set_option quotPrecheck false

local notation "lofV[" A ";" K ";" N "]" =>
  DirectSum.lof k {p : ℕ × ℕ // p.1 + p.2 = N} (fun ij => H[A; K; ij.val.1] ⊗[k] H[A; K; ij.val.2])
local notation "compV[" A ";" K ";" N "]" =>
  DirectSum.component k {p : ℕ × ℕ // p.1 + p.2 = N}
    (fun ij => H[A; K; ij.val.1] ⊗[k] H[A; K; ij.val.2])

private theorem kunneth_on_tmul
    {A : Over B} {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) {i j N : ℕ} (h : i + j = N)
    (a : H[A; K; i]) (b : H[A; K; j]) :
    D.equiv N (lofV[A; K; N] ⟨(i, j), h⟩ (a ⊗ₜ[k] b)) =
      (h ▸ D.productCup.cup i j (D.first.onH i a) (D.second.onH j b) : H[A ⊗ A; P; N]) :=
  D.on_tensor N ⟨(i, j), h⟩ a b

private theorem kunneth_on_tmul_rfl
    {A : Over B} {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (i j : ℕ)
    (a : H[A; K; i]) (b : H[A; K; j]) :
    D.equiv (i + j) (lofV[A; K; i + j] ⟨(i, j), rfl⟩ (a ⊗ₜ[k] b)) =
      D.productCup.cup i j (D.first.onH i a) (D.second.onH j b) :=
  D.on_tensor (i + j) ⟨(i, j), rfl⟩ a b

private theorem equiv_lof_degCast
    {A : Over B} {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) {M M' : ℕ} (h : M = M') (ij : ℕ × ℕ)
    (hij : ij.1 + ij.2 = M) (t : H[A; K; ij.1] ⊗[k] H[A; K; ij.2]) :
    (h ▸ D.equiv M (lofV[A; K; M] ⟨ij, hij⟩ t) : H[A ⊗ A; P; M']) =
      D.equiv M' (lofV[A; K; M'] ⟨ij, hij.trans h⟩ t) := by
  subst h; rfl

/-- Left multiplication by the first projection of a degree-one class. -/
private theorem kunneth_first_mul
    {A : Over B} {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (u : H[A; K; 1]) (i j : ℕ)
    (a : H[A; K; i]) (b : H[A; K; j]) :
    D.productCup.cup 1 (i + j) (D.first.onH 1 u)
        (D.equiv (i + j) (lofV[A; K; i + j] ⟨(i, j), rfl⟩ (a ⊗ₜ[k] b))) =
      D.equiv (1 + (i + j)) (lofV[A; K; 1 + (i + j)] ⟨(1 + i, j), by omega⟩
        (D.baseCup.cup 1 i u a ⊗ₜ[k] b)) := by
  rw [kunneth_on_tmul_rfl, kunneth_on_tmul,
    AbelianDeformCohomologyCupProofs.cup_pullback D.first D.baseCup D.productCup 1 i u a]
  exact (cup_associative D.productCup (D.first.onH 1 u) (D.first.onH i a)
    (D.second.onH j b)).symm

/-- Left multiplication by the second projection of a degree-one class, with the graded sign. -/
private theorem kunneth_second_mul
    {A : Over B} {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P)
    (hsign : ∀ (i : ℕ) (v : H[A ⊗ A; P; 1]) (w : H[A ⊗ A; P; i]),
      D.productCup.cup 1 i v w =
        (-1 : k) ^ i • (Nat.add_comm i 1 ▸ D.productCup.cup i 1 w v : H[A ⊗ A; P; 1 + i]))
    (u : H[A; K; 1]) (i j : ℕ) (a : H[A; K; i]) (b : H[A; K; j]) :
    D.productCup.cup 1 (i + j) (D.second.onH 1 u)
        (D.equiv (i + j) (lofV[A; K; i + j] ⟨(i, j), rfl⟩ (a ⊗ₜ[k] b))) =
      (-1 : k) ^ i • D.equiv (1 + (i + j)) (lofV[A; K; 1 + (i + j)] ⟨(i, 1 + j), by omega⟩
        (a ⊗ₜ[k] D.baseCup.cup 1 j u b)) := by
  rw [kunneth_on_tmul_rfl, kunneth_on_tmul,
    AbelianDeformCohomologyCupProofs.cup_pullback D.second D.baseCup D.productCup 1 j u b,
    ← cup_associative D.productCup (D.second.onH 1 u) (D.first.onH i a) (D.second.onH j b),
    hsign i, map_smul, LinearMap.smul_apply, cup_degCast_left,
    degCast_eq_symm _ _ _ (cup_associative D.productCup (D.first.onH i a) (D.second.onH 1 u)
      (D.second.onH j b)), degCast_smul, degCast_trans, degCast_trans]

/-- The addition coproduct of a cup with a degree-one class, on the bigraded source. -/
private theorem kunneth_addition_mul
    {A : Over B} {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P)
    (hsign : ∀ (i : ℕ) (v : H[A ⊗ A; P; 1]) (w : H[A ⊗ A; P; i]),
      D.productCup.cup 1 i v w =
        (-1 : k) ^ i • (Nat.add_comm i 1 ▸ D.productCup.cup i 1 w v : H[A ⊗ A; P; 1 + i]))
    (x : H[A; K; 1]) (N : ℕ) (w : DirectSum {p : ℕ × ℕ // p.1 + p.2 = N}
      (fun ij => H[A; K; ij.val.1] ⊗[k] H[A; K; ij.val.2])) :
    ((show 1 + N = N + 1 by omega) ▸
        D.productCup.cup 1 N (D.first.onH 1 x + D.second.onH 1 x) (D.equiv N w) :
        H[A ⊗ A; P; N + 1]) =
      D.equiv (N + 1) (leftMul D.baseCup x N w) := by
  have key : degCastL (show 1 + N = N + 1 by omega) ∘ₗ
        D.productCup.cup 1 N (D.first.onH 1 x + D.second.onH 1 x) ∘ₗ
          (D.equiv N).toLinearMap =
      (D.equiv (N + 1)).toLinearMap ∘ₗ leftMul D.baseCup x N := by
    apply DirectSum.linearMap_ext
    rintro ⟨⟨i, j⟩, hij⟩
    apply TensorProduct.ext'
    intro a b
    change i + j = N at hij
    subst hij
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, degCastL_apply]
    rw [leftMul_lof, map_add, map_add, LinearMap.add_apply, kunneth_first_mul,
      kunneth_second_mul D hsign, degCast_add, map_smul, degCast_smul, equiv_lof_degCast,
      equiv_lof_degCast]
  exact LinearMap.congr_fun key w

/-- The `(0, N + 1)` Künneth component of the addition pullback of `y` is `1 ⊗ y` (counit). -/
private theorem kunneth_counit
    {A : Over B} {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    [GrpObj A] [Smooth A.hom] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (D : CechKunneth A K P) (m : CechPullback μ[A] K P) (N : ℕ)
    (y : H[A; K; N + 1]) :
    compV[A; K; N + 1] ⟨(0, N + 1), by omega⟩ ((D.equiv (N + 1)).symm (m.onH (N + 1) y)) =
      (structureZeroClass A K).hom (1 : Γ(A.left, ⊤)) ⊗ₜ[k] y := by
  let one : H[A; K; 0] := (structureZeroClass A K).hom (1 : Γ(A.left, ⊤))
  let w := (D.equiv (N + 1)).symm (m.onH (N + 1) y)
  have hw : D.equiv (N + 1) w = m.onH (N + 1) y := LinearEquiv.apply_symm_apply _ _
  have hspan : ∀ t : H[A; K; 0] ⊗[k] H[A; K; N + 1], ∃ v, t = one ⊗ₜ[k] v := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul a b =>
      obtain ⟨c, rfl⟩ := structureZeroClass_scalar_surjective A K a
      exact ⟨c • b, TensorProduct.smul_tmul c one b⟩
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨v₁, rfl⟩ := h₁
      obtain ⟨v₂, rfl⟩ := h₂
      exact ⟨v₁ + v₂, (TensorProduct.tmul_add _ _ _).symm⟩
  obtain ⟨y', hy'⟩ := hspan (compV[A; K; N + 1] ⟨(0, N + 1), by omega⟩ w)
  change compV[A; K; N + 1] ⟨(0, N + 1), by omega⟩ w = one ⊗ₜ[k] y
  rw [hy']
  congr 1
  let s : A ⟶ A ⊗ A := lift (toUnit A ≫ η[A]) (𝟙 A)
  have hs : 𝟙 A = s ≫ μ[A] := (MonObj.lift_comp_one_left _ _).symm
  have hfst : s ≫ fst A A = toUnit A ≫ η[A] := CartesianMonoidalCategory.lift_fst _ _
  have hsnd : 𝟙 A = s ≫ snd A A := (CartesianMonoidalCategory.lift_snd _ _).symm
  let W (ij : K.ι × P.ι) := K.U ij.1 ⊓ s.left ⁻¹ᵁ P.U ij.2
  have hW (v : A.left) : ∃ ij, v ∈ W ij := by
    obtain ⟨i, hi⟩ := orderedAffineCover_chart_at K v
    obtain ⟨j, hj⟩ := orderedAffineCover_chart_at P (s.left v)
    exact ⟨(i, j), hi, hj⟩
  obtain ⟨L, hL⟩ := exists_orderedAffineCover_subordinate K W hW
  choose chart hchart using hL
  let R := cechPullbackOfCharts (𝟙 A) K L (fun i => (chart i).1) fun i => by
    rw [Over.id_left]
    exact (hchart i).trans inf_le_left
  let Q := cechPullbackOfCharts s P L (fun i => (chart i).2)
    (fun i => (hchart i).trans inf_le_right)
  let cL : CechCup A L := structureCech_frontBackCup_descends (X := A) (K := L)
  have hzero (i : ℕ) (a : H[A; K; i + 1]) : Q.onH (i + 1) (D.first.onH (i + 1) a) = 0 := by
    let T := cechPullback_comp D.first Q
    rw [← cechPullback_onH_comp D.first Q T rfl]
    have hconst : ∀ {f : A ⟶ A} (_ : f = toUnit A ≫ η[A]) (E : CechPullback f K L),
        E.onH (i + 1) a = 0 := by
      intro f hf E
      subst hf
      exact cechPullback_unitSection_zero E i a
    exact hconst hfst T
  have hone : Q.onH 0 (D.first.onH 0 one) = (structureZeroClass A L).hom (1 : Γ(A.left, ⊤)) := by
    simp only [one, structureZeroClass_pullback, map_one]
  have hdecomp : Q.onH (N + 1) ∘ₗ (D.equiv (N + 1)).toLinearMap =
      Q.onH (N + 1) ∘ₗ (D.equiv (N + 1)).toLinearMap ∘ₗ
        lofV[A; K; N + 1] ⟨(0, N + 1), by omega⟩ ∘ₗ compV[A; K; N + 1] ⟨(0, N + 1), by omega⟩ := by
    apply DirectSum.linearMap_ext
    rintro ⟨⟨i, j⟩, hij⟩
    apply TensorProduct.ext'
    intro a b
    change i + j = N + 1 at hij
    rcases i with _ | i
    · obtain rfl : j = N + 1 := by omega
      simp only [LinearMap.comp_apply, DirectSum.component.lof_self]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [component_lof_of_fst_ne _ _ (by simp), map_zero, map_zero, map_zero, kunneth_on_tmul,
        onH_degCast, AbelianDeformCohomologyCupProofs.cup_pullback Q D.productCup cL, hzero,
        map_zero, LinearMap.zero_apply, degCast_zero]
  have hR : Function.Injective (R.onH (N + 1)) :=
    (structureCech_affineRefinement_bijective A R (N + 1) (Nat.succ_pos N)).1
  apply hR
  have h1 := LinearMap.congr_fun hdecomp w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  rw [hy', hw, kunneth_on_tmul, onH_degCast,
    AbelianDeformCohomologyCupProofs.cup_pullback Q D.productCup cL, hone,
    ← cechPullback_onH_comp D.second Q R hsnd] at h1
  rw [cechPullback_onH_comp m Q R hs (N + 1) y, h1]
  exact (cup_units cL (N + 1) (R.onH (N + 1) y')).1.symm

/-- The contraction in degree zero is the functional times the unit class. -/
private theorem cupContraction_zero_apply
    {A : Over B} {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    [CharZero k] [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P) (φ : H[A; K; 1] →ₗ[k] k)
    (x : H[A; K; 1]) :
    cupContraction D m φ 0 x = φ x • (structureZeroClass A K).hom (1 : Γ(A.left, ⊤)) := by
  let one : H[A; K; 0] := (structureZeroClass A K).hom (1 : Γ(A.left, ⊤))
  have hl : D.equiv 1 (lofV[A; K; 1] ⟨(1, 0), rfl⟩ (x ⊗ₜ[k] one)) = D.first.onH 1 x := by
    rw [D.on_tensor]
    change D.productCup.cup 1 0 (D.first.onH 1 x) (D.second.onH 0 one) = _
    rw [structureZeroClass_pullback, map_one]
    exact (cup_degreeOne_unit (A ⊗ A) D.productCup (D.first.onH 1 x)).2
  have hr : D.equiv 1 (lofV[A; K; 1] ⟨(0, 1), rfl⟩ (one ⊗ₜ[k] x)) = D.second.onH 1 x := by
    rw [D.on_tensor]
    change D.productCup.cup 0 1 (D.first.onH 0 one) (D.second.onH 1 x) = _
    rw [structureZeroClass_pullback, map_one]
    exact (cup_degreeOne_unit (A ⊗ A) D.productCup (D.second.onH 1 x)).1
  change contractOne φ 0 ((D.equiv 1).symm (m.onH 1 x)) = _
  rw [abelian_Cech_addition_degreeOne A D m x, ← hl, ← hr, ← map_add,
    LinearEquiv.symm_apply_apply, map_add, contractOne_lof_eq φ _ rfl rfl,
    contractOne_lof_ne φ _ (by omega), add_zero]
end KunnethSteps

theorem finrank_Lie_eq_of_smoothOfRelativeDimension_aux
    (X : Over B) (G : RelativeGroupLaw k X.hom)
    (g : ℕ) [SmoothOfRelativeDimension g X.hom] :
    Module.finrank k (Lie X G) = g := by
  let e : Spec (CommRingCat.of k) ⟶ X.left := (G.one (𝟙 B)).val
  have he : e ≫ X.hom = 𝟙 _ := (G.one (𝟙 B)).2
  let x : X.left := e.base (IsLocalRing.closedPoint k)
  let R := X.left.presheaf.stalk x
  letI : Algebra k R := identityStalkAlgebra X G
  haveI : Smooth X.hom := SmoothOfRelativeDimension.smooth g X.hom
  -- The identity point is closed: a section of a morphism locally of finite type.
  have hx : IsClosed ({x} : Set X.left) := by
    haveI : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
    haveI : LocallyOfFiniteType (e ≫ X.hom) := by rw [he]; infer_instance
    haveI : LocallyOfFiniteType e := locallyOfFiniteType_of_comp e X.hom
    exact e.closedPoints_subset_preimage_closedPoints
      (IsLocalRing.isClosed_singleton_closedPoint k)
  -- The stalk is regular of dimension `g`, so its cotangent space has dimension `g`.
  have hκ : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) = g := by
    haveI : IsRegularLocalRing R := isRegularLocalRing_stalk X.hom x
    have hd := SmoothOfRelativeDimension.ringKrullDim_stalk_eq_of_isClosed k X.hom g x hx
    rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hd] at h
    exact_mod_cast h
  -- Evaluation at the identity splits the structure map `k → R`.
  let π : R →+* k := (Scheme.stalkClosedPointTo e).hom
  have hπ (a : k) : π (algebraMap k R a) = a := by
    have h1 :
        X.left.presheaf.germ ⊤ (e.base (IsLocalRing.closedPoint (CommRingCat.of k))) trivial ≫
          Scheme.stalkClosedPointTo e = e.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom :=
      (Scheme.Hom.germ_stalkMap_assoc (f := e) (U := ⊤)
        (x := IsLocalRing.closedPoint (CommRingCat.of k)) (hx := trivial)
        (h := (stalkClosedPointIso (CommRingCat.of k)).hom)).trans
        (congrArg (fun φ => e.appTop ≫ φ) (germ_stalkClosedPointIso_hom (R := CommRingCat.of k)))
    have h2 : X.hom.appTop ≫ e.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, he, Scheme.Hom.id_appTop]
    have h4 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop ≫ e.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of k)).hom = 𝟙 _ := by
      rw [← Category.assoc X.hom.appTop, h2, Category.id_comp, Iso.inv_hom_id]
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop ≫
        X.left.presheaf.germ ⊤ (e.base (IsLocalRing.closedPoint (CommRingCat.of k))) trivial ≫
          Scheme.stalkClosedPointTo e = 𝟙 _ :=
      (congrArg (fun φ => (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop ≫ φ) h1).trans
        h4
    exact congrArg (fun φ => φ.hom a) h3
  -- Hence the residue field of the identity point is `k`.
  have hbij : Function.Bijective (algebraMap k (IsLocalRing.ResidueField R)) := by
    refine ⟨(algebraMap k _).injective, fun r => ?_⟩
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    have hy : algebraMap k R (π r) - r ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hu' := hu.map π
      rw [map_sub, hπ, sub_self] at hu'
      exact not_isUnit_zero hu'
    refine ⟨π r, ?_⟩
    change IsLocalRing.residue R (algebraMap k R (π r)) = IsLocalRing.residue R r
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hy
  haveI : IsScalarTower k (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) :=
    IsScalarTower.of_algebraMap_smul fun a w => by
      rw [IsScalarTower.algebraMap_apply k R (IsLocalRing.ResidueField R), algebraMap_smul,
        algebraMap_smul]
  have hk : Module.finrank k (IsLocalRing.ResidueField R) = 1 :=
    (LinearEquiv.ofBijective (Algebra.linearMap k (IsLocalRing.ResidueField R))
      hbij).finrank_eq.symm.trans (Module.finrank_self k)
  change Module.finrank k (Module.Dual k (IsLocalRing.CotangentSpace R)) = g
  rw [Subspace.dual_finrank_eq, ← Module.finrank_mul_finrank k (IsLocalRing.ResidueField R)
    (IsLocalRing.CotangentSpace R), hk, one_mul, hκ]

open AbelianDeformCohomology in
theorem cupContraction_cup_degreeOne_aux
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P) (φ : H[A; K; 1] →ₗ[k] k)
    (n : ℕ) (x : H[A; K; 1]) (y : H[A; K; n + 1]) :
    cupContraction D m φ (n + 1)
        ((show 1 + (n + 1) = n + 1 + 1 by omega) ▸ D.baseCup.cup 1 (n + 1) x y) =
      φ x • y - (show 1 + n = n + 1 by omega) ▸ D.baseCup.cup 1 n x (cupContraction D m φ n y) := by
  have hsign : ∀ (i : ℕ) (v : H[A ⊗ A; P; 1]) (w : H[A ⊗ A; P; i]),
      D.productCup.cup 1 i v w =
        (-1 : k) ^ i • (Nat.add_comm i 1 ▸ D.productCup.cup i 1 w v : H[A ⊗ A; P; 1 + i]) :=
    fun i v w => (D.productCup.cup_laws _ rfl).2.2 i v w
  obtain ⟨w, hw⟩ := (D.equiv (n + 1)).surjective (m.onH (n + 1) y)
  have hcounit := kunneth_counit D m n y
  rw [← hw, LinearEquiv.symm_apply_apply] at hcounit
  change contractOne φ (n + 1) ((D.equiv (n + 1 + 1)).symm (m.onH (n + 1 + 1)
      ((show 1 + (n + 1) = n + 1 + 1 by omega) ▸ D.baseCup.cup 1 (n + 1) x y))) =
    φ x • y - (show 1 + n = n + 1 by omega) ▸
      D.baseCup.cup 1 n x (contractOne φ n ((D.equiv (n + 1)).symm (m.onH (n + 1) y)))
  rw [onH_degCast,
    AbelianDeformCohomologyCupProofs.cup_pullback m D.baseCup D.productCup 1 (n + 1) x y,
    abelian_Cech_addition_degreeOne A D m x, ← hw, kunneth_addition_mul D hsign x (n + 1) w,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, contractOne_leftMul, hcounit]
  simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    (cup_degreeOne_unit A D.baseCup x).2]

open AbelianDeformCohomology in
theorem iteratedCup_ne_zero_of_linearIndependent_aux
    [CharZero k] (A : Over B) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {K : A.left.OrderedAffineCover} {P : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (m : CechPullback μ[A] K P)
    (n : ℕ) (x : Fin (n + 1) → H[A; K; 1]) (hx : LinearIndependent k x) :
    iteratedCup D.baseCup n x ≠ 0 := by
  have hker : ∀ (φ : H[A; K; 1] →ₗ[k] k) (n : ℕ) (y : Fin (n + 1) → H[A; K; 1]),
      (∀ i, φ (y i) = 0) → cupContraction D m φ n (iteratedCup D.baseCup n y) = 0 := by
    intro φ n
    induction n with
    | zero =>
      intro y hy
      change cupContraction D m φ 0 (y 0) = 0
      rw [cupContraction_zero_apply D m φ (y 0), hy 0, zero_smul]
    | succ n ih =>
      intro y hy
      rw [iteratedCup, cupContraction_cup_degreeOne_aux A D m φ n (y 0)
        (iteratedCup D.baseCup n (Fin.tail y)), hy 0, zero_smul,
        ih (Fin.tail y) (fun i => hy i.succ), map_zero, degCast_zero, sub_zero]
  induction n with
  | zero => exact hx.ne_zero 0
  | succ n ih =>
    intro h0
    obtain ⟨φ, hφ0, hφ⟩ : ∃ φ : H[A; K; 1] →ₗ[k] k,
        φ (x 0) ≠ 0 ∧ ∀ i : Fin (n + 1), φ (x i.succ) = 0 := by
      let p := Submodule.span k (x '' {i | i ≠ 0})
      have hnot : x 0 ∉ p := hx.notMem_span_image (by simp)
      have hq : p.mkQ (x 0) ≠ 0 := by
        rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hq
      refine ⟨f ∘ₗ p.mkQ, hf, fun i => ?_⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero p).2
        (Submodule.subset_span ⟨i.succ, Fin.succ_ne_zero i, rfl⟩), map_zero]
    have h := congrArg (cupContraction D m φ (n + 1)) h0
    rw [map_zero, iteratedCup, cupContraction_cup_degreeOne_aux A D m φ n (x 0)
      (iteratedCup D.baseCup n (Fin.tail x)), hker φ n (Fin.tail x) hφ, map_zero, degCast_zero,
      sub_zero] at h
    exact smul_ne_zero hφ0 (ih (Fin.tail x) (hx.comp Fin.succ (Fin.succ_injective _))) h

#print axioms finrank_Lie_eq_of_smoothOfRelativeDimension_aux
#print axioms cupContraction_cup_degreeOne_aux
#print axioms iteratedCup_ne_zero_of_linearIndependent_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
