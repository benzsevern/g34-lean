module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34ReferenceThetaFactor
import HodgeLean.Foundations.Library.Families.ThetaAmpleTranslatedFactor
import HodgeLean.Foundations.Program.TorusAlgebraization

/-! # Proof of the degree-one cubic factor on the original G34 cover -/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor

local notation "B" => wtr_Domain 4
local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)

private theorem cubic_baseChange {Λ : Type*} [AddCommGroup Λ]
    (Q : LinearMap.BilinForm ℤ Λ) (x y : ℂ ⊗[ℤ] Λ) :
    (3 • Q).baseChange ℂ x y = 3 * Q.baseChange ℂ x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, mul_add, hx, hx']
  | tmul c l =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul d m =>
      simp only [LinearMap.BilinForm.baseChange_tmul, ← Nat.cast_smul_eq_nsmul ℤ,
        LinearMap.smul_apply, zsmul_eq_mul, Int.cast_mul, Nat.cast_ofNat]
      ring

private theorem cubic_H {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (w : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (z v : b5_V Λ F) :
    b5_H Λ F w (3 • Q) z v = 3 * b5_H Λ F w Q z v := by
  simp only [b5_H, cubic_baseChange]
  ring

private theorem cubic_refinement {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (Q : LinearMap.BilinForm ℤ Λ) (l : Λ) :
    b5_refinement Λ (3 • Q) l = 3 * b5_refinement Λ Q l := by
  simp only [b5_refinement, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp only [← Nat.cast_smul_eq_nsmul ℤ, LinearMap.smul_apply, zsmul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [mul_zero]

private theorem cubic_factor {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (w : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (l : Λ) (z : b5_V Λ F) :
    b5_factor Λ F w (3 • Q) l z = b5_factor Λ F w Q l z ^ 3 := by
  have hχ : b5_chi Λ (3 • Q) l = b5_chi Λ Q l ^ 3 := by
    unfold b5_chi
    rw [cubic_refinement, ← Circle.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [b5_factor, b5_factor, hχ, cubic_H, cubic_H, Circle.coe_pow, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem g34_cubicLine_fibreAppellHumbert_aux {n : ℕ}
    (D : G34PaperHmwc.MarkedFibres n) (m : B) (u : MarkedUniformization (X[m]))
    (Qref : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQref : b2_IsRiemannForm _ u.filtration Qref) (a : b5_V _ u.filtration)
    (e : X[m] ≅ b5_model _ u.filtration u.weightOne Qref)
    {k : ℕ} (b : Module.Basis (Fin (k + 1)) ℂ
      (b5_sections _ u.filtration u.weightOne Qref 3))
    {Lref : (X[m]).left.Modules} (P : Lref.ProjPresentation (X[m]).hom k)
    (hRef : ReferenceThetaFactorIdentification m u Qref hQref a e b P)
    (hLine : Nonempty (Lref ≅
      (Scheme.Modules.pullback (D.objIso m).inv.left).obj (D.obj m).pol)) :
    let Λ := Fin u.rank → ℤ
    let Q : LinearMap.BilinForm ℤ Λ := 3 • Qref
    let χ := -b52_translationCharacter Λ u.filtration u.weightOne Q 1 a
    let Lm := (Scheme.Modules.pullback (D.objIso m).inv.left).obj (D.obj m).pol
    b2_IsRiemannForm Λ u.filtration Q ∧ (∀ l, ‖χ l‖ = 1) ∧
      Nonempty (HasCharacterFactorCoordinates (X[m]) Lm u Q χ 1) := by
  obtain ⟨C⟩ := hRef.2.2
  obtain ⟨lineIso⟩ := hLine
  let Λ := Fin u.rank → ℤ
  let Q : LinearMap.BilinForm ℤ Λ := 3 • Qref
  let T := b52_translationCharacter Λ u.filtration u.weightOne Q 1 a
  let T₁ := b52_translationCharacter Λ u.filtration u.weightOne Qref 1 a
  have hDegree : b52_translationCharacter Λ u.filtration u.weightOne Qref 3 a = 3 • T₁ := by
    simpa only [Nat.one_mul] using
      b52_translationCharacter_mul_degree Λ u.filtration u.weightOne Qref 1 3 a
  have hCancel₃ : 3 • (-T₁) + b52_translationCharacter Λ u.filtration u.weightOne Qref 3 a = 0 := by
    rw [hDegree, ← smul_add, neg_add_cancel, smul_zero]
  have hT : T = b52_translationCharacter Λ u.filtration u.weightOne Qref 3 a := by
    ext l
    change Complex.exp _ = Complex.exp _
    congr 1
    simp only [Q, cubic_H]
    ring
  have hCancel : 1 • (-T) + T = 0 := by
    rw [one_nsmul, hT, hDegree, ← smul_neg, ← hDegree]
    exact hCancel₃
  have hQ : b2_IsRiemannForm Λ u.filtration Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro l
      simp only [Q, ← Nat.cast_smul_eq_nsmul ℤ, LinearMap.smul_apply, hQref.alt, smul_zero]
    · intro x hx y hy
      dsimp only [Q]
      rw [cubic_baseChange, hQref.isotropic x hx y hy, mul_zero]
    · intro x hx hne
      dsimp only [Q]
      rw [cubic_baseChange, mul_left_comm Complex.I (3 : ℂ)]
      change 0 < Complex.reAddGroupHom (((3 : ℕ) : ℂ) *
        (Complex.I * Qref.baseChange ℂ x (b2_conj Λ x)))
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      exact mul_pos (by norm_num) (hQref.positive x hx hne)
  refine ⟨hQ, ?_, ?_⟩
  · intro l
    rw [AddChar.neg_apply', norm_inv, b52_translationCharacter_exp_im Λ u.filtration
      u.weightOne Q (b5_hermitian Λ u.filtration u.weightOne Q hQ),
      Complex.norm_exp_ofReal_mul_I, inv_one]
  · have hSections (U : TopologicalSpace.Opens (ComplexPoint X[m])) :
        u.factorSectionsOn Q 1 a U = u.factorSectionsOn Qref 3 a U := by
      ext s
      simp only [MarkedUniformization.factorSectionsOn, Submodule.mem_mk,
        pow_one, Q, cubic_factor]
    have h : HasFactorCoordinates X[m] Lref u Q 1 a :=
      { sections := fun U ↦
          (C.coordinates.sections U).trans (LinearEquiv.ofEq _ _ (hSections U).symm).toAddEquiv
        restrict := C.coordinates.restrict
        smul := C.coordinates.smul }
    exact ⟨ThetaAmpleTranslatedFactor.originalCoverCoordinates u Q 1 a (-T) lineIso h hCancel⟩

end HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor

#print axioms HodgeLean.Foundations.Program.G34Native.G34ReferenceThetaFactor.g34_cubicLine_fibreAppellHumbert_aux
