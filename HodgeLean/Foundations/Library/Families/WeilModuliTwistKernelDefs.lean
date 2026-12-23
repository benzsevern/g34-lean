module

public import HodgeLean.Foundations.Library.Families.AbelianDeformJointLiftDefs
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Paired graphs and the common PEL twist kernel -/

@[expose] public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel

local notation "SquareZero[" V "]" => TrivSqZeroExt ℂ V
local notation "Mat[" s "," R "]" => Matrix (Fin s) (Fin s) R

section GraphLifts

variable {sig : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W]

/-- The graphs in a paired frame reduce to the reference filtration, and their
mixed pairing vanishes entrywise.
Source: G34 v1.5 §2.1 and van Geemen, LNM 1594, §§5.7–5.10, in signed coordinates. -/
abbrev PairedGraphLifts (s : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M]
    [Module ℂᵐᵒᵖ M] [IsCentralScalar ℂ M] :=
  {AB : Mat[s, SquareZero[M]] × Mat[s, SquareZero[M]] //
    (∀ i j, (AB.1 i j).fst = 0) ∧
    (∀ i j, (AB.2 i j).fst = 0) ∧
    (∀ i j, AB.1 i j + AB.2 j i = 0)}

/-- Changing coefficients sends both graphs along the square-zero extension map.
Source: Mathlib `TrivSqZeroExt.map` and the mixed pairing equation in signed coordinates. -/
def PairedGraphLifts.map (φ : V →ₗ[ℂ] W) (G : PairedGraphLifts sig V) :
    PairedGraphLifts sig W :=
  ⟨(G.1.1.map (TrivSqZeroExt.map φ), G.1.2.map (TrivSqZeroExt.map φ)),
    fun i j ↦ (TrivSqZeroExt.fst_map φ _).trans (G.2.1 i j),
    fun i j ↦ (TrivSqZeroExt.fst_map φ _).trans (G.2.2.1 i j),
    fun i j ↦ by
      change TrivSqZeroExt.map φ (G.1.1 i j) + TrivSqZeroExt.map φ (G.1.2 j i) = 0
      rw [← map_add, G.2.2.2 i j, map_zero]⟩


/-- The second graph is the negative transpose of the first one. Its first graph
has entries in the augmentation ideal, identified with the coefficient module.
Source: G34 v1.5 §2.1 and van Geemen, LNM 1594, §§5.7–5.10, in signed coordinates. -/
def PairedGraphLifts.firstMatrix : PairedGraphLifts sig V ≃ Mat[sig, V] where
  toFun G i j := (G.1.1 i j).snd
  invFun A :=
    ⟨(fun i j ↦ TrivSqZeroExt.inr (A i j), fun i j ↦ -TrivSqZeroExt.inr (A j i)),
      fun _ _ ↦ rfl,
      fun _ _ ↦ by rw [TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_inr, neg_zero],
      fun _ _ ↦ add_neg_cancel _⟩
  left_inv G := by
    have hentry (i j : Fin sig) :
        TrivSqZeroExt.inr (G.1.1 i j).snd = G.1.1 i j :=
      TrivSqZeroExt.ext (G.2.1 i j).symm rfl
    apply Subtype.ext
    apply Prod.ext
    · exact Matrix.ext hentry
    · apply Matrix.ext
      intro i j
      change -TrivSqZeroExt.inr (G.1.1 j i).snd = G.1.2 i j
      rw [hentry]
      exact (eq_neg_of_add_eq_zero_right (G.2.2.2 j i)).symm
  right_inv _ := rfl

/-- The first matrix of paired graphs commutes with changing coefficients: the
augmentation-ideal component of `TrivSqZeroExt.map φ` is `φ` applied entrywise.
Source: Mathlib `TrivSqZeroExt.snd_map`, applied to the first graph entrywise. -/
theorem PairedGraphLifts.firstMatrix_map (φ : V →ₗ[ℂ] W) (G : PairedGraphLifts sig V) :
    firstMatrix (G.map φ) = (firstMatrix G).map φ :=
  Matrix.ext fun i j ↦ TrivSqZeroExt.snd_map φ (G.1.1 i j)

end GraphLifts

#print axioms PairedGraphLifts
#print axioms PairedGraphLifts.map
#print axioms PairedGraphLifts.firstMatrix
#print axioms PairedGraphLifts.firstMatrix_map

open HodgeLean.Foundations.Library.Families.AbelianDeformJointLift (wedgeTwist)

/-- The simultaneous homogeneous equations for the matching generator actions
and the prescribed line, in the common twist coordinates.
Source: G34 v1.5 §2.1 (Moduli; checked against source) (the matching generator actions and the
mixed wedge equation). -/
abbrev WeilTwistCommonKernel {W L : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup L] [Module ℂ L] (U : W →ₗ[ℂ] W) (D : L →ₗ[ℂ] L)
    (κ : L ≃ₗ[ℂ] W) (I : Type) [AddCommGroup I] [Module ℂ I] :=
  {ξ : (W ⊗[ℂ] L) ⊗[ℂ] I //
    TensorProduct.map (TensorProduct.map U LinearMap.id) LinearMap.id ξ =
      TensorProduct.map (TensorProduct.map LinearMap.id D) LinearMap.id ξ ∧
    wedgeTwist κ.toLinearMap ξ = 0}

/-- A family of paired graph coordinates compatible with tensoring a map of
square-zero coefficients.
Source: G34 v1.5 §2.1 (checked against source) (the mixed wedge equation). -/
abbrev WeilTwistGraphComparison {W L : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup L] [Module ℂ L] (sig : ℕ) (U : W →ₗ[ℂ] W) (D : L →ₗ[ℂ] L)
    (κ : L ≃ₗ[ℂ] W) : Prop :=
  ∃ γ : ∀ (I : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I],
      WeilTwistCommonKernel U D κ I ≃ PairedGraphLifts sig I,
    ∀ (I J : Type) [AddCommGroup I] [Module ℂ I] [Module.Finite ℂ I]
      [Module ℂᵐᵒᵖ I] [IsCentralScalar ℂ I] [AddCommGroup J] [Module ℂ J]
      [Module.Finite ℂ J] [Module ℂᵐᵒᵖ J] [IsCentralScalar ℂ J] (φ : I →ₗ[ℂ] J)
      (x : WeilTwistCommonKernel U D κ I) (y : WeilTwistCommonKernel U D κ J),
      y.val = TensorProduct.map LinearMap.id φ x.val →
        γ J y = PairedGraphLifts.map φ (γ I x)

#print axioms WeilTwistCommonKernel
#print axioms WeilTwistGraphComparison

end HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel
