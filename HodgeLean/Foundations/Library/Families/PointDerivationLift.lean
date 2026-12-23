module
-- shake: keep-all

public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.RingHom.Smooth

/-! # Point derivations lift along smooth morphisms (H-mod U1, step (S_ℂ.d), part (d2))

A *point derivation* at a complex point `y` of a complex scheme `Y`, on the sections over an open
`V ∋ y`, is an additive map `δ : Γ(Y, V) → ℂ` that kills the constants (the image of
`Γ(Spec ℂ, ⊤)` under the structure map) and satisfies the Leibniz rule
`δ (a * b) = a(y) δ b + b(y) δ a`; these are the algebraic tangent vectors at `y`.
`exists_lift_of_smooth` says that for a smooth morphism `f : X ⟶ Y`, affine opens `V ⊆ Y` and
`W ⊆ f⁻¹ V` and a complex point `x ∈ W`, every point derivation at `f x` on `Γ(Y, V)` is the
pullback of a point derivation at `x` on `Γ(X, W)`: the algebraic tangent map at `x` is surjective.
The proof is the infinitesimal lifting property of the formally smooth ring map
`Γ(Y, V) → Γ(X, W)` (Mathlib `Smooth.smooth_appLE`, `Algebra.FormallySmooth.lift`) applied to the
dual numbers `ℂ[ε]` and the square-zero ideal `(ε)`: a point derivation at `f x` is a ring map
`Γ(Y, V) → ℂ[ε]` lifting evaluation at `f x`.
Also: evaluation at a complex point is additive and multiplicative (`evaluate_add`,
`evaluate_mul`), sends constants to themselves (`evaluate_const`) and commutes with pullback
(`evaluate_appLE`, `appLE_const`). -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.PointDerivationLift

/-- **Evaluation is additive.**
Source: HodgeConjecture `Point.evaluate` (at `2ead713`); Mathlib `map_add`. -/
theorem evaluate_add {X : Over (Spec (CommRingCat.of ℂ))} {V : X.left.Opens} {p : ComplexPoint X}
    (hp : p ∈ Point.overOpen V) (a b : Γ(X.left, V)) :
    Point.evaluate V (a + b) p = Point.evaluate V a p + Point.evaluate V b p := by
  simp only [Point.evaluate, dite_eq_left (show p.underlying ∈ V from hp), map_add]

/-- **Evaluation is multiplicative.**
Source: HodgeConjecture `Point.evaluate` (at `2ead713`); Mathlib `map_mul`. -/
theorem evaluate_mul {X : Over (Spec (CommRingCat.of ℂ))} {V : X.left.Opens} {p : ComplexPoint X}
    (hp : p ∈ Point.overOpen V) (a b : Γ(X.left, V)) :
    Point.evaluate V (a * b) p = Point.evaluate V a p * Point.evaluate V b p := by
  simp only [Point.evaluate, dite_eq_left (show p.underlying ∈ V from hp), map_mul]

/-- **Evaluation of `1`.**
Source: HodgeConjecture `Point.evaluate` (at `2ead713`); Mathlib `map_one`. -/
theorem evaluate_one {X : Over (Spec (CommRingCat.of ℂ))} {V : X.left.Opens} {p : ComplexPoint X}
    (hp : p ∈ Point.overOpen V) : Point.evaluate V 1 p = 1 := by
  simp only [Point.evaluate, dite_eq_left (show p.underlying ∈ V from hp), map_one]

/-- **Evaluation of `0`.**
Source: HodgeConjecture `Point.evaluate` (at `2ead713`); Mathlib `map_zero`. -/
theorem evaluate_zero {X : Over (Spec (CommRingCat.of ℂ))} {V : X.left.Opens} {p : ComplexPoint X}
    (hp : p ∈ Point.overOpen V) : Point.evaluate V 0 p = 0 := by
  simp only [Point.evaluate, dite_eq_left (show p.underlying ∈ V from hp), map_zero]

/-- **Evaluation of a pulled-back section.** For `f : X ⟶ Y`, opens `W ≤ f⁻¹ V` and `x ∈ W`, the
section `f^* b` restricted to `W` takes at `x` the value of `b` at `f x`.
Source: HodgeConjecture `Point.evaluate_map`, `Point.evaluate_res` (at `2ead713`). -/
theorem evaluate_appLE {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y) {V : Y.left.Opens}
    {W : X.left.Opens} (hWV : W ≤ f.left ⁻¹ᵁ V) (b : Γ(Y.left, V)) (x : ComplexPoint X)
    (hx : x ∈ Point.overOpen W) :
    Point.evaluate W (f.left.appLE V W hWV b) x = Point.evaluate V b (Point.map f x) := by
  rw [Point.evaluate_map f V b x, Point.evaluate_res hWV _ x hx]
  rfl

/-- **Constants pull back to constants.** The constant `c` on `W ⊆ X` is the pullback along `f` of
the constant `c` on `V ⊆ Y`.
Source: Mathlib `Scheme.Hom.appLE_comp_appLE`, `Over.w`. -/
theorem appLE_const {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y) {V : Y.left.Opens}
    {W : X.left.Opens} (hWV : W ≤ f.left ⁻¹ᵁ V) (c : ℂ) :
    X.hom.appLE ⊤ W (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
      f.left.appLE V W hWV
        (Y.hom.appLE ⊤ V (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := by
  have h := Scheme.Hom.appLE_comp_appLE f.left Y.hom ⊤ V W (by simp) hWV
  have h2 : ∀ (g : X.left ⟶ Spec (CommRingCat.of ℂ)) (_ : g = X.hom) (e : W ≤ g ⁻¹ᵁ ⊤),
      g.appLE ⊤ W e = X.hom.appLE ⊤ W (by simp) := by
    rintro _ rfl _
    rfl
  exact (ConcreteCategory.congr_hom (h.trans (h2 _ (Over.w f) _))
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)).symm

/-- **Evaluation of a constant.** At a complex point of `V`, the constant section `c` takes the
value `c`.
Source: HodgeConjecture `Point.evaluate_map`, `ComplexPoint.evaluate_top_eq_appTop` (at
`2ead713`). -/
theorem evaluate_const {X : Over (Spec (CommRingCat.of ℂ))} {V : X.left.Opens} {p : ComplexPoint X}
    (hp : p ∈ Point.overOpen V) (c : ℂ) :
    Point.evaluate V (X.hom.appLE ⊤ V (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) p =
      c := by
  let P : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) := Over.homMk X.hom (Category.comp_id _)
  have hPV : V ≤ P.left ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) := by simp
  refine (evaluate_appLE P hPV ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) p hp).trans ?_
  rw [ComplexPoint.evaluate_top_eq_appTop]
  have hl : (Point.map P p).left = 𝟙 (Spec (CommRingCat.of ℂ)) := Over.w p
  rw [hl, Scheme.Hom.id_appTop]
  exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv_hom_id_apply c

/-- **Point derivations lift along smooth morphisms.** Let `f : X ⟶ Y` be a smooth morphism of
complex schemes, `V ⊆ Y` and `W ⊆ f⁻¹ V` affine opens and `x` a complex point of `W`. Every point
derivation `δ` at `f x` on `Γ(Y, V)` (additive, zero on constants, Leibniz rule at `f x`) is
`δ' ∘ f^*` for a point derivation `δ'` at `x` on `Γ(X, W)`. Source: Grothendieck, EGA IV₄ (1967),
Proposition 17.1.1 and Remark 17.1.2 (infinitesimal lifting property of formally smooth algebras;
citation not checked against the text); Mathlib `Algebra.FormallySmooth.lift`,
`AlgebraicGeometry.Smooth.smooth_appLE`. -/
theorem exists_lift_of_smooth {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    [Smooth f.left] (x : ComplexPoint X) {V : Y.left.Opens} (hV : IsAffineOpen V)
    {W : X.left.Opens} (hW : IsAffineOpen W) (hWV : W ≤ f.left ⁻¹ᵁ V)
    (hx : x ∈ Point.overOpen W) (δ : Γ(Y.left, V) →+ ℂ)
    (hconst : ∀ c : ℂ,
      δ (Y.hom.appLE ⊤ V (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = 0)
    (hmul : ∀ a b, δ (a * b) =
      Point.evaluate V a (Point.map f x) * δ b + Point.evaluate V b (Point.map f x) * δ a) :
    ∃ δ' : Γ(X.left, W) →+ ℂ,
      (∀ c : ℂ,
        δ' (X.hom.appLE ⊤ W (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = 0) ∧
      (∀ a b, δ' (a * b) = Point.evaluate W a x * δ' b + Point.evaluate W b x * δ' a) ∧
      ∀ b, δ' (f.left.appLE V W hWV b) = δ b := by
  have hy : Point.map f x ∈ Point.overOpen V := (Point.mem_overOpen_map_iff f x V).mpr (hWV hx)
  have hδ1 : δ 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, evaluate_one hy, one_mul] at h
    calc δ 1 = (δ 1 + δ 1) - δ 1 := by ring
      _ = δ 1 - δ 1 := by rw [← h]
      _ = 0 := sub_self _
  let ρ : Γ(Y.left, V) →+* TrivSqZeroExt ℂ ℂ :=
    { toFun := fun b ↦
        TrivSqZeroExt.inl (Point.evaluate V b (Point.map f x)) + TrivSqZeroExt.inr (δ b)
      map_one' := by
        ext
        · simp [evaluate_one hy]
        · simp [hδ1]
      map_mul' := fun a b ↦ by
        ext
        · simp [evaluate_mul hy]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, zero_add, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hmul]
          ring
      map_zero' := by
        ext
        · simp [evaluate_zero hy]
        · simp
      map_add' := fun a b ↦ by
        ext
        · simp [evaluate_add hy]
        · simp }
  let : Algebra Γ(Y.left, V) Γ(X.left, W) := (f.left.appLE V W hWV).hom.toAlgebra
  let : Algebra Γ(Y.left, V) (TrivSqZeroExt ℂ ℂ) := ρ.toAlgebra
  have hφ : ∀ b, algebraMap Γ(Y.left, V) Γ(X.left, W) b = f.left.appLE V W hWV b := fun _ ↦ rfl
  have hρ : ∀ b, algebraMap Γ(Y.left, V) (TrivSqZeroExt ℂ ℂ) b = ρ b := fun _ ↦ rfl
  have hsm : (f.left.appLE V W hWV).hom.Smooth :=
    AlgebraicGeometry.Smooth.smooth_appLE f.left hV hW hWV
  have : Algebra.FormallySmooth Γ(Y.left, V) Γ(X.left, W) := hsm.formallySmooth
  have hI : IsNilpotent (TrivSqZeroExt.kerIdeal ℂ ℂ) := ⟨2, TrivSqZeroExt.kerIdeal_sq ℂ ℂ⟩
  let evX : Γ(X.left, W) →+* ℂ :=
    { toFun := fun a ↦ Point.evaluate W a x
      map_one' := evaluate_one hx
      map_mul' := evaluate_mul hx
      map_zero' := evaluate_zero hx
      map_add' := evaluate_add hx }
  let g₀ : Γ(X.left, W) →+* TrivSqZeroExt ℂ ℂ ⧸ TrivSqZeroExt.kerIdeal ℂ ℂ :=
    (Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal ℂ ℂ)).comp ((TrivSqZeroExt.inlHom ℂ ℂ).comp evX)
  have hcomm : ∀ b, g₀ (algebraMap Γ(Y.left, V) Γ(X.left, W) b) =
      algebraMap Γ(Y.left, V) (TrivSqZeroExt ℂ ℂ ⧸ TrivSqZeroExt.kerIdeal ℂ ℂ) b := by
    intro b
    rw [← Ideal.Quotient.mk_algebraMap, hρ, hφ]
    show Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal ℂ ℂ)
        (TrivSqZeroExt.inl (Point.evaluate W (f.left.appLE V W hWV b) x)) =
      Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal ℂ ℂ) (ρ b)
    rw [Ideal.Quotient.eq, evaluate_appLE f hWV b x hx, TrivSqZeroExt.kerIdeal, RingHom.mem_ker,
      TrivSqZeroExt.fstHom_apply]
    simp [ρ]
  let g : Γ(X.left, W) →ₐ[Γ(Y.left, V)] TrivSqZeroExt ℂ ℂ ⧸ TrivSqZeroExt.kerIdeal ℂ ℂ :=
    AlgHom.mk g₀ hcomm
  let L := Algebra.FormallySmooth.lift (TrivSqZeroExt.kerIdeal ℂ ℂ) hI g
  have hfst : ∀ a, (L a).fst = Point.evaluate W a x := by
    intro a
    have h' : Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal ℂ ℂ) (L a) =
        Ideal.Quotient.mk (TrivSqZeroExt.kerIdeal ℂ ℂ)
          (TrivSqZeroExt.inl (Point.evaluate W a x)) :=
      Algebra.FormallySmooth.mk_lift (TrivSqZeroExt.kerIdeal ℂ ℂ) hI g a
    rw [Ideal.Quotient.eq, TrivSqZeroExt.kerIdeal, RingHom.mem_ker, TrivSqZeroExt.fstHom_apply,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, sub_eq_zero] at h'
    exact h'
  let δ' : Γ(X.left, W) →+ ℂ :=
    { toFun := fun a ↦ (L a).snd
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  have hlift : ∀ b, δ' (f.left.appLE V W hWV b) = δ b := by
    intro b
    have h := L.commutes b
    rw [hφ, hρ] at h
    show (L (f.left.appLE V W hWV b)).snd = δ b
    rw [h]
    simp [ρ]
  refine ⟨δ', fun c ↦ ?_, fun a b ↦ ?_, hlift⟩
  · rw [appLE_const f hWV c]
    exact (hlift _).trans (hconst c)
  · show (L (a * b)).snd = Point.evaluate W a x * (L b).snd + Point.evaluate W b x * (L a).snd
    simp only [map_mul, TrivSqZeroExt.snd_mul, hfst, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring

end HodgeLean.Foundations.Library.Families.PointDerivationLift

#print axioms HodgeLean.Foundations.Library.Families.PointDerivationLift.evaluate_add
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationLift.evaluate_mul
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationLift.evaluate_one
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationLift.evaluate_zero
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationLift.evaluate_appLE
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationLift.appLE_const
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationLift.evaluate_const
#print axioms HodgeLean.Foundations.Library.Families.PointDerivationLift.exists_lift_of_smooth
