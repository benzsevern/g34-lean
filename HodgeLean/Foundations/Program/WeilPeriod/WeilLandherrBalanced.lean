module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilLandherrBinary
public import HodgeLean.Foundations.Program.WeilPeriod.WeilLandherrSplitDeterminant

@[expose] public section

/-! Hermitian classification in arbitrary balanced rank over ℚ(√−3). -/
noncomputable section
open HodgeLean.Foundations.HermitianForm
namespace HodgeLean.Foundations.HermitianClass

set_option maxHeartbeats 400000 in
/-- Regular balanced Hermitian spaces are classified by rank, signature and determinant norm class.
Source: Landherr, Abh. Math. Sem. Hamburg 11 (1936), 245–248;
Scharlau, Quadratic and Hermitian Forms, Chapter 10, Theorem 6.9, balanced case over ℚ(√−3). -/
theorem weil_landherr_balanced (n : ℕ) (W W' : Type*) [AddCommGroup W] [AddCommGroup W']
    [Module (QuadraticAlgebra ℚ (-3) 0) W] [Module ℚ W]
    [IsScalarTower ℚ (QuadraticAlgebra ℚ (-3) 0) W]
    [FiniteDimensional ℚ W] [FiniteDimensional (QuadraticAlgebra ℚ (-3) 0) W]
    [Module (QuadraticAlgebra ℚ (-3) 0) W'] [Module ℚ W']
    [IsScalarTower ℚ (QuadraticAlgebra ℚ (-3) 0) W']
    [FiniteDimensional ℚ W'] [FiniteDimensional (QuadraticAlgebra ℚ (-3) 0) W']
    (h : W →ₗ⋆[QuadraticAlgebra ℚ (-3) 0] W →ₗ[QuadraticAlgebra ℚ (-3) 0]
      QuadraticAlgebra ℚ (-3) 0) (hh : h.IsSymm) (hn : h.Nondegenerate)
    (h' : W' →ₗ⋆[QuadraticAlgebra ℚ (-3) 0] W' →ₗ[QuadraticAlgebra ℚ (-3) 0]
      QuadraticAlgebra ℚ (-3) 0) (hh' : h'.IsSymm) (hn' : h'.Nondegenerate)
    (hr : Module.finrank (QuadraticAlgebra ℚ (-3) 0) W = 2 * (n + 1))
    (hr' : Module.finrank (QuadraticAlgebra ℚ (-3) 0) W' = 2 * (n + 1))
    (hs : hermSignature h = (n + 1, n + 1)) (hs' : hermSignature h' = (n + 1, n + 1))
    (hd : detClass h hh hn = detClass h' hh' hn') :
    ∃ e : W ≃ₗ[QuadraticAlgebra ℚ (-3) 0] W', ∀ x y, h' (e x) (e y) = h x y := by
  induction n generalizing W W' with
  | zero => exact weil_landherr_binary W W' h hh hn h' hh' hn' hr hr' hs hs' hd
  | succ n ih =>
    let K := QuadraticAlgebra ℚ (-3) 0
    obtain ⟨U, V, e, hnV, hrV, hsV, he⟩ := hermClass_split_indefinite_pair W h hh hn
      (by omega) (hs ▸ by simp) (hs ▸ by simp)
    obtain ⟨U', V', e', hnV', hrV', hsV', he'⟩ := hermClass_split_indefinite_pair W' h' hh' hn'
      (by omega) (hs' ▸ by simp) (hs' ▸ by simp)
    let hV := (h.domRestrict₁₂ U U).domRestrict₁₂ V V
    let hV' := (h'.domRestrict₁₂ U' U').domRestrict₁₂ V' V'
    have hhV : hV.IsSymm := (hh.domRestrict U).domRestrict V
    have hhV' : hV'.IsSymm := (hh'.domRestrict U').domRestrict V'
    letI : FiniteDimensional ℚ U :=
      FiniteDimensional.of_injective (U.subtype.restrictScalars ℚ) U.injective_subtype
    letI : FiniteDimensional ℚ V :=
      FiniteDimensional.of_injective (V.subtype.restrictScalars ℚ) V.injective_subtype
    letI : FiniteDimensional ℚ U' :=
      FiniteDimensional.of_injective (U'.subtype.restrictScalars ℚ) U'.injective_subtype
    letI : FiniteDimensional ℚ V' :=
      FiniteDimensional.of_injective (V'.subtype.restrictScalars ℚ) V'.injective_subtype
    have hrv : Module.finrank K V = 2 * (n + 1) := by
      change Module.finrank K W = Module.finrank K V + 2 at hrV
      rw [hr] at hrV
      omega
    have hrv' : Module.finrank K V' = 2 * (n + 1) := by
      change Module.finrank K W' = Module.finrank K V' + 2 at hrV'
      rw [hr'] at hrV'
      omega
    have hsv : hermSignature hV = (n + 1, n + 1) := by
      change hermSignature h = ((hermSignature hV).1 + 1, (hermSignature hV).2 + 1) at hsV
      rw [hs] at hsV
      have hp := congrArg Prod.fst hsV
      have hm := congrArg Prod.snd hsV
      apply Prod.ext <;> dsimp only [Prod.fst, Prod.snd] at * <;> omega
    have hsv' : hermSignature hV' = (n + 1, n + 1) := by
      change hermSignature h' = ((hermSignature hV').1 + 1, (hermSignature hV').2 + 1) at hsV'
      rw [hs'] at hsV'
      have hp := congrArg Prod.fst hsV'
      have hm := congrArg Prod.snd hsV'
      apply Prod.ext <;> dsimp only [Prod.fst, Prod.snd] at * <;> omega
    have hdV : detClass hV hhV hnV = detClass hV' hhV' hnV' := by
      have hd1 := weil_hyperbolic_determinant W V h hh hn hV hhV hnV e he
      have hd2 := weil_hyperbolic_determinant W' V' h' hh' hn' hV' hhV' hnV' e' he'
      apply mul_left_cancel (a := ((-1 : ℚˣ) : ℚˣ ⧸ normSubgroup K))
      rw [← hd1, ← hd2]
      exact hd
    obtain ⟨ev, hev⟩ := ih V V' hV hhV hnV hV' hhV' hnV' hrv hrv' hsv hsv' hdV
    let ep := (LinearEquiv.refl K K).prodCongr ((LinearEquiv.refl K K).prodCongr ev)
    let ef := (e.trans ep).trans e'.symm
    refine ⟨ef, fun x y => ?_⟩
    rw [he x y, he' (ef x) (ef y)]
    simp only [ef, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      ep, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    rw [show h' (ev (e x).2.2) (ev (e y).2.2) = h (e x).2.2 (e y).2.2 from
      hev (e x).2.2 (e y).2.2]

#print axioms weil_landherr_balanced
end HodgeLean.Foundations.HermitianClass
