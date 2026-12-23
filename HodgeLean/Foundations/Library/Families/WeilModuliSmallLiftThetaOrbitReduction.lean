module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaGroupLaw
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_ThetaPt_exists_monoidHom_pt_comp_eq_act_eq_of_isPullback
import Mathlib.Tactic.Ring

/-! # Reduction of theta operators along a polarised pullback -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules Polarisation

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitReduction

/-- The pullback, line comparison and theta reduction on the identity pullbacks.
Source: Mumford, Invent. Math. 1 (1966), §1 for theta points, and FLT at 6e837e75,
`Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback`. -/
public structure ThetaOrbitReduction {g d n : ℕ} {B B₀ : Type} [CommRing B] [CommRing B₀]
    (ψ : B →+* B₀) (X : PolarisedAbelianScheme g d n B) (Y : PolarisedAbelianScheme g d n B₀) where
  reduce : pullback Y.f (𝟙 _) ⟶ pullback X.f (𝟙 _)
  square : IsPullback reduce (pullback.snd Y.f (𝟙 _)) (pullback.snd X.f (𝟙 _))
    (Spec.map (CommRingCat.ofHom ψ))
  line : (Scheme.Modules.pullback reduce).obj ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol) ≅
    (Scheme.Modules.pullback (pullback.fst Y.f (𝟙 _))).obj Y.pol
  theta : ThetaPt X.f X.L X.pol (𝟙 _) →* ThetaPt Y.f Y.L Y.pol (𝟙 _)
  act (θ : ThetaPt X.f X.L X.pol (𝟙 _))
      (v : Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol, ⊤)) :
    (theta θ).act (line.hom.app ⊤ (pullbackLocalSection reduce v)) =
      line.hom.app ⊤ (pullbackLocalSection reduce (θ.act v))
  scalar (c : Bˣ) : theta (ThetaPt.ofScalar c) = ThetaPt.ofScalar (Units.map (ψ : B →* B₀) c)

/-- Transport a polarised pullback to the identity-base-changed schemes on which theta
points act. The reduction of theta points preserves scalar operators and the section action.
Source: FLT at 6e837e75,
`Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback`. -/
public theorem exists_thetaReduction_of_isPullback {g d n : ℕ} {B B₀ : Type}
    [CommRing B] [CommRing B₀] (ψ : B →+* B₀)
    (X : PolarisedAbelianScheme g d n B) (Y : PolarisedAbelianScheme g d n B₀)
    (hpb : PolarisedAbelianScheme.IsPullback ψ X Y) :
    Nonempty (ThetaOrbitReduction ψ X Y) := by
  obtain ⟨a, ha, hmul, _, ⟨c⟩⟩ := hpb
  let t := 𝟙 (Spec (CommRingCat.of B))
  let t₀ := 𝟙 (Spec (CommRingCat.of B₀))
  let q := Spec.map (CommRingCat.ofHom ψ)
  let p := pullback.fst X.f t
  let p₀ := pullback.fst Y.f t₀
  letI : IsIso p := inferInstanceAs (IsIso (pullback.fst X.f (𝟙 _)))
  letI : IsIso p₀ := inferInstanceAs (IsIso (pullback.fst Y.f (𝟙 _)))
  let b := (p₀ ≫ a) ≫ inv p
  have hb₁ : b ≫ p = p₀ ≫ a := by simp only [b, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hX : p ≫ X.f = pullback.snd X.f t := by
    exact (pullback.condition (f := X.f) (g := t)).trans (Category.comp_id _)
  have hY : p₀ ≫ Y.f = pullback.snd Y.f t₀ := by
    exact (pullback.condition (f := Y.f) (g := t₀)).trans (Category.comp_id _)
  have htop : IsPullback b p₀ p a := IsPullback.of_vert_isIso ⟨hb₁⟩
  have hsq : IsPullback b (pullback.snd Y.f t₀) (pullback.snd X.f t) q := by
    simpa only [hX, hY] using htop.paste_vert ha
  let line := (Scheme.Modules.pullbackComp b p).app X.pol ≪≫
    (Scheme.Modules.pullbackCongr hb₁).app X.pol ≪≫
    (Scheme.Modules.pullbackComp p₀ a).symm.app X.pol ≪≫
    (Scheme.Modules.pullback p₀).mapIso c
  obtain ⟨β, _, hact, hscalar, _⟩ :=
    ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback ψ X.L Y.L a ha hmul
      X.pol Y.pol t t₀ ψ ((Category.comp_id q).trans (Category.id_comp q).symm) b hb₁ hsq.w line
  exact ⟨⟨b, hsq, line, β, hact, hscalar⟩⟩

/-- Raising a scalar in the square-zero reduction kernel to the invertible degree
is bijective. The correction is linear in the scalar's difference from one. -/
public theorem existsUnique_pow_eq_of_thetaScalarKernel {B B₀ : Type} [CommRing B]
    [CommRing B₀] (ψ : B →+* B₀) (hsq : RingHom.ker ψ ^ 2 = ⊥) (d : ℕ)
    (hd : IsUnit (d : B)) (c : Bˣ) (hc : ψ (c : B) = 1) :
    ∃! u : Bˣ, ψ (u : B) = 1 ∧ u ^ d = c := by
  have sq_zero (x : B) (hx : ψ x = 0) : x * x = 0 := by
    have hm : x ∈ RingHom.ker ψ := RingHom.mem_ker.mpr hx
    have hmul : x * x ∈ RingHom.ker ψ * RingHom.ker ψ := Ideal.mul_mem_mul hm hm
    exact Ideal.mem_bot.mp (by simpa only [← pow_two, hsq] using hmul)
  have expand (x : B) (hx : ψ x = 0) (m : ℕ) : (1 + x) ^ m = 1 + (m : B) * x := by
    induction m with
    | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    | succ m ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      calc
        (1 + (m : B) * x) * (1 + x) =
            1 + ((m : B) + 1) * x + (m : B) * (x * x) := by ring
        _ = 1 + ((m : B) + 1) * x := by rw [sq_zero x hx, mul_zero, add_zero]
  obtain ⟨a, ha⟩ := hd
  let x := (↑a⁻¹ : B) * ((c : B) - 1)
  have hx : ψ x = 0 := by simp only [x, map_mul, map_sub, hc, map_one, sub_self, mul_zero]
  have hmul : (1 + x) * (1 - x) = 1 := by
    calc
      (1 + x) * (1 - x) = 1 - x * x := by ring
      _ = 1 := by rw [sq_zero x hx, sub_zero]
  let u : Bˣ := ⟨1 + x, 1 - x, hmul, (mul_comm _ _).trans hmul⟩
  have hu : ψ (u : B) = 1 := by
    change ψ (1 + x) = 1
    rw [map_add, map_one, hx, add_zero]
  have hdₓ : (d : B) * x = (c : B) - 1 := by
    change (d : B) * ((↑a⁻¹ : B) * ((c : B) - 1)) = (c : B) - 1
    rw [← ha, ← mul_assoc, Units.mul_inv, one_mul]
  have hup : u ^ d = c := by
    apply Units.ext
    change (1 + x) ^ d = (c : B)
    rw [expand x hx, hdₓ, add_sub_cancel]
  refine ⟨u, ⟨hu, hup⟩, fun v ⟨hv, hvp⟩ ↦ ?_⟩
  let y := (v : B) - 1
  have hy : ψ y = 0 := by simp only [y, map_sub, hv, map_one, sub_self]
  have hval : (1 + y : B) = v := add_sub_cancel ..
  have hpow : (1 + y) ^ d = (c : B) := by
    rw [hval, ← Units.val_pow_eq_pow_val, hvp]
  have hdy : (d : B) * y = (d : B) * x := by
    rw [expand y hy, ← hup] at hpow
    exact add_left_cancel (hpow.trans (expand x hx d))
  have hyx : y = x := by
    rw [← ha] at hdy
    calc
      y = (↑a⁻¹ : B) * ((a : B) * y) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑a⁻¹ : B) * ((a : B) * x) := congrArg ((↑a⁻¹ : B) * ·) hdy
      _ = x := by rw [← mul_assoc, Units.inv_mul, one_mul]
  exact Units.ext (hval.symm.trans (congrArg (1 + ·) hyx))

#print axioms exists_thetaReduction_of_isPullback
#print axioms existsUnique_pow_eq_of_thetaScalarKernel

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitReduction
