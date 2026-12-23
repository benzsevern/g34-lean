module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitOpsProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_ThetaPt_act_add_and_act_baseScalar_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_ThetaPt_mul_act
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_ThetaPt_ofScalar_act
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_ThetaPt_one_act
import Mathlib.GroupTheory.OrderOfElement

/-! # Schrödinger relations for normalized theta lifts

The operator construction takes the reduction and unique power-normalized lifts
as inputs. The library works over commutative base rings, at arbitrary
polarization degree and level in the FLT types. The normalized-lift statement
uses a Noetherian upstairs base, a square-zero surjection and invertible
polarization degree. G34 v1.5, §2.1 is the fixed-lattice, fixed-level application.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules Polarisation

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitOps

open WeilModuliSmallLiftThetaOrbitReduction

private theorem act_sum_basis {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {B : Type} [CommRing B] (X : PolarisedAbelianScheme g (N + 1) n B)
    (F : SchrodingerFrame X.f X.L X.pol (𝟙 _) δ)
    (θ : ThetaPt X.f X.L X.pol (𝟙 _)) (c : ((i : Fin g) → ZMod (δ i)) → B) :
    θ.act (∑ h, baseScalar X.f (𝟙 _) (c h) • F.σ h) =
      ∑ h, baseScalar X.f (𝟙 _) (c h) • θ.act (F.σ h) := by
  let V := Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol, ⊤)
  have h := ThetaPt.act_add_and_act_baseScalar_smul X.f X.L X.pol (𝟙 _) θ
  have hzero : θ.act (0 : V) = 0 := by
    simpa only [← baseScalarHom_apply, map_zero, zero_smul] using h.2 0 (0 : V)
  let act : V →+ V := { toFun := θ.act, map_zero' := hzero, map_add' := h.1 }
  change act (∑ k, baseScalar X.f (𝟙 _) (c k) • F.σ k) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ h.2 (c k) (F.σ k)

/-- The section action of a theta point is faithful for a very ample polarisation.
Source: Mumford, Invent. Math. 1 (1966), §1, pp. 297–298 for the action and
projective conventions. Faithfulness here uses the closed immersion by sections. -/
public theorem thetaPt_eq_of_act_eq_of_veryAmple {g d n : ℕ} {B : Type} [CommRing B]
    (X : PolarisedAbelianScheme g d n B) (a b : ThetaPt X.f X.L X.pol (𝟙 _))
    (h : ∀ v, a.act v = b.act v) : a = b :=
  thetaPt_eq_of_act_eq_of_veryAmple_aux X a b h

/-- A theta point is determined by its action on the Schrödinger basis.
Source: Mumford, Invent. Math. 1 (1966), §1, Theorem 2 for irreducibility and
pp. 297–298 for the shift and character conventions. -/
public theorem thetaPt_eq_of_schrodingerFrame_act_eq {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {B : Type} [CommRing B] (X : PolarisedAbelianScheme g (N + 1) n B)
    (F : SchrodingerFrame X.f X.L X.pol (𝟙 _) δ)
    (a b : ThetaPt X.f X.L X.pol (𝟙 _)) (h : ∀ k, a.act (F.σ k) = b.act (F.σ k)) : a = b := by
  apply thetaPt_eq_of_act_eq_of_veryAmple X a b
  intro v
  obtain ⟨c, rfl⟩ := F.basis.surjective v
  rw [act_sum_basis X F a c, act_sum_basis X F b c]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (baseScalar X.f (𝟙 _) (c k) • ·) (h k)

/-- The induced theta reduction uniquely lifts every point killed by the invertible degree.
Source: Mumford, Invent. Math. 1 (1966), §1, pp. 297–298 for the theta conventions,
and Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (March 2021 revision),
Remark 1.3.2.17 and Cor. 1.3.1.12 for the polarization isogeny and its finite flat kernel.
For the finite étaleness of the invertible torsion, see FLT at 6e837e75,
`CerednikDrinfeld.QM.isFinite_etale_schemeKerStr_and_etale_isOpenImmersion_of_forall_nsmulPt_eq_one_of_isUnit`. -/
public theorem existsUnique_thetaPt_lift_of_pow_eq_one {g d n : ℕ} {B B₀ : Type}
    [CommRing B] [IsNoetherianRing B] [CommRing B₀] (ψ : B →+* B₀)
    (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥) (hd : IsUnit (d : B))
    (X : PolarisedAbelianScheme g d n B) (Y : PolarisedAbelianScheme g d n B₀)
    (hpb : PolarisedAbelianScheme.IsPullback ψ X Y) :
    ∃ r : ThetaOrbitReduction ψ X Y,
      ∀ θ₀ : ThetaPt Y.f Y.L Y.pol (𝟙 _), θ₀ ^ d = 1 →
        ∃! θ : ThetaPt X.f X.L X.pol (𝟙 _), r.theta θ = θ₀ ∧ θ ^ d = 1 :=
  existsUnique_thetaPt_lift_of_pow_eq_one_aux ψ hψ hsq hd X Y hpb

private def scalarHom {g d n : ℕ} {B : Type} [CommRing B]
    (X : PolarisedAbelianScheme g d n B) : Bˣ →* ThetaPt X.f X.L X.pol (𝟙 _) where
  toFun := ThetaPt.ofScalar
  map_one' := by
    apply thetaPt_eq_of_act_eq_of_veryAmple X
    intro v
    simp only [ThetaPt.ofScalar_act, Units.val_one, ← baseScalarHom_apply, map_one, one_smul,
      ThetaPt.one_act]
  map_mul' c c' := by
    apply thetaPt_eq_of_act_eq_of_veryAmple X
    intro v
    simp only [ThetaPt.ofScalar_act, ThetaPt.mul_act, Units.val_mul,
      ← baseScalarHom_apply, map_mul, mul_smul]

private theorem scalar_commute {g d n : ℕ} {B : Type} [CommRing B]
    (X : PolarisedAbelianScheme g d n B) (c : Bˣ) (θ : ThetaPt X.f X.L X.pol (𝟙 _)) :
    Commute (scalarHom X c) θ := by
  change ThetaPt.ofScalar c * θ = θ * ThetaPt.ofScalar c
  apply thetaPt_eq_of_act_eq_of_veryAmple X
  intro v
  simp only [ThetaPt.mul_act, ThetaPt.ofScalar_act,
    (ThetaPt.act_add_and_act_baseScalar_smul X.f X.L X.pol (𝟙 _) θ).2]

private theorem lift_eq {G G₀ : Type} [Group G] [Group G₀] (q : G →* G₀) (d : ℕ)
    (hn : ∀ a₀, a₀ ^ d = 1 → ∃! a, q a = a₀ ∧ a ^ d = 1)
    {a b : G} (ha : a ^ d = 1) (hb : b ^ d = 1) (hab : q a = q b) : a = b :=
  (hn (q b) (by rw [← map_pow, hb, map_one])).unique ⟨hab, ha⟩ ⟨rfl, hb⟩

private theorem conjugate_pow_eq_one {G : Type} [Group G] (d : ℕ)
    (a b : G) (hb : b ^ d = 1) : (a * b * a⁻¹) ^ d = 1 := by
  change (MulAut.conj a b) ^ d = 1
  rw [← map_pow, hb, map_one]

private theorem lift_commute {G G₀ : Type} [Group G] [Group G₀] (q : G →* G₀) (d : ℕ)
    (hn : ∀ a₀, a₀ ^ d = 1 → ∃! a, q a = a₀ ∧ a ^ d = 1)
    {a b : G} (hb : b ^ d = 1) (hab : Commute (q a) (q b)) : Commute a b := by
  have h : a * b * a⁻¹ = b := lift_eq q d hn (conjugate_pow_eq_one d a b hb) hb (by
    rw [map_mul, map_mul, map_inv, hab.eq, mul_assoc, mul_inv_cancel, mul_one])
  exact (mul_inv_eq_iff_eq_mul.mp h)

set_option maxHeartbeats 400000 in
/-- Unique normalized theta lifts preserve the reduced shift and diagonal relations.
Source: Mumford, Invent. Math. 1 (1966), §1, pp. 297–298 for the shift and
character conventions. -/
public theorem thetaOrbitOperators_of_normalized_lifts {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {B B₀ : Type} [CommRing B] [CommRing B₀] (ψ : B →+* B₀)
    (X : PolarisedAbelianScheme g (N + 1) n B) (Y : PolarisedAbelianScheme g (N + 1) n B₀)
    (F : SchrodingerFrame Y.f Y.L Y.pol (𝟙 _) δ)
    (r : ThetaOrbitReduction ψ X Y)
    (hn : ∀ θ₀ : ThetaPt Y.f Y.L Y.pol (𝟙 _), θ₀ ^ (N + 1) = 1 →
      ∃! θ : ThetaPt X.f X.L X.pol (𝟙 _), r.theta θ = θ₀ ∧ θ ^ (N + 1) = 1) :
    ∃ (shift : Multiplicative ((i : Fin g) → ZMod (δ i)) →* ThetaPt X.f X.L X.pol (𝟙 _))
      (diagonal : AddChar ((i : Fin g) → ZMod (δ i)) B → ThetaPt X.f X.L X.pol (𝟙 _)),
      (∀ h, r.theta (shift (Multiplicative.ofAdd h)) = F.lift h) ∧
      (∀ χ, r.theta (diagonal χ) = F.dualLift (ψ.toMonoidHom.compAddChar χ)) ∧
      (∀ χ χ', Commute (diagonal χ) (diagonal χ')) ∧
      (∀ χ, diagonal χ ^ (N + 1) = 1) ∧
      ∀ χ h (v : Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 _))).obj X.pol, ⊤)),
        (diagonal χ).act ((shift (Multiplicative.ofAdd h)).act v) =
          baseScalar X.f (𝟙 _) (χ h) • (shift (Multiplicative.ofAdd h)).act ((diagonal χ).act v) := by
  classical
  let K := (i : Fin g) → ZMod (δ i)
  let Θ := ThetaPt X.f X.L X.pol (𝟙 _)
  let Θ₀ := ThetaPt Y.f Y.L Y.pol (𝟙 _)
  have hcard : Fintype.card (Multiplicative K) = N + 1 := by
    rw [Fintype.card_multiplicative, ← Fintype.card_congr e, Fintype.card_fin]
  have hpow (h : Multiplicative K) : h ^ (N + 1) = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  let shifts₀ : Multiplicative K →* Θ₀ :=
    { toFun := fun h ↦ F.lift h.toAdd
      map_one' := by
        apply thetaPt_eq_of_schrodingerFrame_act_eq Y F
        intro k
        change (F.lift 0).act (F.σ k) = (1 : Θ₀).act (F.σ k)
        simp only [F.lift_act, zero_add, ThetaPt.one_act]
      map_mul' := fun a b ↦ by
        apply thetaPt_eq_of_schrodingerFrame_act_eq Y F
        intro k
        change (F.lift (a.toAdd + b.toAdd)).act (F.σ k) = (F.lift a.toAdd * F.lift b.toAdd).act (F.σ k)
        simp only [ThetaPt.mul_act, F.lift_act, add_assoc] }
  have hshift₀ (h : Multiplicative K) : shifts₀ h ^ (N + 1) = 1 := by
    rw [← map_pow, hpow, map_one]
  have hchar (χ : AddChar K B₀) (k : K) : χ k ^ (N + 1) = 1 := by
    rw [← χ.map_nsmul_eq_pow]
    exact (congrArg (fun h : Multiplicative K ↦ χ h.toAdd) (hpow (Multiplicative.ofAdd k))).trans
      χ.map_zero_eq_one
  have hdiag₀ (χ : AddChar K B₀) : F.dualLift χ ^ (N + 1) = 1 := by
    have hact (m : ℕ) (k : K) :
        ((F.dualLift χ) ^ m).act (F.σ k) =
          baseScalar Y.f (𝟙 _) (χ k ^ m) • F.σ k := by
      induction m with
      | zero => simp only [pow_zero, ThetaPt.one_act, ← baseScalarHom_apply, map_one, one_smul]
      | succ m ih =>
        have hsmul := (ThetaPt.act_add_and_act_baseScalar_smul Y.f Y.L Y.pol (𝟙 _) (F.dualLift χ)).2
        rw [pow_succ', ThetaPt.mul_act, ih, hsmul (χ k ^ m) (F.σ k), F.dualLift_act, smul_smul,
          pow_succ' (χ k) m]
        change (baseScalarHom Y.f (𝟙 _) (χ k ^ m) * baseScalarHom Y.f (𝟙 _) (χ k)) • F.σ k =
          baseScalarHom Y.f (𝟙 _) (χ k * χ k ^ m) • F.σ k
        rw [← map_mul, mul_comm (χ k ^ m) (χ k)]
    apply thetaPt_eq_of_schrodingerFrame_act_eq Y F
    intro k
    rw [hact, hchar, ThetaPt.one_act, ← baseScalarHom_apply, map_one, one_smul]
  let lift (a₀ : Θ₀) (ha₀ : a₀ ^ (N + 1) = 1) : Θ := (hn a₀ ha₀).exists.choose
  have lift_spec (a₀ : Θ₀) (ha₀ : a₀ ^ (N + 1) = 1) :
      r.theta (lift a₀ ha₀) = a₀ ∧ lift a₀ ha₀ ^ (N + 1) = 1 :=
    (hn a₀ ha₀).exists.choose_spec
  let s (h : Multiplicative K) := lift (shifts₀ h) (hshift₀ h)
  have hs (h : Multiplicative K) : r.theta (s h) = shifts₀ h ∧ s h ^ (N + 1) = 1 :=
    lift_spec (shifts₀ h) (hshift₀ h)
  have hsComm (a b : Multiplicative K) : Commute (s a) (s b) := by
    apply lift_commute r.theta (N + 1) hn (hs b).2
    rw [(hs a).1, (hs b).1]
    exact (Commute.all a b).map shifts₀
  let shift : Multiplicative K →* Θ :=
    { toFun := s
      map_one' := by
        apply lift_eq r.theta (N + 1) hn (hs 1).2 (one_pow _)
        rw [(hs 1).1, map_one, map_one]
      map_mul' := fun a b ↦ by
        refine lift_eq r.theta (N + 1) hn (hs (a * b)).2 ?_ ?_
        · rw [(hsComm a b).mul_pow, (hs a).2, (hs b).2, mul_one]
        · rw [(hs (a * b)).1, map_mul r.theta, (hs a).1, (hs b).1, map_mul] }
  let reduceChar (χ : AddChar K B) : AddChar K B₀ := ψ.toMonoidHom.compAddChar χ
  let diagonal (χ : AddChar K B) := lift (F.dualLift (reduceChar χ)) (hdiag₀ (reduceChar χ))
  have hdiag (χ : AddChar K B) :
      r.theta (diagonal χ) = F.dualLift (reduceChar χ) ∧ diagonal χ ^ (N + 1) = 1 :=
    lift_spec (F.dualLift (reduceChar χ)) (hdiag₀ (reduceChar χ))
  refine ⟨shift, diagonal, fun h ↦ (hs (Multiplicative.ofAdd h)).1, fun χ ↦ (hdiag χ).1,
    ?_, fun χ ↦ (hdiag χ).2, ?_⟩
  · intro χ χ'
    apply lift_commute r.theta (N + 1) hn (hdiag χ').2
    rw [(hdiag χ).1, (hdiag χ').1]
    apply thetaPt_eq_of_schrodingerFrame_act_eq Y F
    intro k
    simp only [ThetaPt.mul_act, F.dualLift_act,
      (ThetaPt.act_add_and_act_baseScalar_smul Y.f Y.L Y.pol (𝟙 _) (F.dualLift (reduceChar χ))).2,
      (ThetaPt.act_add_and_act_baseScalar_smul Y.f Y.L Y.pol (𝟙 _) (F.dualLift (reduceChar χ'))).2,
      smul_smul]
    rw [mul_comm]
  · intro χ h v
    let j := Multiplicative.ofAdd h
    let c : Bˣ := χ.toMonoidHom.toHomUnits j
    have hc : c ^ (N + 1) = 1 := by rw [← map_pow, hpow, map_one]
    have hc₀ : ((Units.map (ψ : B →* B₀) c : B₀ˣ) : B₀) = reduceChar χ h := rfl
    have hred : F.dualLift (reduceChar χ) * F.lift h =
        scalarHom Y (Units.map (ψ : B →* B₀) c) * F.lift h * F.dualLift (reduceChar χ) := by
      apply thetaPt_eq_of_schrodingerFrame_act_eq Y F
      intro k
      change (F.dualLift (reduceChar χ) * F.lift h).act (F.σ k) =
        (ThetaPt.ofScalar (Units.map (ψ : B →* B₀) c) * F.lift h *
          F.dualLift (reduceChar χ)).act (F.σ k)
      simp only [ThetaPt.mul_act, ThetaPt.ofScalar_act, F.lift_act, F.dualLift_act,
        (ThetaPt.act_add_and_act_baseScalar_smul Y.f Y.L Y.pol (𝟙 _) (F.lift h)).2, hc₀]
      rw [(reduceChar χ).map_add_eq_mul, smul_smul]
      change baseScalarHom Y.f (𝟙 _) (reduceChar χ h * reduceChar χ k) • F.σ (h + k) =
        (baseScalarHom Y.f (𝟙 _) (reduceChar χ h) * baseScalarHom Y.f (𝟙 _) (reduceChar χ k)) • F.σ (h + k)
      rw [map_mul]
    have hp : (scalarHom X c * s j) ^ (N + 1) = 1 := by
      rw [(scalar_commute X c (s j)).mul_pow, ← map_pow, hc, map_one, (hs j).2, mul_one]
    have hconj : diagonal χ * s j * (diagonal χ)⁻¹ = scalarHom X c * s j := by
      have hscalar : r.theta (scalarHom X c) = scalarHom Y (Units.map (ψ : B →* B₀) c) :=
        r.scalar c
      have hshift : shifts₀ j = F.lift h := rfl
      refine lift_eq r.theta (N + 1) hn
        (conjugate_pow_eq_one (N + 1) (diagonal χ) (s j) (hs j).2) hp ?_
      calc
        r.theta (diagonal χ * s j * (diagonal χ)⁻¹) =
            F.dualLift (reduceChar χ) * F.lift h * (F.dualLift (reduceChar χ))⁻¹ := by
          simp only [map_mul, map_inv, (hdiag χ).1, (hs j).1, hshift]
        _ = scalarHom Y (Units.map (ψ : B →* B₀) c) * F.lift h := by
          simp only [hred, mul_assoc, mul_inv_cancel, mul_one]
        _ = r.theta (scalarHom X c * s j) := by
          simp only [map_mul, (hs j).1, hscalar, hshift]
    have hcomm : diagonal χ * s j = scalarHom X c * s j * diagonal χ :=
      mul_inv_eq_iff_eq_mul.mp hconj
    change (diagonal χ).act ((s j).act v) = _
    rw [← ThetaPt.mul_act, hcomm, ThetaPt.mul_act, ThetaPt.mul_act]
    exact ThetaPt.ofScalar_act c _

#print axioms thetaPt_eq_of_act_eq_of_veryAmple
#print axioms thetaPt_eq_of_schrodingerFrame_act_eq
#print axioms existsUnique_thetaPt_lift_of_pow_eq_one
#print axioms thetaOrbitOperators_of_normalized_lifts

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitOps
