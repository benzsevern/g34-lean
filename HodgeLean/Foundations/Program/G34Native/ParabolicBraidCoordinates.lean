module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Abel

@[expose] public section

/-! # The adjacent-braid change of parabolic parameters -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [DecidableEq I]

/-- The parameter change for (A,B) ↦ (ABA⁻¹,A). Its first new parameter is
u - Au + Av and its second is u; all other coordinates are retained.
Source: Dettweiler–Wewers, Variation of local systems and parabolic cohomology,
Israel J. Math. 156 (2006), §2, braid action on parabolic cocycles. -/
def parabolicBraidCoordinates (A : V ≃ₗ[K] V) (a b : I) (hab : a ≠ b) :
    (I → V) ≃ₗ[K] (I → V) where
  toFun x i := if i = a then x a - A (x a) + A (x b) else if i = b then x a else x i
  invFun y i := if i = a then y b else if i = b then y b + A.symm (y a - y b) else y i
  left_inv x := by
    funext i
    by_cases hi : i = a
    · subst i
      simp only [ite_true, if_neg (Ne.symm hab), if_neg hab]
    · by_cases hj : i = b
      · subst i
        simp only [if_neg (Ne.symm hab), if_neg hab, ite_true, map_add, map_sub,
          LinearEquiv.symm_apply_apply]
        abel
      · simp only [if_neg hi, if_neg hj]
  right_inv y := by
    funext i
    by_cases hi : i = a
    · subst i
      simp only [ite_true, if_neg (Ne.symm hab), if_neg hab, map_add,
        LinearEquiv.apply_symm_apply]
      abel
    · by_cases hj : i = b
      · subst i
        simp only [if_neg (Ne.symm hab), if_neg hab, ite_true]
      · simp only [if_neg hi, if_neg hj]
  map_add' x y := by
    funext i
    by_cases hi : i = a
    · simp only [if_pos hi, Pi.add_apply, map_add]
      abel
    · by_cases hj : i = b
      · simp only [if_neg hi, if_pos hj, Pi.add_apply]
      · simp only [if_neg hi, if_neg hj, Pi.add_apply]
  map_smul' c x := by
    funext i
    by_cases hi : i = a
    · simp only [if_pos hi, Pi.smul_apply, map_smul, smul_add, smul_sub, RingHom.id_apply]
    · by_cases hj : i = b
      · simp only [if_neg hi, if_pos hj, Pi.smul_apply, RingHom.id_apply]
      · simp only [if_neg hi, if_neg hj, Pi.smul_apply, RingHom.id_apply]

/-- Constant parameters, representing coboundaries, are unchanged by the braid map.
Source: Dettweiler–Wewers (2006), §2; Brown, Cohomology of Groups, Ch. IV, §2. -/
theorem parabolicBraidCoordinates_constant (A : V ≃ₗ[K] V) (a b : I) (hab : a ≠ b) (v : V) :
    parabolicBraidCoordinates A a b hab (fun _ => v) = fun _ => v := by
  funext i
  change (if i = a then v - A v + A v else if i = b then v else v) = v
  rw [sub_add_cancel, ite_self, ite_self]

/-- The cocycle contribution of the adjacent pair retains its original product-loop value.
The arbitrary incoming prefix can therefore be multiplied onto this identity.
Source: Dettweiler–Wewers (2006), §2; the cocycle equation c(gh)=c(g)+g c(h). -/
theorem parabolicBraid_pair_relation (A B : V ≃ₗ[K] V) (u v : V) :
    let u' := u - A u + A v
    let C := A.symm.trans (B.trans A)
    (u' - C u') + C (u - A u) = (u - A u) + A (v - B v) := by
  dsimp only
  simp only [LinearEquiv.trans_apply, map_add, map_sub, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]
  abel

/-- Locally fixed parameters still represent the zero cocycle after the adjacent braid.
Source: Dettweiler–Wewers (2006), §2; Brown, Ch. IV, §2. -/
theorem parabolicBraid_pair_fixed (A B : V ≃ₗ[K] V) (u v : V)
    (hu : A u = u) (hv : B v = v) :
    let u' := u - A u + A v
    let C := A.symm.trans (B.trans A)
    C u' = u' ∧ A u = u := by
  dsimp only
  rw [hu, sub_self, zero_add]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hv, hu, and_self]

#print axioms parabolicBraidCoordinates
#print axioms parabolicBraidCoordinates_constant
#print axioms parabolicBraid_pair_relation
#print axioms parabolicBraid_pair_fixed
end HodgeLean.Foundations.Program.G34Native
