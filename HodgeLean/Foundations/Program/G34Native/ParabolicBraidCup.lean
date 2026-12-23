module

public import HodgeLean.Foundations.Program.G34Native.ParabolicBraidPrefixCup

@[expose] public section

/-! # The global cup sum under an adjacent braid -/
noncomputable section
open Matrix HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type*} [Group G] [Field K] [StarRing K]
  [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- The standard coefficient form, conjugate linear in its first variable.
Source: G32 Lemma 6.2 with coefficient matrix one. -/
def braidFibreForm : (ι → K) →ₗ⋆[K] (ι → K) →ₗ[K] K :=
  LinearMap.mk₂'ₛₗ (starRingEnd K) (RingHom.id K) (fun x y => star x ⬝ᵥ y)
    (fun x y z => by simp only [star_add, add_dotProduct])
    (fun c x y => by simp only [star_smul, smul_dotProduct, starRingEnd_apply, smul_eq_mul])
    (fun x y z => dotProduct_add _ _ _)
    (fun c x y => by simp only [dotProduct_smul, RingHom.id_apply, smul_eq_mul])

lemma braidFibreForm_apply (x y : ι → K) : braidFibreForm x y = star x ⬝ᵥ y := rfl

lemma braid_F_other (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (hne : a ≠ b)
    (x : Fin r → ι → K) (i : Fin r) (hib : i ≠ b) :
    pc_F (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) i =
      pc_F (pc_tuple σ g) x i := by
  rw [pc_F_eq_Fn, pc_F_eq_Fn, braidParameters_prefix σ g a b hab hne x i i.isLt.le,
    if_neg (by intro h; exact hib (Fin.ext h))]

lemma braid_F_right (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (hne : a ≠ b) (x : Fin r → ι → K) :
    pc_F (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) b =
      pc_F (pc_tuple σ g) x a + pc_Q (pc_tuple σ g) a *ᵥ
        pc_c (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) a := by
  rw [pc_F_eq_Fn, braidParameters_prefix σ g a b hab hne x b b.isLt.le,
    if_pos rfl, pc_F_eq_Fn]

lemma braid_old_F_right (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (x : Fin r → ι → K) :
    pc_F (pc_tuple σ g) x b = pc_F (pc_tuple σ g) x a +
      pc_Q (pc_tuple σ g) a *ᵥ pc_c (pc_tuple σ g) x a := by
  rw [pc_F_eq_Fn, hab, pc_Fn_succ, pc_F_eq_Fn]

/-- The inverse-free cup formula is retained on every parameter tuple.
Source: Dettweiler–Wewers (2006), §2; `parabolicBraid_prefix_cup`. -/
theorem braidParameters_cup (σ : G →* Matrix ι ι K)
    (hu : ∀ z, (σ z)ᴴ * 1 * σ z = 1) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (hne : a ≠ b) (x y : Fin r → ι → K) :
    pc_SInvFree (pc_tuple σ (b4_braid a b g)) 1
      (braidParameters σ g a b hne x) (braidParameters σ g a b hne y) =
      pc_SInvFree (pc_tuple σ g) 1 x y := by
  let T := pc_tuple σ g
  let U := pc_tuple σ (b4_braid a b g)
  let E := braidParameters σ g a b hne
  let H : (ι → K) →ₗ⋆[K] (ι → K) →ₗ[K] K := braidFibreForm
  let f := fun i => H (pc_F T x i + pc_Q T i *ᵥ x i) (pc_Q T i *ᵥ pc_c T y i)
  let e := fun i => H (pc_F U (E x) i + pc_Q U i *ᵥ E x i)
    (pc_Q U i *ᵥ pc_c U (E y) i)
  have hunit : ∀ z p q, H (σ z *ᵥ p) (σ z *ᵥ q) = H p q := by
    intro z p q
    simpa only [H, braidFibreForm_apply, Matrix.one_mulVec] using pc_form_invariant 1 (σ z) (hu z) p q
  have hprefix : ∀ i p q, H (pc_Q T i *ᵥ p) (pc_Q T i *ᵥ q) = H p q := by
    intro i p q
    simpa only [H, braidFibreForm_apply, Matrix.one_mulVec] using
      pc_form_invariant 1 (pc_Q T i) (pc_Q_invariant T 1 (fun i => hu (g i)) i) p q
  have hpair : e a + e b = f a + f b := by
    have hl := parabolicBraid_prefix_cup (braidCoefficientAction σ (g a))
      (braidCoefficientAction σ (g b)) (Matrix.toLin' (pc_Q T a)) H
      (hunit (g a)) (hunit (g b)) (hprefix a) (pc_F T x a) (x a) (x b) (y a) (y b)
    dsimp only at hl
    rw [← braidCoefficientAction_conjugate] at hl
    dsimp only [e, f, E, U, T]
    rw [braid_F_other σ g a b hab hne x a hne,
      braid_F_right σ g a b hab hne x, braid_Q_other σ g a b hab a hne,
      braid_Q_right σ g a b hab, braidParameters_left, braidParameters_right,
      braid_c_right, braid_old_F_right σ g a b hab x, braid_old_Q_right σ g a b hab]
    simpa only [pc_c_unfold, pc_tuple_unfold, show b4_braid a b g a = g a * g b * (g a)⁻¹ by simp [b4_braid],
      braidParameters_left, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.toLin'_apply, braidCoefficientAction,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, T] using hl
  have hother : ∀ i, i ≠ a → i ≠ b → e i = f i := by
    intro i hia hib
    dsimp only [e, f, E, U, T]
    rw [braid_F_other σ g a b hab hne x i hib, braid_Q_other σ g a b hab i hib,
      braidParameters_other σ g a b hne x i hia hib, braid_c_other σ g a b hne y i hia hib]
  have hs := adjacent_partial_sum f e a b hab hpair hother r le_rfl
  rw [if_neg (by omega)] at hs
  have hall : Finset.univ.filter (fun j : Fin r => j.val < r) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
  rw [hall] at hs
  simpa only [pc_SInvFree_unfold, Matrix.one_mulVec, H, braidFibreForm_apply, e, f, U, T, E] using hs

#print axioms braidParameters_cup
end HodgeLean.Foundations.Program.G34Native
