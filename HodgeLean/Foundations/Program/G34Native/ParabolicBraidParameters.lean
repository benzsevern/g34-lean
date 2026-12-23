module

public import HodgeLean.Foundations.Program.G34Native.ParabolicBraidPrefixes
public import HodgeLean.Foundations.Program.G34Native.AdjacentPartialSums

@[expose] public section

/-! # The parameter equivalence and its local null spaces -/
noncomputable section
open Matrix HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type*} [Group G] [Field K] [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- The action of a group element on coefficient vectors, retaining its inverse.
Source: the defining laws of a matrix representation. -/
def braidCoefficientAction (σ : G →* Matrix ι ι K) (g : G) : (ι → K) ≃ₗ[K] (ι → K) where
  toFun := (σ g).mulVec
  invFun := (σ g⁻¹).mulVec
  left_inv x := by rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
  right_inv x := by rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  map_add' := Matrix.mulVec_add _
  map_smul' := Matrix.mulVec_smul _

/-- The full parameter update for a Hurwitz generator.
Source: Dettweiler–Wewers (2006), §2. -/
def braidParameters (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hne : a ≠ b) : (Fin r → ι → K) ≃ₗ[K] (Fin r → ι → K) :=
  parabolicBraidCoordinates (braidCoefficientAction σ (g a)) a b hne

lemma braidParameters_left (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hne : a ≠ b) (x : Fin r → ι → K) :
    braidParameters σ g a b hne x a = x a - σ (g a) *ᵥ x a + σ (g a) *ᵥ x b := by
  change (if a = a then _ else _) = _
  rw [if_pos rfl]
  rfl

lemma braidParameters_right (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hne : a ≠ b) (x : Fin r → ι → K) :
    braidParameters σ g a b hne x b = x a := by
  change (if b = a then _ else if b = b then _ else _) = _
  rw [if_neg (Ne.symm hne), if_pos rfl]

lemma braidParameters_other (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hne : a ≠ b) (x : Fin r → ι → K) (i : Fin r)
    (hia : i ≠ a) (hib : i ≠ b) : braidParameters σ g a b hne x i = x i := by
  change (if i = a then _ else if i = b then _ else _) = _
  rw [if_neg hia, if_neg hib]

lemma braidParameters_constant (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hne : a ≠ b) (v : ι → K) :
    braidParameters σ g a b hne (fun _ => v) = fun _ => v :=
  parabolicBraidCoordinates_constant _ _ _ _ _

lemma braidCoefficientAction_conjugate (σ : G →* Matrix ι ι K) (x y : G) :
    braidCoefficientAction σ (x * y * x⁻¹) =
      (braidCoefficientAction σ x).symm.trans
        ((braidCoefficientAction σ y).trans (braidCoefficientAction σ x)) := by
  apply LinearEquiv.ext
  intro v
  change σ (x * y * x⁻¹) *ᵥ v = σ x *ᵥ (σ y *ᵥ (σ x⁻¹ *ᵥ v))
  rw [map_mul, map_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The product-loop contribution of the moved pair is retained before any prefix is applied.
Source: Dettweiler–Wewers (2006), §2; `parabolicBraid_pair_relation`. -/
theorem braidParameters_pair (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hne : a ≠ b) (x : Fin r → ι → K) :
    pc_c (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) a +
      σ (g a * g b * (g a)⁻¹) *ᵥ
        pc_c (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) b =
      pc_c (pc_tuple σ g) x a + σ (g a) *ᵥ pc_c (pc_tuple σ g) x b := by
  simp only [pc_c_unfold, Matrix.sub_mulVec, Matrix.one_mulVec, pc_tuple_unfold,
    show b4_braid a b g a = g a * g b * (g a)⁻¹ by simp [b4_braid],
    braid_entry_right g a b hne, braidParameters_left, braidParameters_right]
  have h := parabolicBraid_pair_relation (braidCoefficientAction σ (g a))
    (braidCoefficientAction σ (g b)) (x a) (x b)
  dsimp only at h
  rw [← braidCoefficientAction_conjugate] at h
  exact h

lemma braid_Q_other (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (i : Fin r) (hib : i ≠ b) :
    pc_Q (pc_tuple σ (b4_braid a b g)) i = pc_Q (pc_tuple σ g) i := by
  rw [pc_Q_eq_take, pc_Q_eq_take, braid_matrix_prefix σ g a b hab i i.isLt.le,
    if_neg (by intro h; exact hib (Fin.ext h))]

lemma braid_Q_right (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) :
    pc_Q (pc_tuple σ (b4_braid a b g)) b =
      pc_Q (pc_tuple σ g) a * σ (g a * g b * (g a)⁻¹) := by
  rw [pc_Q_eq_take, braid_matrix_prefix σ g a b hab b b.isLt.le, if_pos rfl,
    pc_Q_eq_take]

lemma braid_old_Q_right (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) :
    pc_Q (pc_tuple σ g) b = pc_Q (pc_tuple σ g) a * σ (g a) := by
  rw [pc_Q_eq_take, hab, pc_take_succ_prod]
  rfl

/-- The weighted two-slot contribution includes the actual incoming prefix.
Source: `braidParameters_pair` and the ordered prefix products. -/
theorem braidParameters_weighted_pair (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (hne : a ≠ b) (x : Fin r → ι → K) :
    pc_Q (pc_tuple σ (b4_braid a b g)) a *ᵥ
        pc_c (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) a +
      pc_Q (pc_tuple σ (b4_braid a b g)) b *ᵥ
        pc_c (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) b =
      pc_Q (pc_tuple σ g) a *ᵥ pc_c (pc_tuple σ g) x a +
        pc_Q (pc_tuple σ g) b *ᵥ pc_c (pc_tuple σ g) x b := by
  rw [braid_Q_other σ g a b hab a hne, braid_Q_right σ g a b hab,
    braid_old_Q_right σ g a b hab, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, braidParameters_pair, Matrix.mulVec_add]

/-- All cumulative cocycle values are retained except the one between the moved slots.
Source: Dettweiler–Wewers (2006), §2; the product-loop cocycle identity. -/
theorem braidParameters_prefix (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (hne : a ≠ b)
    (x : Fin r → ι → K) (k : ℕ) (hk : k ≤ r) :
    pc_Fn (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) k =
      if k = b.val then pc_Fn (pc_tuple σ g) x a.val +
        pc_Q (pc_tuple σ g) a *ᵥ
          pc_c (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) a
      else pc_Fn (pc_tuple σ g) x k := by
  simp only [pc_Fn_unfold]
  rw [← braid_Q_other σ g a b hab a hne]
  apply adjacent_partial_sum _ _ a b hab
    (braidParameters_weighted_pair σ g a b hab hne x) _ k hk
  intro i hia hib
  rw [braid_Q_other σ g a b hab i hib]
  simp only [pc_c_unfold, pc_tuple_unfold, braid_entry_other g a b i hia hib,
    braidParameters_other σ g a b hne x i hia hib]

/-- The parameter equivalence retains the global product-loop relation.
Source: Dettweiler–Wewers (2006), §2. -/
theorem braidParameters_relation (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (a b : Fin r) (hab : b.val = a.val + 1) (hne : a ≠ b) (x : Fin r → ι → K) :
    pc_relation (pc_tuple σ (b4_braid a b g)) (braidParameters σ g a b hne x) =
      pc_relation (pc_tuple σ g) x := by
  rw [← pc_Fn_r, braidParameters_prefix σ g a b hab hne x r le_rfl,
    if_neg (by omega), pc_Fn_r]

#print axioms braidCoefficientAction
#print axioms braidParameters
#print axioms braidParameters_pair
end HodgeLean.Foundations.Program.G34Native
