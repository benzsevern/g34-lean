module

public import HodgeLean.Foundations.Program.TorusAlgebraization

@[expose] public section

/-! # B5: torsion points of the theta model, proof module

PAPER: weil-qsqrt3-v1.5.tex, subsec:moduli (l.150), level structures on the abelian sixfolds.
The paper is silent on the torsion computation; standard source Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §1.1 (citation not checked against the text).

The `n`-torsion of the complex points of `b5_model Λ` is computed through the theta
homeomorphism `b5_theta` and its group law `b5_group`: it is `(n⁻¹Λ) ⧸ Λ ≅ Λ ⧸ nΛ`.
-/

noncomputable section
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program

/-- The lattice map `Λ → (ℂ ⊗ Λ) ⧸ F` is injective for a weight-one `F`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1. -/
theorem b5_torsion_latticeMap_injective (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) :
    Function.Injective (b2_latticeMap Λ F) := fun x y hxy ↦
  b52_lattice_injective Λ F hF (by exact congrArg (b2_coord ((ℂ ⊗[ℤ] Λ) ⧸ F)) hxy)

/-- Scaling by `n` and by `n⁻¹` cancel on `(ℂ ⊗ Λ) ⧸ F`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1. -/
theorem b5_torsion_nsmul_inv_smul (Λ : Type) [AddCommGroup Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ))
    (n : ℕ) (hn : n ≠ 0) (w : (ℂ ⊗[ℤ] Λ) ⧸ F) : n • ((n : ℂ)⁻¹ • w) = w := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
    one_smul]

/-- Scaling by `n⁻¹` and by `n` cancel on `(ℂ ⊗ Λ) ⧸ F`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1. -/
theorem b5_torsion_inv_smul_nsmul (Λ : Type) [AddCommGroup Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ))
    (n : ℕ) (hn : n ≠ 0) (w : (ℂ ⊗[ℤ] Λ) ⧸ F) : (n : ℂ)⁻¹ • (n • w) = w := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),
    one_smul]

/-- The class of `n⁻¹ l` in the torus vanishes exactly when `l ∈ nΛ`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1. -/
theorem b5_torsion_halfLattice_eq_zero_iff (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (n : ℕ) (hn : n ≠ 0) (l : Λ) :
    (QuotientAddGroup.mk ((n : ℂ)⁻¹ • b2_latticeMap Λ F l) : b2_torus Λ F) = 0 ↔
      l ∈ (nsmulAddMonoidHom n : Λ →+ Λ).range := by
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, b5_torsion_latticeMap_injective Λ F hF ?_⟩
    rw [nsmulAddMonoidHom_apply, map_nsmul, hm, b5_torsion_nsmul_inv_smul Λ F n hn]
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [nsmulAddMonoidHom_apply, map_nsmul, b5_torsion_inv_smul_nsmul Λ F n hn]

/-- The theta map turns `n`-fold addition on the torus into the `n`-th power of points.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and Theorem 4.5.1. -/
theorem b5_torsion_theta_nsmul (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) (n : ℕ) (t : b2_torus Λ F) :
    letI := b5_groupObj Λ F hF Q hQ
    b5_theta Λ F hF Q hQ (n • t) = b5_theta Λ F hF Q hQ t ^ n := by
  letI := b5_groupObj Λ F hF Q hQ
  obtain ⟨h0, hmul, -⟩ := b5_group_aux Λ F hF Q hQ
  induction n with
  | zero => rw [zero_nsmul, pow_zero]; exact h0
  | succ k ih => rw [succ_nsmul, hmul, ih, pow_succ]

/-- The theta map sends exactly the zero class to the identity point.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Theorem 4.5.1. -/
theorem b5_torsion_theta_eq_one_iff (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) (t : b2_torus Λ F) :
    letI := b5_groupObj Λ F hF Q hQ
    b5_theta Λ F hF Q hQ t = 1 ↔ t = 0 := by
  letI := b5_groupObj Λ F hF Q hQ
  obtain ⟨h0, -, -⟩ := b5_group_aux Λ F hF Q hQ
  constructor
  · intro h
    exact (b5_theta_homeomorph_aux Λ F hF Q hQ).bijective.1 (h.trans h0.symm)
  · rintro rfl
    exact h0

theorem b5_torsion_equiv_aux (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) (n : ℕ) (hn : n ≠ 0) :
    letI := b5_groupObj Λ F hF Q hQ
    haveI : IsCommMonObj (b5_model Λ F hF Q) := b5_commutative_aux Λ F hF Q hQ
    ∃ e : Multiplicative (Λ ⧸ (nsmulAddMonoidHom n : Λ →+ Λ).range) ≃*
        (powMonoidHom n : ComplexPoint (b5_model Λ F hF Q) →*
          ComplexPoint (b5_model Λ F hF Q)).ker,
      ∀ l : Λ, (e (Multiplicative.ofAdd (QuotientAddGroup.mk l)) :
          ComplexPoint (b5_model Λ F hF Q)) =
        b5_theta Λ F hF Q hQ (QuotientAddGroup.mk ((n : ℂ)⁻¹ • b2_latticeMap Λ F l)) := by
  letI := b5_groupObj Λ F hF Q hQ
  haveI : IsCommMonObj (b5_model Λ F hF Q) := b5_commutative_aux Λ F hF Q hQ
  obtain ⟨h0, hmul, -⟩ := b5_group_aux Λ F hF Q hQ
  let θm : Multiplicative (b2_torus Λ F) →* ComplexPoint (b5_model Λ F hF Q) :=
    { toFun := fun t ↦ b5_theta Λ F hF Q hQ (Multiplicative.toAdd t)
      map_one' := h0
      map_mul' := fun a b ↦ hmul (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  let φ : Λ →+ b2_torus Λ F :=
    AddMonoidHom.mk' (fun l ↦ (QuotientAddGroup.mk ((n : ℂ)⁻¹ • b2_latticeMap Λ F l) :
      b2_torus Λ F)) (fun a b ↦ by rw [map_add, smul_add, QuotientAddGroup.mk_add])
  have hS : (nsmulAddMonoidHom n : Λ →+ Λ).range ≤ φ.ker := fun l hl ↦
    AddMonoidHom.mem_ker.mpr ((b5_torsion_halfLattice_eq_zero_iff Λ F hF n hn l).mpr hl)
  let Φ : Λ ⧸ (nsmulAddMonoidHom n : Λ →+ Λ).range →+ b2_torus Λ F :=
    QuotientAddGroup.lift _ φ hS
  have hΦ : ∀ l : Λ, Φ (QuotientAddGroup.mk l) =
      (QuotientAddGroup.mk ((n : ℂ)⁻¹ • b2_latticeMap Λ F l) : b2_torus Λ F) := fun _ ↦ rfl
  have hΦn : ∀ x, n • Φ x = 0 := by
    intro x
    obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hΦ, ← QuotientAddGroup.mk_nsmul, b5_torsion_nsmul_inv_smul Λ F n hn,
      QuotientAddGroup.eq_zero_iff]
    exact ⟨l, rfl⟩
  let f : Multiplicative (Λ ⧸ (nsmulAddMonoidHom n : Λ →+ Λ).range) →*
      (powMonoidHom n : ComplexPoint (b5_model Λ F hF Q) →*
        ComplexPoint (b5_model Λ F hF Q)).ker :=
    (θm.comp (AddMonoidHom.toMultiplicative Φ)).codRestrict _ (fun x ↦ by
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      change b5_theta Λ F hF Q hQ (Φ (Multiplicative.toAdd x)) ^ n = 1
      rw [← b5_torsion_theta_nsmul Λ F hF Q hQ n, hΦn]
      exact h0)
  have hinjf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : b5_theta Λ F hF Q hQ (Φ (Multiplicative.toAdd x)) = 1 :=
      congrArg Subtype.val hx
    rw [b5_torsion_theta_eq_one_iff Λ F hF Q hQ] at h1
    obtain ⟨l, hl⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
    rw [← hl, hΦ, b5_torsion_halfLattice_eq_zero_iff Λ F hF n hn] at h1
    apply toAdd_eq_zero.mp
    rw [← hl]
    exact (QuotientAddGroup.eq_zero_iff l).mpr h1
  have hsurjf : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨t, rfl⟩ := (b5_theta_homeomorph_aux Λ F hF Q hQ).bijective.2 p
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hp' : b5_theta Λ F hF Q hQ (n • (QuotientAddGroup.mk v : b2_torus Λ F)) = 1 := by
      rw [b5_torsion_theta_nsmul Λ F hF Q hQ n]
      exact MonoidHom.mem_ker.mp hp
    rw [b5_torsion_theta_eq_one_iff Λ F hF Q hQ, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff] at hp'
    obtain ⟨l, hl⟩ := hp'
    refine ⟨Multiplicative.ofAdd (QuotientAddGroup.mk l), Subtype.ext ?_⟩
    change b5_theta Λ F hF Q hQ (QuotientAddGroup.mk ((n : ℂ)⁻¹ • b2_latticeMap Λ F l)) = _
    rw [hl, b5_torsion_inv_smul_nsmul Λ F n hn]
  exact ⟨MulEquiv.ofBijective f ⟨hinjf, hsurjf⟩, fun _ ↦ rfl⟩

end HodgeLean.Foundations.Program
