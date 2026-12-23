module

public import HodgeLean.Foundations.Program.VariationHodgeDefs

@[expose] public section

/-!
# Abstract polarized variations of Hodge structure: fibrewise linear algebra

Helper lemmas for the fibre statements of `VariationHodge`: conjugation of subspaces of
`ℂ ⊗[ℚ] V`, the splitting `F^p = H^{p,n-p} ⊕ F^{p+1}` of a Hodge filtration, and the
conjugation behaviour of the complexification of a rational form.
-/

noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Membership in the conjugate of a subspace. -/
theorem d1hs_mem_map_sigmaQ {P : Submodule ℂ (ℂ ⊗[ℚ] V)} {x : ℂ ⊗[ℚ] V} :
    x ∈ P.map (sigmaQ V) ↔ sigmaQ V x ∈ P := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [sigmaQ_involutive]
  · intro h
    exact ⟨sigmaQ V x, h, sigmaQ_involutive V x⟩

/-- Conjugation of subspaces is monotone. -/
theorem d1hs_map_sigmaQ_mono {P P' : Submodule ℂ (ℂ ⊗[ℚ] V)} (h : P ≤ P') :
    P.map (sigmaQ V) ≤ P'.map (sigmaQ V) :=
  Submodule.map_mono h

/-- A rational form commutes with conjugation after scalar extension to `ℂ`. -/
theorem d1hs_baseChange_sigmaQ (Q : LinearMap.BilinForm ℚ V) (x y : ℂ ⊗[ℚ] V) :
    Q.baseChange ℂ (sigmaQ V x) (sigmaQ V y) = starRingEnd ℂ (Q.baseChange ℂ x y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b w =>
      change Q.baseChange ℂ (starRingEnd ℂ a ⊗ₜ[ℚ] u) (starRingEnd ℂ b ⊗ₜ[ℚ] w) = _
      simp only [LinearMap.BilinForm.baseChange_tmul, Rat.smul_def, map_mul, map_ratCast]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

/-- The `(-1)^n`-symmetry of a rational form survives scalar extension to `ℂ`. -/
theorem d1hs_baseChange_symm {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    (hQ : ∀ x y, Q x y = ((-1 : ℚ) ^ n) * Q y x) (x y : ℂ ⊗[ℚ] V) :
    Q.baseChange ℂ x y = ((-1 : ℂ) ^ n) * Q.baseChange ℂ y x := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b w =>
      simp only [LinearMap.BilinForm.baseChange_tmul, Rat.smul_def, hQ u w, Rat.cast_mul,
        Rat.cast_zpow, Rat.cast_neg, Rat.cast_one]
      ring
    | add y z hy hz => rw [map_add, map_add, LinearMap.add_apply, hy, hz, mul_add]
  | add x z hx hz => rw [map_add, map_add, LinearMap.add_apply, hx, hz, mul_add]

section Filtration

variable {n : ℤ} {G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)}

/-- The Hodge piece on the weight line. -/
theorem d1hs_hodgePiece_of_eq {p q : ℤ} (h : p + q = n) :
    d1_hodgePiece n G (p, q) = G p ⊓ (G q).map (sigmaQ V) := by
  simp [d1_hodgePiece, h]

/-- The piece `F^p ∩ \bar F^{n-p}` meets `F^{p+1}` only in `0`. -/
theorem d1hs_disjoint_succ (hG : d1_IsHodgeFiltration n G) (p : ℤ) :
    Disjoint (G p ⊓ (G (n - p)).map (sigmaQ V)) (G (p + 1)) := by
  have h := (hG.isCompl (p + 1)).disjoint
  rw [show n - (p + 1) + 1 = n - p by ring] at h
  exact (h.symm.mono_left inf_le_right)

/-- `F^p = F^{p+1} ⊔ (F^p ∩ \bar F^{n-p})` for a Hodge filtration. -/
theorem d1hs_split (hG : d1_IsHodgeFiltration n G) (p : ℤ) :
    G (p + 1) ⊔ (G p ⊓ (G (n - p)).map (sigmaQ V)) = G p := by
  have h := (hG.isCompl (p + 1)).sup_eq_top
  rw [show n - (p + 1) + 1 = n - p by ring] at h
  rw [inf_comm, ← sup_inf_assoc_of_le _ (hG.antitone (by omega : p ≤ p + 1)), h, top_inf_eq]

/-- `F^p ∩ \bar F^{n-p}` meets `F^{p+1} + \bar F^{n-p+1}` only in `0`. -/
theorem d1hs_disjoint_sup (hG : d1_IsHodgeFiltration n G) (p : ℤ) :
    Disjoint (G p ⊓ (G (n - p)).map (sigmaQ V))
      (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)) := by
  have hle : (G p ⊓ (G (n - p)).map (sigmaQ V)) ⊓
      (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)) ≤ G (p + 1) := by
    calc (G p ⊓ (G (n - p)).map (sigmaQ V)) ⊓
          (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V))
        ≤ (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)) ⊓ G p :=
          le_inf inf_le_right (inf_le_left.trans inf_le_left)
      _ = G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V) ⊓ G p :=
          sup_inf_assoc_of_le _ (hG.antitone (by omega : p ≤ p + 1))
      _ = G (p + 1) := by
          rw [inf_comm, (hG.isCompl p).disjoint.eq_bot, sup_bot_eq]
  rw [disjoint_iff_inf_le]
  exact (le_inf inf_le_left hle).trans (disjoint_iff_inf_le.mp (d1hs_disjoint_succ hG p))

/-- Every step of a Hodge filtration lies in the sum of the Hodge pieces. -/
theorem d1hs_le_iSup (hG : d1_IsHodgeFiltration n G) (k : ℤ) :
    G k ≤ ⨆ pq, d1_hodgePiece n G pq := by
  obtain ⟨c, hc⟩ := hG.separated
  have key : ∀ m : ℕ, G (c - m) ≤ ⨆ pq, d1_hodgePiece n G pq := by
    intro m
    induction m with
    | zero => simp [hc]
    | succ m ih =>
      have hs := d1hs_split hG (c - (m + 1 : ℕ))
      rw [show c - ((m + 1 : ℕ) : ℤ) + 1 = c - m by push_cast; ring] at hs
      rw [← hs]
      refine sup_le ih ?_
      refine le_trans (le_of_eq ?_) (le_iSup _ (c - (m + 1 : ℕ), n - (c - (m + 1 : ℕ))))
      rw [d1hs_hodgePiece_of_eq (by ring)]
  by_cases hk : c ≤ k
  · exact (hG.antitone hk).trans (by rw [hc]; exact bot_le)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = c - m := ⟨(c - k).toNat, by omega⟩
    rw [hm]
    exact key m

end Filtration

end HodgeLean.Foundations.Program
