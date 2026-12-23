module

public import HodgeLean.Foundations.RepFoundations
public import HodgeLean.Papers.PapersSupply

@[expose] public section

/-! # Restriction multiplicity as an eigenspace dimension -/

noncomputable section

open CategoryTheory HodgeLean.Papers

namespace HodgeLean.Foundations

/-- An intertwining map out of the line `χ` is determined by its value at `1`, which is a
`χ`-eigenvector. -/
def rfd_linIntertwiningEquiv {G : Type} [Group G] [Fintype G] (σ : FDRep ℂ G)
    (H : Subgroup G) (χ : H →* ℂˣ) :
    Representation.IntertwiningMap
        ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ))
        (σ.ρ.comp H.subtype) ≃ₗ[ℂ] rfd_eigen σ.ρ H χ where
  toFun f := ⟨f 1, fun h => by
    have := LinearMap.congr_fun (f.isIntertwining' h) 1
    change f (((χ h : ℂˣ) : ℂ) * 1) = σ.ρ h (f 1) at this
    rw [← this, mul_one, ← map_smul, smul_eq_mul, mul_one]⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun v := ⟨LinearMap.smulRight LinearMap.id v.1, fun h => by
    ext
    change (((χ h : ℂˣ) : ℂ) * 1) • v.1 = σ.ρ h ((1 : ℂ) • v.1)
    rw [mul_one, one_smul, v.2 h]⟩
  left_inv f := by
    refine Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_)
    change (1 : ℂ) • f 1 = f 1
    rw [one_smul]
  right_inv v := by
    ext
    change (1 : ℂ) • v.1 = v.1
    rw [one_smul]

theorem rfd_finrank_eigen_eq_papersMult_aux {G : Type} [Group G] [Fintype G] (σ : FDRep ℂ G)
    (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℂ (rfd_eigen σ.ρ H χ) = papersMult H σ χ := by
  classical
  have : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← (rfd_linIntertwiningEquiv σ H χ).finrank_eq, papersMult, ← Nat.cast_inj (R := ℂ),
    ← FDRep.scalar_product_char_eq_finrank_equivariant,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  rfl

/-- **Restriction multiplicities are eigenspace dimensions.** For a finite-dimensional
representation `σ` of a finite group `G`, a subgroup `H` and a character `χ` of `H`,
`⟨σ|_H, χ⟩ = dim Hom_H(χ, σ|_H)` (`papersMult`) equals `dim σ^{H, χ}`: an `H`-map from the line
`χ` is determined by its value at `1`, which lies in `rfd_eigen σ.ρ H χ`, and every vector there
is such a value.
Source: Serre, *Linear representations of finite groups*, §2.6 and §7.1 (Frobenius reciprocity
for a linear character); G32 v0.16, Subsection 4.2 (`V_χ = ⊕_τ Hom_{H′}(χ, τ|_{H′}) ⊗ M_τ`);
`papersMult`, `rfd_eigen`. -/
theorem rfd_finrank_eigen_eq_papersMult {G : Type} [Group G] [Fintype G] (σ : FDRep ℂ G)
    (H : Subgroup G) (χ : H →* ℂˣ) :
    Module.finrank ℂ (rfd_eigen σ.ρ H χ) = papersMult H σ χ :=
  rfd_finrank_eigen_eq_papersMult_aux σ H χ

#print axioms rfd_finrank_eigen_eq_papersMult

end HodgeLean.Foundations
