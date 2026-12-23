module

public import HodgeLean.Foundations.Program.TorusTorsionProofs

@[expose] public section

/-! # B5: torsion points of the theta model

PAPER: weil-qsqrt3-v1.5.tex, subsec:moduli (l.150), level structures on the abelian sixfolds.
The paper is silent on the torsion computation; standard source Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §1.1 (citation not checked against the text).

Scope. For a polarized B2 torus `(Λ, F, Q)` and `n ≠ 0`, the `n`-torsion subgroup of the
complex points of `b5_model Λ F hF Q`, with the group law of `b5_groupObj`, is isomorphic to
`Λ ⧸ nΛ`, the class of `l` going to the theta point of `n⁻¹ l`, so the torsion is
`(n⁻¹Λ) ⧸ Λ`. Naturality in `Λ` and the level-`ℓ` frame (`b5_levelFrame`) are not stated here.
-/

noncomputable section
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program

/-- The `n`-torsion of the complex points of the theta model is `Λ ⧸ nΛ`, through `n⁻¹ l ↦ θ`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 (torsion points of
`V ⧸ Λ` are `n⁻¹Λ ⧸ Λ`), citation not checked against the text. -/
theorem b5_torsion_equiv (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) (n : ℕ) (hn : n ≠ 0) :
    letI := b5_groupObj Λ F hF Q hQ
    haveI : IsCommMonObj (b5_model Λ F hF Q) := b5_commutative_aux Λ F hF Q hQ
    ∃ e : Multiplicative (Λ ⧸ (nsmulAddMonoidHom n : Λ →+ Λ).range) ≃*
        (powMonoidHom n : ComplexPoint (b5_model Λ F hF Q) →*
          ComplexPoint (b5_model Λ F hF Q)).ker,
      ∀ l : Λ, (e (Multiplicative.ofAdd (QuotientAddGroup.mk l)) :
          ComplexPoint (b5_model Λ F hF Q)) =
        b5_theta Λ F hF Q hQ (QuotientAddGroup.mk ((n : ℂ)⁻¹ • b2_latticeMap Λ F l)) :=
  b5_torsion_equiv_aux Λ F hF Q hQ n hn

example (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) :
    letI := b5_groupObj Λ F hF Q hQ
    haveI : IsCommMonObj (b5_model Λ F hF Q) := b5_commutative_aux Λ F hF Q hQ
    ∃ e : Multiplicative (Λ ⧸ (nsmulAddMonoidHom 3 : Λ →+ Λ).range) ≃*
        (powMonoidHom 3 : ComplexPoint (b5_model Λ F hF Q) →*
          ComplexPoint (b5_model Λ F hF Q)).ker,
      ∀ l : Λ, (e (Multiplicative.ofAdd (QuotientAddGroup.mk l)) :
          ComplexPoint (b5_model Λ F hF Q)) =
        b5_theta Λ F hF Q hQ (QuotientAddGroup.mk (((3 : ℕ) : ℂ)⁻¹ • b2_latticeMap Λ F l)) :=
  b5_torsion_equiv Λ F hF Q hQ 3 (by norm_num)

end HodgeLean.Foundations.Program
