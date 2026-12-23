module
-- shake: keep-all

public import HodgeLean.Foundations.SegreProjectiveDefs

/-! # The ordered projective product comparison over a base scheme -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations

open CategoryTheory Limits AlgebraicGeometry ProjectiveSpace

/-- Compare the product of the relative spaces with the base change of the integral product.
The forward map collects the base and the two ordered integral projections; the inverse pairs
the base with each integral projection.
Source: Hartshorne, *Algebraic Geometry*, Thm. II.3.3 (fibre products);
`SegreProjectiveProofs.lean`, the pullback lifts in `spec_g3c_pullback_projectiveSpace_iso_aux`. -/
def g3c_projectiveProductBaseChangeIso (T : Scheme.{0}) (n m : ℕ) :
    pullback (toBase (Fin (n + 1)) T) (toBase (Fin (m + 1)) T) ≅
      pullback (terminal.from T) (terminal.from (g3c_prod n m)) := by
  let a := terminal.from T
  let b := terminal.from (g3c_P n)
  let c := terminal.from (g3c_P m)
  let p := pullback.fst a b
  let q := pullback.fst a c
  let L := pullback p q
  let d := terminal.from (pullback b c)
  let R := pullback a d
  let toProd : L ⟶ pullback b c := pullback.lift (f := b) (g := c)
    (pullback.fst p q ≫ pullback.snd a b)
    (pullback.snd p q ≫ pullback.snd a c)
    (terminal.hom_ext _ _)
  let hom : L ⟶ R := pullback.lift (f := a) (g := d)
    (pullback.fst p q ≫ p) toProd (terminal.hom_ext _ _)
  let toPn : R ⟶ pullback a b := pullback.lift (f := a) (g := b)
    (pullback.fst a d) (pullback.snd a d ≫ pullback.fst b c) (terminal.hom_ext _ _)
  let toPm : R ⟶ pullback a c := pullback.lift (f := a) (g := c)
    (pullback.fst a d) (pullback.snd a d ≫ pullback.snd b c) (terminal.hom_ext _ _)
  let inv : R ⟶ L := pullback.lift (f := p) (g := q) toPn toPm (by
    simp only [toPn, toPm, p, q, pullback.lift_fst])
  have hom_inv : hom ≫ inv = 𝟙 L := by
    apply pullback.hom_ext (f := p) (g := q)
    · apply pullback.hom_ext (f := a) (g := b) <;>
        simp only [hom, inv, toPn, toProd, p, Category.assoc, Category.id_comp,
          pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · apply pullback.hom_ext (f := a) (g := c)
      · simpa only [hom, inv, toPm, p, q, Category.assoc, Category.id_comp,
          pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
          (pullback.condition (f := p) (g := q))
      · simp only [hom, inv, toPm, toProd, Category.assoc, Category.id_comp,
          pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  have inv_hom : inv ≫ hom = 𝟙 R := by
    apply pullback.hom_ext (f := a) (g := d)
    · simp only [hom, inv, toPn, p, Category.assoc, Category.id_comp,
        pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · apply pullback.hom_ext (f := b) (g := c) <;>
        simp only [hom, inv, toPn, toPm, toProd, Category.assoc, Category.id_comp,
          pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  exact (⟨hom, inv, hom_inv, inv_hom⟩ : L ≅ R)

example (T : Scheme.{0}) (n m : ℕ) :
    pullback (toBase (Fin (n + 1)) T) (toBase (Fin (m + 1)) T) ≅
      pullback (terminal.from T) (terminal.from (g3c_prod n m)) :=
  g3c_projectiveProductBaseChangeIso T n m

end HodgeLean.Foundations
