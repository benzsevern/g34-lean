module
-- shake: keep-all

public import HodgeLean.Foundations.SegreProjectiveBaseChangeProofs

/-! # Projection laws for the Segre base-change comparison

An implication from the pullback definitions of projective space and the ordered integral product.
The laws specify the comparison used before the relative Segre map.
-/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations

open CategoryTheory Limits AlgebraicGeometry ProjectiveSpace

/-- The base and both ordered integral projections of the specified comparison.
Source: Hartshorne, *Algebraic Geometry*, Thm. II.3.3 (fibre products);
Mathlib `pullback.lift_fst` and `pullback.lift_snd`. -/
theorem g3c_projectiveProductBaseChangeIso_projections (T : Scheme.{0}) (n m : ℕ) :
    (g3c_projectiveProductBaseChangeIso T n m).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ toBase (Fin (n + 1)) T ∧
    (g3c_projectiveProductBaseChangeIso T n m).hom ≫
        pullback.snd _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd (terminal.from T) (terminal.from (g3c_P n)) ∧
    (g3c_projectiveProductBaseChangeIso T n m).hom ≫
        pullback.snd _ _ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd (terminal.from T) (terminal.from (g3c_P m)) :=
  g3c_projectiveProductBaseChangeIso_projections_aux T n m

example (T : Scheme.{0}) (n m : ℕ) :
    (g3c_projectiveProductBaseChangeIso T n m).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ toBase (Fin (n + 1)) T ∧
    (g3c_projectiveProductBaseChangeIso T n m).hom ≫
        pullback.snd _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd (terminal.from T) (terminal.from (g3c_P n)) ∧
    (g3c_projectiveProductBaseChangeIso T n m).hom ≫
        pullback.snd _ _ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd (terminal.from T) (terminal.from (g3c_P m)) :=
  g3c_projectiveProductBaseChangeIso_projections T n m

end HodgeLean.Foundations
