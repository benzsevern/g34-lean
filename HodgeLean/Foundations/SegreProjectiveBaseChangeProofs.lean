module
-- shake: keep-all

public import HodgeLean.Foundations.SegreProjectiveBaseChangeDefs

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations

open CategoryTheory Limits AlgebraicGeometry ProjectiveSpace

theorem g3c_projectiveProductBaseChangeIso_projections_aux (T : Scheme.{0}) (n m : ℕ) :
    (g3c_projectiveProductBaseChangeIso T n m).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ toBase (Fin (n + 1)) T ∧
    (g3c_projectiveProductBaseChangeIso T n m).hom ≫
        pullback.snd _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd (terminal.from T) (terminal.from (g3c_P n)) ∧
    (g3c_projectiveProductBaseChangeIso T n m).hom ≫
        pullback.snd _ _ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd (terminal.from T) (terminal.from (g3c_P m)) := by
  unfold g3c_projectiveProductBaseChangeIso
  dsimp +zetaHave only
  exact ⟨pullback.lift_fst _ _ _, pullback.lift_snd_assoc _ _ _ _ |>.trans
    (pullback.lift_fst _ _ _), pullback.lift_snd_assoc _ _ _ _ |>.trans
    (pullback.lift_snd _ _ _)⟩

end HodgeLean.Foundations
