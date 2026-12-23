module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BasedCoverSignedWordsDefs
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

theorem based_cover_monodromy_signed_word_aux {U X G ι : Type*}
    [TopologicalSpace U] [TopologicalSpace X] [Group G] [MulAction G U]
    {p : U → X} (cover : IsQuotientCoveringMap p G)
    {y z : X} (x : p ⁻¹' {y}) (stem : Path.Homotopic.Quotient y z)
    (basis : ι → FundamentalGroup X y) (labels : ι → G)
    (word : List (ι × Bool)) (target : FundamentalGroup X z)
    (hlabels : ∀ i, cover.fundamentalGroupToMulOpposite x (basis i) = MulOpposite.op (labels i))
    (hword : FundamentalGroup.fromPath ((stem.trans target.asHom).trans stem.symm) =
      BasedCoverSignedWords.eval basis word) :
    (cover.fundamentalGroupToMulOpposite (cover.isCoveringMap.monodromy stem x) target).unop =
      BasedCoverSignedWords.eval labels word.reverse := by
  let cov := cover.isCoveringMap
  let u := cov.monodromy stem x
  let g := (cover.fundamentalGroupToMulOpposite u target).unop
  have hg : cover.fundamentalGroupToMulOpposite u target = MulOpposite.op g :=
    (MulOpposite.op_unop _).symm
  have hgFiber : cover.toPermFiber z g u = cov.monodromy target.asHom u :=
    Subtype.ext (cover.fundamentalGroupToMulOpposite_apply_eq_iff.mp hg)
  have hback : cov.monodromy stem.symm u = x := by
    change cov.monodromy stem.symm (cov.monodromy stem x) = x
    rw [← cov.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm,
      cov.monodromy_refl, id_eq]
  have htransport : cover.toPermFiber y g x =
      cov.monodromy ((stem.trans target.asHom).trans stem.symm) x := by
    rw [cov.monodromy_trans_apply, cov.monodromy_trans_apply]
    change cover.toPermFiber y g x = cov.monodromy stem.symm (cov.monodromy target.asHom u)
    rw [← hgFiber]
    exact (congrArg (cover.toPermFiber y g) hback.symm).trans
      (cover.monodromy_toPermFiber (γ := stem.symm) (e := u) (g := g)).symm
  have hrebased : cover.fundamentalGroupToMulOpposite x
      (FundamentalGroup.fromPath ((stem.trans target.asHom).trans stem.symm)) =
        MulOpposite.op g :=
    cover.fundamentalGroupToMulOpposite_apply_eq_iff.mpr (congrArg Subtype.val htransport)
  have heval : ∀ letters : List (ι × Bool),
      (cover.fundamentalGroupToMulOpposite x (BasedCoverSignedWords.eval basis letters)).unop =
        BasedCoverSignedWords.eval labels letters.reverse := by
    intro letters
    induction letters with
    | nil => simp only [BasedCoverSignedWords.eval, List.reverse_nil, List.map_nil,
        List.prod_nil, map_one, MulOpposite.unop_one]
    | cons letter rest ih =>
        obtain ⟨i, sign⟩ := letter
        cases sign <;>
          simp only [BasedCoverSignedWords.eval, List.reverse_cons, List.map_append,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_append, List.prod_nil,
            Bool.false_eq_true, ↓reduceIte, mul_one, map_mul, map_inv, hlabels,
            MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_op] at ih ⊢ <;> rw [ih]
  change g = BasedCoverSignedWords.eval labels word.reverse
  rw [hword] at hrebased
  exact (congrArg MulOpposite.unop hrebased).symm.trans (heval word)

#print axioms based_cover_monodromy_signed_word_aux

end HodgeLean.Foundations.Program.G34Native
