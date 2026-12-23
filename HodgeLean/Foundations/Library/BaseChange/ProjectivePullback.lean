module

public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

@[expose] public section

/-! # Projectivity under base change, without the relative-abelian API

The three original B1 declarations retain their names, statements and
proofs. Their former module imports this module together with its original
API definitions, preserving its existing import interface.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ProjectiveSpace

namespace HodgeLean.Foundations.Program

universe u

variable {X S T : Scheme.{u}}

/-- Base change along `g : T ⟶ S` of a scheme `S ×_⊤ Z` over the terminal scheme: the square
`T ×_⊤ Z, T, S ×_⊤ Z, S` is a pullback. -/
theorem b1_pullback_terminal_isPullback {Z : Scheme.{u}} (g : T ⟶ S) (a : Z ⟶ ⊤_ Scheme.{u}) :
    IsPullback (pullback.fst (terminal.from T) a)
      (pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (terminal.hom_ext _ _))
      g (pullback.fst (terminal.from S) a) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_snd, show g ≫ terminal.from S = terminal.from T from terminal.hom_ext _ _]
  exact IsPullback.of_hasPullback _ _

/-- The map `ℙ^d_T ⟶ ℙ^d_S` induced by `g : T ⟶ S`, written as a pullback square over
`ℙ^d_S ⟶ S`. -/
theorem b1_projectiveSpace_isPullback (d : ℕ) (g : T ⟶ S) :
    IsPullback (toBase (Fin (d + 1)) T)
      (pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (terminal.hom_ext _ _))
      g (toBase (Fin (d + 1)) S) :=
  b1_pullback_terminal_isPullback g _

/-- **Projectivity is stable under base change.** If `f : X ⟶ S` has a closed immersion into
`ℙ^d_S` over `S`, then `pullback.snd f g : X ×_S T ⟶ T` has one into `ℙ^d_T` over `T`.
Source: Hartshorne, *Algebraic Geometry*, II.4.8(c); upstream `IsProjective` at `2ead713`. -/
theorem b1_isProjective_pullback_snd (f : X ⟶ S) (g : T ⟶ S) (hf : IsProjective f) :
    IsProjective (pullback.snd f g) := by
  obtain ⟨P⟩ := hf.nonempty_presentation
  have := P.isClosedImmersion
  have hR := b1_projectiveSpace_isPullback P.ambientDimension g
  let j : pullback f g ⟶ ℙ(Fin (P.ambientDimension + 1); T) :=
    hR.lift (pullback.snd f g) (pullback.fst f g ≫ P.immersion)
      (pullback.condition.symm.trans
        ((congrArg (pullback.fst f g ≫ ·) P.immersion_toBase.symm).trans
          (Category.assoc _ _ _).symm))
  have hj : j ≫ toBase (Fin (P.ambientDimension + 1)) T = pullback.snd f g := hR.lift_fst _ _ _
  have hL : IsPullback (pullback.fst f g) j P.immersion
      (pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (terminal.hom_ext _ _)) := by
    refine IsPullback.of_bot ?_ (hR.lift_snd _ _ _).symm hR.flip
    rw [hj, P.immersion_toBase]
    exact IsPullback.of_hasPullback f g
  have : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hL this
  exact ⟨⟨⟨P.ambientDimension, j, hj⟩⟩⟩

#print axioms b1_pullback_terminal_isPullback
#print axioms b1_projectiveSpace_isPullback
#print axioms b1_isProjective_pullback_snd

end HodgeLean.Foundations.Program
