module

public import HodgeLean.Foundations.Library.Families.PolarizationBlock

@[expose] public section

/-! # A polarization block from an immersion into projective space (H-mod unit HM-A2P-pol)

* `isClosedImmersion_pullbackLift_of_isImmersion`: for a proper `f : X ⟶ Y` and an immersion `j : X ⟶ P` over a
  common base `B`, with `P` separated over `B`, the pair `(f, j) : X ⟶ Y ×_B P` is a closed immersion.
* `RelativePolarizationBlock.nonempty_of_isImmersion`: a relative abelian scheme `A` over `M` (a scheme over `ℂ`) whose
  total space has an immersion into `ℙᵈ_ℂ` over `ℂ` has a polarization block (the family is proper over `M` and
  `ℙᵈ_ℂ` is separated over `ℂ`).

Used by the body of `gluedFamily_polarizationBlock_aux`: a quasi-projective total space gives the block.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Library.Families

/-- **A proper morphism paired with an immersion is a closed immersion.** If `f : X ⟶ Y` is proper, `j : X ⟶ P` is an
immersion and `q : P ⟶ B` is separated, then `pullback.lift f j h : X ⟶ Y ×_B P` is an immersion (its composite with
the second projection is `j`) and proper (its composite with the separated first projection is `f`), hence has closed
image, hence is a closed immersion. Source: Hartshorne, *Algebraic Geometry* (1977), Cor. II.4.8(e) (citation not
checked against the text); Stacks Project, Tag 01W6 (permanence of properness, checked against Mathlib source
`IsProper.of_comp`). -/
theorem isClosedImmersion_pullbackLift_of_isImmersion {X Y P B : Scheme.{u}} (f : X ⟶ Y) (j : X ⟶ P)
    (p : Y ⟶ B) (q : P ⟶ B) (h : f ≫ p = j ≫ q) [IsProper f] [IsSeparated q] [IsImmersion j] :
    IsClosedImmersion (pullback.lift f j h) := by
  have : IsImmersion (pullback.lift f j h ≫ pullback.snd p q) := by
    rw [pullback.lift_snd]
    infer_instance
  have : IsImmersion (pullback.lift f j h) := IsImmersion.of_comp _ (pullback.snd p q)
  have : IsProper (pullback.lift f j h ≫ pullback.fst p q) := by
    rw [pullback.lift_fst]
    infer_instance
  have : IsProper (pullback.lift f j h) := IsProper.of_comp _ (pullback.fst p q)
  exact IsClosedImmersion.of_isPreimmersion _ (pullback.lift f j h).isClosedMap.isClosed_range

/-- **A polarization block from an immersion into projective space.** If the total space of a relative abelian scheme
`A` over `M` has an immersion `j` into `ℙᵈ_ℂ` over `ℂ`, then `(A ⟶ M, j)` is a closed immersion into `M ×_ℂ ℙᵈ_ℂ`, so
`A` has a polarization block of dimension `d` with polarization `j`. Source: Hartshorne, *Algebraic Geometry* (1977),
Cor. II.4.8(e) and §II.7 (projective morphisms; citation not checked against the text);
`isClosedImmersion_pullbackLift_of_isImmersion`. -/
theorem RelativePolarizationBlock.nonempty_of_isImmersion {M : Over (Spec ↧ℂ)}
    {A : RelativeAbelianScheme M.left} {d : ℕ} (j : A.total.left ⟶ (degreeProjectiveSpace d).left)
    (hj : A.total.hom ≫ M.hom = j ≫ (degreeProjectiveSpace d).hom) (hji : IsImmersion j) :
    Nonempty (RelativePolarizationBlock M A) :=
  have := A.proper
  have : IsSeparated (degreeProjectiveSpace d).hom := inferInstanceAs (IsSeparated (ProjSpace.π ℂ d))
  ⟨⟨d, j, hj, isClosedImmersion_pullbackLift_of_isImmersion A.total.hom j M.hom _ hj⟩⟩

end HodgeLean.Foundations.Library.Families
