module
-- shake: keep-all

public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic

@[expose] public section

/-! # Functoriality of `ProjSpace.map` in the coefficient ring

For ring maps `R → A → B` whose algebra maps compose, the base-change morphisms of projective
spaces compose: `ProjSpace.map A B n ≫ ProjSpace.map R A n = ProjSpace.map R B n`; and
`ProjSpace.map R R n` is the identity when `R → R` is the identity. Both come from Mathlib's
`Proj.map_comp` and `Proj.map_id` applied to `ProjSpace.mvMapGraded`. The composition law is
main's `Hilbert.ProjectivePresentsBaseChange.projSpace_map_comp` (rings in `Type`, equation
reversed) stated for rings in any universe, without that module's chart-cover imports.

Used by H-mod unit A2-1 (`FramedPolarizedFamilyGlue.lean`) to glue the frame embeddings of the
framed pieces over the affine opens of a fine moduli scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families

universe u

/-- **Base change of projective spaces composes.** For algebras `R → A → B` with
`algebraMap R B = algebraMap A B ∘ algebraMap R A`, the morphism `ℙⁿ_B ⟶ ℙⁿ_R` is the composite
`ℙⁿ_B ⟶ ℙⁿ_A ⟶ ℙⁿ_R`. Source: Mathlib `AlgebraicGeometry.Proj.map_comp` (checked against Mathlib
source); Hartshorne, *Algebraic Geometry* (1977), §II.7, p. 103 (`ℙⁿ_Y = ℙⁿ_ℤ ×_ℤ Y`, functorial in
`Y`; citation not checked against the text). -/
theorem projSpace_map_comp (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B]
    (h : algebraMap R B = (algebraMap A B).comp (algebraMap R A)) (n : ℕ) :
    ProjSpace.map A B n ≫ ProjSpace.map R A n = ProjSpace.map R B n := by
  have hg : (ProjSpace.mvMapGraded A B n).comp (ProjSpace.mvMapGraded R A n) =
      ProjSpace.mvMapGraded R B n := by
    refine GradedRingHom.ext fun x ↦ ?_
    change MvPolynomial.map (algebraMap A B) (MvPolynomial.map (algebraMap R A) x) =
      MvPolynomial.map (algebraMap R B) x
    rw [MvPolynomial.map_map, h]
  rw [ProjSpace.map_eq, ProjSpace.map_eq, ← Proj.map_comp, ProjSpace.map_eq]
  congr 1

/-- **Base change of projective spaces along the identity** is the identity.
Source: Mathlib `AlgebraicGeometry.Proj.map_id` (checked against Mathlib source). -/
theorem projSpace_map_self (R : Type u) [CommRing R] [Algebra R R]
    (h : algebraMap R R = RingHom.id R) (n : ℕ) :
    ProjSpace.map R R n = 𝟙 _ := by
  have hg : ProjSpace.mvMapGraded R R n = GradedRingHom.id _ := by
    refine GradedRingHom.ext fun x ↦ ?_
    change MvPolynomial.map (algebraMap R R) x = x
    rw [h, MvPolynomial.map_id]
  rw [ProjSpace.map_eq, ← Proj.map_id]
  congr 1

/-- **A retraction of coefficient rings gives a retraction of projective spaces.** If
`R → A → R` composes to the identity, then `ℙⁿ_R ⟶ ℙⁿ_A ⟶ ℙⁿ_R` is the identity.
Source: `projSpace_map_comp` and `projSpace_map_self` above. -/
theorem projSpace_map_comp_eq_id (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra A R] (h : (algebraMap A R).comp (algebraMap R A) = RingHom.id R) (n : ℕ) :
    ProjSpace.map A R n ≫ ProjSpace.map R A n = 𝟙 _ :=
  (@projSpace_map_comp R A R _ _ _ _ _ (Algebra.id R) h.symm n).trans
    (@projSpace_map_self R _ (Algebra.id R) rfl n)

end HodgeLean.Foundations.Library.Families
