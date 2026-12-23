module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamily
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModuleSheafCohomologyIso

/-! # Uniform Hilbert bounds on field-valued points

This predicate records the uniform field bound used by the relative assembly. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product)

namespace HodgeLean.Foundations.Library.Hilbert

/-- A single degree for all fixed Hilbert families on field-valued points over ℂ.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1, §5,
“Use of m-Regularity” (checked against source). -/
def UniformHilbertDegreeFieldBound (n : ℕ) (P : Polynomial ℚ) : Prop :=
  ∃ D : ℕ, ∀ (K : Type) [Field K] (s : Spec (.of K) ⟶ Spec ↧ℂ)
      (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) (Over.mk s) (projectiveDegreeTwist n) P J →
      ∀ d ≥ D,
        let p := pullback.snd (degreeProjectiveSpace n).hom s
        let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
        let F := (Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback J.subschemeι).obj
            ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom s)).obj
              (projectiveDegreeTwist n d)))
        Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) ∧
        (∀ (C : (pullback (degreeProjectiveSpace n).hom s).OrderedAffineCover) (i : ℕ),
          Subsingleton ((toOModulePresheaf (R := K) p (kernel q)).HSucc C i) ∧
          Subsingleton ((toOModulePresheaf (R := K) p F).HSucc C i)) ∧
        Module.finrank Γ(Spec (.of K), ⊤) Γ((Scheme.Modules.pushforward p).obj F, ⊤) =
          ⌊P.eval (d : ℚ)⌋₊

example (n : ℕ) (P : Polynomial ℚ) (h : UniformHilbertDegreeFieldBound n P) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] (s : Spec (.of K) ⟶ Spec ↧ℂ)
      (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) (Over.mk s) (projectiveDegreeTwist n) P J →
      ∀ d ≥ D,
        Epi ((Scheme.Modules.pullbackPushforwardAdjunction
          (pullback.snd (degreeProjectiveSpace n).hom s)).counit.app
          (kernel (hilbertTwistRestriction J (projectiveDegreeTwist n d)))) := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D, fun K _ s J hJ d hd => (hD K s J hJ d hd).1⟩

end HodgeLean.Foundations.Library.Hilbert
