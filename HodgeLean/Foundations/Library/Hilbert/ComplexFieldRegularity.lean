module

public import HodgeLean.Foundations.Library.Hilbert.ComplexFieldRegularityProofs
public import HodgeLean.Foundations.Library.Hilbert.UniformHilbertDegreeAssemblyDefs

/-! # Native regularity for complex closed subschemes

Implication from the eventual geometric polynomial to a uniform native
regularity index. The application exposes the scheme-side continuation
expected by the complex leg of field transfer. The comparison from native
regularity to the scheme outputs remains a separate input.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

/-- Choose a native regularity index before choosing the closed subscheme.
Source: Nitsure, Construction of Hilbert and Quot Schemes, Theorem 2.3,
Lemma 2.1 and §5 (checked against source). -/
theorem complexProj_uniform_native_regularity (n : ℕ) (P : Polynomial ℚ) :
    ∃ m : ℕ, ∀ (J : (degreeProjectiveSpace n).left.IdealSheafData),
      (∃ b : ℕ, ∀ d ≥ b, (complexProjQuotientRank J d : ℚ) = P.eval (d : ℚ)) →
      ∃ I : SaturatedIdeal n, ComplexProjPresents I J ∧
        ∀ i : ℕ, 0 < i → Subsingleton
          (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i) :=
  ComplexFieldRegularityProofs.complexProj_uniform_native_regularity_aux n P

/-- The three scheme outputs at a complex closed subscheme and degree.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5
(checked against source). -/
def ComplexProjDegreeBoundAt {n : ℕ} (P : Polynomial ℚ)
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (d : ℕ) : Prop :=
  let p := (degreeProjectiveSpace n).hom
  let F := (Scheme.Modules.pushforward J.subschemeι).obj
    ((Scheme.Modules.pullback J.subschemeι).obj (projectiveDegreeTwist n d))
  let q := (Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app
    (projectiveDegreeTwist n d)
  Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) ∧
    (∀ (C : (degreeProjectiveSpace n).left.OrderedAffineCover) (i : ℕ),
      Subsingleton ((toOModulePresheaf (R := ℂ) p (kernel q)).HSucc C i) ∧
      Subsingleton ((toOModulePresheaf (R := ℂ) p F).HSucc C i)) ∧
    complexProjQuotientRank J d = ⌊P.eval (d : ℚ)⌋₊

-- Unit 6 uses the resulting bound at the complex base before transporting it.
example (n : ℕ) (P : Polynomial ℚ)
    (compare : ∀ (m : ℕ) (J : (degreeProjectiveSpace n).left.IdealSheafData)
        (I : SaturatedIdeal n), ComplexProjPresents I J →
      (∃ b : ℕ, ∀ d ≥ b, (complexProjQuotientRank J d : ℚ) = P.eval (d : ℚ)) →
      (∀ i : ℕ, 0 < i → Subsingleton
        (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i)) →
      ∀ d ≥ m, ComplexProjDegreeBoundAt P J d) :
    ∃ D : ℕ, ∀ (J : (degreeProjectiveSpace n).left.IdealSheafData),
      (∃ b : ℕ, ∀ d ≥ b, (complexProjQuotientRank J d : ℚ) = P.eval (d : ℚ)) →
      ∀ d ≥ D, ComplexProjDegreeBoundAt P J d := by
  obtain ⟨m, hm⟩ := complexProj_uniform_native_regularity n P
  refine ⟨m, fun J hP => ?_⟩
  obtain ⟨I, hIJ, hreg⟩ := hm J hP
  exact compare m J I hIJ hP hreg

example : ∃ I : SaturatedIdeal 1,
    ComplexProjPresents I (⊥ : (degreeProjectiveSpace 1).left.IdealSheafData) :=
  complexProj_exists_saturatedIdeal ⊥

#print axioms complexProj_uniform_native_regularity
#print axioms ComplexProjDegreeBoundAt

end HodgeLean.Foundations.Library.Hilbert
