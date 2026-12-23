module

public import HodgeLean.Foundations.Library.Hilbert.ComplexProjDegreeBoundProofs

/-! # Uniform degree bounds for complex projective closed subschemes

Implication from the eventual quotient section-rank law to generation of the
restriction kernel, positive Čech vanishing, and the prescribed quotient rank
at one uniform degree and every higher degree.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

/-- The twisted quotient has zero positive Čech cohomology and restriction on
global sections is surjective at and above the native regularity index.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 v1, §5 and Lemma 2.1(b) (checked against source). -/
theorem complexProj_quotient_vanishes_and_restriction_surjective {n : ℕ}
    {J : (degreeProjectiveSpace n).left.IdealSheafData} {I : SaturatedIdeal n}
    (hIJ : ComplexProjPresents I J) (m : ℕ)
    (hreg : ∀ i : ℕ, 0 < i → Subsingleton
      (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i))
    (d : ℕ) (hd : m ≤ d) :
    let p := (degreeProjectiveSpace n).hom
    let M := projectiveDegreeTwist n d
    let F := (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M)
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app M
    (∀ (C : (degreeProjectiveSpace n).left.OrderedAffineCover) (i : ℕ),
      Subsingleton ((toOModulePresheaf (R := ℂ) p F).HSucc C i)) ∧
    Function.Surjective (((pushforward p).map q).app ⊤) :=
  ComplexProjDegreeBoundProofs.complexProj_quotient_vanishes_and_restriction_surjective_aux hIJ m hreg d hd

/-- A regular saturated presentation gives all three complex scheme clauses
at every degree at or above its regularity index.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 v1, §5 and Lemma 2.1(b)–(c) (checked against source). -/
theorem complexProj_degreeBoundAt_of_native_regularity {n : ℕ} (P : Polynomial ℚ) (m : ℕ)
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (I : SaturatedIdeal n)
    (hIJ : ComplexProjPresents I J)
    (hP : ∃ b : ℕ, ∀ d ≥ b, (complexProjQuotientRank J d : ℚ) = P.eval (d : ℚ))
    (hreg : ∀ i : ℕ, 0 < i → Subsingleton
      (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i)) :
    ∀ d ≥ m, ComplexProjDegreeBoundAt P J d :=
  ComplexProjDegreeBoundProofs.complexProj_degreeBoundAt_of_native_regularity_aux P m J I hIJ hP hreg

/-- Choose the complex degree bound before choosing the closed subscheme.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 v1, §5 and Theorem 2.3 (checked against source). -/
theorem complexProj_uniform_degree_bound (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (J : (degreeProjectiveSpace n).left.IdealSheafData),
      (∃ b : ℕ, ∀ d ≥ b, (complexProjQuotientRank J d : ℚ) = P.eval (d : ℚ)) →
      ∀ d ≥ D, ComplexProjDegreeBoundAt P J d := by
  obtain ⟨m, hm⟩ := complexProj_uniform_native_regularity n P
  refine ⟨m, fun J hP => ?_⟩
  obtain ⟨I, hIJ, hreg⟩ := hm J hP
  exact complexProj_degreeBoundAt_of_native_regularity P m J I hIJ hP hreg

#print axioms complexProj_quotient_vanishes_and_restriction_surjective
#print axioms complexProj_degreeBoundAt_of_native_regularity
#print axioms complexProj_uniform_degree_bound

end HodgeLean.Foundations.Library.Hilbert
