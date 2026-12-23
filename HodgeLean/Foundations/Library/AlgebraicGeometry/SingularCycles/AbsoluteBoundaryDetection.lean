module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AbsoluteGermTools

@[expose] public section

/-! # Detection away from an algebraic boundary
-/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.ComplexPoint
open TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace AlgebraicGeometry.SingularCycles

lemma boundary_eq_of_supported_germs {Z : Scheme.{0}}
    (q : Z ⟶ Spec (CommRingCat.of ℂ)) [Smooth q] [QuasiCompact q] [IsSeparated q]
    (γ : AlgebraicCycle Z ℚ) (k : ℕ)
    (hk : ∀ x ∈ γ.support, (k : ℕ∞) ≤ Order.coheight x)
    (B : Closeds Z) (hBS : B ≤ a3b4a_classAlgebraicSupport q γ)
    (hB : ∀ x ∈ B, ((k + 1 : ℕ) : ℕ∞) ≤ Order.coheight x)
    (c d : CohomologyWithSupport ℚ (a3b4_an q) (a3b4_cycleSupport q γ) (2 * k))
    (h : ∀ (a : ComplexPoint (Over.mk q)), a.underlying ∉ B →
      supportRelativeCohomologyGerm (a3b4_an q) (a3b4_cycleSupport q γ) (2 * k) ⊤ a (by trivial)
        (relativeCohomologyMap ℚ (2 * k) (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport q γ)) c) =
      supportRelativeCohomologyGerm (a3b4_an q) (a3b4_cycleSupport q γ) (2 * k) ⊤ a (by trivial)
        (relativeCohomologyMap ℚ (2 * k) (a3b4_neighborhoodPairMap Set.univ (a3b4_cycleSupport q γ)) d)) :
    c = d := by
  letI : LocallyOfFiniteType (Over.mk q).hom := inferInstanceAs (LocallyOfFiniteType q)
  letI : QuasiCompact (Over.mk q).hom := ‹QuasiCompact q›
  letI : IsSeparated (Over.mk q).hom := ‹IsSeparated q›
  letI : T2Space (ComplexPoint (Over.mk q)) := HodgeLean.Foundations.Analytic.f4_t2Space (Over.mk q)
  letI (V : Opens (ComplexPoint (Over.mk q))) : ParacompactSpace V := a3b4a_class_openParacompact q V
  let T := a3b4_an q
  let S : Closeds T := ⟨a3b4_cycleSupport q γ, a3b4a_classSupport_isClosed q γ⟩
  let U : Opens T := (B.preimage (ComplexPoint.continuous_underlying_to_zariski (Over.mk q))).compl
  have hH (j : ℕ) (hj : j < 2 * k) : IsZero
      ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj (supportRelativeCohomologySheaf T S j)) :=
    (U.isOpenEmbedding.sheafPullback AddCommGrpCat).map_isZero
      (a3b4a_classSheaf_purity_vanishing q (a3b4a_classAlgebraicSupport q γ) k
        (a3b4a_classAlgebraicSupport_coheight q γ k hk) j hj)
  apply (a3b4a_classCycle_restriction_bijective_of_boundary_codimension q γ k B hBS hB).1
  apply ccm5_relativeGerms_injective_of_lowerVanishing T S U (2 * k) hH
  funext a
  dsimp only
  exact (restricted_supported_germ T S (2 * k) U a.1 a.2 c).trans
    ((h a.1 a.2).trans (restricted_supported_germ T S (2 * k) U a.1 a.2 d).symm)

end AlgebraicGeometry.SingularCycles
