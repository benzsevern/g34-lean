module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PairConeLiftBoundary
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

@[expose] public section

/-! The actual negative cone projection and its degree-one lift class. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CochainComplex HomComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Compose an actual cocycle with the negative first projection of the literal mapping cone.
Source: Mathlib CochainComplex.mappingCone.triangle; Weibel, An Introduction to Homological Algebra, §1.3. -/
def pairConeBoundaryCocycle {C : Type*} [Category* C] [Abelian C]
    {A B I : CochainComplex C ℤ} (φ : A ⟶ B) {n : ℤ} (z : Cocycle A I n) :
    Cocycle (mappingCone φ) I (n + 1) :=
  Cocycle.mk (-((mappingCone.fst φ).1.comp z.1 (add_comm 1 n))) (n + 1 + 1) rfl (by
    rw [δ_neg, δ_comp _ _ (add_comm 1 n) 2 (n + 1) (n + 1 + 1) rfl rfl rfl]
    simp only [Cocycle.δ_eq_zero, Cochain.comp_zero, Cochain.zero_comp,
      smul_zero, add_zero, neg_zero])

/-- An actual graded lift identifies the negative cone-projection class with its quotient cocycle class with the specified degree-dependent sign.
Source: Mathlib HomComplex.mem_coboundaries_iff; Weibel, An Introduction to Homological Algebra, §1.3. -/
theorem pairConeBoundaryCocycle_lift_class
    {C : Type*} [Category* C] [Abelian C]
    (S : ShortComplex (CochainComplex C ℤ)) (I : CochainComplex C ℤ)
    (n : ℤ) (b : Cochain S.X₂ I n) (z : Cocycle S.X₁ I n) (w : Cocycle S.X₃ I (n + 1))
    (hz : (Cochain.ofHom S.f).comp b (zero_add n) = z.1)
    (hw : δ n (n + 1) b = (Cochain.ofHom S.g).comp w.1 (zero_add (n + 1))) :
    CohomologyClass.mk (pairConeBoundaryCocycle S.f z) =
      CohomologyClass.mk ((n + 1).negOnePow •
        (w.precomp (mappingCone.descShortComplex S))) := by
  apply (CohomologyClass.mk_eq_mk_iff _ _).mpr
  apply (mem_coboundaries_iff _ n rfl).mpr
  refine ⟨-((n + 1).negOnePow • mappingCone.descCochain S.f
    (0 : Cochain S.X₁ I (n - 1)) b (by omega)), ?_⟩
  change δ n (n + 1) (-((n + 1).negOnePow • mappingCone.descCochain S.f
      (0 : Cochain S.X₁ I (n - 1)) b (by omega))) =
    -((mappingCone.fst S.f).1.comp z.1 (add_comm 1 n)) -
      (n + 1).negOnePow •
        (Cochain.ofHom (mappingCone.descShortComplex S)).comp w.1 (zero_add (n + 1))
  rw [δ_neg, δ_units_smul, pairCone_lift_boundary S I n b z w hz hw, smul_sub]
  abel

#print axioms pairConeBoundaryCocycle
#print axioms pairConeBoundaryCocycle_lift_class
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
