module

public import HodgeConjecture.Lemmas.Algebra.Homology.DerivedCategory.MappingCoconeShortExact

@[expose] public section

/-! The literal cone coboundary associated to a graded lift. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CochainComplex HomComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- A graded lift relates the negative first cone projection to the quotient cocycle by its literal coboundary, retaining the degree-dependent sign.
Source: Mathlib CochainComplex.mappingCone.δ_descCochain; Weibel, An Introduction to Homological Algebra, §1.3. -/
theorem pairCone_lift_boundary
    {C : Type*} [Category* C] [Abelian C]
    (S : ShortComplex (CochainComplex C ℤ)) (I : CochainComplex C ℤ)
    (n : ℤ) (b : Cochain S.X₂ I n) (z : Cocycle S.X₁ I n) (w : Cocycle S.X₃ I (n + 1))
    (hz : (Cochain.ofHom S.f).comp b (zero_add n) = z.1)
    (hw : δ n (n + 1) b = (Cochain.ofHom S.g).comp w.1 (zero_add (n + 1))) :
    -((mappingCone.fst S.f).1.comp z.1 (add_comm 1 n)) =
      (n + 1).negOnePow •
        ((Cochain.ofHom (mappingCone.descShortComplex S)).comp w.1 (zero_add (n + 1)) -
          δ n (n + 1) (mappingCone.descCochain S.f
            (0 : Cochain S.X₁ I (n - 1)) b (by omega))) := by
  have hq : Cochain.ofHom (mappingCone.descShortComplex S) =
      (mappingCone.snd S.f).comp (Cochain.ofHom S.g) (zero_add 0) := by
    simp only [mappingCone.descShortComplex, mappingCone.ofHom_desc,
      mappingCone.descCochain, Cochain.comp_zero, zero_add]
  have hd := mappingCone.δ_descCochain S.f
    (0 : Cochain S.X₁ I (n - 1)) b (by omega) (n + 1) rfl
  simp only [δ_zero, zero_add, hz, hw, Cochain.comp_units_smul] at hd
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← hq] at hd
  rw [hd]
  have he (a q : Cochain (mappingCone S.f) I (n + 1)) :
      q - ((n + 1).negOnePow • a + q) = -((n + 1).negOnePow • a) := by abel
  rw [he, smul_neg, smul_smul, Int.units_mul_self, one_smul]

#print axioms pairCone_lift_boundary
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
