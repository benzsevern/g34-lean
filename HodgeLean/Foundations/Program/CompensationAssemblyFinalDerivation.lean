module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalLines

@[expose] public section

/-! The induced rational derivation on torus cohomology. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

/-- The exterior derivation transported by the rational cup equivalence.
Source: Bourbaki, Algebra, Chapter III, §7; HodgeBlocks.derivationExt. -/
def cqa_derivation (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (J : Module.End ℚ (HQ X 1)) (n : ℕ) : Module.End ℚ (HQ X n) :=
  let e := (torusCohomology_cupProductOf X).cupWedgeEquiv n
  e.toLinearMap ∘ₗ HodgeBlocks.derivationExt J n ∘ₗ e.symm.toLinearMap

theorem cqa_derivation_cup (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (J : Module.End ℚ (HQ X 1)) (n : ℕ) (v : ⋀[ℚ]^n (HQ X 1)) :
    cqa_derivation X J n ((cupProductOf X).cupWedgeMap n v) =
      (cupProductOf X).cupWedgeMap n (HodgeBlocks.derivationExt J n v) := by
  change (torusCohomology_cupProductOf X).cupWedgeEquiv n
    (HodgeBlocks.derivationExt J n
      (((torusCohomology_cupProductOf X).cupWedgeEquiv n).symm
        ((torusCohomology_cupProductOf X).cupWedgeEquiv n v))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem cqa_derivation_complexify (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (W : letI := (finiteBetti_abelian X).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure X) 3)
    (n : ℕ) (q : ⋀[ℚ]^n (HQ X 1)) :
    (cqa_derivation X W.J n).baseChange ℂ
      (cqa_cupEquivC X n (HodgeBlocks.complexifyWedge n q)) =
    cqa_cupEquivC X n
      (HodgeBlocks.derivationExt W.Jc n (HodgeBlocks.complexifyWedge n q)) := by
  letI := (finiteBetti_abelian X).finite 1
  rw [cqa_cupEquivC_complexify, LinearMap.baseChange_tmul, cqa_derivation_cup,
    ← HodgeBlocks.complexifyWedge_derivationExt, cqa_cupEquivC_complexify]

theorem cqa_derivation_naturalC (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (W : letI := (finiteBetti_abelian X).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure X) 3)
    (n : ℕ) (v : ⋀[ℂ]^n (ℂ ⊗[ℚ] HQ X 1)) :
    (cqa_derivation X W.J n).baseChange ℂ (cqa_cupEquivC X n v) =
      cqa_cupEquivC X n (HodgeBlocks.derivationExt W.Jc n v) := by
  letI := (finiteBetti_abelian X).finite 1
  let Φ := HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv (V := HQ X 1) n
  obtain ⟨t, rfl⟩ := Φ.surjective v
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul c q =>
    have he : Φ (c ⊗ₜ[ℚ] q) = c • HodgeBlocks.complexifyWedge n q := by
      rw [← HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv_tmul]
      change Φ (c ⊗ₜ[ℚ] q) = c • Φ ((1 : ℂ) ⊗ₜ[ℚ] q)
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, map_smul, map_smul, cqa_derivation_complexify]

theorem cqa_line_eigen (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (W : letI := (finiteBetti_abelian X).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure X) 3)
    (n : ℕ) (s : ℂ) (v : ℂ ⊗[ℚ] HQ X n)
    (hv : v ∈ cqa_line X n (Module.End.eigenspace W.Jc s)) :
    (cqa_derivation X W.J n).baseChange ℂ v = ((n : ℂ) * s) • v := by
  letI := (finiteBetti_abelian X).finite 1
  rw [← cqa_cupEquivC_range] at hv
  obtain ⟨z, ⟨q, rfl⟩, rfl⟩ := hv
  simp only [LinearEquiv.coe_coe]
  rw [cqa_derivation_naturalC]
  have he := LinearMap.congr_fun
    (HodgeBlocks.derivationExt_comp_exteriorPower_map_eigenspace W.Jc n s) q
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at he
  rw [he, map_smul]

theorem cqa_conjugate_eigenvector_independent {V : Type*} [AddCommGroup V] [Module ℚ V]
    (T : Module.End ℚ V) (b : ℂ) (hb : b ≠ conj b) (u : ℂ ⊗[ℚ] V)
    (hu : u ≠ 0) (he : T.baseChange ℂ u = b • u) :
    LinearIndependent ℂ (![u, HodgeBlocks.sigmaQ V u] : Fin 2 → ℂ ⊗[ℚ] V) := by
  have hs : T.baseChange ℂ (HodgeBlocks.sigmaQ V u) =
      conj b • HodgeBlocks.sigmaQ V u := by
    rw [← HodgeBlocks.sigmaQ_baseChange, he, map_smulₛₗ]
  have hs0 : HodgeBlocks.sigmaQ V u ≠ 0 := by
    intro h
    apply hu
    have hh := congrArg (HodgeBlocks.sigmaQ V) h
    simpa only [HodgeBlocks.sigmaQ_involutive, map_zero] using hh
  have hinj : Function.Injective (![b, conj b] : Fin 2 → ℂ) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hb hij)
    · exact False.elim (hb hij.symm)
    · rfl
  apply Module.End.eigenvectors_linearIndependent' (T.baseChange ℂ) ![b, conj b] hinj
  intro i
  fin_cases i
  · exact ⟨Module.End.mem_eigenspace_iff.mpr he, hu⟩
  · exact ⟨Module.End.mem_eigenspace_iff.mpr hs, hs0⟩

end HodgeLean.Foundations.Program
