module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalMatched

@[expose] public section

/-! Matched rational coordinates on the geometric determinant lines. -/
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

theorem cqa_matched_coordinates_core (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsCommMonObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2)
    (WA : letI := (finiteBetti_abelian A).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure A) 3)
    (hWA : letI := (finiteBetti_abelian A).finite 1; WA.IsWeilType) (WY : letI := (finiteBetti_abelian Y).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure Y) 3)
    (hWY : letI := (finiteBetti_abelian Y).finite 1; WY.IsWeilType) (W : letI := (finiteBetti_abelian (A ⊗ Y)).finite 1
      HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure (A ⊗ Y)) 3)
    (hW : letI := (finiteBetti_abelian (A ⊗ Y)).finite 1; W.IsWeilType)
    (hJA : ∀ a, W.J (homPullback (fst A Y) 1 a) = homPullback (fst A Y) 1 (WA.J a))
    (hJY : ∀ b, W.J (homPullback (snd A Y) 1 b) = homPullback (snd A Y) 1 (WY.J b))
    (hkWA : 2 * Module.finrank ℂ ↥(WA.Vs ⊓ (abelianWeightOneHodgeStructure A).H (1, 0)) = 6) (hkWY : 2 * Module.finrank ℂ ↥(WY.Vs ⊓ (abelianWeightOneHodgeStructure Y).H (1, 0)) = 2) (hkW : 2 * Module.finrank ℂ ↥(W.Vs ⊓ (abelianWeightOneHodgeStructure (A ⊗ Y)).H (1, 0)) = 8)
    (ξ : HQ (A ⊗ Y) 8) (hξ : ξ ∈ cqa_weilAt (A ⊗ Y) W hW 8 hkW) (hξ0 : ξ ≠ 0) :
    ∃ (u : ℂ ⊗[ℚ] HQ A 6) (w : ℂ ⊗[ℚ] HQ Y 2) (c : ℂ),
      u ∈ cqa_line A 6 WA.Vs ∧ w ∈ cq9_line Y WY.Vs ∧ w ≠ 0 ∧ c ≠ 0 ∧
      LinearIndependent ℂ (![u, HodgeBlocks.sigmaQ (HQ A 6) u] : Fin 2 → ℂ ⊗[ℚ] HQ A 6) ∧
      (1 ⊗ₜ[ℚ] ξ) = c • cq8_crossC A Y 6 2 u w +
        conj c • cq8_crossC A Y 6 2 (HodgeBlocks.sigmaQ (HQ A 6) u) (HodgeBlocks.sigmaQ (HQ Y 2) w) := by
  letI := (finiteBetti_abelian A).finite 1
  letI := (finiteBetti_abelian Y).finite 1
  letI := (finiteBetti_abelian (A ⊗ Y)).finite 1
  have rA : Module.finrank ℂ WA.Vs = 6 := hWA.symm.trans hkWA
  have rY : Module.finrank ℂ WY.Vs = 2 := hWY.symm.trans hkWY
  have rP : Module.finrank ℂ W.Vs = 8 := hW.symm.trans hkW
  let bA := Module.finBasisOfFinrankEq ℂ WA.Vs rA
  let bY := Module.finBasisOfFinrankEq ℂ WY.Vs rY
  let a : Fin 6 → ℂ ⊗[ℚ] HQ A 1 := fun i => bA i
  let b : Fin 2 → ℂ ⊗[ℚ] HQ Y 1 := fun i => bY i
  have ha : LinearIndependent ℂ a := bA.linearIndependent.map' WA.Vs.subtype
    (LinearMap.ker_eq_bot.mpr WA.Vs.subtype_injective)
  have hb : LinearIndependent ℂ b := bY.linearIndependent.map' WY.Vs.subtype
    (LinearMap.ker_eq_bot.mpr WY.Vs.subtype_injective)
  let u := (cupProductOf A).cupMultiC 6 a
  let w := (cupProductOf Y).cupMultiC 2 b
  have hu : u ∈ cqa_line A 6 WA.Vs := Submodule.subset_span ⟨a, fun i => (bA i).property, rfl⟩
  have hw' : w ∈ cqa_line Y 2 WY.Vs := Submodule.subset_span ⟨b, fun i => (bY i).property, rfl⟩
  have hw : w ∈ cq9_line Y WY.Vs := cqa_line_two Y WY.Vs ▸ hw'
  have hu0 : u ≠ 0 := cq9_multi_nonzero (torusCohomology_cupProductOf A) 6 a ha
  have hw0 : w ≠ 0 := cq9_multi_nonzero (torusCohomology_cupProductOf Y) 2 b hb
  let v := Fin.append (fun i => (homPullback (fst A Y) 1).baseChange ℂ (a i))
    (fun i => (homPullback (snd A Y) 1).baseChange ℂ (b i))
  have hvind : LinearIndependent ℂ v := cqa_product_append_independent A Y a b ha hb
  have hcross : cq8_crossC A Y 6 2 u w = (cupProductOf (A ⊗ Y)).cupMultiC 8 v :=
    cqa_cross_cupMultiC A Y 6 2 a b
  have hcross0 : cq8_crossC A Y 6 2 u w ≠ 0 := by
    rw [hcross]
    exact cq9_multi_nonzero (torusCohomology_cupProductOf (A ⊗ Y)) 8 v hvind
  have hAf (i : Fin 6) : (homPullback (fst A Y) 1).baseChange ℂ (a i) ∈ W.Vs := by
    apply Module.End.mem_eigenspace_iff.mpr
    change W.J.baseChange ℂ _ = HodgeBlocks.WeilAction.omegaC (3 : ℚ) • _
    rw [cqa_baseChange_commutes W.J WA.J _ hJA]
    have he : WA.J.baseChange ℂ (a i) = HodgeBlocks.WeilAction.omegaC (3 : ℚ) • a i :=
      Module.End.mem_eigenspace_iff.mp (bA i).property
    rw [he, map_smul]
  have hYf (i : Fin 2) : (homPullback (snd A Y) 1).baseChange ℂ (b i) ∈ W.Vs := by
    apply Module.End.mem_eigenspace_iff.mpr
    change W.J.baseChange ℂ _ = HodgeBlocks.WeilAction.omegaC (3 : ℚ) • _
    rw [cqa_baseChange_commutes W.J WY.J _ hJY]
    have he : WY.J.baseChange ℂ (b i) = HodgeBlocks.WeilAction.omegaC (3 : ℚ) • b i :=
      Module.End.mem_eigenspace_iff.mp (bY i).property
    rw [he, map_smul]
  have hv : ∀ i, v i ∈ W.Vs := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [v, Fin.append_left] using hAf j
    · simpa only [v, Fin.append_right] using hYf j
  have hcrossmem : cq8_crossC A Y 6 2 u w ∈ cqa_line (A ⊗ Y) 8 W.Vs := by
    rw [hcross]
    exact Submodule.subset_span ⟨v, hv, rfl⟩
  have hξmem := (cqa_weilAt_mem_iff (A ⊗ Y) W hW 8 hkW ξ).mp hξ
  obtain ⟨x, hx, z, hz, hsum⟩ := Submodule.mem_sup.mp hξmem
  let ω := HodgeBlocks.WeilAction.omegaC (3 : ℚ)
  have heX := cqa_line_eigen (A ⊗ Y) W 8 ω x hx
  have heZ : (cqa_derivation (A ⊗ Y) W.J 8).baseChange ℂ z =
      conj ((8 : ℂ) * ω) • z := by
    simpa only [ω, map_mul, map_natCast, map_ofNat, Nat.cast_ofNat, HodgeBlocks.WeilAction.conj_omegaC] using
      cqa_line_eigen (A ⊗ Y) W 8 (-ω) z hz
  have hconj := cqa_conjugate_eigenparts (cqa_derivation (A ⊗ Y) W.J 8) _
    (cqa_weight_omega_nonreal 8 (by decide)) ξ x z heX heZ hsum.symm
  have hx0 : x ≠ 0 := by
    intro he
    have hz0 : z = 0 := by rw [← hconj, he, map_zero]
    have hzero : (1 : ℂ) ⊗ₜ[ℚ] ξ = 0 := by rw [← hsum, he, hz0, add_zero]
    exact hξ0 (HodgeBlocks.complexify_injective (hzero.trans (map_zero _).symm))
  let S := cqa_line (A ⊗ Y) 8 W.Vs
  have hcn : (⟨cq8_crossC A Y 6 2 u w, hcrossmem⟩ : S) ≠ 0 :=
    fun h => hcross0 (congrArg Subtype.val h)
  obtain ⟨c, hc'⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ)
    (⟨cq8_crossC A Y 6 2 u w, hcrossmem⟩ : S) hcn).mp
      (cqa_line_finrank (A ⊗ Y) W.Vs 8 rP) (⟨x, hx⟩ : S)
  have hc : c • cq8_crossC A Y 6 2 u w = x := congrArg S.subtype hc'
  have hc0 : c ≠ 0 := by intro he; apply hx0; rw [← hc, he, zero_smul]
  have hind : LinearIndependent ℂ (![u, HodgeBlocks.sigmaQ (HQ A 6) u] : Fin 2 → ℂ ⊗[ℚ] HQ A 6) :=
    cqa_conjugate_eigenvector_independent (cqa_derivation A WA.J 6) _
      (cqa_weight_omega_nonreal 6 (by decide)) u hu0 (cqa_line_eigen A WA 6 ω u hu)
  refine ⟨u, w, c, hu, hw, hw0, hc0, hind, ?_⟩
  have hsigma : HodgeBlocks.sigmaQ (HQ (A ⊗ Y) 8) (cq8_crossC A Y 6 2 u w) =
      cq8_crossC A Y 6 2 (HodgeBlocks.sigmaQ (HQ A 6) u) (HodgeBlocks.sigmaQ (HQ Y 2) w) := by
    simp only [cq8_crossC, LinearMap.compl₁₂_apply, CupProduct.sigmaQ_cupC,
      HodgeBlocks.sigmaQ_baseChange]
  calc
    (1 : ℂ) ⊗ₜ[ℚ] ξ = x + z := hsum.symm
    _ = c • cq8_crossC A Y 6 2 u w + conj c • HodgeBlocks.sigmaQ (HQ (A ⊗ Y) 8)
        (cq8_crossC A Y 6 2 u w) := by rw [← hconj, ← hc, map_smulₛₗ]
    _ = _ := by rw [hsigma]

end HodgeLean.Foundations.Program
