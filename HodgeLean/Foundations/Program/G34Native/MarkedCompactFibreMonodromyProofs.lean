module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2ReferenceInputs
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2Marking
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSubgroupComparison
import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianIntervalWord
import all HodgeLean.Foundations.Program.G34Native.MarkedPhiCycleInputsProofs
import HodgeLean.Foundations.Program.G34Native.PeripheralPathSquare
import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportComparisonProofs
import HodgeLean.Foundations.Program.CoverAnalyticThree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyExactness
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactDeck
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactPrintedDeckProofs

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre referenceParameter
  referenceConfiguration sheetSubgroup)
open MarkedFullBaseDescent (infinitySection)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseReferenceMonodromy

set_option quotPrecheck false in
local notation "Fibre(" b ")" => FundamentalGroup (centreCover b).puncturedBase (centreInfinity b)
local notation "ι(" b ")" => FundamentalGroup.map (includeCentre b) (centreInfinity b)
set_option quotPrecheck false in
local notation "m(" b ", " x ")" =>
  (GaloisCurveCover.puncturedMap_isQuotientCoveringMap (centreCover b)).fundamentalGroupToMulOpposite x
local notation "b₀" => referenceParameter
local notation "s" => FundamentalGroup.map infinitySection referenceParameter

set_option quotPrecheck false in
local notation "retainedReference" =>
  ((MarkedFullBaseGlobalSheet.centreIndex b₀).suppliedCover (by decide : 2 ≤ 20)
    printedMonodromy_nielsen printedMonodromy_nontrivial
    (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centrePresentation b₀)).2

set_option maxHeartbeats 400000 in
/-- One lift labels the actual powered Appendix tuple in printed order.
Source: `NielsenCoverIndex.suppliedCover`, `poweredAppendixClasses` and G34 v1.5, Appendix A. -/
theorem reference_appendix_label_marking_aux
    (q : Path.Homotopic.Quotient (retainedReference).y (centreInfinity b₀))
    (hγ : ∀ j : Fin 20, ((retainedReference).gamma j.rev).toPath.trans q =
      q.trans (poweredAppendixClasses j).toPath) :
    ∃ x : (centreCover b₀).puncturedMap ⁻¹' {centreInfinity b₀},
      ∀ j : Fin 20, m(b₀, x) (poweredAppendixClasses j) = MulOpposite.op (printedMonodromy j) := by
  let d := retainedReference
  let cover := (centreCover b₀).puncturedMap_isQuotientCoveringMap
  let cov := cover.isCoveringMap
  let x := cov.monodromy q d.x
  refine ⟨x, fun j ↦ cover.fundamentalGroupToMulOpposite_apply_eq_iff.mpr ?_⟩
  have hd := d.monodromy j.rev
  rw [Fin.rev_rev] at hd
  have hroot : (centreCover b₀).root j = printedMonodromy j :=
    congrFun (markedPrintedCover_marking (MarkedFullBaseGlobalSheet.centreIndex b₀)).1 j
  have hdeck : cover.toPermFiber d.y (printedMonodromy j) d.x =
      cov.monodromy (d.gamma j.rev).toPath d.x :=
    Subtype.ext (cover.fundamentalGroupToMulOpposite_apply_eq_iff.mp
      (hd.trans (congrArg MulOpposite.op hroot)))
  have hsq := congrArg (fun p ↦ cov.monodromy p d.x) (hγ j)
  change cov.monodromy ((d.gamma j.rev).toPath.trans q) d.x =
    cov.monodromy (q.trans (poweredAppendixClasses j).toPath) d.x at hsq
  have hlift : cover.toPermFiber (centreInfinity b₀) (printedMonodromy j) x =
      cov.monodromy (poweredAppendixClasses j).toPath x := by
    calc
      cover.toPermFiber (centreInfinity b₀) (printedMonodromy j) x =
          cov.monodromy q (cover.toPermFiber d.y (printedMonodromy j) d.x) :=
        (cover.monodromy_toPermFiber (γ := q) (g := printedMonodromy j) (e := d.x)).symm
      _ = cov.monodromy q (cov.monodromy (d.gamma j.rev).toPath d.x) :=
        congrArg (cov.monodromy q) hdeck
      _ = cov.monodromy ((d.gamma j.rev).toPath.trans q) d.x :=
        (cov.monodromy_trans_apply (d.gamma j.rev).toPath q d.x).symm
      _ = cov.monodromy (q.trans (poweredAppendixClasses j).toPath) d.x := hsq
      _ = cov.monodromy (poweredAppendixClasses j).toPath x :=
        cov.monodromy_trans_apply q (poweredAppendixClasses j).toPath d.x
  exact congrArg Subtype.val hlift

#print axioms reference_appendix_label_marking_aux

section

-- Fix the multiplication type before elaborating the two based loops.
local infixl:70 " *ₜ " =>
  @Mul.mul (FundamentalGroup MarkedFullBaseDescent.Configuration referenceConfiguration) _

open MarkedPlumbingAtlasDefs (plumbingLeft plumbingRight)

private abbrev printedLabel (j : Fin 20) : PrintedReflectionGroupᵐᵒᵖ :=
  MulOpposite.op (printedMonodromy j)

private abbrev reflectionLabel (i : Fin 10) : PrintedReflectionGroupᵐᵒᵖ :=
  MulOpposite.op (printedGenerator i)

private theorem reflectionLabel_sq (i : Fin 10) : reflectionLabel i * reflectionLabel i = 1 := by
  change MulOpposite.op (printedGenerator i * printedGenerator i) = MulOpposite.op 1
  rw [← pow_two, printedGenerator_sq]

private theorem reflectionLabel_pair (i : Fin 10) (a : PrintedReflectionGroupᵐᵒᵖ) :
    reflectionLabel i * (reflectionLabel i * a) = a := by
  rw [← mul_assoc, reflectionLabel_sq, one_mul]

set_option maxHeartbeats 400000 in
-- The reversed interval word cancels paired reflections, leaving at most one.
private theorem printedInterval_power (k : Fin 17) :
    peripheralIntervalProduct printedLabel (Fin.ofNat 20 (plumbingLeft k - 1))
      (Fin.ofNat 20 (plumbingRight k - 1)) ^ markedRootPlumbingExponent k = 1 := by
  fin_cases k
  · change (reflectionLabel 3 * (reflectionLabel 3 * (reflectionLabel 2 * (reflectionLabel 2 * (reflectionLabel 1 * (reflectionLabel 1 * (reflectionLabel 0 * (reflectionLabel 0 * 1)))))))) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 8 * (reflectionLabel 8 * (reflectionLabel 7 * (reflectionLabel 7 * (reflectionLabel 6 * (reflectionLabel 6 * (reflectionLabel 5 * (reflectionLabel 5 * (reflectionLabel 4 * (reflectionLabel 4 * (reflectionLabel 3 * (reflectionLabel 3 * (reflectionLabel 2 * (reflectionLabel 2 * (reflectionLabel 1 * (reflectionLabel 1 * (reflectionLabel 0 * (reflectionLabel 0 * 1)))))))))))))))))) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 3 * (reflectionLabel 3 * (reflectionLabel 2 * (reflectionLabel 2 * (reflectionLabel 1 * (reflectionLabel 1 * (reflectionLabel 0 * 1))))))) ^ 12 = 1
    simp only [reflectionLabel_pair, mul_one]
    have hs := reflectionLabel_sq 0
    rw [← pow_two] at hs
    rw [show 12 = 2 * 6 by decide, pow_mul, hs, one_pow]
  · change (reflectionLabel 3 * (reflectionLabel 3 * (reflectionLabel 2 * (reflectionLabel 2 * (reflectionLabel 1 * (reflectionLabel 1 * 1)))))) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 3 * (reflectionLabel 3 * (reflectionLabel 2 * (reflectionLabel 2 * (reflectionLabel 1 * 1))))) ^ 12 = 1
    simp only [reflectionLabel_pair, mul_one]
    have hs := reflectionLabel_sq 1
    rw [← pow_two] at hs
    rw [show 12 = 2 * 6 by decide, pow_mul, hs, one_pow]
  · change (reflectionLabel 2 * (reflectionLabel 2 * 1)) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 3 * (reflectionLabel 3 * (reflectionLabel 2 * (reflectionLabel 2 * 1)))) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 3 * (reflectionLabel 3 * 1)) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 4 * (reflectionLabel 4 * 1)) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 5 * (reflectionLabel 5 * (reflectionLabel 4 * (reflectionLabel 4 * 1)))) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 7 * (reflectionLabel 7 * (reflectionLabel 6 * (reflectionLabel 6 * (reflectionLabel 5 * (reflectionLabel 5 * (reflectionLabel 4 * (reflectionLabel 4 * 1)))))))) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 8 * (reflectionLabel 7 * (reflectionLabel 7 * (reflectionLabel 6 * (reflectionLabel 6 * (reflectionLabel 5 * (reflectionLabel 5 * (reflectionLabel 4 * (reflectionLabel 4 * 1))))))))) ^ 12 = 1
    simp only [reflectionLabel_pair]
    rw [mul_one]
    have hs := reflectionLabel_sq 8
    rw [← pow_two] at hs
    rw [show 12 = 2 * 6 by decide, pow_mul, hs, one_pow]
  · change (reflectionLabel 8 * (reflectionLabel 8 * (reflectionLabel 7 * (reflectionLabel 7 * (reflectionLabel 6 * (reflectionLabel 6 * (reflectionLabel 5 * (reflectionLabel 5 * (reflectionLabel 4 * (reflectionLabel 4 * 1)))))))))) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 5 * (reflectionLabel 5 * 1)) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 6 * (reflectionLabel 6 * 1)) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 7 * (reflectionLabel 7 * (reflectionLabel 6 * (reflectionLabel 6 * 1)))) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]
  · change (reflectionLabel 7 * (reflectionLabel 7 * 1)) ^ 6 = 1
    simp only [reflectionLabel_pair, one_pow]

open MarkedFullBaseTransportedSlits (poweredSlitConjugator)
open MarkedFullBaseMeridianMotion
  (referenceMeridianEndpoint reference_meridian_sweep_on_appendix_class
    powered_meridian_endpoint_interval_word)
open MarkedFullBaseDescent (parameterMeridian)

set_option maxHeartbeats 400000 in
/-- Return the actual powered Appendix generator after conjugation along the infinity section.
Source: G34 v1.5, Lemma 8.2 and Appendix A, and
`MarkedFullBaseTransportedSlitsChecks.poweredAppendixClasses`. -/
theorem printed_reference_based_return_aux
    (x : (centreCover b₀).puncturedMap ⁻¹' {centreInfinity b₀})
    (hmark : ∀ j : Fin 20,
      m(b₀, x) (poweredAppendixClasses j) = MulOpposite.op (printedMonodromy j)) :
    ∀ (β : FundamentalGroup (boundary_punctured 17) b₀) (j : Fin 20),
      ∃ a : Fibre(b₀),
        ι(b₀) a = s β *ₜ ι(b₀) (poweredAppendixClasses j) *ₜ (s β)⁻¹ ∧
        m(b₀, printedInfinityLift) a = m(b₀, printedInfinityLift) (poweredAppendixClasses j) := by
  let i : Fibre(b₀) →* FundamentalGroup MarkedFullBaseDescent.Configuration
      referenceConfiguration := ι(b₀)
  let μ := m(b₀, x)
  let F := i.prod μ
  let N := F.range
  let σ := MonoidHom.prod s (1 : FundamentalGroup (boundary_punctured 17) b₀ →*
    PrintedReflectionGroupᵐᵒᵖ)
  let π := FundamentalGroup.map referenceParameterProjection referenceConfiguration
  let δ (k : Fin 17) : FundamentalGroup (boundary_punctured 17) b₀ :=
    FundamentalGroup.fromPath ⟦boundary_loop (fun _ ↦ markedRootPlumbingReference) k⟧
  have hkernel {a b : Fibre(b₀)} (h : i a = i b) : μ a = μ b := by
    have hab : a * b⁻¹ ∈ i.ker := by
      apply MonoidHom.mem_ker.mpr
      rw [map_mul, map_inv, h, mul_inv_cancel]
    have hm := MonoidHom.mem_ker.mp (reference_centre_kernel_le_monodromy x hab)
    change μ (a * b⁻¹) = 1 at hm
    rw [map_mul, map_inv, mul_inv_eq_one] at hm
    exact hm
  have hgen (k : Fin 17) : σ (δ k) ∈ Subgroup.normalizer N := by
    let u := σ (δ k)
    let C := (MulAut.conj u).toMonoidHom.comp F
    have hforward (a : Fibre(b₀)) : u * F a * u⁻¹ ∈ N := by
      have hle : Subgroup.closure (Set.range poweredAppendixClasses) ≤ N.comap C := by
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨j, rfl⟩
        let z := referenceMeridianEndpoint k (poweredAppendixClasses j)
        refine ⟨z, Prod.ext (reference_meridian_sweep_on_appendix_class k j).symm ?_⟩
        change μ z = 1 * μ (poweredAppendixClasses j) * 1⁻¹
        have hw : μ (poweredSlitConjugator poweredAppendixClasses k j) = 1 := by
          unfold poweredSlitConjugator
          dsimp only
          split
          · let left := Fin.ofNat 20 (plumbingLeft k - 1)
            let right := Fin.ofNat 20 (plumbingRight k - 1)
            have hword : μ (peripheralIntervalProduct poweredAppendixClasses left right) =
                peripheralIntervalProduct printedLabel left right := by
              simp only [peripheralIntervalProduct, map_list_prod, List.map_map,
                Function.comp_def]
              congr 1
              apply List.map_congr_left
              intro t _
              exact hmark t
            change μ ((peripheralIntervalProduct poweredAppendixClasses left right ^
              markedRootPlumbingExponent k)⁻¹) = 1
            rw [map_inv, map_pow, hword, printedInterval_power, inv_one]
          · exact map_one μ
        dsimp only [z]
        rw [powered_meridian_endpoint_interval_word]
        simp only [map_mul, map_inv, hw, one_mul, inv_one, mul_one]
      rw [reference_powered_appendix_generates] at hle
      exact hle (Subgroup.mem_top a)
    apply Subgroup.mem_normalizer_iff.mpr
    intro v
    constructor
    · rintro ⟨a, rfl⟩
      exact hforward a
    · rintro ⟨a, ha⟩
      have hi : i a ∈ π.ker :=
        referenceFibre_range_eq_ker ▸ (show i a ∈ i.range from ⟨a, rfl⟩)
      have hb := (inferInstance : π.ker.Normal).conj_mem _ hi (s (δ k))⁻¹
      change _ ∈ (FundamentalGroup.map referenceParameterProjection referenceConfiguration).ker at hb
      rw [← referenceFibre_range_eq_ker] at hb
      obtain ⟨b, hb⟩ := hb
      have hfirst : i b = v.1 := by
        have he : i a = s (δ k) *ₜ v.1 *ₜ (s (δ k))⁻¹ := congrArg Prod.fst ha
        change i b = (s (δ k))⁻¹ *ₜ i a *ₜ ((s (δ k))⁻¹)⁻¹ at hb
        rw [hb, he]
        have cancelConjugation {G : Type} [Group G] (t z : G) :
            t⁻¹ * (t * z * t⁻¹) * (t⁻¹)⁻¹ = z := by
          group
        exact cancelConjugation (s (δ k)) v.1
      obtain ⟨b', hb'⟩ := hforward b
      have hh := congrArg Prod.snd hb'
      change μ b' = (1 : PrintedReflectionGroupᵐᵒᵖ) * μ b * 1⁻¹ at hh
      rw [one_mul, inv_one, mul_one] at hh
      have ha₂ := congrArg Prod.snd ha
      change μ a = (1 : PrintedReflectionGroupᵐᵒᵖ) * v.2 * 1⁻¹ at ha₂
      rw [one_mul, inv_one, mul_one] at ha₂
      have hi' : i b' = i a := (congrArg Prod.fst hb').trans
        ((congrArg (fun z ↦ s (δ k) *ₜ z *ₜ (s (δ k))⁻¹) hfirst).trans
          (congrArg Prod.fst ha).symm)
      exact ⟨b, Prod.ext hfirst (hh.symm.trans ((hkernel hi').trans ha₂))⟩
  have hle : Subgroup.closure (Set.range δ) ≤ (Subgroup.normalizer N).comap σ :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨k, rfl⟩; exact hgen k)
  have hδ : Subgroup.closure (Set.range δ) = ⊤ :=
    (boundaryMeridiansGenerate 17 (fun _ ↦ markedRootPlumbingReference)).1
  rw [hδ] at hle
  intro β j
  have hβ : σ β ∈ Subgroup.normalizer N := hle (Subgroup.mem_top β)
  obtain ⟨a, ha⟩ := ((Subgroup.mem_normalizer_iff.mp hβ) (F (poweredAppendixClasses j))).mp
    (show F (poweredAppendixClasses j) ∈ N from ⟨_, rfl⟩)
  have hm := congrArg Prod.snd ha
  change μ a = (1 : PrintedReflectionGroupᵐᵒᵖ) * μ (poweredAppendixClasses j) * 1⁻¹ at hm
  rw [one_mul, inv_one, mul_one] at hm
  refine ⟨a, congrArg Prod.fst ha, ?_⟩
  let cover := (centreCover b₀).puncturedMap_isQuotientCoveringMap
  obtain ⟨g, hg⟩ := cover.exists_toPermFiber_eq x printedInfinityLift
  rw [← hg, cover.fundamentalGroupToMulOpposite_toPermFiber,
    cover.fundamentalGroupToMulOpposite_toPermFiber]
  exact congrArg (fun t : PrintedReflectionGroupᵐᵒᵖ ↦ MulOpposite.op (g * t.unop * g⁻¹)) hm

#print axioms printed_reference_based_return_aux

private theorem based_return_descent
    (hreturn : ∀ (β : FundamentalGroup (boundary_punctured 17) b₀) (j : Fin 20),
        ∃ a : Fibre(b₀),
          ι(b₀) a = s β *ₜ ι(b₀) (poweredAppendixClasses j) *ₜ (s β)⁻¹ ∧
          m(b₀, printedInfinityLift) a = m(b₀, printedInfinityLift) (poweredAppendixClasses j)) :
    ∃ ρ : FundamentalGroup MarkedFullBaseDescent.Configuration referenceConfiguration →*
        PrintedReflectionGroupᵐᵒᵖ,
      ρ.comp ι(b₀) = m(b₀, printedInfinityLift) ∧ ρ.comp s = 1 :=
  reference_reflection_hdescent printedInfinityLift poweredAppendixClasses
    reference_powered_appendix_generates (reference_centre_kernel_le_monodromy printedInfinityLift)
    hreturn

open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)

private theorem based_path_square {X : Type} [TopologicalSpace X] {x y : X}
    (F : C(unitInterval × unitInterval, X)) (a : Path x y) (k : Path x x) (l : Path y y)
    (h₀ : ∀ u, F (0, u) = k u) (h₁ : ∀ u, F (1, u) = l u)
    (ha₀ : ∀ t, F (t, 0) = a t) (ha₁ : ∀ t, F (t, 1) = a t) :
    (k.trans a).Homotopic (a.trans l) := by
  have e₀₀ : x = F (0, 0) := k.source.symm.trans (h₀ 0).symm
  have e₀₁ : x = F (0, 1) := k.target.symm.trans (h₀ 1).symm
  have e₁₀ : y = F (1, 0) := l.source.symm.trans (h₁ 0).symm
  have e₁₁ : y = F (1, 1) := l.target.symm.trans (h₁ 1).symm
  have h := (peripheral_path_square_boundary F).pathCast e₀₀ e₁₁
  rw [Path.cast_trans _ _ e₀₀ e₀₁ e₁₁, Path.cast_trans _ _ e₀₀ e₁₀ e₁₁] at h
  have hk : ((peripheralSquareVertical 0).map F.continuous).cast e₀₀ e₀₁ = k :=
    Path.ext (funext h₀)
  have hl : ((peripheralSquareVertical 1).map F.continuous).cast e₁₀ e₁₁ = l :=
    Path.ext (funext h₁)
  have hbottom : ((peripheralSquareHorizontal 0).map F.continuous).cast e₀₀ e₁₀ = a :=
    Path.ext (funext ha₀)
  have htop : ((peripheralSquareHorizontal 1).map F.continuous).cast e₀₁ e₁₁ = a :=
    Path.ext (funext ha₁)
  rw [hk, hl, hbottom, htop] at h
  exact h

namespace MarkedCompactFibreMonodromyProofs

open MarkedFullBaseChart (position)
open MarkedFullBaseGlobalSheet (centre_branch centreIndex)
open MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs (centrePresentation)
local notation "selectedPath" =>
  MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreSelectedPath
local notation "centreTuple" =>
  MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.presentationTuple
local notation "complementChange" =>
  MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.complementChange

local notation "B" => boundary_punctured 17
local notation "branches" c => (fun j : Fin 20 ↦ (position c j : OnePoint ℂ))

set_option maxHeartbeats 400000 in
/-- Read the actual infinity path as both horizontal edges of the chart square.
Source: `BranchConfigurationChart.chart_fibre` and `peripheral_path_square_boundary`. -/
theorem printed_fibre_selected_path_square_aux (b : B)
    (T : BranchConfigurationChart (fun t : unitInterval ↦ branches (selectedPath b t)) 0)
    (hinfty : ∀ (t : unitInterval) z,
      z.val = OnePoint.infty → (T.move t z).val = OnePoint.infty) :
    let p := selectedPath b
    let E := (complementChange ((centre_branch b₀).trans (congrArg (fun c ↦ branches c)
      p.source).symm)).trans ((T.move 1).trans
        (complementChange ((congrArg (fun c ↦ branches c) p.target).trans (centre_branch b).symm)))
    ∃ hE : E (centreInfinity b₀) = centreInfinity b,
      ∀ k : Fibre(b₀),
        (infinityPath b).trans
          ((FundamentalGroup.mapOfEq ⟨E, E.continuous⟩ hE k).toPath.map (includeCentre b)) =
          (ι(b₀) k).toPath.trans (infinityPath b) := by
  let p := selectedPath b
  let toStart := complementChange ((centre_branch b₀).trans
    (congrArg (fun c ↦ branches c) p.source).symm)
  let toEnd := complementChange
    ((congrArg (fun c ↦ branches c) p.target).trans (centre_branch b).symm)
  let E := toStart.trans ((T.move 1).trans toEnd)
  have hE : E (centreInfinity b₀) = centreInfinity b :=
    Subtype.ext (hinfty 1 (toStart (centreInfinity b₀)) rfl)
  refine ⟨hE, fun k ↦ ?_⟩
  obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective k.toPath
  have hk : FundamentalGroup.fromPath ⟦r⟧ = k := congrArg FundamentalGroup.fromPath hr
  subst k
  let F : C(unitInterval × unitInterval, MarkedFullBaseDescent.Configuration) :=
    ⟨fun v ↦ ⟨(p (T.chart (v.1, toStart (r v.2))).val.1,
       (T.chart (v.1, toStart (r v.2))).val.2),
       (T.chart (v.1, toStart (r v.2))).property⟩,
     by
       let A := T.chart.continuous.comp
         (continuous_fst.prodMk (toStart.continuous.comp (r.continuous.comp continuous_snd)))
       exact ((p.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp A))).prodMk
         (continuous_snd.comp (continuous_subtype_val.comp A))).subtype_mk _⟩
  let a := p.map infinitySection.continuous
  let K := r.map (includeCentre b₀).continuous
  let L := ((r.map E.continuous).cast hE.symm hE.symm).map (includeCentre b).continuous
  have hF (t u : unitInterval) :
      (F (t, u)).val = (p t, (T.move t (toStart (r u))).val) := by
    change (p (T.chart (t, toStart (r u))).val.1, (T.chart (t, toStart (r u))).val.2) = _
    rw [T.chart_fibre]
  have hv₀ (u : unitInterval) : F (0, u) = K u := by
    apply Subtype.ext
    rw [hF]
    exact Prod.ext p.source (congrArg Subtype.val (T.move_reference (toStart (r u))))
  have hv₁ (u : unitInterval) : F (1, u) = L u := by
    apply Subtype.ext
    rw [hF]
    exact Prod.ext p.target rfl
  have hh₀ (t : unitInterval) : F (t, 0) = a t := by
    apply Subtype.ext
    rw [hF, r.source, hinfty t _ rfl] <;> rfl
  have hh₁ (t : unitInterval) : F (t, 1) = a t := by
    apply Subtype.ext
    rw [hF, r.target, hinfty t _ rfl] <;> rfl
  have hs : Path.Homotopic.Quotient.mk (K.trans a) =
      Path.Homotopic.Quotient.mk (a.trans L) :=
    Path.Homotopic.Quotient.eq.mpr (based_path_square F a K L hv₀ hv₁ hh₀ hh₁)
  have htrans := (Path.Homotopic.Quotient.mk_trans a L).symm.trans
    (hs.symm.trans (Path.Homotopic.Quotient.mk_trans K a))
  have hL : Path.Homotopic.Quotient.mk L =
      (FundamentalGroup.mapOfEq ⟨E, E.continuous⟩ hE
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))).toPath.map (includeCentre b) :=
    (congrArg (fun k : Fibre(b) ↦ k.toPath.map (includeCentre b))
      (FundamentalGroup.mapOfEq_apply ⟨E, E.continuous⟩ hE
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r)))).symm
  exact (congrArg ((Path.Homotopic.Quotient.mk a).trans) hL).symm.trans htrans

#print axioms printed_fibre_selected_path_square_aux

private theorem chart_lift_labels {G : Type} [Group G] [Finite G] {r : ℕ}
    (C D : GaloisCurveCover G r) (E : C.puncturedBase ≃ₜ D.puncturedBase)
    (A : C.puncturedSurface ≃ₜ D.puncturedSurface)
    (hA : ∀ u, D.puncturedMap (A u) = E (C.puncturedMap u))
    (hAG : ∀ g : G, ∀ u, A (g • u) = g • A u)
    {y : C.puncturedBase} {z : D.puncturedBase} (hE : E y = z)
    (x : C.puncturedMap ⁻¹' {y}) :
    Function.Surjective (FundamentalGroup.mapOfEq ⟨E, E.continuous⟩ hE) ∧
    ∃ u : D.puncturedMap ⁻¹' {z}, ∀ k : FundamentalGroup C.puncturedBase y,
      D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u
        (FundamentalGroup.mapOfEq ⟨E, E.continuous⟩ hE k) =
      C.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x k := by
  subst z
  let f : C(C.puncturedBase, D.puncturedBase) := ⟨E, E.continuous⟩
  have hmap (k : FundamentalGroup C.puncturedBase y) :
      FundamentalGroup.mapOfEq f rfl k = FundamentalGroup.map f y k := by
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] <;> rfl
  obtain ⟨e, he⟩ := RiemannRochTop_homeomorph_pi1_map E y
  have hfun (k : FundamentalGroup C.puncturedBase y) :
      FundamentalGroup.mapOfEq f rfl k = e k := by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective k.toPath
    have hk : FundamentalGroup.fromPath ⟦p⟧ = k := congrArg FundamentalGroup.fromPath hp
    rw [← hk, hmap, he] <;> rfl
  refine ⟨fun l ↦ ⟨e.symm l, (hfun _).trans (e.apply_symm_apply l)⟩, ?_⟩
  let u : D.puncturedMap ⁻¹' {E y} := ⟨A x, (hA x).trans (congrArg E x.property)⟩
  refine ⟨u, fun k ↦ ?_⟩
  rw [hmap]
  exact (caf_fundamentalGroupToMulOpposite_map D.puncturedMap_isQuotientCoveringMap
    C.puncturedMap_isQuotientCoveringMap A f A.continuous hAG hA x u rfl k).symm

set_option maxHeartbeats 400000 in
private theorem selected_chart_cover_comparison (b : B)
    (T : BranchConfigurationChart (fun t : unitInterval ↦ branches (selectedPath b t)) 0)
    (hmove :
      let p := selectedPath b
      let hs := congrArg (fun c ↦ branches c) p.source
      let ht := congrArg (fun c ↦ branches c) p.target
      let E := (complementChange hs.symm).trans ((T.move 1).trans (complementChange ht))
      let R := centrePresentation b₀
      centreTuple (centrePresentation b) =
        ⟨E R.y, fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j)⟩) :
    let p := selectedPath b
    let E := (complementChange ((centre_branch b₀).trans (congrArg (fun c ↦ branches c)
      p.source).symm)).trans ((T.move 1).trans
        (complementChange ((congrArg (fun c ↦ branches c) p.target).trans (centre_branch b).symm)))
    ∃ A : (centreCover b₀).puncturedSurface ≃ₜ (centreCover b).puncturedSurface,
      (∀ u, (centreCover b).puncturedMap (A u) = E ((centreCover b₀).puncturedMap u)) ∧
      ∀ (g : PrintedReflectionGroup) u, A (g • u) = g • A u := by
  let p := selectedPath b
  let hs := congrArg (fun c ↦ branches c) p.source
  let ht := congrArg (fun c ↦ branches c) p.target
  let E := (complementChange hs.symm).trans ((T.move 1).trans (complementChange ht))
  let R := retainedReference
  let S := ((centreIndex b).suppliedCover (by decide : 2 ≤ 20)
    printedMonodromy_nielsen printedMonodromy_nontrivial (centrePresentation b)).2
  let hlabels (v : MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.BasedTuple (branches b)) :
      Prop :=
    ∃ z : (centreCover b).puncturedMap ⁻¹' {v.1},
      ∀ j, m(b, z) (v.2 j) = MulOpposite.op (printedMonodromy j.rev)
  have hz : hlabels (centreTuple (centrePresentation b)) := ⟨S.x, fun j ↦ S.monodromy j⟩
  rw [hmove] at hz
  obtain ⟨z, hz⟩ := hz
  exact MarkedPlumbingTransportComparisonProofs.comparison_over_chart
    (centreCover b₀) (centreCover b) E R.y R.x z R.gamma R.prod_eq R.universal
    (fun j ↦ (R.monodromy j).trans (hz j).symm)

set_option maxHeartbeats 400000 in
/-- The selected infinity-fixed chart compares both the based paths and their named deck labels.
Source: `centre_selected_path_chart`, `comparison_over_chart` and covering-map path lifting. -/
theorem printed_fibre_selected_path_transport_aux
    (b : B) (hb : b ≠ b₀) :
    ∃ x : (centreCover b).puncturedMap ⁻¹' {centreInfinity b},
      ∀ l : Fibre(b), ∃ k : Fibre(b₀),
        (infinityPath b).trans (l.toPath.map (includeCentre b)) =
          (ι(b₀) k).toPath.trans (infinityPath b) ∧
        m(b, x) l = m(b₀, printedInfinityLift) k := by
  obtain ⟨T, hinfty, hmove⟩ :=
    MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centre_selected_path_chart b hb
  obtain ⟨hE, hsquare⟩ := printed_fibre_selected_path_square_aux b T hinfty
  obtain ⟨A, hA, hAG⟩ := selected_chart_cover_comparison b T hmove
  obtain ⟨hsurj, x, hx⟩ := chart_lift_labels (centreCover b₀) (centreCover b)
    _ A hA hAG hE printedInfinityLift
  refine ⟨x, fun l ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hsurj l
  exact ⟨k, hsquare k, hx k⟩

#print axioms printed_fibre_selected_path_transport_aux

end MarkedCompactFibreMonodromyProofs

private theorem inverse_base_change_square {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path.Homotopic.Quotient x y)
    (l : Path.Homotopic.Quotient y y) (k : Path.Homotopic.Quotient x x)
    (h : (a.trans l).trans a.symm = k) :
    l.trans a.symm = a.symm.trans k := by
  have hc : a.symm.trans (a.trans l) = l := by
    rw [← trans_assoc a.symm a l, symm_trans a, refl_trans]
  have hs : a.symm.trans ((a.trans l).trans a.symm) = l.trans a.symm :=
    (trans_assoc a.symm (a.trans l) a.symm).symm.trans
      (congrArg (fun p ↦ p.trans a.symm) hc)
  exact hs.symm.trans (congrArg (a.symm.trans) h)

set_option maxHeartbeats 400000 in
/-- Use the inverse of the common change of base for the retained Appendix generators.
Source: `MarkedFullBaseE2Marking.reference_export_reversed_classes`. -/
theorem printed_reference_comparison_path_aux :
    ∃ q : Path.Homotopic.Quotient (retainedReference).y (centreInfinity b₀),
      ∀ j : Fin 20, ((retainedReference).gamma j.rev).toPath.trans q =
        q.trans (poweredAppendixClasses j).toPath := by
  obtain ⟨a, ha⟩ := MarkedFullBaseE2Marking.reference_export_reversed_classes
    MarkedFullBaseE2Marking.reference_export_chart_homotopy
  refine ⟨a.symm, fun j ↦ ?_⟩
  let l := ((retainedReference).gamma j.rev).toPath
  have h : (a.trans l).trans a.symm = (poweredAppendixClasses j).toPath :=
    congrArg FundamentalGroup.toPath (ha j)
  exact inverse_base_change_square a l (poweredAppendixClasses j).toPath h

#print axioms printed_reference_comparison_path_aux

/-- Compare a reference vertical loop with its representative after the section path.
Source: `reference_reflection_hdescent` and `infinityPath`. -/
theorem printed_fibre_based_transport_reference_aux
    (hreturn : ∀ (β : FundamentalGroup (boundary_punctured 17) b₀) (j : Fin 20),
        ∃ a : Fibre(b₀),
          ι(b₀) a = s β *ₜ ι(b₀) (poweredAppendixClasses j) *ₜ (s β)⁻¹ ∧
          m(b₀, printedInfinityLift) a = m(b₀, printedInfinityLift) (poweredAppendixClasses j)) :
    ∀ l : Fibre(b₀), ∃ k : Fibre(b₀),
      (infinityPath b₀).trans (l.toPath.map (includeCentre b₀)) =
        (ι(b₀) k).toPath.trans (infinityPath b₀) ∧
      m(b₀, printedInfinityLift) l = m(b₀, printedInfinityLift) k := by
  intro l
  let p₀ := MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreSelectedPath b₀
  let β := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p₀)
  let p := FundamentalGroup.map referenceParameterProjection referenceConfiguration
  have hl : ι(b₀) l ∈ p.ker :=
    referenceFibre_range_eq_ker ▸ (show ι(b₀) l ∈ (ι(b₀)).range from ⟨l, rfl⟩)
  have hk := (inferInstance : p.ker.Normal).conj_mem _ hl (s β)⁻¹
  change (s β)⁻¹ *ₜ ι(b₀) l *ₜ ((s β)⁻¹)⁻¹ ∈
    (FundamentalGroup.map referenceParameterProjection referenceConfiguration).ker at hk
  rw [inv_inv, ← referenceFibre_range_eq_ker] at hk
  obtain ⟨k, hk⟩ := hk
  let L : FundamentalGroup MarkedFullBaseDescent.Configuration referenceConfiguration := ι(b₀) l
  let K : FundamentalGroup MarkedFullBaseDescent.Configuration referenceConfiguration := ι(b₀) k
  let S : FundamentalGroup MarkedFullBaseDescent.Configuration referenceConfiguration := s β
  change K = S⁻¹ * L * S at hk
  refine ⟨k, ?_, ?_⟩
  · have he : L * S = S * K := by
      rw [hk, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    exact congrArg FundamentalGroup.toPath he
  · obtain ⟨ρ, hι, hs⟩ := based_return_descent hreturn
    have hsβ : ρ S = 1 := DFunLike.congr_fun hs β
    have hρ : ρ K = ρ (S⁻¹ * L * S) := congrArg (fun g ↦ ρ g) hk
    rw [map_mul, map_mul, map_inv, hsβ, inv_one, one_mul, mul_one] at hρ
    exact (DFunLike.congr_fun hι l).symm.trans (hρ.symm.trans (DFunLike.congr_fun hι k))

#print axioms printed_fibre_based_transport_reference_aux

private theorem appended_reference_labels
    (hreturn : ∀ (β : FundamentalGroup (boundary_punctured 17) b₀) (j : Fin 20),
        ∃ a : Fibre(b₀),
          ι(b₀) a = s β *ₜ ι(b₀) (poweredAppendixClasses j) *ₜ (s β)⁻¹ ∧
          m(b₀, printedInfinityLift) a = m(b₀, printedInfinityLift) (poweredAppendixClasses j))
    {y : MarkedFullBaseDescent.Configuration}
    (a : Path.Homotopic.Quotient referenceConfiguration y)
    (l k : Fibre(b₀)) :
    attach (.inl (PathSubgroupCover.sheet sheetSubgroup ((ι(b₀) l).toPath.trans a))) =
      attach (.inl (PathSubgroupCover.sheet sheetSubgroup ((ι(b₀) k).toPath.trans a))) ↔
      m(b₀, printedInfinityLift) l = m(b₀, printedInfinityLift) k := by
  let L : Path.Homotopic.Quotient referenceConfiguration referenceConfiguration := (ι(b₀) l).toPath
  let K : Path.Homotopic.Quotient referenceConfiguration referenceConfiguration := (ι(b₀) k).toPath
  let p := K.trans a
  let q := L.trans a
  have hpq : p.trans (p.symm.trans q) = q := by
    rw [← trans_assoc, trans_symm, refl_trans]
  have hqp : q.trans p.symm = L.trans K.symm := by
    let r := L.trans K.symm
    have hr : r.trans p = q := by
      dsimp only [r, p, q]
      rw [trans_assoc, ← trans_assoc K.symm, symm_trans, refl_trans]
    rw [← hr, trans_assoc, trans_symm, trans_refl]
  have hs : PathSubgroupCover.sheet sheetSubgroup p = PathSubgroupCover.sheet sheetSubgroup q ↔
      (ι(b₀) k)⁻¹ * ι(b₀) l ∈ sheetSubgroup := by
    have h := PathSubgroupCover.sheet_eq_iff (x := y) sheetSubgroup p (p.symm.trans q)
    rw [hpq, hqp] at h
    exact h
  constructor
  · intro h
    have hh : PathSubgroupCover.sheet sheetSubgroup q =
        PathSubgroupCover.sheet sheetSubgroup p :=
      Sum.inl_injective (Quotient.exact h : pointLabel (.inl _) = pointLabel (.inl _))
    have hd := hs.mp hh.symm
    rw [← map_inv, ← map_mul] at hd
    change k⁻¹ * l ∈ sheetSubgroup.comap ι(b₀) at hd
    rw [MarkedFullBaseSubgroupComparison.reference_sheet_subgroup_eq_stabilizer
      printedInfinityLift (based_return_descent hreturn)] at hd
    change m(b₀, printedInfinityLift) (k⁻¹ * l) * 1 = 1 at hd
    rw [mul_one, map_mul, map_inv] at hd
    exact (inv_mul_eq_one.mp hd).symm
  · intro h
    exact congrArg (fun t ↦ attach (.inl t))
      (congrFun (prefix_eq_of_label l k h) (PathSubgroupCover.sheet sheetSubgroup a))

/-- Compare the global and static labels in the retained centre presentation.
Source: `reference_reflection_hdescent`, `reference_sheet_subgroup_eq_stabilizer`,
and the comparison along `infinityPath`. -/
theorem printed_fibre_monodromy_agreement_aux
    (hreturn : ∀ (β : FundamentalGroup (boundary_punctured 17) b₀) (j : Fin 20),
        ∃ a : Fibre(b₀),
          ι(b₀) a = s β *ₜ ι(b₀) (poweredAppendixClasses j) *ₜ (s β)⁻¹ ∧
          m(b₀, printedInfinityLift) a = m(b₀, printedInfinityLift) (poweredAppendixClasses j))
    (htransport : ∀ b : boundary_punctured 17, b ≠ b₀ →
      ∃ x : (centreCover b).puncturedMap ⁻¹' {centreInfinity b},
        ∀ l : Fibre(b), ∃ k : Fibre(b₀),
          (infinityPath b).trans (l.toPath.map (includeCentre b)) =
            (ι(b₀) k).toPath.trans (infinityPath b) ∧
          m(b, x) l = m(b₀, printedInfinityLift) k) : PrintedFibreMonodromyAgreement := by
  intro b
  have hlocal : ∃ x : (centreCover b).puncturedMap ⁻¹' {centreInfinity b},
      ∀ l : Fibre(b), ∃ k : Fibre(b₀),
        (infinityPath b).trans (l.toPath.map (includeCentre b)) =
          (ι(b₀) k).toPath.trans (infinityPath b) ∧
        m(b, x) l = m(b₀, printedInfinityLift) k := by
    by_cases hb : b = b₀
    · subst b
      exact ⟨printedInfinityLift, printed_fibre_based_transport_reference_aux hreturn⟩
    · exact htransport b hb
  obtain ⟨x, hx⟩ := hlocal
  refine ⟨x, fun l g ↦ ?_⟩
  obtain ⟨k, hk, hm⟩ := hx l
  rw [hk, hm]
  exact (appended_reference_labels hreturn (infinityPath b) k (printedStaticLoop g)).trans
    (iff_of_eq (congrArg (fun label ↦ m(b₀, printedInfinityLift) k = label) (loop_label g)))

#print axioms printed_fibre_monodromy_agreement_aux

end

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
