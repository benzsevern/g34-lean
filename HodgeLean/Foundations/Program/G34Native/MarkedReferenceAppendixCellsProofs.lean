module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCellsDefs
import HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWordSpan
import HodgeLean.Foundations.Program.G34Native.PrintedCentralFactorScalar
public import HodgeLean.Foundations.Program.G34Native.PeripheralEdgeCells
public import HodgeLean.Foundations.Program.G34Native.PeripheralDeltaAssembly
public import HodgeLean.Foundations.Program.G34Native.PeripheralTriangleAssembly
public import HodgeLean.Foundations.Program.G34Native.PeripheralLiftedFaces
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2Marking
public import HodgeLean.Foundations.Program.G34Native.ReversedBasedPresentation
public import HodgeLean.Foundations.Program.G34Native.MarkedPeripheralPresentation
public import HodgeLean.Foundations.Program.G34Native.BranchConfigurationChart
public import HodgeLean.Foundations.Program.G34Native.PeripheralLassoConjugation
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPathDefs
public import HodgeLean.Foundations.Program.HurwitzPrymRexCoverLocal
public import HodgeLean.Foundations.Program.RigidStartingSystemChart
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCompactIdentification
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportComparison
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlotConstancy
public import HodgeLean.Foundations.Program.G34Native.MarkedRootTransportedDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportedCovers

/-! Proof of `MarkedReferenceAppendixCells`, one per statement. The targets of
statements 1, 3 and 5 take the leaves they go through as hypotheses and have bodies. Statement 0
(`appendix_base_classes_presentation_aux`, through main's `peripheral_lassos_isConj`, received as
`hconj`), statement 1a (`appendix_sheet_exists_aux`) and statement 1b
(`appendix_cells_of_base_sheet_aux`) have bodies, with the helpers below. The two coordinate statements are
`appendix_cells_coordinates_central_aux` and
`appendix_cells_coordinates_base_indep_aux`. -/

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs
open HodgeLean.Foundations.WeilHermitian Convexity AlgebraicTopology.Singular
open scoped Matrix

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

local notation "C₀" => markedPrintedCover printedCoverBase

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

local notation "Cref" => centreCover referenceParameter

set_option quotPrecheck false in
local notation "exportedRef" =>
  ((MarkedFullBaseGlobalSheet.centreIndex referenceParameter).suppliedCover (by decide : 2 ≤ 20)
    printedMonodromy_nielsen printedMonodromy_nontrivial
    (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centrePresentation
      referenceParameter)).2

/-- Conjugation by a path class, as a homomorphism of fundamental groups. Source: Hatcher, Algebraic
Topology, §1.1, Proposition 1.5 (change of basepoint), citation not checked against the text. -/
@[expose] def pathConjHom {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path.Homotopic.Quotient x y) :
    FundamentalGroup X y →* FundamentalGroup X x where
  toFun γ := FundamentalGroup.fromPath ((a.trans γ.asHom).trans a.symm)
  map_one' := by
    change FundamentalGroup.fromPath ((a.trans (Path.Homotopic.Quotient.refl y)).trans a.symm) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl x)
    rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  map_mul' γ δ := by
    change FundamentalGroup.fromPath
        ((a.trans (Path.Homotopic.Quotient.trans δ.asHom γ.asHom)).trans a.symm) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans
        ((a.trans δ.asHom).trans a.symm) ((a.trans γ.asHom).trans a.symm))
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc a.symm a, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]

example {X : Type*} [TopologicalSpace X] {x : X} :
    pathConjHom (Path.Homotopic.Quotient.refl x) 1 = 1 := map_one _

/-- Reversing a path class twice gives it back. -/
theorem quotient_symm_symm {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path.Homotopic.Quotient x y) : a.symm.symm = a := by
  induction a using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

/-- Conjugating back by the reversed path class undoes `pathConjHom`. -/
theorem pathConjHom_symm_apply {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path.Homotopic.Quotient x y) (γ : FundamentalGroup X y) :
    pathConjHom a.symm (pathConjHom a γ) = γ := by
  change FundamentalGroup.fromPath
      ((a.symm.trans ((a.trans γ.asHom).trans a.symm)).trans a.symm.symm) = γ
  rw [quotient_symm_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Conjugation by a path class, as an isomorphism of fundamental groups. Source: Hatcher, Algebraic
Topology, §1.1, Proposition 1.5 (change of basepoint), citation not checked against the text. -/
@[expose] def pathConjEquiv {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path.Homotopic.Quotient x y) :
    FundamentalGroup X y ≃* FundamentalGroup X x where
  toFun := pathConjHom a
  invFun := pathConjHom a.symm
  left_inv := pathConjHom_symm_apply a
  right_inv γ := by
    have h := pathConjHom_symm_apply a.symm γ
    rwa [quotient_symm_symm] at h
  map_mul' := map_mul (pathConjHom a)

example {X : Type*} [TopologicalSpace X] {x y : X} (a : Path.Homotopic.Quotient x y)
    (γ : FundamentalGroup X y) : pathConjEquiv a γ = pathConjHom a γ := rfl

/-- The induced map of a continuous map at a point, read with the equation `rfl`, is the induced
map. -/
theorem mapOfEq_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) : FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext p
  simp [FundamentalGroup.mapOfEq]

/-- The fundamental group of the reference fibre at infinity is isomorphic to that of the printed
cover at `appendixBasepoint`, by the inverse reference move.
Source: `referenceMove`; functoriality of the fundamental group under a homeomorphism. -/
@[expose] def referenceClassEquiv :
    FundamentalGroup (Cref).puncturedBase (centreInfinity referenceParameter) ≃*
      FundamentalGroup (C₀).puncturedBase appendixBasepoint where
  toFun := FundamentalGroup.map ⟨referenceMove.symm, referenceMove.symm.continuous⟩
    (centreInfinity referenceParameter)
  invFun := FundamentalGroup.mapOfEq ⟨referenceMove, referenceMove.continuous⟩
    (referenceMove.apply_symm_apply _)
  left_inv c := by
    have h := b65r_mapOfEq_leftInverse referenceMove.symm
      (rfl : referenceMove.symm (centreInfinity referenceParameter) = appendixBasepoint) c
    rwa [mapOfEq_rfl] at h
  right_inv c := by
    have h := b65r_mapOfEq_leftInverse referenceMove (referenceMove.apply_symm_apply _) c
    rwa [mapOfEq_rfl] at h
  map_mul' := map_mul _

example (i : Fin 20) : referenceClassEquiv (poweredAppendixClasses i) = appendixBaseClasses i :=
  rfl

/-- A reversed-product presentation is carried along a group isomorphism. -/
theorem reversed_presentation_mulEquiv {A A' : Type} [Group A] [Group A'] {r : ℕ}
    (e : A ≃* A') (γ : Fin r → A) (δ : Fin r → A') (hδ : ∀ j, e (γ j) = δ j)
    (hp : (List.ofFn γ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (γ j) = v j) :
    (List.ofFn δ).reverse.prod = 1 ∧
      ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).reverse.prod = 1 →
        ∃! φ : A' →* H, ∀ j, φ (δ j) = v j := by
  have hd : δ = fun j ↦ e (γ j) := funext fun j ↦ (hδ j).symm
  subst hd
  constructor
  · have hl : (List.ofFn fun j ↦ e (γ j)) = (List.ofFn γ).map e := (List.map_ofFn ..).symm
    rw [hl, ← List.map_reverse, ← map_list_prod, hp, map_one]
  · intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hu H v hv
    refine ⟨φ.comp e.symm.toMonoidHom, fun j ↦ ?_, fun ψ hψ ↦ ?_⟩
    · change φ (e.symm (e (γ j))) = v j
      rw [e.symm_apply_apply]
      exact hφ j
    · have h1 : ψ.comp e.toMonoidHom = φ := huniq _ hψ
      ext x
      change ψ x = φ (e.symm x)
      rw [← h1]
      change ψ x = ψ (e (e.symm x))
      rw [e.apply_symm_apply]

/-- The class of a prefixed lasso is the conjugate of the class of the lasso. -/
theorem lasso_prefix_class {B : Set (OnePoint ℂ)} {o y : ↥Bᶜ} {b : OnePoint ℂ}
    (p : Path o y) (L : PeripheralLasso B y b) :
    FundamentalGroup.fromPath ⟦(L.prefix p).loop⟧ =
      FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk p).trans
        (FundamentalGroup.fromPath ⟦L.loop⟧).asHom).trans (Path.Homotopic.Quotient.mk p).symm) := by
  apply congrArg FundamentalGroup.fromPath
  change ⟦(p.trans L.stem).trans (L.circle.trans (p.trans L.stem).symm)⟧ =
    ⟦(p.trans (L.stem.trans (L.circle.trans L.stem.symm))).trans p.symm⟧
  have e : (p.trans L.stem).symm = L.stem.symm.trans p.symm := Path.trans_symm p L.stem
  rw [e]
  apply Quotient.sound
  exact (Path.Homotopic.trans_assoc p L.stem (L.circle.trans (L.stem.symm.trans p.symm))).trans
    ((Path.Homotopic.trans_assoc p (L.stem.trans (L.circle.trans L.stem.symm)) p.symm).trans
      ((Path.Homotopic.refl p).hcomp
        ((Path.Homotopic.trans_assoc L.stem (L.circle.trans L.stem.symm) p.symm).trans
          ((Path.Homotopic.refl L.stem).hcomp
            (Path.Homotopic.trans_assoc L.circle L.stem.symm p.symm))))).symm

/-- Every powered Appendix class at infinity is the class of a positive lasso around the branch
point with the same label.
Source: `MarkedFullBaseE2Marking.reference_export_reversed_classes`, the exported lassos and
`PeripheralLasso.prefix` (as `reference_label_two_lasso` in the Checks module, for every label). -/
theorem powered_appendix_lasso (j : Fin 20) :
    ∃ L : PeripheralLasso (Set.range (Cref).branch) (centreInfinity referenceParameter)
      ((Cref).branch j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = poweredAppendixClasses j := by
  obtain ⟨a, ha⟩ := MarkedFullBaseE2Marking.reference_export_reversed_classes
    MarkedFullBaseE2Marking.reference_export_chart_homotopy
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  have h2 := ha j
  have hc := (exportedRef).lasso_class j.rev
  rw [← hc] at h2
  have key : ∀ (z : OnePoint ℂ) (_ : z = (Cref).branch j)
      (L : PeripheralLasso (Set.range (Cref).branch) (exportedRef).y z),
      FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk p).trans
        (FundamentalGroup.fromPath ⟦L.loop⟧).asHom).trans (Path.Homotopic.Quotient.mk p).symm) =
          poweredAppendixClasses j →
      ∃ P : PeripheralLasso (Set.range (Cref).branch) (centreInfinity referenceParameter)
        ((Cref).branch j), FundamentalGroup.fromPath ⟦P.loop⟧ = poweredAppendixClasses j := by
    intro z hz L h2
    subst hz
    exact ⟨L.prefix p, (lasso_prefix_class p L).trans h2⟩
  exact key _ (congrArg (Cref).branch (Fin.rev_rev j)) ((exportedRef).lassos j.rev) h2

local notation "SlitP" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

set_option maxHeartbeats 400000 in
/-- A homeomorphism of punctured spheres that agrees pointwise with the cover-free slit chart moves
a positive lasso at a point to a positive lasso at its image, with the image class.
Source: `branch_chart_preserves_affine_track` along `markedPlumbingSlitPath`, as in
`BranchConfigurationChartChecks`. -/
theorem chart_lasso_push (e : Fin 17 → ℕ) (t : ↥(SlitP e)) {b b' : Fin 20 → OnePoint ℂ}
    (hb : b = markedPlumbingBaseBranches e (markedPlumbingBaseReference e))
    (hb' : b' = markedPlumbingBaseBranches e t)
    (m : ↥(Set.range b)ᶜ ≃ₜ ↥(Set.range b')ᶜ)
    (hm : ∀ z : ↥(Set.range b)ᶜ,
      (m z).val = ((markedPlumbingBaseChart e).move t ⟨z.val, hb ▸ z.property⟩).val)
    (y : ↥(Set.range b)ᶜ) (o : ↥(Set.range b')ᶜ) (hy : m y = o) (j : Fin 20)
    (L : PeripheralLasso (Set.range b) y (b j)) :
    ∃ M : PeripheralLasso (Set.range b') o (b' j),
      FundamentalGroup.fromPath ⟦M.loop⟧ =
        FundamentalGroup.mapOfEq ⟨m, m.continuous⟩ hy (FundamentalGroup.fromPath ⟦L.loop⟧) := by
  subst hb hb' hy
  have hm' : m = (markedPlumbingBaseChart e).move t :=
    Homeomorph.ext fun z ↦ Subtype.ext (hm z)
  subst hm'
  let p := markedPlumbingSlitPath e (markedPlumbingBaseReference e).property t
  let a (u : unitInterval) (k : Fin 20) :=
    MarkedPlumbingAtlasDefs.plumbingPosition (fun i ↦ (p u).val i ^ e i)
      k.val (MarkedPlumbingAtlasDefs.plumbingChain k)
  have ha : Continuous a := continuous_pi fun k ↦
    (MarkedPlumbingAtlasDefs.plumbingPosition_continuous k.val
      (MarkedPlumbingAtlasDefs.plumbingChain k)).comp
      (continuous_pi fun i ↦
        (((continuous_apply i).comp continuous_subtype_val).comp p.continuous).pow (e i))
  obtain ⟨M, hM⟩ := branch_chart_preserves_affine_track (markedPlumbingBaseChart e) p a ha
    (fun u i k h ↦ markedPlumbingBaseBranches_injective e (p u)
      (congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) h)) (fun _ _ ↦ rfl) y j L
  refine ⟨M, ?_⟩
  rw [hM, mapOfEq_rfl]

/-- Two homeomorphisms that agree up to an equality of target covers agree on underlying points. -/
theorem heq_homeomorph_val {Y : Type} [TopologicalSpace Y]
    {X X' : GaloisCurveCover PrintedReflectionGroup 20} (h : X = X')
    (f : Y ≃ₜ X.puncturedBase) (g : Y ≃ₜ X'.puncturedBase) (hfg : HEq f g) (z : Y) :
    (f z).val = (g z).val := by
  subst h
  cases eq_of_heq hfg
  rfl

/-- The branch points of the printed cover are the slit-chart branch points at the reference.
Source: `markedPrintedCover_marking` and `marked_root_plumbing_selector_reference`, as in
`puncturedMoveAt`. -/
theorem printed_branch_eq_reference : (C₀).branch =
    markedPlumbingBaseBranches markedRootPlumbingExponent
      (markedPlumbingBaseReference markedRootPlumbingExponent) :=
  (congrArg (fun i : PrintedCoverIndex ↦ ((markedPrintedGeometricPrymFamily).cover i).branch)
    (marked_root_plumbing_selector_reference markedRootPlumbingExponent
      (markedPlumbingBaseReference markedRootPlumbingExponent).property)).symm.trans
    (markedPrintedCover_marking (markedRootPlumbingSelector markedRootPlumbingExponent
      (markedPlumbingBaseReference markedRootPlumbingExponent))).2

/-- `referenceMove` is the cover-free slit chart at `referenceSlit` on underlying points. -/
theorem referenceMove_val (z : (C₀).puncturedBase) :
    (referenceMove z).val = ((markedPlumbingBaseChart markedRootPlumbingExponent).move referenceSlit
      ⟨z.val, printed_branch_eq_reference ▸ z.property⟩).val := by
  have hh : HEq referenceMove (puncturedMoveAt referenceSlit) := by
    unfold referenceMove
    first
      | exact eqRec_heq _ _
      | exact cast_heq _ _
      | exact (eqRec_heq_iff_heq).2 HEq.rfl
  exact heq_homeomorph_val centre_eq_referenceSlit referenceMove _ hh z

theorem appendix_base_classes_presentation_aux
    (hconj : ∀ {B : Set (OnePoint ℂ)} (_ : B.Finite) {o : ↥Bᶜ} {b : OnePoint ℂ}
      (L L' : PeripheralLasso B o b),
      IsConj (FundamentalGroup.fromPath ⟦L.loop⟧) (FundamentalGroup.fromPath ⟦L'.loop⟧)) :
    (List.ofFn appendixBaseClasses).reverse.prod = 1 ∧
    (∀ (H : Type) [Group H] (v : Fin 20 → H), (List.ofFn v).reverse.prod = 1 →
      ∃! φ : FundamentalGroup (C₀).puncturedBase appendixBasepoint →* H,
        ∀ j, φ (appendixBaseClasses j) = v j) ∧
    ∀ j, ∃ L : PeripheralLasso (Set.range (C₀).branch) appendixBasepoint ((C₀).branch j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = appendixBaseClasses j := by
  obtain ⟨a, ha⟩ := MarkedFullBaseE2Marking.reference_export_reversed_classes
    MarkedFullBaseE2Marking.reference_export_chart_homotopy
  obtain ⟨hrp, hru⟩ := based_presentation_reverse (exportedRef).gamma (exportedRef).prod_eq
    (exportedRef).universal
  have hcl (j : Fin 20) : ((pathConjEquiv a).trans referenceClassEquiv)
      ((exportedRef).gamma j.rev) = appendixBaseClasses j := by
    change referenceClassEquiv (pathConjHom a ((exportedRef).gamma j.rev)) = _
    rw [show pathConjHom a ((exportedRef).gamma j.rev) = poweredAppendixClasses j from ha j]
    rfl
  have hpres := reversed_presentation_mulEquiv ((pathConjEquiv a).trans referenceClassEquiv)
    (fun j ↦ (exportedRef).gamma j.rev) appendixBaseClasses hcl hrp hru
  refine ⟨hpres.1, hpres.2, fun j ↦ ?_⟩
  obtain ⟨y, _, _, _, _, _, hl⟩ := marked_cover_peripheral_presentation (by omega)
    printedMonodromy_nielsen printedMonodromy_nontrivial printedCoverBase
  obtain ⟨L, -, -⟩ := hl j
  letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  letI : PathConnectedSpace (C₀).puncturedBase :=
    HurwitzPrymRexCover.pathConnectedSpace_compl ℂ (Module.finrank_self ℂ)
      (Set.finite_range (C₀).branch) y
  let L₀ : PeripheralLasso (Set.range (C₀).branch) appendixBasepoint ((C₀).branch j) :=
    L.prefix (PathConnectedSpace.somePath appendixBasepoint y)
  have hb' : (Cref).branch = markedPlumbingBaseBranches markedRootPlumbingExponent referenceSlit :=
    (congrArg GaloisCurveCover.branch centre_eq_referenceSlit).trans
      (markedPrintedCover_marking (markedRootPlumbingSelector markedRootPlumbingExponent
        referenceSlit)).2
  obtain ⟨M, hM⟩ := chart_lasso_push markedRootPlumbingExponent referenceSlit
    printed_branch_eq_reference hb'
    referenceMove
    referenceMove_val appendixBasepoint (centreInfinity referenceParameter)
    (referenceMove.apply_symm_apply _) j L₀
  obtain ⟨P, hP⟩ := powered_appendix_lasso j
  have h1 := hconj (Set.finite_range (Cref).branch) M P
  rw [hM, hP] at h1
  have h2 := MonoidHom.map_isConj (referenceClassEquiv :
    FundamentalGroup (Cref).puncturedBase (centreInfinity referenceParameter) →*
      FundamentalGroup (C₀).puncturedBase appendixBasepoint) h1
  have h3 : referenceClassEquiv (FundamentalGroup.mapOfEq
      ⟨referenceMove, referenceMove.continuous⟩ (referenceMove.apply_symm_apply _)
      (FundamentalGroup.fromPath ⟦L₀.loop⟧)) = FundamentalGroup.fromPath ⟦L₀.loop⟧ :=
    referenceClassEquiv.apply_symm_apply _
  have h4 : IsConj (FundamentalGroup.fromPath ⟦L₀.loop⟧) (appendixBaseClasses j) := by
    rw [← h3]
    exact h2
  exact L₀.conjugate _ h4

/-- Based monodromy is natural under an equivariant map of covers over a map of bases. Source:
Hatcher, Algebraic Topology, §1.3 (lifts of paths through a covering are carried by maps of
coverings), citation not checked against the text; Mathlib
`fundamentalGroupToMulOpposite_apply_mk_eq`. -/
theorem fundamentalGroupToMulOpposite_map {E E' X X' G : Type*} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace X] [TopologicalSpace X'] [Group G] [MulAction G E]
    [MulAction G E'] {p : E → X} {p' : E' → X'} (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G) (Ψ : C(E, E')) (m : C(X, X'))
    (hΨ : ∀ z, p' (Ψ z) = m (p z)) (hG : ∀ (g : G) z, Ψ (g • z) = g • Ψ z) {x : X}
    (s : p ⁻¹' {x}) (s' : p' ⁻¹' {m x}) (hs : Ψ s.1 = s'.1) (γ : FundamentalGroup X x) :
    hp'.fundamentalGroupToMulOpposite s' (FundamentalGroup.map m x γ) =
      hp.fundamentalGroupToMulOpposite s γ := by
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  have hq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) = γ := by rw [hc]
  subst hq
  obtain ⟨Γ, hpΓ, hΓ0⟩ := hp.isCoveringMap.exists_path_lifts c.toContinuousMap s.1
    (c.source.trans s.2.symm)
  have h2 := hp.unop_fundamentalGroupToMulOpposite_smul (e := s)
    (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))
  change _ = (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk c) s : E) at h2
  rw [hp.isCoveringMap.monodromy_eq_apply_one hpΓ hΓ0] at h2
  have hpΓ' : p' ∘ (Ψ.comp Γ) = (c.map m.continuous : C(unitInterval, X')) := by
    funext t
    change p' (Ψ (Γ t)) = m (c t)
    exact (hΨ (Γ t)).trans (congrArg m (congrFun hpΓ t))
  have hΓ'0 : (Ψ.comp Γ) 0 = s'.1 := by
    change Ψ (Γ 0) = s'.1
    rw [hΓ0, hs]
  have hΓ'1 : (Ψ.comp Γ) 1 =
      (hp.fundamentalGroupToMulOpposite s
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))).unop • s'.1 := by
    change Ψ (Γ 1) = _
    rw [← h2, hG, hs]
  have h3 := hp'.fundamentalGroupToMulOpposite_apply_mk_eq hpΓ' hΓ'0 hΓ'1
  exact h3.trans (MulOpposite.op_unop _)

/-- The printed cover and the reference cover are identified by an equivariant homeomorphism of
punctured surfaces over `referenceMove`.
Source: `markedPlumbingTransportedCompactIdentification` at `referenceSlit` (over
`MarkedReferencePrymMotion.move`), the reference agreement `markedPlumbingTransportedFamily_marking`
with `marked_root_plumbing_selector_reference`, the identification at `referenceSlit` from
`marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy` and
`markedPlumbing_simultaneousConjugacy`, and `centre_eq_referenceSlit`. -/
theorem printed_reference_surface_move :
    ∃ Ψ : (C₀).puncturedSurface ≃ₜ (Cref).puncturedSurface,
      (∀ z, (Cref).puncturedMap (Ψ z) = referenceMove ((C₀).puncturedMap z)) ∧
      ∀ (g : PrintedReflectionGroup) z, Ψ (g • z) = g • Ψ z := by
  have hF0 : markedPlumbingTransportedFamily markedRootPlumbingExponent
      marked_root_transported_exponent_pos
      (markedPlumbingSlitReference markedRootPlumbingExponent
        marked_root_transported_exponent_pos) = C₀ :=
    (markedPlumbingTransportedFamily_marking markedRootPlumbingExponent
      marked_root_transported_exponent_pos).1.trans
      (congrArg markedPrintedGeometricPrymFamily.cover
        (marked_root_plumbing_selector_reference markedRootPlumbingExponent
          (markedPlumbingBaseReference markedRootPlumbingExponent).property))
  obtain ⟨I₀, hI₀g, hI₀p⟩ := reference_surface_identification hF0
  obtain ⟨A, E, -, hAg, hEA, hEp, -⟩ := markedPlumbingTransportedCompactIdentification
    markedRootPlumbingExponent marked_root_transported_exponent_pos referenceSlit
  obtain ⟨B, hBp, hBg⟩ := (marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy
    markedRootPlumbingExponent marked_root_transported_exponent_pos).mpr
    (markedPlumbing_simultaneousConjugacy markedRootPlumbingExponent
      marked_root_transported_exponent_pos) referenceSlit
  obtain ⟨I₁, hI₁g, hI₁p⟩ := reference_surface_identification centre_eq_referenceSlit
  refine ⟨I₀.trans (A.trans (B.trans I₁)), fun z ↦ ?_, fun g z ↦ ?_⟩
  · apply Subtype.ext
    change ((Cref).puncturedMap (I₁ (B (A (I₀ z))))).val = _
    refine (hI₁p _).trans ((hBp _).trans ?_)
    refine ((congrArg (markedPlumbingTransportedFamily markedRootPlumbingExponent
      marked_root_transported_exponent_pos referenceSlit).map (hEA (I₀ z)).symm).trans
      (hEp (I₀ z).val)).trans ?_
    refine (congrArg (MarkedReferencePrymMotion.move markedRootPlumbingExponent referenceSlit)
      (hI₀p z)).trans ?_
    exact (referenceMove_val ((C₀).puncturedMap z)).symm
  · change I₁ (B (A (I₀ (g • z)))) = g • I₁ (B (A (I₀ z)))
    exact (congrArg (fun w ↦ I₁ (B (A w))) (hI₀g g z)).trans
      ((congrArg (fun w ↦ I₁ (B w)) (hAg g _)).trans
        ((congrArg (fun w ↦ I₁ w) (hBg g _)).trans (hI₁g g _)))

theorem appendix_sheet_exists_aux :
    ∃ s : (C₀).puncturedMap ⁻¹' {appendixBasepoint},
      ∀ j, (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite s
        (appendixBaseClasses j) = MulOpposite.op ((C₀).root j) := by
  obtain ⟨q, hγ⟩ := MarkedCompactTotal.printed_reference_comparison_path
  obtain ⟨x, hx⟩ := MarkedCompactTotal.reference_appendix_label_marking q hγ
  obtain ⟨Ψ, hΨp, hΨg⟩ := printed_reference_surface_move
  have hΨs (w : (Cref).puncturedSurface) :
      (C₀).puncturedMap (Ψ.symm w) = referenceMove.symm ((Cref).puncturedMap w) := by
    have h := hΨp (Ψ.symm w)
    rw [Ψ.apply_symm_apply] at h
    rw [h, referenceMove.symm_apply_apply]
  have hΨsg (g : PrintedReflectionGroup) (w : (Cref).puncturedSurface) :
      Ψ.symm (g • w) = g • Ψ.symm w := by
    apply Ψ.injective
    rw [Ψ.apply_symm_apply, hΨg, Ψ.apply_symm_apply]
  have hs : (C₀).puncturedMap (Ψ.symm x.1) = appendixBasepoint := by
    rw [hΨs]
    exact congrArg referenceMove.symm x.2
  refine ⟨⟨Ψ.symm x.1, hs⟩, fun j ↦ ?_⟩
  have hroot : (C₀).root j = printedMonodromy j :=
    congrFun (markedPrintedCover_marking printedCoverBase).1 j
  rw [hroot]
  exact (fundamentalGroupToMulOpposite_map (Cref).puncturedMap_isQuotientCoveringMap
    (C₀).puncturedMap_isQuotientCoveringMap ⟨Ψ.symm, Ψ.symm.continuous⟩
    ⟨referenceMove.symm, referenceMove.symm.continuous⟩ hΨs hΨsg x ⟨Ψ.symm x.1, hs⟩ rfl
    (poweredAppendixClasses j)).trans (hx j)

theorem appendix_cells_of_base_sheet_aux
    (B : PeripheralBaseCells (C₀).branch appendixBasepoint appendixBaseClasses)
    (s : (C₀).puncturedMap ⁻¹' {appendixBasepoint})
    (hs : ∀ j, (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite s
      (appendixBaseClasses j) = MulOpposite.op ((C₀).root j)) :
    ∃ A : AppendixCells, A.base = B ∧ A.sheet = s ∧ Function.Injective A.cells.vert ∧
      hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri := by
  obtain ⟨L, hc, hp, h0, hd⟩ :=
    GaloisCurveCover.peripheral_triangles C₀ appendixBasepoint s appendixBaseClasses B
  obtain ⟨he, hv⟩ := GaloisCurveCover.peripheral_lifted_vertices C₀ (by norm_num)
    appendixBasepoint s appendixBaseClasses hs B L hp h0 hd
  let F := liftedDeltaMap (by norm_num : 0 < 20) (C₀).root L
    (GaloisCurveCover.peripheral_lifted_faces C₀ appendixBasepoint s appendixBaseClasses hs B L
      hp h0 hd) he
  have hproj : ∀ ε t, (C₀).map (F.edge ε t) =
      B.base.edge ((edgeSheetEquiv PrintedReflectionGroup 20 ε).1) t := by
    rintro (⟨i, g⟩ | ⟨i, g⟩ | ⟨i, g⟩) t
    · exact (hp (Sum.inl (i, g)) _).trans
        (congrArg (fun f : C(unitInterval, OnePoint ℂ) => f t)
          (B.base.faces (Sum.inl (i, ()))).2.2)
    · exact (hp (Sum.inl (i, g)) _).trans
        (congrArg (fun f : C(unitInterval, OnePoint ℂ) => f t)
          (B.base.faces (Sum.inl (i, ()))).2.1)
    · exact (hp (Sum.inl (i, g)) _).trans
        (congrArg (fun f : C(unitInterval, OnePoint ℂ) => f t)
          (B.base.faces (Sum.inl (i, ()))).1)
  have hdeck : ∀ h ε t, F.edge (hg2_actEdge h ε) t = h • F.edge ε t := by
    intro h ε t
    exact (congrArg (fun f : C(unitInterval, (C₀).C) => f t)
      (lifted_edges_deck L (fun h => ((C₀).holomorphic_action h).continuous) hd h ε)).symm
  have hsk := GaloisCurveCover.peripheral_skeleta C₀ (by norm_num) B.base F hproj hdeck
  have hstart : F.vert (Sum.inl 1) = ((s : (C₀).puncturedSurface) : (C₀).C) :=
    (h0 (Sum.inl (⟨0, by norm_num⟩, 1))).trans (one_smul _ _)
  refine ⟨⟨B, s, hs, F, hstart, hproj, hp, fun g ε ↦ ?_⟩, rfl, rfl, hv, ?_⟩
  · ext t
    exact (hdeck g ε t).symm
  · change hg8_Cells (hg8_skel1 F) hg8_bd L
    rw [hsk.2]
    exact hc

theorem appendix_cells_nonempty_aux
    (hpres : (List.ofFn appendixBaseClasses).reverse.prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin 20 → H), (List.ofFn v).reverse.prod = 1 →
        ∃! φ : FundamentalGroup (C₀).puncturedBase appendixBasepoint →* H,
          ∀ j, φ (appendixBaseClasses j) = v j) ∧
      ∀ j, ∃ L : PeripheralLasso (Set.range (C₀).branch) appendixBasepoint ((C₀).branch j),
        FundamentalGroup.fromPath ⟦L.loop⟧ = appendixBaseClasses j)
    (hsheet : ∃ s : (C₀).puncturedMap ⁻¹' {appendixBasepoint},
      ∀ j, (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite s
        (appendixBaseClasses j) = MulOpposite.op ((C₀).root j))
    (hlift : ∀ (B : PeripheralBaseCells (C₀).branch appendixBasepoint appendixBaseClasses)
      (s : (C₀).puncturedMap ⁻¹' {appendixBasepoint}),
      (∀ j, (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite s
        (appendixBaseClasses j) = MulOpposite.op ((C₀).root j)) →
      ∃ A : AppendixCells, A.base = B ∧ A.sheet = s ∧ Function.Injective A.cells.vert ∧
        hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    Nonempty AppendixCells := by
  obtain ⟨hp, hu, hl⟩ := hpres
  obtain ⟨B⟩ := peripheral_base_cells_aux (by norm_num) (C₀).branch (C₀).branch_injective
    appendixBasepoint appendixBaseClasses hp hu hl
  obtain ⟨s, hs⟩ := hsheet
  obtain ⟨A, -⟩ := hlift B s hs
  exact ⟨A⟩

private theorem appendix_vertex_sheet (A : AppendixCells) (g : PrintedReflectionGroup) :
    A.cells.vert (Sum.inl g) = g • ((A.sheet : (C₀).puncturedSurface) : (C₀).C) := by
  let ε : hg2_Edge PrintedReflectionGroup 20 := Sum.inl (0, 1)
  have h := congrArg (fun f : C(unitInterval, (C₀).C) ↦ f 0) (A.deck g ε)
  change g • A.cells.edge ε 0 = A.cells.edge (hg2_actEdge g ε) 0 at h
  rw [(A.cells.ends ε).1, (A.cells.ends (hg2_actEdge g ε)).1] at h
  change g • A.cells.vert (Sum.inl 1) = A.cells.vert (Sum.inl (g * 1)) at h
  rw [A.starts, mul_one] at h
  exact h.symm

private theorem appendix_triangle_start (A : AppendixCells)
    (τ : hg2_Tri PrintedReflectionGroup 20) :
    A.cells.tri τ (StdSimplex.single 0) = (triangleSheetEquiv PrintedReflectionGroup 20 τ).2 •
      ((A.sheet : (C₀).puncturedSurface) : (C₀).C) := by
  have h := congrArg (fun f : C(unitInterval, (C₀).C) ↦ f 0) (A.cells.faces τ).2.2
  rw [(hg5_face_vertex _).1, (A.cells.ends _).1] at h
  rcases τ with ⟨i, g⟩ | ⟨i, g⟩ <;> exact h.trans (appendix_vertex_sheet A g)

private theorem appendix_delta_eq_of_tri
    (F F' : hg8_DeltaMap (C₀).root (C₀).C) (htri : F.tri = F'.tri) : F = F' := by
  have hedge : F.edge = F'.edge := by
    funext ε
    rcases ε with ⟨i, g⟩ | ⟨i, g⟩ | ⟨i, g⟩
    · exact ((F.faces (Sum.inl (i, g))).2.2).symm.trans
        ((congrArg (fun L ↦ hg5_face (L (Sum.inl (i, g))) 2) htri).trans
          (F'.faces (Sum.inl (i, g))).2.2)
    · exact ((F.faces (Sum.inl (i, g))).2.1).symm.trans
        ((congrArg (fun L ↦ hg5_face (L (Sum.inl (i, g))) 1) htri).trans
          (F'.faces (Sum.inl (i, g))).2.1)
    · exact ((F.faces (Sum.inl (i, g))).1).symm.trans
        ((congrArg (fun L ↦ hg5_face (L (Sum.inl (i, g))) 0) htri).trans
          (F'.faces (Sum.inl (i, g))).1)
  have hvert : F.vert = F'.vert := by
    funext v
    obtain ⟨ε, rfl | rfl⟩ := vertex_on_edge (by norm_num) (C₀).root v
    · exact (F.ends ε).1.symm.trans
        ((congrArg (fun f : C(unitInterval, (C₀).C) ↦ f 0) (congrFun hedge ε)).trans
          (F'.ends ε).1)
    · exact (F.ends ε).2.symm.trans
        ((congrArg (fun f : C(unitInterval, (C₀).C) ↦ f 1) (congrFun hedge ε)).trans
          (F'.ends ε).2)
  cases F
  cases F'
  simp only at htri hedge hvert
  subst_vars
  rfl

set_option maxHeartbeats 400000 in
theorem appendix_cells_unique_aux (A A' : AppendixCells) (hb : A.base = A'.base)
    (hs : HEq A.sheet A'.sheet) : HEq A.cells A'.cells := by
  apply heq_of_eq
  apply appendix_delta_eq_of_tri
  funext τ
  refine (C₀).lift_unique_dense hg5_P hg5_P_preconnected hg5_P_dense
    (A.cells.tri τ) (A'.cells.tri τ) ?_ ?_ (StdSimplex.single 0) hg5_single0_mem_P ?_
  · intro a
    rw [A.projects_tri, A'.projects_tri, hb]
  · intro a ha
    rw [A.projects_tri]
    exact A.base.interior_avoid _ _ ha
  · rw [appendix_triangle_start, appendix_triangle_start, eq_of_heq hs]

theorem appendix_cells_attachments_aux (A : AppendixCells)
    (hlift : ∀ (B : PeripheralBaseCells (C₀).branch appendixBasepoint appendixBaseClasses)
      (s : (C₀).puncturedMap ⁻¹' {appendixBasepoint}),
      (∀ j, (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite s
        (appendixBaseClasses j) = MulOpposite.op ((C₀).root j)) →
      ∃ A : AppendixCells, A.base = B ∧ A.sheet = s ∧ Function.Injective A.cells.vert ∧
        hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hunique : ∀ (A A' : AppendixCells), A.base = A'.base → HEq A.sheet A'.sheet →
      HEq A.cells A'.cells) :
    Function.Injective A.cells.vert ∧
      hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
        hg8_Iends (hg8_edge1 A.cells) ∧
      hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri := by
  obtain ⟨A₀, hb, hs, hv, ht⟩ := hlift A.base A.sheet A.monodromy
  have hc : A₀.cells = A.cells := eq_of_heq (hunique A₀ A hb (heq_of_eq hs))
  refine ⟨?_, GaloisCurveCover.peripheral_edge_cells C₀ (by norm_num) appendixBasepoint
    appendixBaseClasses A.base A.cells A.projects
    (fun h ε t ↦ (congrArg (fun f : C(unitInterval, (C₀).C) ↦ f t) (A.deck h ε)).symm), ?_⟩
  · rw [← hc]
    exact hv
  · rw [← hc]
    exact ht

set_option maxHeartbeats 400000 in
private theorem appendix_central_sheet (A A' : AppendixCells) :
    ∃ g : PrintedReflectionGroup, (∀ k, g * k = k * g) ∧
      ((A'.sheet : (C₀).puncturedSurface) : (C₀).C) =
        g • ((A.sheet : (C₀).puncturedSurface) : (C₀).C) := by
  let cov := (C₀).puncturedMap_isQuotientCoveringMap
  obtain ⟨g, hg⟩ := cov.exists_toPermFiber_eq A.sheet A'.sheet
  refine ⟨g, ?_, ?_⟩
  · have hroot (j : Fin 20) : Commute g ((C₀).root j) := by
      have h := A'.monodromy j
      change cov.fundamentalGroupToMulOpposite A'.sheet (appendixBaseClasses j) = _ at h
      rw [← hg, cov.fundamentalGroupToMulOpposite_toPermFiber, A.monodromy,
        MulOpposite.unop_op] at h
      have h' := congrArg (fun v : PrintedReflectionGroupᵐᵒᵖ ↦ v.unop * g) h
      change g * (C₀).root j = (C₀).root j * g
      simpa only [MulOpposite.unop_op, mul_assoc, inv_mul_cancel, mul_one] using h'
    intro k
    have hk : k ∈ Subgroup.closure (Set.range (C₀).root) := by
      have hgen : Subgroup.closure (Set.range (C₀).root) = ⊤ :=
        (printedMatrix_nielsen (markedPrintedGeometricPrymFamily.nielsen printedCoverBase)).2
      rw [hgen]
      exact Subgroup.mem_top k
    change Commute g k
    induction hk using Subgroup.closure_induction with
    | mem k hk =>
      obtain ⟨j, rfl⟩ := hk
      exact hroot j
    | one => exact Commute.one_right g
    | mul x y _ _ hx hy => exact hx.mul_right hy
    | inv x _ hx => exact hx.inv_right
  · have h := congrArg Subtype.val hg
    rw [cov.toPermFiber_apply_apply_coe] at h
    exact (congrArg Subtype.val h).symm

set_option maxHeartbeats 400000 in
private theorem appendix_translated_edge (A A' : AppendixCells) (hb : A.base = A'.base)
    (g : PrintedReflectionGroup) (hg : ∀ k, g * k = k * g)
    (hs : ((A'.sheet : (C₀).puncturedSurface) : (C₀).C) =
      g • ((A.sheet : (C₀).puncturedSurface) : (C₀).C)) (ε : hg2_Edge PrintedReflectionGroup 20) :
    A'.cells.edge ε = A.cells.edge (hg2_actEdge g ε) := by
  let m : C((C₀).C, (C₀).C) := ⟨fun x ↦ g • x, ((C₀).holomorphic_action g).continuous⟩
  have htri (τ : hg2_Tri PrintedReflectionGroup 20) :
      A'.cells.tri τ = m.comp (A.cells.tri τ) := by
    refine (C₀).lift_unique_dense hg5_P hg5_P_preconnected hg5_P_dense
      (A'.cells.tri τ) (m.comp (A.cells.tri τ)) ?_ ?_
      (StdSimplex.single 0) hg5_single0_mem_P ?_
    · intro a
      change (C₀).map (A'.cells.tri τ a) = (C₀).map (g • A.cells.tri τ a)
      rw [(C₀).galois.1, A'.projects_tri, A.projects_tri, hb]
    · intro a ha
      rw [A'.projects_tri]
      exact A'.base.interior_avoid _ _ ha
    · change A'.cells.tri τ (StdSimplex.single 0) = g • A.cells.tri τ (StdSimplex.single 0)
      rw [appendix_triangle_start, appendix_triangle_start, hs, ← mul_smul, ← mul_smul, hg]
  have face (τ : hg2_Tri PrintedReflectionGroup 20) (i : Fin 3) :
      hg5_face (A'.cells.tri τ) i = m.comp (hg5_face (A.cells.tri τ) i) := by
    rw [htri]
    ext t
    rfl
  rw [← A.deck]
  change A'.cells.edge ε = m.comp (A.cells.edge ε)
  rcases ε with ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩
  · exact ((A'.cells.faces (Sum.inl (i, k))).2.2).symm.trans
      ((face (Sum.inl (i, k)) 2).trans
        (congrArg m.comp (A.cells.faces (Sum.inl (i, k))).2.2))
  · exact ((A'.cells.faces (Sum.inl (i, k))).2.1).symm.trans
      ((face (Sum.inl (i, k)) 1).trans
        (congrArg m.comp (A.cells.faces (Sum.inl (i, k))).2.1))
  · exact ((A'.cells.faces (Sum.inl (i, k))).1).symm.trans
      ((face (Sum.inl (i, k)) 0).trans
        (congrArg m.comp (A.cells.faces (Sum.inl (i, k))).1))

set_option maxHeartbeats 400000 in
private theorem appendix_translated_homology (A A' : AppendixCells) (g : PrintedReflectionGroup)
    (hedge : ∀ ε, A'.cells.edge ε = A.cells.edge (hg2_actEdge g ε))
    (z : hg2_H1 ℤ (C₀).root) :
    hg8_H1map A'.cells z = hg8_H1map A.cells (hg2_H1act ℤ (C₀).root g z) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  let w' : LinearMap.ker (hg2_bd1 ℤ (C₀).root) :=
    ⟨hg2_chainAct1 ℤ g w.1, by
      rw [LinearMap.mem_ker, hg2_bd1_act, LinearMap.mem_ker.mp w.2, map_zero]⟩
  have hc : hg8_cycle1 A'.cells w = hg8_cycle1 A.cells w' := by
    apply Subtype.ext
    change hg5_chain1 A'.cells.edge w.1 = hg5_chain1 A.cells.edge (hg2_chainAct1 ℤ g w.1)
    simp only [hedge, hg2_chainAct1, Finsupp.lmapDomain_apply, hg5_chain1,
      Finsupp.linearCombination_mapDomain]
    rfl
  change _ = hg8_H1map A.cells (Submodule.Quotient.mk w')
  exact congrArg
    ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass hc

set_option maxHeartbeats 400000 in
private theorem appendix_central_mulVec (g : PrintedReflectionGroup) (hg : ∀ k, g * k = k * g) :
    ∃ u : ParabolicKˣ, ∀ v : Fin 6 → ParabolicK,
      printedParabolicRepresentation g *ᵥ v = (u : ParabolicK) • v := by
  obtain ⟨n, hn⟩ := PrintedCentralFactorScalar.printedRepresentation_central g hg
  have hω : (g34b_ω : ParabolicK) ≠ 0 := by
    intro h
    have h' := congrArg hp_embed h
    rw [parabolic_embedding_omega, map_zero] at h'
    have hq := g34h_omega_sq_add
    rw [h'] at hq
    norm_num at hq
  let u := Units.mk0 ((-g34b_ω : ParabolicK) ^ n) (pow_ne_zero _ (neg_ne_zero.mpr hω))
  refine ⟨u, fun v ↦ funext fun k ↦ hp_embed.injective ?_⟩
  have h := DFunLike.congr_fun hn (fun j ↦ hp_embed (v j))
  rw [printedRepresentation_apply] at h
  change hp_embed ((printedParabolicRepresentation g *ᵥ v) k) =
    hp_embed (((-g34b_ω : ParabolicK) ^ n) * v k)
  have he : (fun j ↦ hp_embed ((printedParabolicRepresentation g *ᵥ v) j)) =
      printedMatrix g *ᵥ (fun j ↦ hp_embed (v j)) := by
    have hm : (printedParabolicRepresentation g).map hp_embed = printedMatrix g :=
      printedParabolicRepresentation_evaluation g
    funext j
    rw [RingHom.map_mulVec, hm]
    rfl
  rw [congrFun he k, map_mul, map_pow, map_neg, parabolic_embedding_omega]
  exact congrFun h k

set_option maxHeartbeats 400000 in
private theorem appendix_translated_coordinates (A A' : AppendixCells) (hb : A.base = A'.base)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hv' : Function.Injective A'.cells.vert)
    (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
      hg8_Iends (hg8_edge1 A'.cells))
    (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri)
    (g : PrintedReflectionGroup) (hg : ∀ k, g * k = k * g)
    (hs : ((A'.sheet : (C₀).puncturedSurface) : (C₀).C) =
      g • ((A.sheet : (C₀).puncturedSurface) : (C₀).C))
    (a : ParabolicK)
    (hu : ∀ v : Fin 6 → ParabolicK, printedParabolicRepresentation g *ᵥ v = a • v) :
    ∀ x, A'.coordinatesOf hv' he' ht' x = a • A.coordinatesOf hv he ht x := by
  intro x
  let hD := markedPrintedGeometricPrymFamily.nielsen printedCoverBase
  let geom := printedFactorCellularEquiv C₀ hD A.cells hv he ht A.deck
  let geom' := printedFactorCellularEquiv C₀ hD A'.cells hv' he' ht' A'.deck
  let cell := printedTupleCellularEquiv printedCoverBase (C₀).root
    (markedPrintedCover_root_eq printedCoverBase)
  let rest := (cell.symm.trans (parabolicTupleEqEquiv
    printedCoverParabolicTuple_base)).trans printedParabolicBasis.equivFun
  have hgeom : geom' x = a • geom x := by
    apply printedRootCharacter_injective (C₀).root (printedMatrix_nielsen hD).1
    apply LinearMap.ext
    intro z
    have hz := appendix_translated_homology A A' g (appendix_translated_edge A A' hb g hg hs) z
    have h₁ := DFunLike.congr_fun
      (printedFactorCellularEquiv_character C₀ hD A'.cells hv' he' ht' A'.deck x) z
    have h₂ := DFunLike.congr_fun
      (printedFactorCellularEquiv_character C₀ hD A.cells hv he ht A.deck x)
        (hg2_H1act ℤ (C₀).root g z)
    change printedRootCharacter (C₀).root (geom' x) z = _ at h₁
    change printedRootCharacter (C₀).root (geom x) (hg2_H1act ℤ (C₀).root g z) = _ at h₂
    have hchars : (printedCurveFactor C₀).cellularKCharacters C₀ A'.cells hv' he' ht' x z =
        (printedCurveFactor C₀).cellularKCharacters C₀ A.cells hv he ht x
          (hg2_H1act ℤ (C₀).root g z) := by
      apply QuadraticAlgebra.ext <;>
        exact congrArg (fun w ↦ singularH1Characters
          (TopCat.of (C₀).C) ((printedCurveFactor C₀).toSingularH1 C₀ _) w) hz
    rw [h₁, hchars, ← h₂, map_smul, LinearMap.smul_apply]
    change printedRootFunctional (equivariantCellularCharacters printedParabolicRepresentation
      (C₀).root (geom x) (hg2_H1act ℤ (C₀).root g z)) =
        a • printedRootFunctional
          (equivariantCellularCharacters printedParabolicRepresentation (C₀).root (geom x) z)
    rw [equivariantCellularCharacters_act, hu, map_smul]
  change rest (geom' x) = a • rest (geom x)
  rw [hgeom, map_smul]

set_option maxHeartbeats 400000 in
theorem appendix_cells_coordinates_central_aux (A A' : AppendixCells) (hb : A.base = A'.base)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hv' : Function.Injective A'.cells.vert)
    (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
      hg8_Iends (hg8_edge1 A'.cells))
    (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri) :
    ∃ u : ParabolicKˣ, ∀ x,
      A'.coordinatesOf hv' he' ht' x = (u : ParabolicK) • A.coordinatesOf hv he ht x := by
  obtain ⟨g, hg, hs⟩ := appendix_central_sheet A A'
  obtain ⟨u, hu⟩ := appendix_central_mulVec g hg
  exact ⟨u, appendix_translated_coordinates A A' hb hv he ht hv' he' ht' g hg hs u hu⟩

set_option maxHeartbeats 400000 in
/-- Agreement of the cellular-to-singular homology maps gives agreement of the
explicit Appendix A coordinates.
Source: `printedFactorCellularEquiv_character` and `printedRootCharacter_injective`. -/
theorem appendix_coordinates_of_homology_agreement (A A' : AppendixCells)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hv' : Function.Injective A'.cells.vert)
    (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
      hg8_Iends (hg8_edge1 A'.cells))
    (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri)
    (hH1 : ∀ z, hg8_H1map A'.cells z = hg8_H1map A.cells z) :
    A'.coordinatesOf hv' he' ht' = A.coordinatesOf hv he ht := by
  apply LinearEquiv.ext
  intro x
  let hD := markedPrintedGeometricPrymFamily.nielsen printedCoverBase
  let geom := printedFactorCellularEquiv C₀ hD A.cells hv he ht A.deck
  let geom' := printedFactorCellularEquiv C₀ hD A'.cells hv' he' ht' A'.deck
  let cell := printedTupleCellularEquiv printedCoverBase (C₀).root
    (markedPrintedCover_root_eq printedCoverBase)
  let rest := (cell.symm.trans (parabolicTupleEqEquiv
    printedCoverParabolicTuple_base)).trans printedParabolicBasis.equivFun
  have hgeom : geom' x = geom x := by
    apply printedRootCharacter_injective (C₀).root (printedMatrix_nielsen hD).1
    apply LinearMap.ext
    intro z
    have h₁ := DFunLike.congr_fun
      (printedFactorCellularEquiv_character C₀ hD A'.cells hv' he' ht' A'.deck x) z
    have h₂ := DFunLike.congr_fun
      (printedFactorCellularEquiv_character C₀ hD A.cells hv he ht A.deck x) z
    change printedRootCharacter (C₀).root (geom' x) z = _ at h₁
    change printedRootCharacter (C₀).root (geom x) z = _ at h₂
    rw [h₁, h₂]
    apply QuadraticAlgebra.ext <;>
      exact congrArg (fun w ↦ singularH1Characters
        (TopCat.of (C₀).C) ((printedCurveFactor C₀).toSingularH1 C₀ _) w) (hH1 z)
  change rest (geom' x) = rest (geom x)
  rw [hgeom]

#print axioms appendix_coordinates_of_homology_agreement

theorem appendix_cells_coordinates_base_indep_aux (A A' : AppendixCells)
    (hs : HEq A.sheet A'.sheet)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hv' : Function.Injective A'.cells.vert)
    (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
      hg8_Iends (hg8_edge1 A'.cells))
    (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri) :
    A'.coordinatesOf hv' he' ht' = A.coordinatesOf hv he ht := by
  apply appendix_coordinates_of_homology_agreement A A' hv he ht hv' he' ht'
  intro z
  obtain ⟨w, hw, c, hc, rfl⟩ :=
    AppendixClosedLiftWordSpan.appendix_cellular_class_closed_word A z
  obtain ⟨β, lift, loop, hβ, hlift, hloop, _⟩ :=
    AppendixClosedLiftWord.appendix_closed_word_path_chain A w hw
  have hsheet := eq_of_heq hs
  have hw' : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A'.sheet
      (AppendixClosedLiftWord.wordClass w) = 1 := by
    rw [← hsheet]
    exact hw
  let lift' : Path (A'.sheet : (C₀).puncturedSurface) A'.sheet :=
    lift.cast (congrArg Subtype.val hsheet.symm) (congrArg Subtype.val hsheet.symm)
  exact (AppendixClosedLiftWord.appendix_closed_word_representative A' w hw' β hβ
    lift' hlift loop hloop c hc).trans
      (AppendixClosedLiftWord.appendix_closed_word_representative A w hw β hβ
        lift hlift loop hloop c hc).symm

theorem appendix_cells_coordinates_unit_aux (A A' : AppendixCells)
    (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (hv' : Function.Injective A'.cells.vert)
    (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
      hg8_Iends (hg8_edge1 A'.cells))
    (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri)
    (hcentral : ∀ (A A' : AppendixCells), A.base = A'.base →
      ∀ (hv : Function.Injective A.cells.vert)
        (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
          hg8_Iends (hg8_edge1 A.cells))
        (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
        (hv' : Function.Injective A'.cells.vert)
        (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
          hg8_Iends (hg8_edge1 A'.cells))
        (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri),
        ∃ u : ParabolicKˣ, ∀ x,
          A'.coordinatesOf hv' he' ht' x = (u : ParabolicK) • A.coordinatesOf hv he ht x)
    (hindep : ∀ (A A' : AppendixCells), HEq A.sheet A'.sheet →
      ∀ (hv : Function.Injective A.cells.vert)
        (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
          hg8_Iends (hg8_edge1 A.cells))
        (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
        (hv' : Function.Injective A'.cells.vert)
        (he' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A'.cells : Set (hg8_skel1 A'.cells))
          hg8_Iends (hg8_edge1 A'.cells))
        (ht' : hg8_Cells (hg8_skel1 A'.cells) hg8_bd A'.cells.tri),
        A'.coordinatesOf hv' he' ht' = A.coordinatesOf hv he ht)
    (hlift : ∀ (B : PeripheralBaseCells (C₀).branch appendixBasepoint appendixBaseClasses)
      (s : (C₀).puncturedMap ⁻¹' {appendixBasepoint}),
      (∀ j, (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite s
        (appendixBaseClasses j) = MulOpposite.op ((C₀).root j)) →
      ∃ A : AppendixCells, A.base = B ∧ A.sheet = s ∧ Function.Injective A.cells.vert ∧
        hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ∃ u : ParabolicKˣ, ∀ x,
      A'.coordinatesOf hv' he' ht' x = (u : ParabolicK) • A.coordinatesOf hv he ht x := by
  obtain ⟨A'', hb, hs, hv'', ht''⟩ := hlift A'.base A.sheet A.monodromy
  have he'' : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A''.cells : Set (hg8_skel1 A''.cells))
      hg8_Iends (hg8_edge1 A''.cells) :=
    GaloisCurveCover.peripheral_edge_cells C₀ (by norm_num) appendixBasepoint
      appendixBaseClasses A''.base A''.cells A''.projects
      (fun h ε t ↦ (congrArg (fun f : C(unitInterval, (C₀).C) ↦ f t) (A''.deck h ε)).symm)
  obtain ⟨u, hu⟩ := hcentral A'' A' hb hv'' he'' ht'' hv' he' ht'
  have h2 := hindep A A'' (heq_of_eq hs.symm) hv he ht hv'' he'' ht''
  exact ⟨u, fun x ↦ by rw [hu, h2]⟩

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
