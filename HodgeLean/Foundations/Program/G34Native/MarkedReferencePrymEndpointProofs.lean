module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointDefs

import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedSlots
import HodgeLean.Foundations.Program.G34Native.RelativePrymVHSComparison
import HodgeLean.Foundations.Program.G34Native.SaturatedProjectorHodge
import HodgeLean.Foundations.Program.PrymFamilyB4Action
import all HodgeLean.Foundations.Program.G34Native.MarkedPlumbingPositiveChartProofs
import all HodgeLean.Foundations.Program.G34Native.CompactChartContinuationConsumer

@[expose] public section

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.WeilHermitian HodgeBlocks
open scoped UpperHalfPlane TensorProduct
open Set
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open HodgeLean.Foundations.Library.Families
namespace HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover)

local notation "e" => markedRootPlumbingExponent
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "Data" => MarkedDiagonalIntegralData (markedRootPlumbingChart e) (markedRootPlumbingSelector e)

local notation "C(" a ")" => (GeometricPrymFamily.cover Geo a)
local notation "B(" a ")" => (GeometricPrymFamily.factor Geo a)

private theorem endpointExponentPos : ∀ j, 0 < markedRootPlumbingExponent j := by
  decide +kernel

private abbrev PrintedCover := GaloisCurveCover PrintedReflectionGroup 20

private abbrev BasedLoops (C : PrintedCover) :=
  Σ y : C.puncturedBase, Fin 20 → FundamentalGroup C.puncturedBase y

private def movedLoops {C D : PrintedCover}
    (m : C.puncturedBase ≃ₜ D.puncturedBase) (r : BasedLoops C) : BasedLoops D :=
  ⟨m r.1, fun j ↦ FundamentalGroup.map ⟨m, m.continuous⟩ r.1 (r.2 j)⟩

private theorem movedLoops_retarget {C C' D : PrintedCover} (h : C = C')
    (m : C.puncturedBase ≃ₜ D.puncturedBase) (n : C'.puncturedBase ≃ₜ D.puncturedBase)
    (hm : ∀ z w, z.val = w.val → (m z).val = (n w).val) (r : BasedLoops C') :
    movedLoops m (h.symm ▸ r) = movedLoops n r := by
  cases h
  have he : m = n := Homeomorph.ext fun z ↦ Subtype.ext (hm z z rfl)
  rw [he]

private theorem chartMove_value {β : Type} [TopologicalSpace β]
    {a b : β → Fin 20 → OnePoint ℂ} {r t : β}
    (h : a = b) (T : BranchConfigurationChart a r)
    (z : ↥(Set.range (b r))ᶜ) (w : ↥(Set.range (a r))ᶜ) (hw : z.val = w.val) :
    (((h ▸ T : BranchConfigurationChart b r).move t) z).val = (T.move t w).val := by
  cases h
  cases Subtype.ext hw
  rfl

private theorem retainedLoops_cast {C D : PrintedCover} (h : C = D)
    {P : ∀ b y, (Fin 20 → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop}
    (R : NielsenPeripheralCoverExport.RetainsData C P) :
    (⟨(h ▸ R : NielsenPeripheralCoverExport.RetainsData D P).y,
      (h ▸ R : NielsenPeripheralCoverExport.RetainsData D P).gamma⟩ : BasedLoops D) =
        (h ▸ (⟨R.y, R.gamma⟩ : BasedLoops C)) := by
  cases h
  rfl

set_option maxHeartbeats 400000 in
private theorem selectedRetained_movedLoops
    (t : marked_smoothing_domain (markedRootPlumbingChart e)) :
    let S := markedPlumbingSelectedRetained e endpointExponentPos t
    let R := markedPlumbingReferenceCoverData
    (⟨S.y, S.gamma⟩ : BasedLoops (C(markedRootPlumbingSelector e t))) =
      movedLoops (puncturedMove t) ⟨R.y, R.gamma⟩ := by
  intro S R
  let he := endpointExponentPos
  let r := markedPlumbingSlitReference e he
  let E := (markedPlumbingPositiveChart e he).move t
  have hs : markedPlumbingSelectedCover e he r = markedPrintedCover printedCoverBase :=
    congrArg markedPrintedCover
      (marked_root_plumbing_selector_reference e (markedPlumbingBaseReference e).property)
  have ht : (fun u ↦ (markedPlumbingSelectedCover e he u).branch) =
      markedPlumbingBaseBranches e := funext branch_cover
  have hmove (z : (markedPlumbingSelectedCover e he r).puncturedBase)
      (w : (markedPrintedCover printedCoverBase).puncturedBase) (hw : z.val = w.val) :
      (E z).val = (puncturedMove t w).val := by
    change ((((ht.symm ▸ markedPlumbingBaseChart e :
      BranchConfigurationChart (fun u ↦ (markedPlumbingSelectedCover e he u).branch) r).move t)
      z).val) = MarkedReferencePrymMotion.move e t w.val
    let w' : ↥(Set.range (markedPlumbingBaseBranches e r))ᶜ :=
      ⟨z.val, (congrFun ht r) ▸ z.property⟩
    calc
      _ = ((markedPlumbingBaseChart e).move t w').val :=
        chartMove_value ht.symm (markedPlumbingBaseChart e) z w' rfl
      _ = MarkedReferencePrymMotion.move e t w.val := by
        rw [← hw] <;> rfl
  have hb₀ := marked_plumbing_retained_chart_basis e he t
  change (⟨S.y, S.gamma⟩ : BasedLoops (C(markedRootPlumbingSelector e t))) =
    movedLoops E (⟨(hs.symm ▸ R : NielsenPeripheralCoverExport.RetainsData _ _).y,
      (hs.symm ▸ R : NielsenPeripheralCoverExport.RetainsData _ _).gamma⟩) at hb₀
  rw [retainedLoops_cast] at hb₀
  exact hb₀.trans (movedLoops_retarget hs E (puncturedMove t) hmove ⟨R.y, R.gamma⟩)

set_option maxHeartbeats 400000 in
theorem marked_reference_prym_based_match_aux
    (D : Data) : MatchingMonodromy D := by
  let R := markedPlumbingReferenceCoverData
  refine ⟨R.y, R.x, R.gamma, R.prod_eq, R.universal, R.presentation, fun u ↦ ?_⟩
  let t := MarkedReferencePrymMotion.path e (anchor D) u
  let S := markedPlumbingSelectedRetained e endpointExponentPos t
  let C := C(markedRootPlumbingSelector e t)
  let refMono := (markedPrintedCover printedCoverBase).puncturedMap_isQuotientCoveringMap
  let labelsAgree (r : BasedLoops C) : Prop :=
    ∃ z : C.puncturedMap ⁻¹' {r.1}, ∀ j,
      refMono.fundamentalGroupToMulOpposite R.x (R.gamma j) =
      C.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite z (r.2 j)
  change labelsAgree (movedLoops (puncturedMove t) ⟨R.y, R.gamma⟩)
  rw [← selectedRetained_movedLoops t]
  refine ⟨S.x, fun j ↦ (R.monodromy j).trans ?_⟩
  exact (congrArg MulOpposite.op
    ((congrFun (markedPrintedCover_marking printedCoverBase).1 j.rev).trans
      (congrFun (markedPrintedCover_marking (markedRootPlumbingSelector e t)).1 j.rev).symm)).trans
        (S.monodromy j).symm

private abbrev DeckMove (C D : PrintedCover) :=
  {E : C.C ≃ₜ D.C // ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x}

set_option maxHeartbeats 400000 in
private theorem cancelInitialMark
    {C A B A' B' : PrintedCover} (ha : A = A') (hb : B = B')
    (first : C.C ≃ₜ A.C) (last : C.C ≃ₜ B.C)
    (m : DeckMove A' B')
    (hm : b6m_H1Equiv m.val =
      b6m_H1Equiv (ha ▸ hb ▸ (first.symm.trans last) : A'.C ≃ₜ B'.C)) :
    b6m_H1Equiv (first.trans (ha.symm ▸ hb.symm ▸ m : DeckMove A B).val) =
      b6m_H1Equiv last := by
  cases ha
  cases hb
  simp only [← b6m_H1Equiv_trans_aux, hm, ← b6m_H1Equiv_symm_aux]
  ext z
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

open HodgeLean.Foundations.Library.Hurwitz (TopologicalCoverFamily)

set_option maxHeartbeats 400000 in
private theorem compactMove_realizing_homology
    (K : TopologicalCoverFamily centreCover) (walks : HasWalks (compactDeck K))
    {a b : boundary_punctured 17} (walk : CompactChartWalk K.projection a b) :
    b6m_H1Equiv (compactMove K walks (pathClass walk)) =
      b6m_H1Equiv (((K.fibre a).trans (fibreMove walk)).trans (K.fibre b).symm) := by
  let left := b6m_H1Equiv (K.fibre a)
  let right := b6m_H1Equiv (K.fibre b).symm
  have hh := chartWalk_homotopy_invariant (compactProducts K)
    (selectedWalk walks (pathClass walk)) walk (selectedWalk_path walks (pathClass walk))
  unfold compactMove
  simp only [← b6m_H1Equiv_trans_aux]
  exact congrArg (fun T ↦ (left.trans T).trans right) hh

set_option maxHeartbeats 400000 in
private theorem continuedHomology
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁)
    (hwalk : RealizesInteriorMove hcover hmono D₀ D₁ hr₀ hr₁ h₀ h₁) :
    let E := continuedLift hcover hmono walks D₀ D₁ hr₀ hr₁ h₀ h₁ hwalk
    b6m_H1Equiv E.val = b6m_H1Equiv (endpointLift D₁ h₁).val := by
  intro E
  let K := printedCommonWindowFamily hcover hmono
  let p := overlapPath hwalk
  let walk := Classical.choose hwalk
  have hreal := Classical.choose_spec hwalk
  have hm : b6m_H1Equiv (compactMove K walks p) =
      b6m_H1Equiv (interiorMove D₀ D₁ hr₀ hr₁ h₀ h₁) :=
    (compactMove_realizing_homology K walks walk).trans (congrArg b6m_H1Equiv hreal)
  exact cancelInitialMark (centre_eq D₀ hr₀).symm (centre_eq D₁ hr₁).symm
    (endpointLift D₀ h₀).val (endpointLift D₁ h₁).val
    ⟨compactMove K walks p, (compactMove_continuation_laws K walks).2.2 p⟩ hm

set_option maxHeartbeats 400000 in
private theorem factorMark_of_homology {a b : PrintedCoverIndex}
    (E E' : DeckMove C(a) C(b))
    (he : b6m_H1Equiv E.val = b6m_H1Equiv E'.val)
    (u : (B(a)).lattice C(a)) :
    MarkedReferencePrymMotion.factorMark (a := a) (b := b) E.val E.property u =
      MarkedReferencePrymMotion.factorMark (a := a) (b := b) E'.val E'.property u := by
  apply Subtype.ext
  change retainedCoverPeriodMark (C := C(a)) (D := C(b)) E.val u.val =
    retainedCoverPeriodMark (C := C(a)) (D := C(b)) E'.val u.val
  exact congrArg (fun H ↦ (b6m_period_comparison (C(b)).C).choose
    (H ((b6m_period_comparison (C(a)).C).choose.symm u.val))) he

set_option maxHeartbeats 400000 in
theorem marked_reference_prym_compact_overlap_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (D₀ D₁ : Data) (hr₀ : D₀.radius = markedRootPlumbingRadius)
    (hr₁ : D₁.radius = markedRootPlumbingRadius)
    (h₀ : MatchingMonodromy D₀) (h₁ : MatchingMonodromy D₁)
    (hwalk : RealizesInteriorMove hcover hmono D₀ D₁ hr₀ hr₁ h₀ h₁) :
    continuedComparison hcover hmono walks D₀ D₁ hr₀ hr₁ h₀ h₁ hwalk =
      comparison D₁ h₁ := by
  let E := continuedLift hcover hmono walks D₀ D₁ hr₀ hr₁ h₀ h₁ hwalk
  let E' : DeckMove C(printedCoverBase) C(index D₁) :=
    ⟨(endpointLift D₁ h₁).val, (endpointLift D₁ h₁).property.2⟩
  have hh : b6m_H1Equiv E.val = b6m_H1Equiv E'.val :=
    continuedHomology hcover hmono walks D₀ D₁ hr₀ hr₁ h₀ h₁ hwalk
  apply LinearEquiv.ext
  intro x
  let read := (B(printedCoverBase)).h1 C(printedCoverBase)
  apply read.injective
  apply AddMonoidHom.ext
  intro u
  exact (MarkedReferencePrymMotion.transport_apply E.val E.property x u).trans
    ((congrArg ((B(index D₁)).h1 C(index D₁) x)
      (factorMark_of_homology E E' hh u)).trans
        (MarkedReferencePrymMotion.transport_apply E'.val E'.property x u).symm)

private abbrev periods (a : PrintedCoverIndex) := (B(a)).lattice C(a)

local notation "F" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "P[" a "]" => (g34h_PrymFamily.fiber F a)
private def restrictedIntersection (a : PrintedCoverIndex) :
    LinearMap.BilinForm ℤ (periods a) :=
  projectorQ (b4_groupEnd ℂ (C := (C(a)).C) ((B(a)).coefficient))
    ((B(a)).denominator) ((B(a)).intersection)

local notation "E[" a "]" =>
  polarizationForm (torusCohomology_cupProductOf (g32t_Sixfold.X (g34h_PrymFamily.fiber F a)))
    (g34h_PrymFamily.nondegenerate F a)

set_option maxHeartbeats 400000 in
private theorem periodCharacterComparison {a : PrintedCoverIndex} {L : Type} [AddCommGroup L]
    (m : L ≃+ periods a) (T : b2b_dual L ≃ₗ[ℚ] HQ P[a].X 1)
    (hT : ∀ x u, (B(a)).h1 C(a) (T x) (m u) = x u) :
    ((b2b_hodgeOne L (((B(a)).filtration C(a)).comap
        (b2_cplxMap m.toAddMonoidHom))).map (T.toLinearMap.baseChange ℂ) = b60c_F P[a]) ∧
    (∀ x y, b2b_dualForm L ((restrictedIntersection a).compl₁₂ m.toIntLinearEquiv.toLinearMap
      m.toIntLinearEquiv.toLinearMap) x y = E[a] (T x) (T y)) := by
  let C := C(a)
  let B := B(a)
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  letI : Module.Finite ℤ (B.lattice C) :=
    Module.Finite.of_injective (B.lattice C).subtype Subtype.val_injective
  letI : Module.Free ℤ (B.lattice C) :=
    Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ C.C))
      (B.lattice C)).2
  let p := b4_groupEnd ℂ (C := C.C) B.coefficient
  let hF := projectorWeightOne p B.denominator B.projector_sq B.denominator_ne_zero
    (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
    (b4_groupEnd_periodF C.holomorphic_action B.coefficient)
  let hQ := projectorRiemann p B.denominator (b3_periodF ℂ C.C) B.intersection
    (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) B.intersection B.intersection_spec)
  constructor
  · exact sixfold_markedHodgeOne (B.filtration C) hF (restrictedIntersection a) hQ (B.operator C)
      (B.operator_sq C) (B.operator_preserves C) m T hT
  · exact sixfold_markedDualForm (B.filtration C) hF (restrictedIntersection a) hQ (B.operator C)
      (B.operator_sq C) (B.operator_preserves C) m T hT

private theorem mapFiltration_of_common
    {L V W : Type} [AddCommGroup L] [Module ℚ L]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (source : L ≃ₗ[ℚ] V) (target : L ≃ₗ[ℚ] W) (T : V ≃ₗ[ℚ] W)
    (hT : ∀ x, T (source x) = target x)
    (G : Submodule ℂ (ℂ ⊗[ℚ] L)) (FV : Submodule ℂ (ℂ ⊗[ℚ] V))
    (FW : Submodule ℂ (ℂ ⊗[ℚ] W))
    (hV : G.map (source.toLinearMap.baseChange ℂ) = FV)
    (hW : G.map (target.toLinearMap.baseChange ℂ) = FW) :
    FV.map (T.toLinearMap.baseChange ℂ) = FW := by
  have hcomp : T.toLinearMap.comp source.toLinearMap = target.toLinearMap := LinearMap.ext hT
  rw [← hV, ← Submodule.map_comp, ← LinearMap.baseChange_comp, hcomp, hW]

private theorem pairing_of_common
    {L V W : Type} [AddCommGroup L] [Module ℚ L]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (source : L ≃ₗ[ℚ] V) (target : L ≃ₗ[ℚ] W) (T : V ≃ₗ[ℚ] W)
    (hT : ∀ x, T (source x) = target x)
    (Q : LinearMap.BilinForm ℚ L) (QV : LinearMap.BilinForm ℚ V) (QW : LinearMap.BilinForm ℚ W)
    (hV : ∀ x y, Q x y = QV (source x) (source y))
    (hW : ∀ x y, Q x y = QW (target x) (target y)) (x y : V) :
    QV x y = QW (T x) (T y) := by
  obtain ⟨u, rfl⟩ := source.surjective x
  obtain ⟨v, rfl⟩ := source.surjective y
  rw [hT u, hT v, ← hV, hW]

local notation "Lₚ" => periods printedCoverBase

private def printedCharacterMark : b2b_dual Lₚ ≃ₗ[ℚ] HQ (P[printedCoverBase]).X 1 :=
  (b4b_addHomLinearEquiv Lₚ).symm.trans ((B(printedCoverBase)).h1 C(printedCoverBase)).symm

set_option maxHeartbeats 400000 in
private theorem printedCharacterMark_eval (x : b2b_dual Lₚ) (l : Lₚ) :
    (B(printedCoverBase)).h1 C(printedCoverBase) (printedCharacterMark x) l = x l :=
  congrArg (fun f : Lₚ →+ ℚ ↦ f l)
    (((B(printedCoverBase)).h1 C(printedCoverBase)).apply_symm_apply x.toAddMonoidHom)

set_option maxHeartbeats 400000 in
private theorem printedCharacterMark_hodge :
    (b2b_hodgeOne Lₚ ((B(printedCoverBase)).filtration C(printedCoverBase))).map
      (printedCharacterMark.toLinearMap.baseChange ℂ) = b60c_F P[printedCoverBase] := by
  let r := AddEquiv.refl Lₚ
  let Fₚ := (B(printedCoverBase)).filtration C(printedCoverBase)
  let mapₚ := printedCharacterMark.toLinearMap.baseChange ℂ
  have hId : b2_cplxMap r.toAddMonoidHom = LinearMap.id := b2_cplxMap_id
  have hcomap : Fₚ.comap (b2_cplxMap r.toAddMonoidHom) = Fₚ :=
    (congrArg Fₚ.comap hId).trans (by simp only [Submodule.comap_id])
  exact (congrArg (fun V ↦ (b2b_hodgeOne Lₚ V).map mapₚ) hcomap.symm).trans
    (periodCharacterComparison (a := printedCoverBase) r printedCharacterMark
      printedCharacterMark_eval).1

set_option maxHeartbeats 400000 in
private theorem printedCharacterMark_pairing :
    ∀ x y, b2b_dualForm Lₚ (restrictedIntersection printedCoverBase) x y =
      E[printedCoverBase] (printedCharacterMark x) (printedCharacterMark y) := by
  let r := AddEquiv.refl Lₚ
  have h := (periodCharacterComparison r printedCharacterMark printedCharacterMark_eval).2
  exact h

section

variable (D : Data) (h : MatchingMonodromy D)

private def anchorCharacterMark : b2b_dual Lₚ ≃ₗ[ℚ] HQ (P[index D]).X 1 :=
  printedCharacterMark.trans (comparison D h).symm

private theorem anchorCharacterMark_comp (x : b2b_dual Lₚ) :
    comparison D h (anchorCharacterMark D h x) = printedCharacterMark x :=
  (comparison D h).apply_symm_apply _

set_option maxHeartbeats 400000 in
private theorem anchorCharacterMark_eval (x : b2b_dual Lₚ) (l : Lₚ) :
    (B(index D)).h1 C(index D) (anchorCharacterMark D h x) (factorPeriodMark D h l) = x l := by
  let E := endpointLift D h
  let read := (B(printedCoverBase)).h1 C(printedCoverBase)
  exact (MarkedReferencePrymMotion.transport_apply (a := printedCoverBase) (b := index D)
    E.val E.property.2 (anchorCharacterMark D h x) l).symm.trans
      ((congrArg (fun y ↦ read y l) (anchorCharacterMark_comp D h x)).trans
        (printedCharacterMark_eval x l))

set_option maxHeartbeats 400000 in
private theorem endpoint_hodgeFiltration
    (hF : (B(printedCoverBase)).filtration C(printedCoverBase) =
      ((B(index D)).filtration C(index D)).comap
        (b2_cplxMap (factorPeriodMark D h).toAddMonoidHom)) :
    (b60c_F P[index D]).map ((comparison D h).toLinearMap.baseChange ℂ) =
      b60c_F P[printedCoverBase] := by
  let G := b2b_hodgeOne Lₚ ((B(printedCoverBase)).filtration C(printedCoverBase))
  have ha : G.map ((anchorCharacterMark D h).toLinearMap.baseChange ℂ) = b60c_F P[index D] :=
    (congrArg (fun V ↦ (b2b_hodgeOne Lₚ V).map
      ((anchorCharacterMark D h).toLinearMap.baseChange ℂ)) hF).trans
      (periodCharacterComparison (factorPeriodMark D h) (anchorCharacterMark D h)
        (anchorCharacterMark_eval D h)).1
  exact mapFiltration_of_common (anchorCharacterMark D h) printedCharacterMark (comparison D h)
    (anchorCharacterMark_comp D h) G (b60c_F P[index D]) (b60c_F P[printedCoverBase])
    ha printedCharacterMark_hodge

set_option maxHeartbeats 400000 in
private theorem endpoint_dualForm
    (hQ : ∀ x y : Lₚ, (B(printedCoverBase)).intersection x.val y.val =
      (B(index D)).intersection (factorPeriodMark D h x).val (factorPeriodMark D h y).val) :
    ∀ x y, E[index D] x y = E[printedCoverBase] (comparison D h x) (comparison D h y) := by
  let m := factorPeriodMark D h
  let pulled := (restrictedIntersection (index D)).compl₁₂
    m.toIntLinearEquiv.toLinearMap m.toIntLinearEquiv.toLinearMap
  have hForm : restrictedIntersection printedCoverBase = pulled :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hQ x y
  have ha (x y : b2b_dual Lₚ) :
      b2b_dualForm Lₚ (restrictedIntersection printedCoverBase) x y =
        E[index D] (anchorCharacterMark D h x) (anchorCharacterMark D h y) :=
    (congrArg (fun Q ↦ b2b_dualForm Lₚ Q x y) hForm).trans
      ((periodCharacterComparison m (anchorCharacterMark D h) (anchorCharacterMark_eval D h)).2 x y)
  exact pairing_of_common (anchorCharacterMark D h) printedCharacterMark (comparison D h)
    (anchorCharacterMark_comp D h) (b2b_dualForm Lₚ (restrictedIntersection printedCoverBase))
    E[index D] E[printedCoverBase] ha printedCharacterMark_pairing

end

set_option maxHeartbeats 400000 in
theorem marked_reference_prym_hodge_of_periods_aux
    (D : Data) (h : MatchingMonodromy D)
    (hF : (B(printedCoverBase)).filtration (C(printedCoverBase)) =
      ((B(index D)).filtration (C(index D))).comap
        (b2_cplxMap (factorPeriodMark D h).toAddMonoidHom))
    (hQ : ∀ x y : (B(printedCoverBase)).lattice (C(printedCoverBase)),
      (B(printedCoverBase)).intersection x.val y.val =
        (B(index D)).intersection (factorPeriodMark D h x).val (factorPeriodMark D h y).val) :
    MarkedReferencePrymHodge D (comparison D h) := by
  exact ⟨endpoint_hodgeFiltration D h hF,
    MarkedReferencePrymMotion.transport_quadratic (endpointLift D h).val
      (endpointLift D h).property.2, endpoint_dualForm D h hQ⟩

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint
