module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedSlotsDefs
import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingTransportComparison
import all HodgeLean.Foundations.Program.G34Native.MarkedPlumbingPositiveChartProofs

@[expose] public section

noncomputable section
open Set Topology HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)
local notation "D" => markedPlumbingSelectedCover
local notation "T" => markedPlumbingPositiveChart

private abbrev BasedTuple (b : Fin 20 → OnePoint ℂ) :=
  Σ y : ↥(Set.range b)ᶜ, Fin 20 → FundamentalGroup ↥(Set.range b)ᶜ y

private def mapTuple {a b : Fin 20 → OnePoint ℂ}
    (E : ↥(Set.range a)ᶜ ≃ₜ ↥(Set.range b)ᶜ) (p : BasedTuple a) : BasedTuple b :=
  ⟨E p.1, fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ p.1 (p.2 j)⟩

private theorem tuple_move_id {a : Fin 20 → OnePoint ℂ}
    (p : BasedTuple a) (f : C(↥(Set.range a)ᶜ, ↥(Set.range a)ᶜ))
    (hf : f = ContinuousMap.id _) :
    p = ⟨f p.1, fun j ↦ FundamentalGroup.map f p.1 (p.2 j)⟩ := by
  subst f
  change p = ⟨p.1, _⟩
  cases p with
  | mk y γ =>
    have hmap (η : FundamentalGroup ↥(Set.range a)ᶜ y) :
        FundamentalGroup.map (ContinuousMap.id _) y η = η := by
      obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective η.toPath
      have hc' : FundamentalGroup.fromPath ⟦c⟧ = η :=
        congrArg FundamentalGroup.fromPath hc
      subst η
      exact congrArg (fun q : Path y y ↦ FundamentalGroup.fromPath ⟦q⟧) (Path.map_id c)
    exact congrArg
      (fun δ : Fin 20 → FundamentalGroup ↥(Set.range a)ᶜ y ↦ (⟨y, δ⟩ : BasedTuple a))
      (funext fun j ↦ (hmap (γ j)).symm)

private def retainedTuple {C : GaloisCurveCover PrintedReflectionGroup 20}
    {P : ∀ b y, (Fin 20 → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop}
    (d : NielsenPeripheralCoverExport.RetainsData C P) : BasedTuple C.branch :=
  ⟨d.y, d.gamma⟩

private theorem retainedTuple_cast {A C : GaloisCurveCover PrintedReflectionGroup 20}
    {P : ∀ b y, (Fin 20 → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop}
    (h : A = C) (d : NielsenPeripheralCoverExport.RetainsData A P) :
    retainedTuple (h ▸ d) = (congrArg GaloisCurveCover.branch h ▸ retainedTuple d) := by
  cases h
  rfl

private theorem presentationTuple_cast {a b : Fin 20 → OnePoint ℂ}
    (h : a = b) (p : OrderedBranchPresentation a) :
    (⟨(h ▸ p : OrderedBranchPresentation b).y, (h ▸ p : OrderedBranchPresentation b).gamma⟩ :
      BasedTuple b) = (h ▸ (⟨p.y, p.gamma⟩ : BasedTuple a)) := by
  cases h
  rfl

private theorem tuple_cast_trans {a b c : Fin 20 → OnePoint ℂ}
    (h : a = b) (k : b = c) (p : BasedTuple a) :
    (k ▸ (h ▸ p : BasedTuple b) : BasedTuple c) = (h.trans k ▸ p) := by
  cases h
  cases k
  rfl

private theorem mapTuple_retarget {B : Type} [TopologicalSpace B]
    {a b : B → Fin 20 → OnePoint ℂ} {r t : B}
    (h : a = b) (A : BranchConfigurationChart a r) (p : BasedTuple (a r)) :
    (congrFun h t ▸ mapTuple (A.move t) p) =
      mapTuple ((h ▸ A : BranchConfigurationChart b r).move t) (congrFun h r ▸ p) := by
  cases h
  rfl

set_option maxHeartbeats 400000 in
theorem marked_plumbing_retained_chart_basis_aux (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : ↥(Slit e)) :
    let R := markedPlumbingRetainedReference e he
    let S := markedPlumbingSelectedRetained e he t
    let E := (T e he).move t
    (⟨S.y, S.gamma⟩ : Σ q : (D e he t).puncturedBase,
      Fin 20 → FundamentalGroup (D e he t).puncturedBase q) =
      ⟨E R.y, fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j)⟩ := by
  classical
  by_cases ht : t.val = 1
  · have h : t = markedPlumbingSlitReference e he := Subtype.ext ht
    subst t
    dsimp only
    rw [markedPlumbingSelectedRetained, dite_eq_left (show
      (markedPlumbingSlitReference e he).val = 1 from rfl)]
    let R := markedPlumbingRetainedReference e he
    let E := (T e he).move (markedPlumbingSlitReference e he)
    exact tuple_move_id (retainedTuple R) ⟨E, E.continuous⟩
      (ContinuousMap.ext (T e he).move_reference)
  · let r := markedPlumbingSlitReference e he
    let s := markedRootPlumbingSelector e t
    let p := markedPlumbingBasePresentation e t
    let data := NielsenCoverIndex.suppliedCover (by decide) printedMonodromy_nielsen
      printedMonodromy_nontrivial s p
    have h : D e he t = data.1.val := by
      have hp : s.presentation = some p := by
        simp only [s, markedRootPlumbingSelector, if_neg ht, p]
      change s.markedCover _ _ _ = _
      simp only [NielsenCoverIndex.markedCover, hp, data]
    have hr : D e he r = markedPrintedCover printedCoverBase :=
      congrArg markedPrintedCover
        (marked_root_plumbing_selector_reference e (markedPlumbingBaseReference e).property)
    have hc : (fun u ↦ (D e he u).branch) = markedPlumbingBaseBranches e :=
      funext fun u ↦ (markedPrintedCover_marking (markedPlumbingSlitIndex e he u)).2
    let A := markedPlumbingBaseChart e
    let R := markedPlumbingReferencePresentation e
    let q : BasedTuple (markedPlumbingBaseBranches e r) := ⟨R.y, R.gamma⟩
    have hsource : retainedTuple (markedPlumbingRetainedReference e he) =
        (congrFun hc.symm r ▸ q) := by
      change retainedTuple (hr.symm ▸ markedPlumbingReferenceCoverData) = _
      rw [retainedTuple_cast]
      let hmark : (markedPrintedCover printedCoverBase).branch = markedPlumbingBaseBranches e r :=
        (markedPrintedCover_marking printedCoverBase).2.trans
          (marked_plumbing_base_branches_reference e).symm
      have hq : q = (hmark ▸ retainedTuple markedPlumbingReferenceCoverData) :=
        presentationTuple_cast hmark _
      rw [hq]
      exact (tuple_cast_trans hmark (congrFun hc.symm r)
        (retainedTuple markedPlumbingReferenceCoverData)).symm
    have hout : retainedTuple data.2 = mapTuple (A.move t) q := rfl
    dsimp only
    change retainedTuple (markedPlumbingSelectedRetained e he t) =
      mapTuple ((T e he).move t) (retainedTuple (markedPlumbingRetainedReference e he))
    rw [markedPlumbingSelectedRetained, dite_eq_right ht]
    change retainedTuple (h.symm ▸ data.2) = _
    rw [retainedTuple_cast, hsource]
    calc
      _ = (congrFun hc.symm t ▸ mapTuple (A.move t) q) :=
        congrArg (fun v : BasedTuple (markedPlumbingBaseBranches e t) ↦
          (congrFun hc.symm t ▸ v : BasedTuple (D e he t).branch)) hout
      _ = _ := mapTuple_retarget hc.symm A q

set_option maxHeartbeats 400000 in
theorem marked_plumbing_retained_hconj_aux (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (hslots : ∀ t,
      let R := markedPlumbingRetainedReference e he
      let E := (T e he).move t
      ∃ u : (D e he t).puncturedMap ⁻¹' {E R.y}, ∀ j,
        printedMatrix (((D e he t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u
          (FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j))).unop) =
          g34h_tuple skelg34_omega j.rev) :
    MarkedPlumbingSimultaneousConjugacy e he := by
  let F := markedPlumbingTransportedFamily e he
  let r := markedPlumbingSlitReference e he
  let R := markedPlumbingRetainedReference e he
  let C := D e he
  obtain ⟨href, _, hb, U, hU, y, x, γ, hp, hu, _, _, hmatch⟩ :=
    markedPlumbingTransportedFamily_marking e he
  obtain ⟨I, hIG, hI⟩ := reference_surface_identification href
  apply (marked_plumbing_transport_isomorphic_iff_simultaneous_conjugacy e he).mp
  intro t
  let E := (T e he).move t
  obtain ⟨u, hu'⟩ := hslots t
  have hroot : (C r).root = printedMonodromy :=
    (markedPrintedCover_marking (markedPlumbingSlitIndex e he r)).1
  have hlabels (j : Fin 20) :
      (C r).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite R.x (R.gamma j) =
        (C t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u
          (FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j)) := by
    apply MulOpposite.unop_injective
    apply printedMatrix_injective
    have hR := congrArg (fun a : MulOpposite PrintedReflectionGroup ↦ printedMatrix a.unop)
      (R.monodromy j)
    rw [hroot] at hR
    exact hR.trans ((congrFun printedMonodromy_matrix j.rev).trans (hu' j).symm)
  obtain ⟨A, hA, hAG⟩ := MarkedPlumbingTransportComparisonProofs.comparison_over_chart
    (C r) (C t) E R.y R.x u R.gamma R.prod_eq R.universal hlabels
  obtain ⟨v, hv⟩ := hmatch t
  obtain ⟨P, hP, hPG⟩ := MarkedPlumbingTransportComparisonProofs.comparison_over_chart
    (F r) (F t) (U.move t) y x v γ hp hu (fun j ↦ (hv j).symm)
  have hG (g : PrintedReflectionGroup) (z : (F t).puncturedSurface) :
      P.symm (g • z) = g • P.symm z := by
    apply P.injective
    rw [P.apply_symm_apply, hPG, P.apply_symm_apply]
  have hJ (g : PrintedReflectionGroup) (z : (F r).puncturedSurface) :
      I.symm (g • z) = g • I.symm z := by
    apply I.injective
    rw [I.apply_symm_apply, hIG, I.apply_symm_apply]
  refine ⟨P.symm.trans (I.symm.trans A), fun z ↦ ?_, fun g z ↦ ?_⟩
  · change ((C t).puncturedMap (A (I.symm (P.symm z)))).val = ((F t).puncturedMap z).val
    have hz : Homeomorph.setCongr
        (congrArg (fun b : Fin 20 → OnePoint ℂ ↦ (Set.range b)ᶜ) (hb r).symm)
        ((F r).puncturedMap (P.symm z)) = (C r).puncturedMap (I.symm (P.symm z)) := by
      apply Subtype.ext
      change ((F r).puncturedMap (P.symm z)).val = _
      have hIz := hI (I.symm (P.symm z))
      rw [I.apply_symm_apply] at hIz
      exact hIz
    rw [hA, ← hz]
    exact (hU t ((F r).puncturedMap (P.symm z))).symm.trans
      (congrArg Subtype.val ((hP (P.symm z)).symm.trans
        (congrArg (F t).puncturedMap (P.apply_symm_apply z))))
  · change A (I.symm (P.symm (g • z))) = g • A (I.symm (P.symm z))
    rw [hG, hJ, hAG]

end HodgeLean.Foundations.Program.G34Native
