module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.CompactChartContinuation
public import HodgeLean.Foundations.Library.Hurwitz.CoverFamily
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs

/-! Compact transport on integral homology for the centre-cover family.
Source: B. Severn, weil-qsqrt3 v1.5 §3.2, Lemma 3.3 (checked against source). -/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native

local notation "D" => MarkedFullBaseGlobalSheet.centreCover

/-- Transport the deck action to the actual total-space fibre.
Source: TopologicalCoverFamily.fibre. -/
@[expose] public def compactDeck (F : TopologicalCoverFamily D) (b : boundary_punctured 17)
    (g : PrintedReflectionGroup) (x : {x : F.Total // F.projection x = b}) :
    {x : F.Total // F.projection x = b} :=
  F.fibre b (g • (F.fibre b).symm x)

/-- Conjugate the actual total-space fibre maps to the compact curve fibres.
Source: TopologicalCoverFamily.fibre and CompactChartContinuation.fibreMove. -/
@[expose] public def compactMove (F : TopologicalCoverFamily D) (walks : HasWalks (compactDeck F))
    {b c : boundary_punctured 17} (p : Path.Homotopic.Quotient b c) :
    (D b).C ≃ₜ (D c).C :=
  ((F.fibre b).trans (fibreMove (selectedWalk walks p))).trans (F.fibre c).symm

private theorem compactProducts (F : TopologicalCoverFamily D) : HasOpenProducts F.projection := by
  intro b
  obtain ⟨U, e, hU, hb, hs, ht, hbase⟩ := F.local_product b
  refine ⟨U, (D b).C, inferInstance, inferInstance, hU, hb, ?_⟩
  let target := (Homeomorph.setCongr ht).trans
    ((Homeomorph.Set.prod U (Set.univ : Set (D b).C)).trans
      ((Homeomorph.refl U).prodCongr (Homeomorph.Set.univ (D b).C)))
  refine ⟨⟨((Homeomorph.setCongr hs.symm).trans e.toHomeomorphSourceTarget).trans target, ?_⟩⟩
  intro x
  exact hbase x.val (hs.symm ▸ x.property)

set_option maxHeartbeats 400000 in
public theorem compactMove_continuation_laws
    (F : TopologicalCoverFamily D)
    (walks : HasWalks (compactDeck F)) :
    (∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (compactMove F walks (.refl b)) z = z) ∧
    (∀ {b c d} (p : Path.Homotopic.Quotient b c)
      (q : Path.Homotopic.Quotient c d) (z : b6m_H1 (D b).C),
      b6m_H1Equiv (compactMove F walks (p.trans q)) z =
        b6m_H1Equiv (compactMove F walks q)
          (b6m_H1Equiv (compactMove F walks p) z)) ∧
    (∀ {b c} (p : Path.Homotopic.Quotient b c)
      (g : PrintedReflectionGroup) (x : (D b).C),
      compactMove F walks p (g • x) = g • compactMove F walks p x) := by
  have hid (b) (z : b6m_H1 (D b).C) : b6m_H1Equiv (compactMove F walks (.refl b)) z = z := by
    unfold compactMove
    simp only [← b6m_H1Equiv_trans_aux, selected_h1_id (compactProducts F) walks,
      ← b6m_H1Equiv_symm_aux, LinearEquiv.trans_apply, LinearEquiv.refl_apply,
      LinearEquiv.symm_apply_apply]
  have hcomp {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C) : b6m_H1Equiv (compactMove F walks (p.trans q)) z =
        b6m_H1Equiv (compactMove F walks q) (b6m_H1Equiv (compactMove F walks p) z) := by
    unfold compactMove
    simp only [← b6m_H1Equiv_trans_aux, selected_h1_trans (compactProducts F) walks p q,
      ← b6m_H1Equiv_symm_aux, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hdeck {b c} (p : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup)
      (x : (D b).C) : compactMove F walks p (g • x) = g • compactMove F walks p x := by
    have h := chartWalk_deck_natural (compactDeck F) (selectedWalk walks p)
      (selectedWalk_deck walks p) g (F.fibre b x)
    have h' := congrArg (F.fibre c).symm h
    simpa only [compactMove, compactDeck, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using h'
  exact ⟨hid, hcomp, hdeck⟩

#print axioms compactMove_continuation_laws

end HodgeLean.Foundations.Program.G34Native
