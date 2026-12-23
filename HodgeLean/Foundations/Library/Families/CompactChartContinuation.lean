module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.CompactChartContinuationProofs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program CategoryTheory

namespace HodgeLean.Foundations.Library.Families.CompactChartContinuation

/-! Implication from open compact product charts to homotopy invariance of
chart-walk H₁ transport. -/

/-- Chart walks in the same relative homotopy class induce the same integral H₁ map.
Source: Hatcher, Algebraic Topology, §1.2 and §2.1; geometricH1Transport_eq_on_overlap. -/
theorem chartWalk_homotopy_invariant
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    (localProducts : HasOpenProducts π) {b c : B}
    (first second : CompactChartWalk π b c) (samePath : pathClass first = pathClass second) :
    b6m_H1Equiv (fibreMove first) = b6m_H1Equiv (fibreMove second) :=
  chartWalk_homotopy_invariant_aux localProducts first second samePath

example
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    (localProducts : HasOpenProducts π) {b c : B}
    (first second : CompactChartWalk π b c) (samePath : pathClass first = pathClass second) :
    b6m_H1Equiv (fibreMove first) = b6m_H1Equiv (fibreMove second) :=
  chartWalk_homotopy_invariant localProducts first second samePath

/-- Compatible chart moves compose to a pointwise deck square.
Source: CompactFamilyChart.fibreCoordinate and composition of commuting squares. -/
theorem chartWalk_deck_natural
    {B X G : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    (act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b})
    {b c : B} (walk : CompactChartWalk π b c) (compatible : PreservesDeck act walk)
    (g : G) (x : {x : X // π x = b}) :
    fibreMove walk (act b g x) = act c g (fibreMove walk x) :=
  chartWalk_deck_natural_aux act walk compatible g x

example
    {B X G : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
    (act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b})
    {b c : B} (walk : CompactChartWalk π b c) (compatible : PreservesDeck act walk)
    (g : G) (x : {x : X // π x = b}) :
    fibreMove walk (act b g x) = act c g (fibreMove walk x) :=
  chartWalk_deck_natural act walk compatible g x

section

variable {B X G : Type} [TopologicalSpace B] [TopologicalSpace X] {π : X → B}
  {act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b}}

theorem selected_h1_id (products : HasOpenProducts π) (walks : HasWalks act) (b : B) :
    b6m_H1Equiv (fibreMove (selectedWalk walks (.refl b))) = LinearEquiv.refl ℤ _ := by
  have h := chartWalk_homotopy_invariant products (selectedWalk walks (.refl b))
    (.nil b) (selectedWalk_path walks (.refl b))
  change _ = b6m_H1Equiv (Homeomorph.refl _) at h
  rw [b6m_H1Equiv_refl_aux] at h
  exact h

theorem selected_h1_trans (products : HasOpenProducts π) (walks : HasWalks act)
    {b c d : B} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d) :
    b6m_H1Equiv (fibreMove (selectedWalk walks (p.trans q))) =
      (b6m_H1Equiv (fibreMove (selectedWalk walks p))).trans
        (b6m_H1Equiv (fibreMove (selectedWalk walks q))) := by
  have hpath : pathClass (append (selectedWalk walks p) (selectedWalk walks q)) = p.trans q := by
    rw [pathClass_append, selectedWalk_path, selectedWalk_path]
  have h := chartWalk_homotopy_invariant products (selectedWalk walks (p.trans q))
    (append (selectedWalk walks p) (selectedWalk walks q))
    ((selectedWalk_path walks (p.trans q)).trans hpath.symm)
  rwa [fibreMove_append, ← b6m_H1Equiv_trans_aux] at h

/-- Integral H₁ continuation on the fundamental groupoid of the base.
Source: chartWalk_homotopy_invariant and functoriality of b6m_H1Equiv. -/
def integralHomology (products : HasOpenProducts π) (walks : HasWalks act) :
    FundamentalGroupoid B ⥤ ModuleCat ℤ where
  obj b := ModuleCat.of ℤ (b6m_H1 {x : X // π x = b.as})
  map p := ModuleCat.ofHom (b6m_H1Equiv (fibreMove (selectedWalk walks p))).toLinearMap
  map_id b := ModuleCat.hom_ext (LinearMap.ext fun z ↦ by
    change b6m_H1Equiv (fibreMove (selectedWalk walks (.refl b.as))) z = z
    rw [selected_h1_id products walks b.as] <;> rfl)
  map_comp p q := ModuleCat.hom_ext (LinearMap.ext fun z ↦ by
    change b6m_H1Equiv (fibreMove (selectedWalk walks (p.trans q))) z =
      b6m_H1Equiv (fibreMove (selectedWalk walks q))
        (b6m_H1Equiv (fibreMove (selectedWalk walks p)) z)
    rw [selected_h1_trans products walks p q] <;> rfl)

example (products : HasOpenProducts π) (walks : HasWalks act) {b c : FundamentalGroupoid B}
    (p : b ⟶ c) (z : b6m_H1 {x : X // π x = b.as}) :
    ((integralHomology products walks).map p) z =
      b6m_H1Equiv (fibreMove (selectedWalk walks p)) z := rfl

end

end HodgeLean.Foundations.Library.Families.CompactChartContinuation
