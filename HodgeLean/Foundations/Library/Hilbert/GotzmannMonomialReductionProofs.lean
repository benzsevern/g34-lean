module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannMacaulayProofs
public import HodgeLean.Foundations.Library.Hilbert.GotzmannCrystallization

import HodgeLean.Foundations.Library.Hilbert.GotzmannStableModel
import HodgeLean.Foundations.Library.Hilbert.GotzmannSupportComparison
import HodgeLean.Foundations.Library.Hilbert.MacaulayUpperShadow
import HodgeLean.Foundations.Library.Hilbert.MacaulayColexSteps
import HodgeLean.Foundations.Library.Hilbert.CoordinateHomogeneousPreimages

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- A generic initial ideal at maximal growth has a monomial generating set in the same degree bound.
Source: M. Green, Generic Initial Ideals, Six Lectures on Commutative Algebra (1998),
Corollary 2.28 (crystallization principle). -/
theorem exists_monomial_model_of_gotzmann_growth_aux (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    ∃ M : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
      M.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ e ≤ d, f.IsHomogeneous e} ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ m : Fin (n + 1) →₀ ℕ, f = monomial m 1} ∧
      ∀ e, quotientHilbertFunction n M e = quotientHilbertFunction n J e := by
  obtain ⟨M, hMhom, hMmon, hMrank, hcrystallize⟩ :=
    exists_monomial_model_with_crystallization n d J hhom hgen
  let T : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    Ideal.span {f | f ∈ M ∧ ∃ e ≤ d, f.IsHomogeneous e}
  have hle : T ≤ M := Ideal.span_le.mpr fun _ hf => hf.1
  obtain ⟨hThom, hEq⟩ := homogeneous_span_le_degree_data n d M
  change equationSpace n T d = equationSpace n M d at hEq
  have hTstart : quotientHilbertFunction n T d = gotzmannExpansionValue a d := by
    calc
      quotientHilbertFunction n T d = quotientHilbertFunction n M d := by
        unfold quotientHilbertFunction
        rw [hEq]
      _ = gotzmannExpansionValue a d := (hMrank d).trans hstart
  have hupper := quotientHilbertFunction_le_succ_of_gotzmann_expansion_aux
    n d s a ha hs hd T hThom hTstart
  have hlower := quotientHilbertFunction_antitone n (d + 1) T M hle
  have hMnext := (hMrank (d + 1)).trans hnext
  rw [← hMnext] at hupper
  exact ⟨M, hMhom, hcrystallize (le_antisymm hupper hlower), hMmon, hMrank⟩

private theorem supportTail_eq_of_least {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (z : σ) (hz : ∀ i, e z ≤ e i)
    (B : Finset (σ →₀ ℕ)) : monomialSupportTail e B z = B := by
  classical
  ext u
  simp [monomialSupportTail, hz]

private theorem successor_card_eq_support_sum {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (z : σ) (hz : ∀ i, e z ≤ e i)
    (q : ℕ) (B : Finset (σ →₀ ℕ)) (hdeg : ∀ u ∈ B, u.degree = q)
    (hstable : IsMonomialDownwardStable e B) :
    (monomialColexSuccessors q B).card = ∑ i, (monomialSupportTail e B i).card := by
  classical
  have hfilter : (Finset.univ.filter fun i => e z ≤ e i) = Finset.univ := by
    ext i
    simp [hz i]
  simpa only [supportTail_eq_of_least e z hz, hfilter]
    using card_monomialSuccessorTail_eq_sum e q B hdeg hstable z

/-- The monomial case of the lower inequality in the successor step.
Source: S. Murai, A combinatorial proof of Gotzmann's persistence theorem for monomial
ideals, arXiv:math/0504429. -/
theorem gotzmann_monomial_growth_lower_bound_aux (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e})
    (hmon : J = Ideal.span {f | f ∈ J ∧ ∃ m : Fin (n + 1) →₀ ℕ, f = monomial m 1})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    gotzmannExpansionValue a (d + 2) ≤ quotientHilbertFunction n J (d + 2) := by
  classical
  let e : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin (n + 1)).symm)
  let z := e.symm ⟨0, by rw [Fintype.card_fin]; omega⟩
  have hz (i) : e z ≤ e i := by
    change (e (e.symm _)).val ≤ (e i).val
    rw [e.apply_symm_apply]
    exact Nat.zero_le _
  have hrev (i j) (hij : e i < e j) : j < i :=
    Fin.rev_lt_rev.mp (show i.rev < j.rev from hij)
  obtain ⟨g, hg, hstable, hbound, hrank⟩ :=
    exists_strongly_stable_initialModel_of_gotzmann_growth n d s a ha hs hd
      J hhom hgen hstart hnext
  let I := J.map g.toRingHom
  let m : MonomialOrder (Fin (n + 1)) := MonomialOrder.lex
  let M := GotzmannInitialIdeal.initialIdeal m I
  have hI := homogeneous_ideal_map_homogeneous g.toAlgHom hg J hhom
  let B₀ := standardMonomialSlice M d
  let B₁ := standardMonomialSlice M (d + 1)
  let B₂ := standardMonomialSlice M (d + 2)
  obtain ⟨hB₀, hc₀, hb₀, hstep₀⟩ :=
    standardMonomialSlice_data_of_stable_initialIdeal n d d le_rfl e hrev m I hI hstable hbound
  obtain ⟨hB₁, hc₁, hb₁, hstep₁⟩ :=
    standardMonomialSlice_data_of_stable_initialIdeal n d (d + 1) (by omega)
      e hrev m I hI hstable hbound
  have hc₂ := (standardMonomialSlice_data_of_stable_initialIdeal n d (d + 2) (by omega)
    e hrev m I hI hstable hbound).2.1
  change ∀ u ∈ B₀, u.degree = d at hB₀
  change ∀ u ∈ B₁, u.degree = d + 1 at hB₁
  change B₀.card = quotientHilbertFunction n M d at hc₀
  change B₁.card = quotientHilbertFunction n M (d + 1) at hc₁
  change B₂.card = quotientHilbertFunction n M (d + 2) at hc₂
  change IsMonomialDownwardStable e B₀ at hb₀
  change IsMonomialDownwardStable e B₁ at hb₁
  change B₁ = monomialColexSuccessors d B₀ at hstep₀
  change B₂ = monomialColexSuccessors (d + 1) B₁ at hstep₁
  obtain ⟨L₀, hLcard, hL₀, hi₀, _⟩ :=
    exists_monomialColexInitial_card_successors_ge e d B₀ hB₀
  let L₁ := monomialColexSuccessors d L₀
  let L₂ := monomialColexSuccessors (d + 1) L₁
  obtain ⟨hl₀, hi₁⟩ := monomialColexInitial_stable_succ e d L₀ hL₀ hi₀
  have hL₁ : ∀ u ∈ L₁, u.degree = d + 1 :=
    fun _ hu => (mem_monomialColexSuccessors.mp hu).1
  obtain ⟨hl₁, _⟩ := monomialColexInitial_stable_succ e (d + 1) L₁ hL₁ hi₁
  have hg₀ := (hLcard.trans hc₀).trans ((hrank d).trans hstart)
  have hg₁ : L₁.card = gotzmannExpansionValue a (d + 1) :=
    (card_monomialColexSuccessors_eq_sum e d L₀ hL₀ hi₀).trans
      (sum_monomialColexExtensionWeight_eq_gotzmann e d s a ha hs hd L₀ hL₀ hi₀ hg₀)
  have hg₂ : L₂.card = gotzmannExpansionValue a (d + 2) :=
    (card_monomialColexSuccessors_eq_sum e (d + 1) L₁ hL₁ hi₁).trans
      (sum_monomialColexExtensionWeight_eq_gotzmann e (d + 1) s a ha (by omega)
        (by omega) L₁ hL₁ hi₁ hg₁)
  have htail₀ := card_monomialSupportTail_le_of_colexInitial e d B₀ L₀
    hB₀ hL₀ hb₀ hi₀ hLcard
  have hsum : (∑ i, (monomialSupportTail e B₀ i).card) =
      ∑ i, (monomialSupportTail e L₀ i).card := by
    rw [← successor_card_eq_support_sum e z hz d B₀ hB₀ hb₀, ← hstep₀,
      ← successor_card_eq_support_sum e z hz d L₀ hL₀ hl₀]
    exact (hc₁.trans ((hrank (d + 1)).trans hnext)).trans hg₁.symm
  have heq (i) : (monomialSupportTail e B₀ i).card = (monomialSupportTail e L₀ i).card := by
    refine le_antisymm (htail₀ i) (le_of_not_gt ?_)
    intro hlt
    exact (ne_of_lt (Finset.sum_lt_sum (fun j _ => htail₀ j)
      ⟨i, Finset.mem_univ i, hlt⟩)) hsum
  have htail₁ (i) : (monomialSupportTail e B₁ i).card = (monomialSupportTail e L₁ i).card := by
    rw [hstep₀, card_monomialSuccessorTail_eq_sum e d B₀ hB₀ hb₀,
      show L₁ = monomialColexSuccessors d L₀ from rfl,
      card_monomialSuccessorTail_eq_sum e d L₀ hL₀ hl₀]
    exact Finset.sum_congr rfl (fun j _ => heq j)
  have hcard₂ : B₂.card = L₂.card := by
    rw [hstep₁, successor_card_eq_support_sum e z hz (d + 1) B₁ hB₁ hb₁,
      show L₂ = monomialColexSuccessors (d + 1) L₁ from rfl,
      successor_card_eq_support_sum e z hz (d + 1) L₁ hL₁ hl₁]
    exact Finset.sum_congr rfl (fun i _ => htail₁ i)
  rw [← hg₂, ← hcard₂, hc₂, hrank (d + 2)]

#print axioms gotzmann_monomial_growth_lower_bound_aux

end HodgeLean.Foundations.Library.Hilbert
