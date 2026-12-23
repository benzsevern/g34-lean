module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparison

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparisonProofs

public section

noncomputable section

open HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparison

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBasePrymTransport (periods filtration form inclusion slitAmbientMark integralAssembly)
open MarkedPrintedUnitSlit (point select)

local notation "e" => markedRootPlumbingExponent
local notation "Printed" => markedPrintedGeometricPrymFamily

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks))
    (he : ∀ j, 0 < markedRootPlumbingExponent j) :
    ∃ mark : ∀ b hb, (periods hcover hmono walks).fiber b ≃+
        MarkedPlumbingSlitPrym.Homology e he (MarkedPlumbingSlitPrym.chartPoint e b hb),
      (∀ b hb, (filtration hcover hmono walks) b =
        (MarkedPlumbingSlitPrym.filtration e he (MarkedPlumbingSlitPrym.chartPoint e b hb)).comap
          (b2_cplxMap (mark b hb).toAddMonoidHom)) →
      ∀ b hb, ((b2b_vhs (Fin 17 → ℂ)
        (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks) h).F 1 b).map
        ((MarkedPlumbingSlitPrym.cmp e he (periods hcover hmono walks) mark b hb).toLinearMap.baseChange ℂ) =
          b60c_F ((markedPlumbingTransportedPrymFamily e he).toPrymFamily.fiber
            (MarkedPlumbingSlitPrym.chartPoint e b hb)) := by
  let comparison := compare_in_retained_period_coordinates hcover hmono walks h he
  exact ⟨comparison.choose, fun hFpull ↦ MarkedPlumbingSlitPrym.compare_filtration e he
    (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks)
    h comparison.choose hFpull⟩

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks))
    (he : ∀ j, 0 < markedRootPlumbingExponent j) :
    ∃ mark : ∀ b hb, (periods hcover hmono walks).fiber b ≃+
        MarkedPlumbingSlitPrym.Homology e he (MarkedPlumbingSlitPrym.chartPoint e b hb),
      (∀ b hb, (form hcover hmono walks) b =
        (MarkedPlumbingSlitPrym.form e he (MarkedPlumbingSlitPrym.chartPoint e b hb)).compl₁₂
          (mark b hb).toIntLinearEquiv.toLinearMap
          (mark b hb).toIntLinearEquiv.toLinearMap) →
      ∀ b hb x y, (b2b_vhs (Fin 17 → ℂ)
        (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks) h).Q b x y =
        polarizationForm
          (torusCohomology_cupProductOf ((markedPlumbingTransportedPrymFamily e he).toPrymFamily.fiber
            (MarkedPlumbingSlitPrym.chartPoint e b hb)).X)
          ((markedPlumbingTransportedPrymFamily e he).toPrymFamily.nondegenerate
            (MarkedPlumbingSlitPrym.chartPoint e b hb))
          (MarkedPlumbingSlitPrym.cmp e he (periods hcover hmono walks) mark b hb x)
          (MarkedPlumbingSlitPrym.cmp e he (periods hcover hmono walks) mark b hb y) := by
  let comparison := compare_in_retained_period_coordinates hcover hmono walks h he
  exact ⟨comparison.choose, fun hQpull ↦ MarkedPlumbingSlitPrym.compare_polarization e he
    (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks)
    h comparison.choose hQpull⟩

private theorem existsUnitCharacter {L : Type} [AddCommGroup L]
    [Module.Free ℤ L] [Module.Finite ℤ L] (hpos : 0 < Module.finrank ℤ L) :
    ∃ (l : L) (x : b2b_dual L), x l = 1 := by
  let basis := Module.finBasis ℤ L
  let i : Fin (Module.finrank ℤ L) := ⟨0, hpos⟩
  refine ⟨basis i, (Algebra.linearMap ℤ ℚ).comp (basis.coord i), ?_⟩
  change (Algebra.linearMap ℤ ℚ) (basis.coord i (basis i)) = 1
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    Algebra.linearMap_apply, map_one]

private theorem negatedMark_ne {L : Type} {H : Type*} [AddCommGroup L] [AddCommGroup H]
    {A : Type*} (mark : L ≃+ H) (f : H → A) (hf : Function.Injective f)
    (x : b2b_dual L) (l : L) (hx : x l = 1) :
    f (-(mark l)) ≠ f (mark l) := by
  intro hneg
  have hl : -l = l := mark.injective ((mark.map_neg l).trans (hf hneg))
  apply (by decide : (-1 : ℚ) ≠ 1)
  calc
    (-1 : ℚ) = -(x l) := congrArg Neg.neg hx.symm
    _ = x (-l) := (x.map_neg l).symm
    _ = x l := congrArg x hl
    _ = 1 := hx

private theorem unitMarkedPeriod {L : Type} [AddCommGroup L]
    [Module.Free ℤ L] [Module.Finite ℤ L] {H A : Type*} [AddCommGroup H]
    (hpos : 0 < Module.finrank ℤ L) (mark : L ≃+ H)
    (f : H → A) (hf : Function.Injective f) (ambient : L → A)
    (hm : ∀ l, f (mark l) = ambient l) :
    ∃ (l : L) (x : b2b_dual L),
      x l = 1 ∧ f (mark l) = ambient l ∧ f (-(mark l)) ≠ ambient l := by
  obtain ⟨l, x, hx⟩ := existsUnitCharacter hpos
  exact ⟨l, x, hx, hm l, fun hneg ↦
    negatedMark_ne mark f hf x l hx (hneg.trans (hm l).symm)⟩

set_option maxHeartbeats 400000 in
private theorem slitUnitCharacter
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (he : ∀ j, 0 < markedRootPlumbingExponent j)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    let L := periods hcover hmono walks
    let t := MarkedPlumbingSlitPrym.chartPoint e b hb
    let G := markedPlumbingTransportedPrymFamily e he
    let C := G.cover t
    let D := (Printed).cover (select (point b hb))
    let M := fun E : C.C ≃ₜ D.C ↦ retainedCoverPeriodMark (C := C) (D := D) E
    let ambient := fun l ↦ slitAmbientMark hcover hmono walks b hb (inclusion hcover hmono walks b l)
    ∃ (mark : ∀ b hb, L.fiber b ≃+
        MarkedPlumbingSlitPrym.Homology e he (MarkedPlumbingSlitPrym.chartPoint e b hb))
      (E : C.C ≃ₜ D.C) (l : L.fiber b) (x : b2b_dual (L.fiber b)),
      x l = 1 ∧ M E (mark b hb l).val = ambient l ∧ M E (-mark b hb l).val ≠ ambient l := by
  intro L t G C D M ambient
  have marks := chooseMark (retainedSlitMark hcover hmono walks he)
  refine Exists.elim marks ?_
  intro mark hm
  refine Exists.elim (hm b hb) ?_
  intro E hE
  have hrank : Module.finrank ℤ (L.fiber b) = 16 :=
    (mark b hb).toIntLinearEquiv.finrank_eq.trans (G.rank t)
  have hpos : 0 < Module.finrank ℤ (L.fiber b) := hrank.symm ▸ (by decide : 0 < 16)
  let f : MarkedPlumbingSlitPrym.Homology e he t → b3_periodLattice ℂ D.C :=
    fun v ↦ M E v.val
  have hf : Function.Injective f := (M E).injective.comp Subtype.val_injective
  exact ⟨mark, E, unitMarkedPeriod hpos (mark b hb) f hf ambient (hE.2.2)⟩

-- Evaluate a basis character of the actual reference lattice through both comparisons.
set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks))
    (he : ∀ j, 0 < markedRootPlumbingExponent j) :
    let L := periods hcover hmono walks
    let b := boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)
    let hb := marked_root_plumbing_reference_pos
    let t := MarkedPlumbingSlitPrym.chartPoint e b hb
    let k := select (point b hb)
    let G := markedPlumbingTransportedPrymFamily e he
    let C := G.cover t
    let D := (Printed).cover k
    let M := fun E : C.C ≃ₜ D.C ↦ retainedCoverPeriodMark (C := C) (D := D) E
    let ambient := fun l ↦ slitAmbientMark hcover hmono walks b hb (inclusion hcover hmono walks b l)
    ∃ (mark : ∀ b hb, L.fiber b ≃+
        MarkedPlumbingSlitPrym.Homology e he (MarkedPlumbingSlitPrym.chartPoint e b hb))
      (E : C.C ≃ₜ D.C) (l : L.fiber b) (x : b2b_dual (L.fiber b)) (l' : ((Printed).factor k).lattice D),
      l'.val = ambient l ∧ M E (mark b hb l).val = ambient l ∧
      ((Printed).factor k).h1 D ((integralAssembly hcover hmono walks h).choose b hb x) l' = 1 ∧
      (G.factor t).h1 C (MarkedPlumbingSlitPrym.cmp e he L mark b hb x) (mark b hb l) = 1 ∧
      M E (-mark b hb l).val ≠ ambient l := by
  intro L b hb t k G C D M ambient
  have unit := slitUnitCharacter hcover hmono walks he b hb
  dsimp only at unit
  obtain ⟨mark, E, l, x, hx, hmark, hsign⟩ := unit
  have period := printedPeriod hcover hmono walks h b hb x l
  dsimp only at period
  refine Exists.elim period ?_
  intro l' hl'
  exact ⟨mark, E, l, x, l', hl'.1, hmark, hl'.2.trans hx,
    (plumbingEval hcover hmono walks he mark b hb x l).trans hx, hsign⟩

set_option maxHeartbeats 400000 in
/-- Both retained period comparisons evaluated on the same half-character.
Source: G34 v1.5, §8.1, Lemmas 8.1–8.2 and Appendix A (checked against source). -/
@[irreducible] def IntegratedHalfCharacterEvaluation
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks))
    (he : ∀ j, 0 < markedRootPlumbingExponent j)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (integrated : (periods hcover hmono walks).fiber b →
      b3_periodLattice ℂ ((Printed).cover (select (point b hb))).C) : Prop :=
    let L := periods hcover hmono walks
    let t := MarkedPlumbingSlitPrym.chartPoint e b hb
    let k := select (point b hb)
    let G := markedPlumbingTransportedPrymFamily e he
    let C := G.cover t
    let D := (Printed).cover k
    let M := fun E : C.C ≃ₜ D.C ↦ retainedCoverPeriodMark (C := C) (D := D) E
    ∃ (mark : ∀ b hb, L.fiber b ≃+
        MarkedPlumbingSlitPrym.Homology e he (MarkedPlumbingSlitPrym.chartPoint e b hb))
      (E : C.C ≃ₜ D.C) (l : L.fiber b) (x : b2b_dual (L.fiber b)) (l' : ((Printed).factor k).lattice D),
      l'.val = integrated l ∧ M E (mark b hb l).val = l'.val ∧
      ((Printed).factor k).h1 D ((integralAssembly hcover hmono walks h).choose b hb x) l' = 1 / 2 ∧
      (G.factor t).h1 C (MarkedPlumbingSlitPrym.cmp e he L mark b hb x) (mark b hb l) = 1 / 2 ∧
      (G.factor t).h1 C (MarkedPlumbingSlitPrym.cmp e he L mark b hb x) (-mark b hb l) =
        -(1 / 2 : ℚ)

set_option maxHeartbeats 400000 in
theorem integratedHalfCharacterEvaluation_iff
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks))
    (he : ∀ j, 0 < markedRootPlumbingExponent j)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (integrated : (periods hcover hmono walks).fiber b →
      b3_periodLattice ℂ ((Printed).cover (select (point b hb))).C) :
    IntegratedHalfCharacterEvaluation hcover hmono walks h he b hb integrated ↔
      (let L := periods hcover hmono walks
       let t := MarkedPlumbingSlitPrym.chartPoint e b hb
       let k := select (point b hb)
       let G := markedPlumbingTransportedPrymFamily e he
       let C := G.cover t
       let D := (Printed).cover k
       let M := fun E : C.C ≃ₜ D.C ↦ retainedCoverPeriodMark (C := C) (D := D) E
       ∃ (mark : ∀ b hb, L.fiber b ≃+
           MarkedPlumbingSlitPrym.Homology e he (MarkedPlumbingSlitPrym.chartPoint e b hb))
         (E : C.C ≃ₜ D.C) (l : L.fiber b) (x : b2b_dual (L.fiber b)) (l' : ((Printed).factor k).lattice D),
         l'.val = integrated l ∧ M E (mark b hb l).val = l'.val ∧
         ((Printed).factor k).h1 D ((integralAssembly hcover hmono walks h).choose b hb x) l' = 1 / 2 ∧
         (G.factor t).h1 C (MarkedPlumbingSlitPrym.cmp e he L mark b hb x) (mark b hb l) = 1 / 2 ∧
         (G.factor t).h1 C (MarkedPlumbingSlitPrym.cmp e he L mark b hb x) (-mark b hb l) =
           -(1 / 2 : ℚ)) := by
  delta IntegratedHalfCharacterEvaluation
  rfl

set_option maxHeartbeats 400000 in
theorem integratedHalfCharacter_evaluation
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks))
    (he : ∀ j, 0 < markedRootPlumbingExponent j)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (integrated : (periods hcover hmono walks).fiber b →
      b3_periodLattice ℂ ((Printed).cover (select (point b hb))).C)
    (hi : ∀ l, slitAmbientMark hcover hmono walks b hb (inclusion hcover hmono walks b l) =
      integrated l) :
    IntegratedHalfCharacterEvaluation hcover hmono walks h he b hb integrated := by
  rw [integratedHalfCharacterEvaluation_iff]
  intro L t k G C D M
  have unit := slitUnitCharacter hcover hmono walks he b hb
  dsimp only at unit
  obtain ⟨mark, E, l, unitChar, hx, hmark, _⟩ := unit
  let x : b2b_dual (L.fiber b) := (1 / 2 : ℚ) • unitChar
  have hxHalf : x l = (1 / 2 : ℚ) := by
    change (1 / 2 : ℚ) * unitChar l = 1 / 2
    rw [hx, mul_one]
  have period := printedPeriod hcover hmono walks h b hb x l
  dsimp only at period
  refine Exists.elim period ?_
  intro l' hl'
  have hplumbing := (plumbingEval hcover hmono walks he mark b hb x l).trans hxHalf
  refine ⟨mark, E, l, x, l', hl'.1.trans (hi l), hmark.trans hl'.1.symm,
    hl'.2.trans hxHalf, hplumbing, ?_⟩
  rw [map_neg, hplumbing]


#print axioms integratedHalfCharacterEvaluation_iff
#print axioms integratedHalfCharacter_evaluation

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparison
