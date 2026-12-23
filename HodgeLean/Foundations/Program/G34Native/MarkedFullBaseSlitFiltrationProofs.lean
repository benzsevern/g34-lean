module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport

import all HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsH1
import HodgeLean.Foundations.Program.G34Native.RelativePrymVHSComparison
import HodgeLean.Foundations.Program.RelativeTorusAlg

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators Matrix UpperHalfPlane TensorProduct
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitFiltration

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedUnitSlit (chart select point)
open MarkedFullBasePrymTransport (integralAssembly slitPrymMark slitAmbientMark inclusion saturationMark)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open scoped CategoryTheory.MonObj

local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily

private theorem ambient_filtration_comap {i j : PrintedCoverIndex} (eq : i = j) :
    let C := fun k ↦ (markedPrintedGeometricPrymFamily.cover k).C
    let m : b3_periodLattice ℂ (C i) ≃ₗ[ℤ] b3_periodLattice ℂ (C j) :=
      eq ▸ LinearEquiv.refl ℤ _
    (b3_periodF ℂ (C j)).comap (b2_cplxMap m.toAddEquiv.toAddMonoidHom) =
      b3_periodF ℂ (C i) := by
  subst j
  let C := (markedPrintedGeometricPrymFamily.cover i).C
  change (b3_periodF ℂ C).comap (b2_cplxMap (AddMonoidHom.id (b3_periodLattice ℂ C))) =
    b3_periodF ℂ C
  rw [b2_cplxMap_id, Submodule.comap_id]

private theorem comap_of_period_square
    {H L A S : Type*} [AddCommGroup H] [AddCommGroup L] [AddCommGroup A] [AddCommGroup S]
    (i : H →+ L) (ambient : L →+ A) (incl : S →+ A) (mark : H →+ S)
    (F : Submodule ℂ (ℂ ⊗[ℤ] A))
    (square : ambient.comp i = incl.comp mark) :
    (F.comap (b2_cplxMap ambient)).comap (b2_cplxMap i) =
      (F.comap (b2_cplxMap incl)).comap (b2_cplxMap mark) := by
  rw [← Submodule.comap_comp, ← Submodule.comap_comp,
    ← b2a_cplxMap_comp, ← b2a_cplxMap_comp, square]

set_option maxHeartbeats 400000 in
private theorem numerator_period_compat
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (u : boundary_punctured 17) (hu : ∀ j, 0 < (u.val j).re)
    (x : (fullBasePeriods hcover hmono walks).fiber u) :
    let a := MarkedFullBasePrymTransport.numerator hcover hmono walks
    let ambient := slitAmbientMark hcover hmono walks
    ambient u hu (a u x) =
      b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (select (point u hu))).C)
        (markedPrintedGeometricPrymFamily.factor (select (point u hu))).coefficient
        (ambient u hu x) := by
  intro a ambient
  let L := fullBasePeriods hcover hmono walks
  let j := fullBaseIndex u
  have atIndex (j' : PrintedCoverIndex) (eq : j = j') :
      let m : L.fiber u ≃ₗ[ℤ] b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover j').C :=
        eq ▸ (LinearEquiv.refl ℤ _ : L.fiber u ≃ₗ[ℤ]
          b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover j).C)
      m (a u x) = b4_groupEnd ℂ (markedPrintedGeometricPrymFamily.factor j').coefficient (m x) := by
    cases eq
    rfl
  exact atIndex _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit u hu)

set_option maxHeartbeats 400000 in
@[expose] noncomputable def factorPeriodMark {G : Type} [Group G] [Fintype G] {r : ℕ}
    (C : GaloisCurveCover G r) (B : CurveFactorData C) :
    B.lattice C ≃+ b2_abelianLattice (B.fiber C).X :=
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  saturatedFactorMark (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
    (b4_groupEnd_periodF C.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) B.intersection B.intersection_spec)
    (B.operator C) (B.operator_sq C) (B.operator_preserves C)

set_option maxHeartbeats 400000 in
private theorem factorFiltration_of_periodEval {G : Type} [Group G] [Fintype G] {r : ℕ}
    {H : Type} [AddCommGroup H] (C : GaloisCurveCover G r) (B : CurveFactorData C)
    (F : Submodule ℂ (ℂ ⊗[ℤ] H))
    (m : H ≃+ B.lattice C)
    (compare : b2b_dual H ≃ₗ[ℚ] HQ (B.fiber C).X 1)
    (hpull : F = (B.filtration C).comap (b2_cplxMap m.toAddMonoidHom))
    (hperiod : ∀ x l, b63g4_periodEval (B.fiber C).X (factorPeriodMark C B (m l)) (compare x) = x l) :
    (b2b_filtration H F 1).map (compare.toLinearMap.baseChange ℂ) = b60c_F (B.fiber C) := by
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  letI : Module.Finite ℤ (B.lattice C) :=
    Module.Finite.of_injective (B.lattice C).subtype Subtype.val_injective
  letI : Module.Free ℤ (B.lattice C) :=
    Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ C.C))
      (B.lattice C)).2
  let p := b4_groupEnd ℂ (C := C.C) B.coefficient
  let R := projectorQ p B.denominator B.intersection
  let hF := projectorWeightOne p B.denominator B.projector_sq B.denominator_ne_zero
    (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
    (b4_groupEnd_periodF C.holomorphic_action B.coefficient)
  let hQ := projectorRiemann p B.denominator (b3_periodF ℂ C.C) B.intersection
    (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) B.intersection B.intersection_spec)
  rw [b2bpol_filtration_one, hpull]
  exact sixfold_markedHodgeOne (B.filtration C) hF R hQ (B.operator C)
    (B.operator_sq C) (B.operator_preserves C) m compare hperiod

set_option maxHeartbeats 400000 in
private theorem pullback_of_slit_inclusion_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    let k := select (point b hb)
    let C := markedPrintedGeometricPrymFamily.cover k
    let B := markedPrintedGeometricPrymFamily.factor k
    let i := inclusion hcover hmono walks b
    let ambient := (slitAmbientMark hcover hmono walks b hb).toAddEquiv.toAddMonoidHom
    ∀ (m : (MarkedFullBasePrymTransport.periods hcover hmono walks).fiber b ≃+ B.lattice C),
      (B.lattice C).subtype.toAddMonoidHom.comp m.toAddMonoidHom = ambient.comp i →
      MarkedFullBasePrymTransport.filtration hcover hmono walks b =
        (B.filtration C).comap (b2_cplxMap m.toAddMonoidHom) := by
  intro k C B i ambient m hcomp
  have hAmbient : CommonPrymVariation.filtration fullBaseIndex b =
      (b3_periodF ℂ C.C).comap (b2_cplxMap ambient) :=
    (ambient_filtration_comap (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit b hb)).symm
  have hSource := congrArg (fun F ↦ F.comap (b2_cplxMap i)) hAmbient
  exact hSource.trans (comap_of_period_square i ambient
    (B.lattice C).subtype.toAddMonoidHom m.toAddMonoidHom (b3_periodF ℂ C.C) hcomp.symm)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem selectedPeriodMark
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ j, 0 < (b.val j).re) →
      (fun j ↦ (r : ℂ) * b.val j) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (markedPrintedGeometricPrymFamily.cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (markedPrintedGeometricPrymFamily.factor (s ⟨_, hmem b hb⟩)).coefficient
        (ambient b hb x))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    let k := s ⟨_, hmem b hb⟩
    let C := markedPrintedGeometricPrymFamily.cover k
    let B := markedPrintedGeometricPrymFamily.factor k
    ∃ e : b63l_saturation (LinearMap.range (a b)) ≃+ B.lattice C,
      (∀ l, (e l).val = ambient b hb l.val) ∧
      ∀ l, selectedFactorPeriodsOfAmbient s r hmem L a ambient ha b hb l =
        factorPeriodMark C B (e l) :=
  selectedFactorPeriodsOfAmbient_mark s r hmem L a ambient ha b hb

set_option maxHeartbeats 400000 in
private theorem family_periodEval_of_mark_eq {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix) (k : D.S)
    {y : b2_abelianLattice (D.toPrymFamily.fiber k).X} {z : (D.factor k).lattice (D.cover k)}
    (c : HQ (D.toPrymFamily.fiber k).X 1) {v : ℚ}
    (hy : y = factorPeriodMark (D.cover k) (D.factor k) z)
    (hc : b63g4_periodEval (D.toPrymFamily.fiber k).X y c = v) :
    b63g4_periodEval ((D.factor k).fiber (D.cover k)).X
      (factorPeriodMark (D.cover k) (D.factor k) z) c = v := by
  subst hy
  exact hc

set_option maxHeartbeats 400000 in
private theorem family_mark_apply {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix) {k₁ k₂ : D.S}
    {H S : Type} [AddCommGroup H] [AddCommGroup S]
    (sat : H ≃+ S) (mark : S ≃+ b2_abelianLattice (D.toPrymFamily.fiber k₁).X)
    (e : S ≃+ (D.factor k₁).lattice (D.cover k₁))
    (total : H ≃+ b2_abelianLattice (D.toPrymFamily.fiber k₂).X)
    (m : H ≃+ (D.factor k₂).lattice (D.cover k₂))
    (hk : k₁ = k₂) (htotal : ∀ l, HEq (total l) (mark (sat l)))
    (hm : ∀ l, HEq (m l) (e (sat l)))
    (h : ∀ s, mark s = factorPeriodMark (D.cover k₁) (D.factor k₁) (e s)) (l : H) :
    total l = factorPeriodMark (D.cover k₂) (D.factor k₂) (m l) := by
  subst hk
  rw [eq_of_heq (htotal l), eq_of_heq (hm l)]
  exact h (sat l)

set_option maxHeartbeats 400000 in
private theorem family_filtration_of_mark {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix) (k : D.S)
    {H : Type} [AddCommGroup H] (F : Submodule ℂ (ℂ ⊗[ℤ] H))
    (m : H ≃+ (D.factor k).lattice (D.cover k))
    (mark : H ≃+ b2_abelianLattice (D.toPrymFamily.fiber k).X)
    (compare : b2b_dual H ≃ₗ[ℚ] HQ (D.toPrymFamily.fiber k).X 1)
    (hpull : F = ((D.factor k).filtration (D.cover k)).comap (b2_cplxMap m.toAddMonoidHom))
    (hmark : ∀ l, mark l = factorPeriodMark (D.cover k) (D.factor k) (m l))
    (heval : ∀ x l, b63g4_periodEval (D.toPrymFamily.fiber k).X (mark l) (compare x) = x l) :
    (b2b_filtration H F 1).map (compare.toLinearMap.baseChange ℂ) =
      b60c_F (D.toPrymFamily.fiber k) :=
  factorFiltration_of_periodEval (D.cover k) (D.factor k) F m compare hpull
    (fun x l ↦ family_periodEval_of_mark_eq D k (compare x) (hmark l) (heval x l))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem slit_factor_marking
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    let k := select (point b hb)
    let C := markedPrintedGeometricPrymFamily.cover k
    let B := markedPrintedGeometricPrymFamily.factor k
    let H := (MarkedFullBasePrymTransport.periods hcover hmono walks).fiber b
    ∃ m : H ≃+ B.lattice C,
      (B.lattice C).subtype.toAddMonoidHom.comp m.toAddMonoidHom =
        (slitAmbientMark hcover hmono walks b hb).toAddEquiv.toAddMonoidHom.comp
          (inclusion hcover hmono walks b) ∧
      ∀ l, slitPrymMark hcover hmono walks b hb l = factorPeriodMark C B (m l) := by
  refine Exists.elim (selectedPeriodMark select markedRootPlumbingRadius
    (fun u hu ↦ (point u hu).property) (fullBasePeriods hcover hmono walks)
    (MarkedFullBasePrymTransport.numerator hcover hmono walks) (slitAmbientMark hcover hmono walks)
    (numerator_period_compat hcover hmono walks) b hb) ?_
  intro e he
  refine ⟨(saturationMark hcover hmono walks b).trans e,
    AddMonoidHom.ext (fun l ↦ he.1 (saturationMark hcover hmono walks b l)), fun l ↦ ?_⟩
  exact family_mark_apply markedPrintedGeometricPrymFamily (saturationMark hcover hmono walks b)
    (selectedFactorPeriodsOfAmbient select markedRootPlumbingRadius
      (fun u hu ↦ (point u hu).property) (fullBasePeriods hcover hmono walks)
      (MarkedFullBasePrymTransport.numerator hcover hmono walks) (slitAmbientMark hcover hmono walks)
      (numerator_period_compat hcover hmono walks) b hb)
    e (slitPrymMark hcover hmono walks b hb) ((saturationMark hcover hmono walks b).trans e)
    rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) he.2 l

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem integralAssembly_preserves_slit_filtration_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks)) :
    ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      ((b2b_vhs (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks) h).F 1 b).map
        (((integralAssembly hcover hmono walks h).choose b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((PrintedPrym).fiber (select (point b hb))) := by
  intro b hb
  refine Exists.elim (slit_factor_marking hcover hmono walks b hb) ?_
  intro m hm
  exact family_filtration_of_mark markedPrintedGeometricPrymFamily (select (point b hb))
    (MarkedFullBasePrymTransport.filtration hcover hmono walks b) m
    (slitPrymMark hcover hmono walks b hb) ((integralAssembly hcover hmono walks h).choose b hb)
    (pullback_of_slit_inclusion_aux hcover hmono walks b hb m hm.1) hm.2
    ((integralAssembly hcover hmono walks h).choose_spec.1 b hb)

#print axioms slit_factor_marking
#print axioms integralAssembly_preserves_slit_filtration_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitFiltration
