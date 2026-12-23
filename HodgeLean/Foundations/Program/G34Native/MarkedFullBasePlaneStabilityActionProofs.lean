module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlit
public import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsH1
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotionDefs
public import HodgeLean.Foundations.Program.G34Native.SaturatedProjector
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators Matrix UpperHalfPlane TensorProduct
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityActionProofs

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedUnitSlit (select point)
open MarkedFullBasePrymTransport (periods slitPrymMark)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedFullBasePrymTransport (numerator inclusion retraction saturationMark)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

set_option maxHeartbeats 400000 in
/-- The quadratic group-ring endomorphism commutes with transport of the continued curve
periods (the pattern of `numerator_transport_aux`, with `quadratic_fixed`).
Source: G34 v1.5, §3, proof of Lemma 3.5 (`lem:constancy`: `ι` acts by flat endomorphisms);
`GeometricPrymFamily.quadratic_fixed`, `MarkedReferencePrymMotion.periodGroupEnd`. -/
theorem quadratic_transport {b c : boundary_punctured 17}
    (path : Path.Homotopic.Quotient b c) (x : (fullBasePeriods hcover hmono walks).fiber b) :
    (fullBasePeriods hcover hmono walks).transport path
        (b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)
          (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).quadratic_coefficient x) =
      b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex c)).C)
        (markedPrintedGeometricPrymFamily.factor (fullBaseIndex c)).quadratic_coefficient
        ((fullBasePeriods hcover hmono walks).transport path x) := by
  let F := printedCommonWindowFamily hcover hmono
  let C := markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)
  let D := markedPrintedGeometricPrymFamily.cover (fullBaseIndex c)
  let E : C.C ≃ₜ D.C := compactMove F walks path
  let a := (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).quadratic_coefficient
  let a' := (markedPrintedGeometricPrymFamily.factor (fullBaseIndex c)).quadratic_coefficient
  have hcoeff : a = a' :=
    (markedPrintedGeometricPrymFamily.quadratic_fixed (fullBaseIndex b)).trans
      (markedPrintedGeometricPrymFamily.quadratic_fixed (fullBaseIndex c)).symm
  let P := retainedCoverPeriodMark (C := C) (D := D) E
  change P (b4_groupEnd ℂ a x) = b4_groupEnd ℂ a' (P x)
  calc
    P (b4_groupEnd ℂ a x) = b4_groupEnd ℂ a (P x) :=
      MarkedReferencePrymMotion.periodGroupEnd E
        ((compactMove_continuation_laws F walks).2.2 path) a x
    _ = b4_groupEnd ℂ a' (P x) :=
      congrArg (fun coefficient ↦ b4_groupEnd ℂ coefficient (P x)) hcoeff

set_option maxHeartbeats 400000 in
/-- The quadratic action preserves the saturated numerator image (`commutes` on the
projector lattice).
Source: `CurveFactorData.commutes`; `projectorLattice_eq_saturation`. -/
theorem quadratic_mapsTo {Λ : Type} [AddCommGroup Λ] [Module.IsTorsionFree ℤ Λ]
    (a q : Λ →+ Λ) (N : ℕ) (hN : N ≠ 0) (ha : ∀ x, a (a x) = N • a x)
    (hcomm : ∀ x, a (q x) = q (a x)) (x : Λ)
    (hx : x ∈ b63l_saturation (LinearMap.range a.toIntLinearMap)) :
    q x ∈ b63l_saturation (LinearMap.range a.toIntLinearMap) := by
  rw [← projectorLattice_eq_saturation a N hN ha, mem_projectorLattice] at hx ⊢
  rw [hcomm, hx, map_nsmul]

set_option maxHeartbeats 400000 in
/-- The quadratic action restricted to the saturated image, read through a marking `e`: it is
nonzero, it is `q` under `e`, and the retracted action `retract (q (e l))` is `N` times it.
Source: `CurveFactorData.quadratic_sq`; `RelativePrymRetraction.retract`. -/
theorem restricted_quadratic {Λ K : Type} [AddCommGroup Λ] [AddCommGroup K]
    [Module.IsTorsionFree ℤ Λ] (a q : Λ →+ Λ) (N : ℕ) (hN : N ≠ 0)
    (ha : ∀ x, a (a x) = N • a x) (hcomm : ∀ x, a (q x) = q (a x))
    (hsq : ∀ x : projectorLattice a N, q (q x) = (-3 : ℤ) • (x : Λ))
    [Nontrivial (projectorLattice a N)]
    (e : K ≃+ b63l_saturation (LinearMap.range a.toIntLinearMap)) :
    ∃ τ : K →+ K, τ ≠ 0 ∧ (∀ l, (e (τ l) : Λ) = q (e l)) ∧
      ∀ l, RelativePrymRetraction.retract a.toIntLinearMap e (q (e l : Λ)) = N • τ l := by
  let S := b63l_saturation (LinearMap.range a.toIntLinearMap)
  let R : S →ₗ[ℤ] S := q.toIntLinearMap.restrict (p := S) (q := S)
    (fun x hx ↦ quadratic_mapsTo a q N hN ha hcomm x hx)
  let τ : K →+ K := e.symm.toAddMonoidHom.comp (R.toAddMonoidHom.comp e.toAddMonoidHom)
  have he : ∀ l, (e (τ l) : Λ) = q (e l) := fun l ↦
    congrArg Subtype.val (e.apply_symm_apply (R (e l)))
  refine ⟨τ, ?_, he, ?_⟩
  · intro h0
    obtain ⟨v, hv0⟩ := exists_ne (0 : projectorLattice a N)
    have hv' : (v : Λ) ∈ b63l_saturation (LinearMap.range a.toIntLinearMap) :=
      (projectorLattice_eq_saturation a N hN ha) ▸ v.property
    apply hv0
    have hl : e (e.symm ⟨v, hv'⟩) = ⟨v, hv'⟩ := e.apply_symm_apply _
    have h0' : τ (e.symm ⟨v, hv'⟩) = 0 := DFunLike.congr_fun h0 _
    have hq : q v = 0 := by
      have h1 := he (e.symm ⟨v, hv'⟩)
      rw [h0', map_zero, ZeroMemClass.coe_zero, hl] at h1
      exact h1.symm
    have h3 : (-3 : ℤ) • (v : Λ) = 0 := by rw [← hsq v, hq, map_zero]
    exact Subtype.ext ((smul_eq_zero_iff_right (by norm_num : (-3 : ℤ) ≠ 0)).mp h3)
  · intro l
    have key : ∀ x ∈ b63l_saturation (LinearMap.range a.toIntLinearMap), a (q x) = N • q x := by
      intro x hx
      have h := quadratic_mapsTo a q N hN ha hcomm x hx
      rw [← projectorLattice_eq_saturation a N hN ha, mem_projectorLattice] at h
      exact h
    have hqx := key _ (e l).property
    have h1 : (e (RelativePrymRetraction.retract a.toIntLinearMap e (q (e l : Λ))) : Λ) =
        a (q (e l)) :=
      congrArg Subtype.val (e.apply_symm_apply _)
    have h2 : (e (N • τ l) : Λ) = N • q (e l) := by
      rw [map_nsmul, AddSubmonoidClass.coe_nsmul, he]
    exact e.injective (Subtype.ext (h1.trans (hqx.trans h2.symm)))

set_option maxHeartbeats 400000 in
/-- On every fibre of the full-base Prym periods, the restricted quadratic action.
Source: G34 v1.5, §3, proof of Lemma 3.5 (`lem:constancy`); `GeometricPrymFamily.rank`. -/
theorem tau1_exists :
    ∃ τ : ∀ b, (periods hcover hmono walks).fiber b →+ (periods hcover hmono walks).fiber b,
      ∀ b, τ b ≠ 0 ∧
        (∀ l, inclusion hcover hmono walks b (τ b l) =
          b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)
            (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).quadratic_coefficient
            (inclusion hcover hmono walks b l)) ∧
        ∀ l, retraction hcover hmono walks b
            (b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)
              (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).quadratic_coefficient
              (inclusion hcover hmono walks b l)) =
          (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).denominator • τ b l := by
  have hb (b : boundary_punctured 17) := by
    let C := markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)
    let P := markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)
    haveI : Nontrivial (P.lattice C) := Module.nontrivial_of_finrank_pos (R := ℤ)
      (by rw [markedPrintedGeometricPrymFamily.rank (fullBaseIndex b)]; norm_num)
    exact restricted_quadratic (b4_groupEnd ℂ (C := C.C) P.coefficient)
      (b4_groupEnd ℂ (C := C.C) P.quadratic_coefficient) P.denominator P.denominator_ne_zero
      P.projector_sq P.commutes P.quadratic_sq (saturationMark hcover hmono walks b)
  choose τ hτ using hb
  exact ⟨τ, hτ⟩

set_option maxHeartbeats 400000 in
/-- Any fibrewise action that is `q` under `inclusion` is flat (inclusion law of
`saturatedTransport` and `quadratic_transport`).
Source: G34 v1.5, §3, proof of Lemma 3.5 (`lem:constancy`: `ι` acts by flat endomorphisms);
`MarkedFullBasePrymTransport.saturatedTransport`. -/
theorem tau1_flat
    (τ : ∀ b, (periods hcover hmono walks).fiber b →+ (periods hcover hmono walks).fiber b)
    (hτ : ∀ b l, inclusion hcover hmono walks b (τ b l) =
      b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)
        (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).quadratic_coefficient
        (inclusion hcover hmono walks b l))
    {b c : boundary_punctured 17} (γ : Path.Homotopic.Quotient b c)
    (l : (periods hcover hmono walks).fiber b) :
    (periods hcover hmono walks).transport γ (τ b l) =
      τ c ((periods hcover hmono walks).transport γ l) := by
  have hmark : ∀ y : (periods hcover hmono walks).fiber b,
      inclusion hcover hmono walks c ((periods hcover hmono walks).transport γ y) =
        (fullBasePeriods hcover hmono walks).transport γ (inclusion hcover hmono walks b y) :=
    fun y ↦ (MarkedFullBasePrymTransport.saturatedTransport hcover hmono walks).choose_spec.choose_spec
      γ y
  have hinj : Function.Injective (inclusion hcover hmono walks c) := fun x y h ↦
    (saturationMark hcover hmono walks c).injective (Subtype.ext h)
  apply hinj
  rw [hmark, hτ b, quadratic_transport hcover hmono walks γ, hτ c, hmark]

set_option maxHeartbeats 400000 in
/-- The slit identification `slitAmbientMark` (an index cast) intertwines the numerator
endomorphisms (the `compat` pattern of `slitPrymMark`).
Source: `MarkedPrintedBaseComparison.fullBaseIndex_eq_slit`;
`MarkedFullBasePrymTransport.slitAmbientMark`. -/
theorem slitAmbient_numerator (u : boundary_punctured 17) (hu : ∀ j, 0 < (u.val j).re)
    (x : (fullBasePeriods hcover hmono walks).fiber u) :
    MarkedFullBasePrymTransport.slitAmbientMark hcover hmono walks u hu
        (numerator hcover hmono walks u x) =
      b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (select (point u hu))).C)
        (markedPrintedGeometricPrymFamily.factor (select (point u hu))).coefficient
        (MarkedFullBasePrymTransport.slitAmbientMark hcover hmono walks u hu x) := by
  let L := fullBasePeriods hcover hmono walks
  let j := fullBaseIndex u
  have atIndex (j' : PrintedCoverIndex) (eq : j = j') :
      let m : L.fiber u ≃ₗ[ℤ] b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover j').C :=
        eq ▸ (LinearEquiv.refl ℤ _ : L.fiber u ≃ₗ[ℤ]
          b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover j).C)
      m (numerator hcover hmono walks u x) =
        b4_groupEnd ℂ (markedPrintedGeometricPrymFamily.factor j').coefficient (m x) := by
    cases eq
    rfl
  exact atIndex _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit u hu)

set_option maxHeartbeats 400000 in
/-- The slit identification `slitAmbientMark` (an index cast) intertwines the quadratic
group-ring endomorphisms.
Source: `MarkedPrintedBaseComparison.fullBaseIndex_eq_slit`;
`MarkedFullBasePrymTransport.slitAmbientMark`. -/
theorem slitAmbient_quadratic (u : boundary_punctured 17) (hu : ∀ j, 0 < (u.val j).re)
    (x : (fullBasePeriods hcover hmono walks).fiber u) :
    MarkedFullBasePrymTransport.slitAmbientMark hcover hmono walks u hu
        (b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex u)).C)
          (markedPrintedGeometricPrymFamily.factor (fullBaseIndex u)).quadratic_coefficient x) =
      b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (select (point u hu))).C)
        (markedPrintedGeometricPrymFamily.factor (select (point u hu))).quadratic_coefficient
        (MarkedFullBasePrymTransport.slitAmbientMark hcover hmono walks u hu x) := by
  let L := fullBasePeriods hcover hmono walks
  let j := fullBaseIndex u
  have atIndex (j' : PrintedCoverIndex) (eq : j = j') :
      let m : L.fiber u ≃ₗ[ℤ] b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover j').C :=
        eq ▸ (LinearEquiv.refl ℤ _ : L.fiber u ≃ₗ[ℤ]
          b3_periodLattice ℂ (markedPrintedGeometricPrymFamily.cover j).C)
      m (b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover j).C)
          (markedPrintedGeometricPrymFamily.factor j).quadratic_coefficient x) =
        b4_groupEnd ℂ (markedPrintedGeometricPrymFamily.factor j').quadratic_coefficient (m x) := by
    cases eq
    rfl
  exact atIndex _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit u hu)

set_option maxHeartbeats 400000 in
/-- On a retained curve factor, the saturated factor marking carries `operator` to the period
transpose `W.J` (`CurveFactorData.h1_quadratic` read through `curveFactor_h1_eval_mark`).
Source: G34 v1.5, Lemma 3.3 (`lem:weiltype`); `CurveFactorData.h1_quadratic`,
`curveFactor_h1_eval_mark`. -/
theorem curveFactor_periodEval_operator {G : Type} [Group G] [Fintype G] {n : ℕ}
    (C : GaloisCurveCover G n) (P : CurveFactorData C) (y : P.lattice C)
    (φ : HQ (P.fiber C).X 1) :
    letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) :=
      b3_periodLattice_finite (Module.finrank_self ℂ)
    letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
    b63g4_periodEval (P.fiber C).X
        (saturatedFactorMark (b4_groupEnd ℂ P.coefficient) P.denominator P.projector_sq
          P.denominator_ne_zero (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
          (b4_groupEnd_periodF C.holomorphic_action P.coefficient) P.intersection
          (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) P.intersection
            P.intersection_spec)
          (P.operator C) (P.operator_sq C) (P.operator_preserves C) (P.operator C y)) φ =
      b63g4_periodEval (P.fiber C).X
        (saturatedFactorMark (b4_groupEnd ℂ P.coefficient) P.denominator P.projector_sq
          P.denominator_ne_zero (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
          (b4_groupEnd_periodF C.holomorphic_action P.coefficient) P.intersection
          (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) P.intersection
            P.intersection_spec)
          (P.operator C) (P.operator_sq C) (P.operator_preserves C) y) ((P.fiber C).W.J φ) := by
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) :=
    b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  exact ((curveFactor_h1_eval_mark C P φ (P.operator C y)).symm.trans
    (P.h1_quadratic C φ y).symm).trans (curveFactor_h1_eval_mark C P ((P.fiber C).W.J φ) y)

set_option maxHeartbeats 400000 in
/-- On a geometric Prym family, a marking that is the saturated factor marking after `m`
carries an action that `m` reads as `operator` to the period transpose `W.J`.
Source: G34 v1.5, Lemma 3.3 (`lem:weiltype`); `CurveFactorData.h1_quadratic`. -/
theorem family_hadj_of_mark {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix) (k : D.S)
    {S : Type} [AddCommGroup S]
    (mark : S ≃+ b2_abelianLattice (D.toPrymFamily.fiber k).X)
    (m : S ≃+ (D.factor k).lattice (D.cover k))
    (hm : letI : Module.Finite ℤ (b3_periodLattice ℂ (D.cover k).C) :=
        b3_periodLattice_finite (Module.finrank_self ℂ)
      letI : Module.Free ℤ (b3_periodLattice ℂ (D.cover k).C) := b3_periodLattice_free
      ∀ s, mark s =
        saturatedFactorMark (b4_groupEnd ℂ (D.factor k).coefficient) (D.factor k).denominator
          (D.factor k).projector_sq (D.factor k).denominator_ne_zero
          (b3_periodF ℂ (D.cover k).C) (b3_isWeightOne (Module.finrank_self ℂ))
          (b4_groupEnd_periodF (D.cover k).holomorphic_action (D.factor k).coefficient)
          (D.factor k).intersection
          (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) (D.factor k).intersection
            (D.factor k).intersection_spec)
          ((D.factor k).operator (D.cover k)) ((D.factor k).operator_sq (D.cover k))
          ((D.factor k).operator_preserves (D.cover k)) (m s))
    (t : S →+ S) (ht : ∀ s, m (t s) = (D.factor k).operator (D.cover k) (m s))
    (s : S) (φ : HQ (D.toPrymFamily.fiber k).X 1) :
    b63g4_periodEval (D.toPrymFamily.fiber k).X (mark (t s)) φ =
      b63g4_periodEval (D.toPrymFamily.fiber k).X (mark s) ((D.toPrymFamily.fiber k).W.J φ) := by
  letI : Module.Finite ℤ (b3_periodLattice ℂ (D.cover k).C) :=
    b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ (D.cover k).C) := b3_periodLattice_free
  rw [hm, hm, ht]
  exact curveFactor_periodEval_operator (D.cover k) (D.factor k) (m s) φ

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- Any fibrewise action that is `q` under `inclusion` meets `hadj`: through
`selectedFactorPeriodsOfAmbient_mark`, `slitPrymMark` reads it as `CurveFactorData.operator`
(the restriction of `q`, after the index cast `slitAmbient_quadratic`).
Source: G34 v1.5, Lemma 3.3 (`lem:weiltype`); `selectedFactorPeriodsOfAmbient_mark`,
`CurveFactorData.h1_quadratic`. -/
theorem tau1_hadj
    (τ : ∀ b, (periods hcover hmono walks).fiber b →+ (periods hcover hmono walks).fiber b)
    (hτ : ∀ b l, inclusion hcover hmono walks b (τ b l) =
      b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)).C)
        (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).quadratic_coefficient
        (inclusion hcover hmono walks b l))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (l : (periods hcover hmono walks).fiber b)
    (φ : HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (select (point b hb))).X 1) :
    b63g4_periodEval (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (select (point b hb))).X
        (slitPrymMark hcover hmono walks b hb (τ b l)) φ =
      b63g4_periodEval
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (select (point b hb))).X
        (slitPrymMark hcover hmono walks b hb l)
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (select (point b hb))).W.J φ) := by
  obtain ⟨e, he, hsel⟩ := selectedFactorPeriodsOfAmbient_mark select markedRootPlumbingRadius
    (fun u hu ↦ (point u hu).property) (fullBasePeriods hcover hmono walks)
    (numerator hcover hmono walks) (MarkedFullBasePrymTransport.slitAmbientMark hcover hmono walks)
    (slitAmbient_numerator hcover hmono walks) b hb
  have hop : ∀ y, e (saturationMark hcover hmono walks b (τ b y)) =
      (markedPrintedGeometricPrymFamily.factor (select (point b hb))).operator
        (markedPrintedGeometricPrymFamily.cover (select (point b hb)))
        (e (saturationMark hcover hmono walks b y)) := by
    intro y
    apply Subtype.ext
    refine (he _).trans ?_
    refine ((congrArg (MarkedFullBasePrymTransport.slitAmbientMark hcover hmono walks b hb)
      (hτ b y)).trans (slitAmbient_quadratic hcover hmono walks b hb _)).trans ?_
    exact congrArg
      (b4_groupEnd ℂ (C := (markedPrintedGeometricPrymFamily.cover (select (point b hb))).C)
        (markedPrintedGeometricPrymFamily.factor (select (point b hb))).quadratic_coefficient)
      (he _).symm
  exact family_hadj_of_mark markedPrintedGeometricPrymFamily (select (point b hb))
    (slitPrymMark hcover hmono walks b hb) ((saturationMark hcover hmono walks b).trans e)
    (fun y ↦ hsel (saturationMark hcover hmono walks b y)) (τ b) hop l φ

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityActionProofs

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStability

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedUnitSlit (select point)
open MarkedFullBasePrymTransport (periods slitPrymMark)

local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

theorem exists_flat_prym_lattice_action_aux :
    ∃ τ : ∀ b, (periods hcover hmono walks).fiber b →+ (periods hcover hmono walks).fiber b,
      (∀ b, τ b ≠ 0) ∧
      (∀ {b c} (γ : Path.Homotopic.Quotient b c) (l : (periods hcover hmono walks).fiber b),
        (periods hcover hmono walks).transport γ (τ b l) =
          τ c ((periods hcover hmono walks).transport γ l)) ∧
      ∀ b (hb : ∀ j, 0 < (b.val j).re) (l : (periods hcover hmono walks).fiber b) φ,
        b63g4_periodEval ((PrintedPrym).fiber (select (point b hb))).X
            (slitPrymMark hcover hmono walks b hb (τ b l)) φ =
          b63g4_periodEval ((PrintedPrym).fiber (select (point b hb))).X
            (slitPrymMark hcover hmono walks b hb l)
            (((PrintedPrym).fiber (select (point b hb))).W.J φ) := by
  obtain ⟨τ, hτ⟩ := MarkedFullBasePlaneStabilityActionProofs.tau1_exists hcover hmono walks
  exact ⟨τ, fun b ↦ (hτ b).1,
    fun γ l ↦ MarkedFullBasePlaneStabilityActionProofs.tau1_flat hcover hmono walks τ
      (fun b ↦ (hτ b).2.1) γ l,
    fun b hb l φ ↦ MarkedFullBasePlaneStabilityActionProofs.tau1_hadj hcover hmono walks τ
      (fun b ↦ (hτ b).2.1) b hb l φ⟩

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStability
