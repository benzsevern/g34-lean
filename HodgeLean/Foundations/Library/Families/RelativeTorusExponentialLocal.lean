module

public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialLocalProofs
public import Mathlib.Topology.IsLocalHomeomorph
import HodgeLean.Foundations.Library.Families.RelativeTorusLieChartsDefs
import HodgeLean.Foundations.Library.Families.SmoothPullbackChartsDefs
import HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A relative exponential chart over a continuous base
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set TopologicalSpace
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj MonoidalCategory Topology

namespace HodgeLean.Foundations.Library.Families.RelativeTorusExponentialLocal

open RelativeTorusExponential (PullbackPoints fibreExp pointInPullback)
open RelativeDegreeOnePeriodCoordinates (fibreDimension)
open RelativeTorusLieCharts (fibreExpHom)
open SmoothPullbackCharts (ofSection toSection)

/-- The framed exponential has an open chart along the zero section of a continuous pullback.
Source: SGA 7 I (1972), Exposé IX, §§13.1.3–13.1.5 (relative analytic uniformization).
G34 v1.5, §6, proof of `thm:transfer` (application on the polydisc, checked against the source). -/
theorem exists_local_fibreExp_zeroChart
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (hq : Continuous q)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) (b₀ : B) :
    ∃ (U : Opens B) (_ : b₀ ∈ U) (r : ℕ)
      (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ))
      (e : OpenPartialHomeomorph (U × (Fin r → ℂ)) (PullbackPoints M A (fun b : U ↦ q b))),
      (∀ b : U, (b, 0) ∈ e.source) ∧
      EqOn (fun p : U × (Fin r → ℂ) ↦
        pointInPullback A (fun b : U ↦ q b) p.1
          (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2))) e e.source :=
  exists_local_fibreExp_zeroChart_aux M A q hq hP b₀

private theorem continuous_of_zeroChart
    {B V T : Type*} [TopologicalSpace B] [TopologicalSpace T]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : B × V → T) (e : OpenPartialHomeomorph (B × V) T)
    (hzero : ∀ b, (b, 0) ∈ e.source) (hexp : EqOn F e e.source)
    (multiple : ℕ → T → T) (hmultiple : ∀ n, Continuous (multiple n))
    (hscale : ∀ (n : ℕ) b v, F (b, (n : ℂ) • v) = multiple n (F (b, v))) :
    Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have ht : Tendsto (fun n : ℕ ↦ (p.1, ((n + 1 : ℕ) : ℂ)⁻¹ • p.2)) atTop
      (𝓝 (p.1, (0 : V))) := by
    have hi : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.prodMk_nhds (by simpa only [zero_smul] using hi.smul_const p.2)
  obtain ⟨k, hk⟩ := (ht.eventually (e.open_source.mem_nhds (hzero p.1))).exists
  let n := k + 1
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  let s (z : B × V) : B × V := (z.1, (n : ℂ)⁻¹ • z.2)
  have hs : Continuous s := continuous_fst.prodMk (continuous_snd.const_smul _)
  have hsp : s p ∈ e.source := hk
  have hc := (hmultiple n).continuousAt.comp (x := p)
    ((e.continuousOn.continuousAt (e.open_source.mem_nhds hsp)).comp hs.continuousAt)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsp)] with z hz
  change F z = multiple n (e (s z))
  rw [← hexp hz, ← hscale]
  rw [smul_inv_smul₀ hn]

private theorem continuous_section_comp
    {B Q : Type} [TopologicalSpace B] [TopologicalSpace Q]
    {M : Over (Spec ↧ℂ)} {X : Over M.left} {q : B → ComplexPoint M}
    (b : Q → B) (x : ∀ z, Over.mk (q (b z)).left ⟶ X)
    (hx : Continuous (fun z ↦ ofSection q (b z) (x z))) (m : X ⟶ X) :
    Continuous (fun z ↦ ofSection q (b z) (x z ≫ m)) := by
  let m' : Over.mk (X.hom ≫ M.hom) ⟶ Over.mk (X.hom ≫ M.hom) :=
    Over.homMk m.left (by
      change m.left ≫ X.hom ≫ M.hom = X.hom ≫ M.hom
      rw [← Category.assoc, Over.w m])
  have hbase : Continuous b := continuous_fst.comp (continuous_subtype_val.comp hx)
  have hval := (Point.continuous_map m').comp (continuous_snd.comp (continuous_subtype_val.comp hx))
  exact ((hbase.prodMk hval).subtype_mk _).congr (fun _ ↦ Subtype.ext rfl)

private theorem continuous_section_mul
    {B Q : Type} [TopologicalSpace B] [TopologicalSpace Q]
    {M : Over (Spec ↧ℂ)} {X : Over M.left} [GrpObj X] {q : B → ComplexPoint M}
    (b : Q → B) (x y : ∀ z, Over.mk (q (b z)).left ⟶ X)
    (hx : Continuous (fun z ↦ ofSection q (b z) (x z)))
    (hy : Continuous (fun z ↦ ofSection q (b z) (y z))) :
    Continuous (fun z ↦ ofSection q (b z) (x z * y z)) := by
  obtain ⟨e, he⟩ := Hilbert.complexPointsPullbackHomeomorph X.hom X.hom M.hom
  let T : Over (Spec ↧ℂ) := Over.mk (X.hom ≫ M.hom)
  let R : Over (Spec ↧ℂ) := Over.mk (pullback.snd X.hom X.hom ≫ X.hom ≫ M.hom)
  let p : T ⟶ M := SmoothPullbackCharts.projection M X
  let pair (z : Q) : {w : ComplexPoint T × ComplexPoint T // Point.map p w.1 = Point.map p w.2} :=
    ⟨((ofSection q (b z) (x z)).val.2, (ofSection q (b z) (y z)).val.2),
      (ofSection q (b z) (x z)).property.trans (ofSection q (b z) (y z)).property.symm⟩
  let m : R ⟶ T := Over.homMk μ[X].left (by
    change μ[X].left ≫ X.hom ≫ M.hom = pullback.snd X.hom X.hom ≫ X.hom ≫ M.hom
    have hm : μ[X].left ≫ X.hom = pullback.fst X.hom X.hom ≫ X.hom := Over.w μ[X]
    rw [← Category.assoc, hm, pullback.condition, Category.assoc])
  have hb : Continuous b := continuous_fst.comp (continuous_subtype_val.comp hx)
  have hp : Continuous pair :=
    ((continuous_snd.comp (continuous_subtype_val.comp hx)).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp hy))).subtype_mk _
  have hm (z : Q) : Point.map m (e.symm (pair z)) = (ofSection q (b z) (x z * y z)).val.2 := by
    have hpair := (he (e.symm (pair z))).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply (pair z)))
    have hw : (x z).left ≫ X.hom = (y z).left ≫ X.hom :=
      (Over.w (x z)).trans (Over.w (y z)).symm
    have hl : (e.symm (pair z)).left = (lift (x z) (y z)).left := by
      apply pullback.hom_ext
      · have hf : (lift (x z) (y z)).left ≫ pullback.fst X.hom X.hom = (x z).left :=
          pullback.lift_fst _ _ hw
        exact (congrArg (fun w : ComplexPoint T × ComplexPoint T ↦ w.1.left) hpair).trans hf.symm
      · have hs : (lift (x z) (y z)).left ≫ pullback.snd X.hom X.hom = (y z).left :=
          pullback.lift_snd _ _ hw
        exact (congrArg (fun w : ComplexPoint T × ComplexPoint T ↦ w.2.left) hpair).trans hs.symm
    apply Over.OverMorphism.ext
    change (e.symm (pair z)).left ≫ m.left = (x z * y z).left
    rw [hl, Hom.mul_def]
    rfl
  have hval := (Point.continuous_map m).comp (e.symm.continuous.comp hp)
  have hc : Continuous (fun z ↦ (ofSection q (b z) (x z * y z)).val) := by
    apply (hb.prodMk hval).congr
    intro z
    exact Prod.ext rfl (hm z)
  exact hc.subtype_mk _

/-- An exponential chart along the zero section gives a local homeomorphism on the whole
framed pullback. Rescaling gives continuity, and fibrewise translations move the chart.
Source: Conrad, `Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic` (2005), §7.1.
The rescaling argument follows `RelativeExponentialContinuation.analytic_exp_and_kernel_sections`. -/
theorem fibreExp_isLocalHomeomorph_of_zeroChart
    {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) {r : ℕ}
    (frame : ∀ b, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ))
    (e : OpenPartialHomeomorph (B × (Fin r → ℂ)) (PullbackPoints M A q))
    (hzero : ∀ b, (b, 0) ∈ e.source)
    (he : EqOn (fun p : B × (Fin r → ℂ) ↦
      pointInPullback A q p.1 (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2))) e e.source) :
    IsLocalHomeomorph (fun p : B × (Fin r → ℂ) ↦
      pointInPullback A q p.1 (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2))) := by
  let V := Fin r → ℂ
  let P := PullbackPoints M A q
  let F (p : B × V) : P := pointInPullback A q p.1
    (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2))
  let s (b : B) (v : V) : Over.mk (q b).left ⟶ A.total := toSection (F (b, v))
  have hsection (z : P) : ofSection q z.val.1 (toSection z) = z := Subtype.ext rfl
  have hread (b : B) (x : Over.mk (q b).left ⟶ A.total) :
      toSection (ofSection q b x) = x := Over.OverMorphism.ext rfl
  have hmul (b : B) (v w : V) : s b (v + w) = s b v * s b w := by
    change b1_fiber_complexPoints_group A (q b) ((fibreExpHom A (q b) (hP b)) (frame b (v + w))).toMul =
      b1_fiber_complexPoints_group A (q b) ((fibreExpHom A (q b) (hP b)) (frame b v)).toMul *
        b1_fiber_complexPoints_group A (q b) ((fibreExpHom A (q b) (hP b)) (frame b w)).toMul
    rw [map_add, map_add, toMul_add, map_mul]
  let multiple (n : ℕ) (z : P) : P := ofSection q z.val.1 (toSection z ≫ (𝟙 A.total) ^ n)
  have hmultiple (n : ℕ) : Continuous (multiple n) :=
    continuous_section_comp (fun z : P ↦ z.val.1) toSection
      (continuous_id.congr (fun z ↦ (hsection z).symm)) _
  have hscale (n : ℕ) (b : B) (v : V) : F (b, (n : ℂ) • v) = multiple n (F (b, v)) := by
    have hp : s b ((n : ℂ) • v) = s b v ^ n := by
      change b1_fiber_complexPoints_group A (q b)
        ((fibreExpHom A (q b) (hP b)) (frame b ((n : ℂ) • v))).toMul =
          b1_fiber_complexPoints_group A (q b)
            ((fibreExpHom A (q b) (hP b)) (frame b v)).toMul ^ n
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul, toMul_nsmul, map_pow]
    change F (b, (n : ℂ) • v) = ofSection q b (s b v ≫ (𝟙 A.total) ^ n)
    rw [MonObj.comp_pow, Category.comp_id, ← hp]
    exact (hsection _).symm
  have hF := continuous_of_zeroChart F e hzero he multiple hmultiple hscale
  have hneg (b : B) (v : V) : s b (-v) = (s b v)⁻¹ := by
    change b1_fiber_complexPoints_group A (q b) ((fibreExpHom A (q b) (hP b)) (frame b (-v))).toMul =
      (b1_fiber_complexPoints_group A (q b) ((fibreExpHom A (q b) (hP b)) (frame b v)).toMul)⁻¹
    rw [map_neg, map_neg, toMul_neg, map_inv]
  let shift (v : V) (z : P) : P := ofSection q z.val.1 (toSection z * s z.val.1 v)
  have heval (b : B) (x : Over.mk (q b).left ⟶ A.total) (v : V) :
      shift v (ofSection q b x) = ofSection q b (x * s b v) :=
    congrArg (fun y : Over.mk (q b).left ⟶ A.total ↦ ofSection q b (y * s b v)) (hread b x)
  have hshift (v : V) : Continuous (shift v) := by
    have hc : Continuous (fun z : P ↦ F (z.val.1, v)) :=
      hF.comp ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
    exact continuous_section_mul (fun z : P ↦ z.val.1) toSection (fun z ↦ s z.val.1 v)
      (continuous_id.congr (fun z ↦ (hsection z).symm))
      (hc.congr (fun z ↦ (hsection (F (z.val.1, v))).symm))
  have hcancel (v : V) (z : P) : shift (-v) (shift v z) = z := by
    change shift (-v) (ofSection q z.val.1 (toSection z * s z.val.1 v)) = z
    rw [heval, hneg, mul_inv_cancel_right, hsection]
  let τ (v : V) : P ≃ₜ P :=
    { toFun := shift v
      invFun := shift (-v)
      left_inv := hcancel v
      right_inv := fun z ↦ by simpa only [neg_neg] using hcancel (-v) z
      continuous_toFun := hshift v
      continuous_invFun := hshift (-v) }
  apply IsLocalHomeomorph.mk
  intro p
  let d := (Homeomorph.refl B).prodCongr (Homeomorph.addRight (-p.2))
  have hp : d p ∈ e.source := by
    change (p.1, p.2 + -p.2) ∈ e.source
    rw [add_neg_cancel]
    exact hzero p.1
  refine ⟨d.toOpenPartialHomeomorph.trans (e.trans (τ p.2).toOpenPartialHomeomorph),
    ⟨trivial, hp, trivial⟩, ?_⟩
  intro z hz
  have hd : d z ∈ e.source := hz.2.1
  change F z = shift p.2 (e (d z))
  rw [← he hd]
  change F z = ofSection q z.1 (s z.1 (z.2 + -p.2) * s z.1 p.2)
  rw [← hmul, neg_add_cancel_right]
  exact (hsection _).symm

#print axioms exists_local_fibreExp_zeroChart
#print axioms fibreExp_isLocalHomeomorph_of_zeroChart

end HodgeLean.Foundations.Library.Families.RelativeTorusExponentialLocal
