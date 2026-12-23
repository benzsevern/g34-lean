module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationMarkingDefs
public import HodgeLean.Foundations.Library.Families.RelativeProductMarkingBase
public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialDefs
public import HodgeLean.Adapters.DegreeOneLatticeLoops
public import Mathlib.Topology.Covering.Basic
import HodgeLean.Foundations.Library.Families.RelativeChernInputsFramesEndpoint
import HodgeLean.Foundations.CupProductOfNatural
import HodgeLean.Foundations.Library.Families.RelativeChernInputsFramesLocal

/-! # Marked period loops and local frames -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program HodgeLean.RealDefs
open HodgeLean.Foundations.CupProductOfNatural
open HodgeLean.Topology.RationalSheafComparison (sheafPullback sheafPullback_id)
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeChernInputsFrames

open RelativePolarizationMarking RelativeTorusExponential
open RelativeDegreeOnePeriodCoordinates (fibreDimension)

/-- The fibre exponentials in a local complex frame form a covering map of the topological
pullback. Source: Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic*
(2005), §7.1 (checked against source in `RelativeTorusExponential`), for the relative
uniformization over an analytic base and its continuous pullbacks. -/
theorem exists_local_coveringFrame
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (hq : Continuous q)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) (b₀ : B) :
    ∃ (U : Opens B) (_ : b₀ ∈ U) (r : ℕ)
      (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ)),
      IsCoveringMap (fun p : U × (Fin r → ℂ) ↦
        pointInPullback A (fun b : U ↦ q b) p.1
          (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2))) := by
  obtain ⟨U, hbU, r, frame, hlocal⟩ :=
    RelativeChernInputsFramesLocal.exists_local_fibreExp_localHomeomorph M A q hq hP b₀
  obtain ⟨W, hbW, hWU, hcover⟩ :=
    RelativeChernInputsFramesLocal.exists_local_covering_of_fibreExp_localHomeomorph
      M A q hP b₀ hbU frame hlocal
  exact ⟨W, hbW, r, fun b ↦ frame (Opens.inclusion hWU b), hcover⟩

section Transport

variable {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
  {A : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
  {X : Over (Spec ↧ℂ)} [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  {hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom}

/-- The reference lattice loop varies continuously in the total pullback after transport by
the topological marking. Source: `IntegralProductMarking.on_fibre` and
`abelianLatticeLoop`. -/
private theorem continuous_transportedLatticeLoop (mark : IntegralProductMarking A q X hP)
    (w : abelianPeriodLattice X) :
    Continuous (fun p : B × UnitAddCircle ↦ pointInPullback A q p.1
      (mark.fibre p.1 (abelianLatticeLoop X w p.2))) := by
  apply (mark.product.continuous.comp
    (continuous_fst.prodMk ((abelianLatticeLoop X w).continuous.comp continuous_snd))).congr
  intro p
  exact Subtype.ext (mark.on_fibre p.1 (abelianLatticeLoop X w p.2))

set_option maxRecDepth 2048 in
/-- A straight lattice loop homotopic to the transported reference loop has the prescribed
marking label. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
§1.1, and `IntegralProductMarking.preservesPeriods`. -/
private theorem lattice_eq_of_transportedLoopHomotopy (mark : IntegralProductMarking A q X hP)
    (b : B) (w : abelianPeriodLattice X) :
    let Y := (b1_complexFiber A (q b)).total
    letI : IsProjective Y.hom := hP b
    letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A (q b).left
    ∀ l : abelianPeriodLattice Y,
      ContinuousMap.Homotopy
        ((⟨mark.fibre b, (mark.fibre b).continuous⟩ : C(ComplexPoint X, ComplexPoint Y)).comp
          (abelianLatticeLoop X w))
        (abelianLatticeLoop Y l) → l = mark.lattice b w := by
  classical
  let Y := (b1_complexFiber A (q b)).total
  letI : IsProjective Y.hom := hP b
  letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A (q b).left
  dsimp only
  intro l H
  let f : C(ComplexPoint X, ComplexPoint Y) := ⟨mark.fibre b, (mark.fibre b).continuous⟩
  let g : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y) := TopCat.ofHom f
  let p := abelianLatticeLoop X w
  have hperiod (x : HQ Y 1) : abelianPeriod Y x l = abelianPeriod Y x (mark.lattice b w) := by
    let c := cupComparison Y 1 x
    have hnat : cupComparison X 1 (sheafPullback g 1 x) =
        AlgebraicTopology.Singular.cohomologyMap ℚ 1 g c := by
      rw [← sheafPullbackLinear_apply (X := Y) (Y := X) g 1 x]
      exact cupComparison_sheafPullback (X := Y) X g 1 x
    have hmarked : abelianPeriod X (sheafPullback g 1 x) w =
        abelianPeriod Y x (mark.lattice b w) :=
      mark.preservesPeriods b x w
    calc
      abelianPeriod Y x l = loopPeriod (abelianLatticeLoop Y l) c := rfl
      _ = loopPeriod (f.comp p) c :=
        congrArg (fun L ↦ L c) (loopPeriod_eq_of_homotopy H).symm
      _ = loopPeriod p (AlgebraicTopology.Singular.cohomologyMap ℚ 1 g c) :=
        loopPeriod_comp f p c
      _ = loopPeriod p (cupComparison X 1 (sheafPullback g 1 x)) :=
        congrArg (fun z ↦ loopPeriod p z) hnat.symm
      _ = abelianPeriod Y x (mark.lattice b w) := hmarked
  apply (abelianLatticeBasis Y).repr.injective
  ext j
  have hcoord (a : abelianPeriodLattice Y) :
      abelianPeriod Y (abelianH1Basis Y j) a = (abelianLatticeBasis Y).repr a j := by
    rw [abelianPeriod_eq_sum, Module.Basis.repr_self, Finset.sum_eq_single j]
    · rw [Finsupp.single_eq_same, one_mul]
    · intro i _ hij
      rw [Finsupp.single_eq_of_ne hij, zero_mul]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  exact Int.cast_injective ((hcoord l).symm.trans
    ((hperiod (abelianH1Basis Y j)).trans (hcoord (mark.lattice b w))))

/-- After one shrink of the base, the transported reference loops lift continuously through
the framed exponentials. The difference of their two endpoints is the corresponding marked
period in the frame. Source: Hatcher, *Algebraic Topology* (2002), Proposition 1.30, and
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(checked against source in `RelativeTorusExponential`). -/
theorem coveringFrame_liftEndpoint_eq_markedLattice
    (mark : IntegralProductMarking A q X hP) (b₀ : B) {U : Opens B} (hb₀ : b₀ ∈ U)
    {r : ℕ}
    (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ))
    (hcover : IsCoveringMap (fun p : U × (Fin r → ℂ) ↦
      pointInPullback A (fun b : U ↦ q b) p.1
        (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2)))) :
    ∃ (W : Opens B) (_ : b₀ ∈ W) (hWU : W ≤ U),
      ∀ w : abelianPeriodLattice X, ∃ lift : C(unitInterval × W, Fin r → ℂ),
        (∀ (t : unitInterval) (b : W),
          fibreExp A (q b) (hP b) (frame (Opens.inclusion hWU b) (lift (t, b))) =
            mark.fibre b (abelianLatticeLoop X w ((t : ℝ) : UnitAddCircle))) ∧
        ∀ b : W, lift (1, b) - lift (0, b) =
          (frame (Opens.inclusion hWU b)).symm (mark.lattice b w).val := by
  obtain ⟨W, hbW, hWU, hlifts⟩ :=
    RelativeChernInputsFramesEndpoint.exists_common_markedLoop_lifts mark b₀ hb₀ frame hcover
  refine ⟨W, hbW, hWU, fun w ↦ ?_⟩
  obtain ⟨lift, hlift⟩ := hlifts w
  refine ⟨lift, hlift, fun b ↦ ?_⟩
  let Y := (b1_complexFiber A (q b)).total
  letI : IsProjective Y.hom := hP b
  letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A (q b).left
  let e := frame (Opens.inclusion hWU b)
  let pathLift : C(unitInterval, Fin (dim Y.left) → ℂ) :=
    ⟨fun t ↦ e (lift (t, b)),
      e.toLinearMap.continuous_of_finiteDimensional.comp
        (lift.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let f : C(UnitAddCircle, ComplexPoint Y) :=
    (⟨mark.fibre b, (mark.fibre b).continuous⟩ : C(ComplexPoint X, ComplexPoint Y)).comp
      (abelianLatticeLoop X w)
  obtain ⟨l, hd, ⟨H⟩⟩ :=
    RelativeChernInputsFramesEndpoint.exists_straightLoop_of_exponentialLift Y f pathLift
      (fun t ↦ (hlift t b).symm)
  have hm := lattice_eq_of_transportedLoopHomotopy mark b w l H
  apply e.injective
  rw [map_sub, LinearEquiv.apply_symm_apply, ← hm]
  exact hd.symm

end Transport

#print axioms continuous_transportedLatticeLoop
#print axioms lattice_eq_of_transportedLoopHomotopy
#print axioms exists_local_coveringFrame
#print axioms coveringFrame_liftEndpoint_eq_markedLattice

end HodgeLean.Foundations.Library.Families.RelativeChernInputsFrames
