module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationMarkingDefs
public import Mathlib.Topology.Homotopy.Contractible
import HodgeLean.Foundations.AbelianQuotient.Surjectivity
import HodgeLean.Foundations.Library.Families.RelativeTorusGluedProduct
import HodgeLean.Foundations.Library.Families.RelativeTorusKernelChartPullback
import HodgeLean.Foundations.Library.Families.RelativeTorusNormalizedProductProofs
import HodgeLean.Foundations.Library.Families.RelativeTorusTrivialization

/-! # Proofs for the normalized relative torus product -/

public section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program HodgeLean.RealDefs
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open HodgeLean.Topology.RationalSheafComparison (sheafPullback)
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families

open RelativeDegreeOnePeriodCoordinates (fibreDimension)
open RelativeTorusExponential (PullbackPoints fibreExp_eq_one_iff fibreLattice pointInPullback)
open RelativeTorusLieCharts (fibreExpHom)

-- The period type compares the lattice instances of a base-changed fibre inside the marking.
set_option maxRecDepth 2048 in
theorem relTorus_exists_normalizedIntegralProductMarking_aux
    (M : Over (Spec (CommRingCat.of ℂ))) [Smooth M.hom]
    (A : RelativeAbelianScheme M.left) {B : Type} [TopologicalSpace B]
    [ContractibleSpace B] [T2Space B] [ParacompactSpace B]
    (q : B → ComplexPoint M) (hq : Continuous q) (b₀ : B)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec (CommRingCat.of ℂ))) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (e : (b1_complexFiber A (q b₀)).total ≅ X) [IsMonHom e.hom] :
    ∃ P : IntegralProductMarking A q X hP,
      (∀ x, P.fibre b₀ x = Point.map e.inv x) ∧
      ∀ b x y, P.fibre b (x * y) = P.fibre b x * P.fibre b y := by
  let Y (b : B) := (b1_complexFiber A (q b)).total
  letI (b : B) : IsProjective (Y b).hom := hP b
  letI (b : B) : IsIntegral (Y b).left := b1_baseChange_isIntegral_of_field A (q b).left
  letI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  letI (b : B) : IsCommMonObj (Y b) := isCommMonObj_of_complexSelfProductIntegral (Y b)
    (complexSelfProductIntegral_of_isIntegral (Y b))
  letI : T2Space (ComplexPoint (Y b₀)) := Analytic.f4_t2Space (Y b₀)
  obtain ⟨-, Ψ, -, -⟩ := relTorus_pullback_trivialization M A q hq b₀
  letI : T2Space (PullbackPoints M A q) := Ψ.t2Space
  let pr (z : PullbackPoints M A q) := z.1.1
  choose inc hinc using fun b : B ↦ relTorus_fibreHomeomorph M A (q b)
  let incl (b : B) : Additive (ComplexPoint (Y b)) ≃ₜ pr ⁻¹' {b} :=
    (inc b).trans
      { toFun := fun z ↦ ⟨⟨(b, z.1), z.2⟩, rfl⟩
        invFun := fun z ↦ ⟨z.1.1.2, z.1.2.trans (congrArg q (show z.1.1.1 = b from z.2))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun z ↦ Subtype.ext (Subtype.ext (Prod.ext (show z.1.1.1 = b from z.2).symm rfl))
        continuous_toFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
          |>.subtype_mk _
        continuous_invFun := (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  have hincl (b : B) (x : Additive (ComplexPoint (Y b))) :
      (incl b x : PullbackPoints M A q) = pointInPullback A q b x :=
    Subtype.ext (Prod.ext rfl (hinc b x))
  obtain ⟨U, hU, ⟨D⟩⟩ := relTorus_exists_continuousPullbackKernelCharts M A q hq b₀ hP incl hincl
  let β₀ := (D b₀).integral ⟨b₀, hU b₀⟩
  have hpr : Continuous pr := continuous_fst.comp continuous_subtype_val
  have hsurj (b : B) : Function.Surjective (fibreExpHom A (q b) (hP b)) :=
    surjective_complexExponential (Y b) (fibreDimension A (q b))
  have hker (b : B) (v : Fin (fibreDimension A (q b)) → ℂ) :
      fibreExpHom A (q b) (hP b) v = 0 ↔ v ∈ fibreLattice A (q b) (hP b) :=
    fibreExp_eq_one_iff A (q b) (hP b) v
  obtain ⟨β, φ, Φ, -, -, hφ, hΦ, hloop⟩ :=
    relTorus_exists_gluedProduct hpr incl (fun b ↦ fibreExpHom A (q b) (hP b))
      (fun b ↦ fibreLattice A (q b) (hP b)) hsurj hker U hU D b₀ β₀
  let E := Point.isoMapHomeomorph e.symm
  have horigin : ∃ L : abelianPeriodLattice X ≃+ abelianPeriodLattice (Y b₀),
      ∀ w, (Point.continuousMap e.inv).comp (abelianLatticeLoop X w) =
        abelianLatticeLoop (Y b₀) (L w) := by
    obtain ⟨F, hF⟩ := spec_abelianHom_analyticRepresentation e.inv
    obtain ⟨G, hG⟩ := spec_abelianHom_analyticRepresentation e.hom
    have hGF : G.comp F = LinearMap.id := by
      apply spec_analyticRepresentation_unique X
      intro v
      apply Additive.toMul.injective
      rw [LinearMap.comp_apply, LinearMap.id_apply, hG, hF,
        ← Point.map_comp_apply, e.inv_hom_id, Point.map_id]
    have hFG : F.comp G = LinearMap.id := by
      apply spec_analyticRepresentation_unique (Y b₀)
      intro v
      apply Additive.toMul.injective
      rw [LinearMap.comp_apply, LinearMap.id_apply, hF, hG,
        ← Point.map_comp_apply, e.hom_inv_id, Point.map_id]
    let L : abelianPeriodLattice X ≃+ abelianPeriodLattice (Y b₀) :=
      { toFun := fun w ↦ ⟨F w, AbelianQuotient.homPullback_analyticRepresentation_mem_lattice e.inv F hF w⟩
        invFun := fun w ↦ ⟨G w, AbelianQuotient.homPullback_analyticRepresentation_mem_lattice e.hom G hG w⟩
        left_inv := fun w ↦ Subtype.ext (LinearMap.congr_fun hGF w)
        right_inv := fun w ↦ Subtype.ext (LinearMap.congr_fun hFG w)
        map_add' := fun w v ↦ Subtype.ext (F.map_add w v) }
    exact ⟨L, AbelianQuotient.homPullback_analyticRepresentation_loop e.inv F hF⟩
  obtain ⟨L, hL⟩ := horigin
  let transport (b : B) : abelianPeriodLattice (Y b₀) ≃+ abelianPeriodLattice (Y b) :=
    (β₀.repr.trans (β b).repr.symm).toAddEquiv
  let fibre (b : B) : ComplexPoint X ≃ₜ ComplexPoint (Y b) := E.trans (φ b).toHomeomorph
  let product := ((Homeomorph.refl B).prodCongr E).trans Φ
  have hmarked (b : B) (w : abelianPeriodLattice (Y b₀)) :
      (⟨φ b, (φ b).continuous⟩ : C(ComplexPoint (Y b₀), ComplexPoint (Y b))).comp
        (abelianLatticeLoop (Y b₀) w) = abelianLatticeLoop (Y b) (transport b w) := by
    refine ContinuousMap.ext fun z ↦ ?_
    induction z using QuotientAddGroup.induction_on with
    | H t =>
      change Additive.toMul (φ b (oneParameterSubgroup (Y b₀) (fibreDimension A (q b₀)) w t)) =
        Additive.toMul (oneParameterSubgroup (Y b) (fibreDimension A (q b)) (transport b w) t)
      rw [← complexExponential_smul, ← complexExponential_smul]
      exact congrArg Additive.toMul (hloop b w t)
  let f (b : B) : C(ComplexPoint X, ComplexPoint (Y b)) := ⟨fibre b, (fibre b).continuous⟩
  have hperiod (b : B) (x : HQ (Y b) 1) (w : abelianPeriodLattice X) :
      abelianPeriod X (sheafPullback (TopCat.ofHom (f b)) 1 x) w =
        abelianPeriod (Y b) x (transport b (L w)) := by
    have hloop_comp : (f b).comp (abelianLatticeLoop X w) =
        abelianLatticeLoop (Y b) (transport b (L w)) := by
      calc
        _ = (⟨φ b, (φ b).continuous⟩ : C(ComplexPoint (Y b₀), ComplexPoint (Y b))).comp
            ((Point.continuousMap e.inv).comp (abelianLatticeLoop X w)) := rfl
        _ = _ := by rw [hL, hmarked]
    exact RelativeTorusNormalizedProductProofs.period_eq_of_comp_latticeLoop
      (X := X) (Z := Y b) (f b) x w (transport b (L w)) hloop_comp
  let P : IntegralProductMarking A q X hP :=
    { fibre := fibre
      product := product
      on_fibre := fun b x ↦ congrArg Subtype.val ((hΦ b (E x)).trans (hincl b (φ b (E x))))
      lattice := fun b ↦ L.trans (transport b)
      preservesPeriods := hperiod }
  refine ⟨P, fun x ↦ hφ (E x), fun b x y ↦ ?_⟩
  have hmul : Point.map e.inv (x * y) = Point.map e.inv x * Point.map e.inv y :=
    MonObj.mul_comp x y e.inv
  change Additive.toMul (φ b (Additive.ofMul (Point.map e.inv (x * y)))) =
    Additive.toMul (φ b (Additive.ofMul (Point.map e.inv x))) *
      Additive.toMul (φ b (Additive.ofMul (Point.map e.inv y)))
  rw [hmul]
  exact congrArg Additive.toMul ((φ b).map_add (Additive.ofMul (Point.map e.inv x))
    (Additive.ofMul (Point.map e.inv y)))

end HodgeLean.Foundations.Library.Families
