module

public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialDefs
public import HodgeLean.Foundations.Library.Families.RelativeExponentialContinuation
public import HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts

/-! # Local relative exponential and its holomorphic kernel sections
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open scoped ContDiff CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeTorusExponential

open RelativeDegreeOnePeriodCoordinates (fibreDimension)
open RelativeTorusLieCharts

private theorem localExponential_of_exponentialChart
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) {U : Opens B} {r : ℕ}
    (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ))
    (C : AnalyticLieCharts E (Fin r → ℂ)
      (fun b : U ↦ (fibreExpHom A (q b) (hP b)).comp (frame b).toLinearMap.toAddMonoidHom)
      (fun b x ↦ pointInPullback A (fun t : U ↦ q t) b x.toMul) (fun x ↦ x.1.1))
    (hchart : HasExponentialChart C) (centre : U) :
    Nonempty (LocalExponential E A q hP centre r) := by
  let V := Fin r → ℂ
  let T := OverOpen A q U
  let G (b : U) := Additive (ComplexPoint (b1_complexFiber A (q b)).total)
  let exp (b : U) : V →+ G b :=
    (fibreExpHom A (q b) (hP b)).comp (frame b).toLinearMap.toAddMonoidHom
  let incl (b : U) (x : G b) : T := pointInPullback A (fun t : U ↦ q t) b x.toMul
  let : ChartedSpace (E × V) T := C.charts
  obtain ⟨e, hzero, hexp, he, hlog⟩ := hchart
  have hbase (p : U × V) (hp : p ∈ e.source) (b : U) (x : G b)
      (h : e p = incl b x) : p.1 = b := by
    have h' : incl p.1 (exp p.1 p.2) = incl b x := (hexp p hp).symm.trans h
    exact (C.incl_over p.1 _).symm.trans
      ((congrArg (fun y : T ↦ y.1.1) h').trans (C.incl_over b x))
  obtain ⟨hhol, hext⟩ :=
    RelativeExponentialContinuation.analytic_exp_and_kernel_sections
      exp incl C.incl_injective C.powers C.powers_eq C.powers_analytic e hzero hexp hbase he hlog
  refine ⟨{ frame := frame, continuous_exp := ?_, extend_kernel := ?_ }⟩
  · let forgetWindow (x : T) : PullbackPoints M A q := ⟨(x.1.1.1, x.1.2), x.2⟩
    have hforget : Continuous forgetWindow :=
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp
        continuous_subtype_val).subtype_mk _
    exact (hforget.comp hhol.continuous).congr (fun _ ↦ Subtype.ext rfl)
  · intro v hv
    have hker (b : U) (w : V) :
        exp b w = 0 ↔ frame b w ∈ fibreLattice A (q b) (hP b) :=
      fibreExp_eq_one_iff A (q b) (hP b) (frame b w)
    obtain ⟨W, s, hW, hc, hs, hsv, hkernel⟩ := hext centre v ((hker centre v).mpr hv)
    let W' : Set B := Subtype.val '' W
    let s' : B → V := Function.extend (Subtype.val : U → B) s (fun _ ↦ 0)
    have hs' (b : U) : s' b = s b := Subtype.val_injective.extend_apply s (fun _ ↦ 0) b
    have hsub : W' ⊆ (U : Set B) := fun _ ⟨b, _, h⟩ ↦ h ▸ b.2
    refine ⟨W', hsub, s', U.isOpen.isOpenMap_subtype_val _ hW, ⟨centre, hc, rfl⟩,
      ?_, (hs' centre).trans hsv, ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      apply ContMDiffAt.contMDiffWithinAt
      apply (contMDiffAt_subtype_iff (U := U)).mp
      exact ((hs b hb).contMDiffAt (hW.mem_nhds hb)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hs')
    · rintro _ ⟨b, hb, rfl⟩
      rw [hs' b]
      exact (hker b (s b)).mp (hkernel b hb)

theorem relTorus_exists_localExponential_aux
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (M : Over (Spec ↧ℂ)) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hq : an_IsHom (an_manifoldSpace E B) (f4_analytification M) q)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) (b₀ : B) :
    ∃ (U : Set B) (_ : IsOpen U) (hb₀ : b₀ ∈ U) (r : ℕ),
      Nonempty (LocalExponential E A q hP ⟨b₀, hb₀⟩ r) := by
  obtain ⟨U, hb₀, r, frame, ⟨C⟩⟩ := relTorus_exists_analyticLieCharts M A q hq hP b₀
  exact ⟨U, U.isOpen, hb₀, r,
    localExponential_of_exponentialChart A q hP frame C
      (analyticLieCharts_hasExponentialChart C) ⟨b₀, hb₀⟩⟩

#print axioms localExponential_of_exponentialChart
#print axioms relTorus_exists_localExponential_aux

end HodgeLean.Foundations.Library.Families.RelativeTorusExponential
