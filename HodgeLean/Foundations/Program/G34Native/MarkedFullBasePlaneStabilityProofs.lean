module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrame
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlit
import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriods
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistedEigenSplit
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFlatFiltrationContinuation

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.Adapters HodgeLean.RealDefs
open scoped UpperHalfPlane TensorProduct
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStability

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedUnitSlit (chart select point pullback_mem)
open MarkedFullBasePrymTransport (periods filtration form integralAssembly integralData slitPrymMark)
open MarkedFullSlitFrame (pullback plane)

local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily

theorem plane_stable_of_flat_compare_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hscale : ∀ t : marked_smoothing_domain W, pullback D t.val ∈ boundary_punctured 17)
    (T : ∀ b, Module.End ℚ (D.variation.L.fiber b))
    (hT : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : D.variation.L.fiber b),
      D.variation.L.transport γ (T b x) = T c (D.variation.L.transport γ x))
    (hcomm : ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
      D.compare b hb (T b x) =
        ((PrintedPrym).fiber (s ⟨_, D.chart_mem b hb⟩)).W.J (D.compare b hb x)) :
    ∀ (t : marked_smoothing_domain W) x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t) := by
  let bRef := boundary_cover 17 (fun _ : Fin 17 ↦ D.reference)
  have hslit (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
      T b = marked_slit_rational_operator D b hb := by
    apply LinearMap.ext
    intro y
    exact ((D.compare b hb).symm_apply_apply (T b y)).symm.trans
      (congrArg (D.compare b hb).symm (hcomm b hb y))
  have hmark : (T bRef).baseChange ℂ = marked_diagonal_operator D :=
    (congrArg (LinearMap.baseChange ℂ) (hslit bRef D.reference_pos)).trans
      (marked_slit_rational_operator_reference D)
  let S : Set (boundary_punctured 17) := {b | ∀ j, 0 < (b.val j).re}
  have hS : IsOpen S := by
    have hopen : IsOpen (⋂ j : Fin 17, {b : boundary_punctured 17 | 0 < (b.val j).re}) :=
      isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
        (Complex.continuous_re.comp ((continuous_apply j).comp continuous_subtype_val))
    convert hopen using 1
    ext b
    simp only [S, Set.mem_setOf_eq, Set.mem_iInter]
  have hne : S.Nonempty := ⟨bRef, D.reference_pos⟩
  have hslitF : ∀ b ∈ S, ∀ x ∈ D.variation.F 1 b,
      (T b).baseChange ℂ x ∈ D.variation.F 1 b := by
    intro b hb
    rw [hslit b hb]
    exact marked_slit_rational_operator_preserves D b hb
  have hF : ∀ b, ∀ x ∈ D.variation.F 1 b, (T b).baseChange ℂ x ∈ D.variation.F 1 b :=
    boundary_flat_preserves_filtration_of_open D.variation T hT 1 S hS hne hslitF
  intro t x hx
  have hst := boundary_untwisted_stable_of_flat D.variation T hT 1 (fun _ : Fin 17 ↦ D.reference)
    (boundary_principalLift ⟨_, hscale t⟩) (hF _)
  rw [← hmark]
  exact hst x hx

/-- Transfer a flat operator matching the Prym action from a variation and comparison that the
integral data carries up to equality (radius `markedRootPlumbingRadius`).
Source: `MarkedDiagonalIntegralDataOf` (field substitution). -/
theorem exists_flat_compare_of_assembly
    (D' : MarkedDiagonalIntegralData chart select)
    (V' : d1_PolarizedVHS (Fin 17 → ℂ) (boundary_punctured 17))
    (C : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      V'.L.fiber b ≃ₗ[ℚ] HQ ((PrintedPrym).fiber (select (point b hb))).X 1)
    (hr : D'.radius = markedRootPlumbingRadius) (hv : D'.variation = V')
    (hc : HEq D'.compare C)
    (T : ∀ b, Module.End ℚ (V'.L.fiber b))
    (hT : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : V'.L.fiber b),
      V'.L.transport γ (T b x) = T c (V'.L.transport γ x))
    (hcomm : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (x : V'.L.fiber b),
      (C b hb).toLinearMap (T b x) =
        ((PrintedPrym).fiber (select (point b hb))).W.J ((C b hb).toLinearMap x)) :
    ∃ T' : ∀ b, Module.End ℚ (D'.variation.L.fiber b),
      (∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : D'.variation.L.fiber b),
        D'.variation.L.transport γ (T' b x) = T' c (D'.variation.L.transport γ x)) ∧
      ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        D'.compare b hb (T' b x) =
          ((PrintedPrym).fiber (select ⟨_, D'.chart_mem b hb⟩)).W.J (D'.compare b hb x) := by
  subst hv
  obtain ⟨radius, radius_pos, chart_mem, variation, weight_one, effective, lattice, lattice_fg,
    lattice_span, lattice_flat, compare, compare_filtration, compare_polarization,
    compare_integral, reference, reference_pos⟩ := D'
  dsimp only [MarkedDiagonalIntegralData.radius] at hr
  subst hr
  obtain rfl := eq_of_heq hc
  exact ⟨T, hT, hcomm⟩

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

variable
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks))

set_option hygiene false in
local notation "V" => b2b_vhs (Fin 17 → ℂ) (B := boundary_punctured 17)
  (MarkedFullBasePrymTransport.periods hcover hmono walks)
  (MarkedFullBasePrymTransport.filtration hcover hmono walks)
  (MarkedFullBasePrymTransport.form hcover hmono walks) h

theorem assembly_flat_operator_of_lattice_action_aux
    (τ : ∀ b, (periods hcover hmono walks).fiber b →+ (periods hcover hmono walks).fiber b)
    (hτ : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (l : (periods hcover hmono walks).fiber b),
      (periods hcover hmono walks).transport γ (τ b l) =
        τ c ((periods hcover hmono walks).transport γ l))
    (hadj : ∀ b (hb : ∀ j, 0 < (b.val j).re) (l : (periods hcover hmono walks).fiber b) φ,
      b63g4_periodEval ((PrintedPrym).fiber (select (point b hb))).X
          (slitPrymMark hcover hmono walks b hb (τ b l)) φ =
        b63g4_periodEval ((PrintedPrym).fiber (select (point b hb))).X
          (slitPrymMark hcover hmono walks b hb l)
          (((PrintedPrym).fiber (select (point b hb))).W.J φ)) :
    ∃ T : ∀ b, Module.End ℚ ((V).L.fiber b),
      (∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : (V).L.fiber b),
        (V).L.transport γ (T b x) = T c ((V).L.transport γ x)) ∧
      ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        (integralAssembly hcover hmono walks h).choose b hb (T b x) =
          ((PrintedPrym).fiber (select (point b hb))).W.J
            ((integralAssembly hcover hmono walks h).choose b hb x) := by
  let T : ∀ b, Module.End ℚ ((V).L.fiber b) := fun b ↦
    show Module.End ℚ (b2b_dual ((periods hcover hmono walks).fiber b)) from
      LinearMap.lcomp ℚ ℚ (τ b).toIntLinearMap
  refine ⟨T, ?_, ?_⟩
  · intro b c γ (x : b2b_dual ((periods hcover hmono walks).fiber b))
    refine (b2b_dualTransport_apply (periods hcover hmono walks) γ (T b x)).trans ?_
    refine Eq.trans ?_
      (congrArg (T c) (b2b_dualTransport_apply (periods hcover hmono walks) γ x)).symm
    apply LinearMap.ext
    intro l
    change x (τ b (((periods hcover hmono walks).transport γ).symm l)) =
      x (((periods hcover hmono walks).transport γ).symm (τ c l))
    congr 1
    rw [AddEquiv.eq_symm_apply, hτ, AddEquiv.apply_symm_apply]
  · intro b hb x
    have hev := (integralAssembly hcover hmono walks h).choose_spec.1 b hb
    apply (abelianPeriodEquiv ((PrintedPrym).fiber (select (point b hb))).X).injective
    apply AddMonoidHom.ext
    intro m
    obtain ⟨l, rfl⟩ := (slitPrymMark hcover hmono walks b hb).surjective m
    refine ((hev (T b x) l).trans (hev x (τ b l)).symm).trans ?_
    exact hadj b hb l ((integralAssembly hcover hmono walks h).choose b hb x)

variable
    (hF : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      ((V).F 1 b).map
        (((integralAssembly hcover hmono walks h).choose b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((PrintedPrym).fiber (select (point b hb))))
    (hQ : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks h).choose b hb
      (V).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((PrintedPrym).fiber k).X)
          ((PrintedPrym).nondegenerate k) (compare x) (compare y))

local notation "data" => integralData hcover hmono walks h hF hQ
local notation "D" => Subtype.val (data)
local notation "hscale" => pullback_mem (W := chart) (s := select) D
  (Subtype.property (data)) (inf_le_right : chart ≤ boundary_punctured 17)

/-- The assembled integral data carries the polarized torus VHS and the assembly comparison.
Source: `marked_relative_prym_integral_data` (the `choose_spec.2` witness of
`MarkedFullBasePrymTransport.integralData`). -/
theorem integralData_variation_compare :
    (D).variation = V ∧ HEq (D).compare (integralAssembly hcover hmono walks h).choose :=
  let hex := ((integralAssembly hcover hmono walks h).choose_spec.2 hF hQ).choose_spec
  ⟨hex.2.2.1, hex.2.2.2⟩

theorem integralData_plane_stable_aux
    (T : ∀ b, Module.End ℚ ((V).L.fiber b))
    (hT : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : (V).L.fiber b),
      (V).L.transport γ (T b x) = T c ((V).L.transport γ x))
    (hcomm : ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
      (integralAssembly hcover hmono walks h).choose b hb (T b x) =
        ((PrintedPrym).fiber (select (point b hb))).W.J
          ((integralAssembly hcover hmono walks h).choose b hb x)) :
    ∀ (t : marked_smoothing_domain chart) x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t) := by
  obtain ⟨hv, hc⟩ := integralData_variation_compare hcover hmono walks h hF hQ
  obtain ⟨T', hT', hcomm'⟩ := exists_flat_compare_of_assembly D (V)
    (integralAssembly hcover hmono walks h).choose (Subtype.property (data)) hv hc T hT hcomm
  exact plane_stable_of_flat_compare_aux D hscale T' hT' hcomm'

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStability
