module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStability
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityActionProofs

/-! The restricted quadratic action on the full-base Prym periods: nonzero on every fibre, flat,
with period transpose the marked Prym action on the positive slit. With it, stability of the
common untwisted plane under the assembled diagonal operator follows from the assembly's
filtration and polarization comparisons alone. -/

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

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

/-- The full-base Prym periods carry a nonzero flat additive action whose period transpose on
the positive slit is the marked Prym action `W.J`: the quadratic group-ring endomorphism
restricted to the saturated numerator image.
Source: G34 v1.5, §3, proof of Lemma 3.5 (`lem:constancy`: `e` and `ι` act by flat
endomorphisms) and Lemma 3.3 (`lem:weiltype`) for `J`; `CurveFactorData.h1_quadratic`,
`GeometricPrymFamily.quadratic_fixed`, `MarkedFullBasePrymTransport.slitPrymMark`. -/
theorem exists_flat_prym_lattice_action :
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
            (((PrintedPrym).fiber (select (point b hb))).W.J φ) :=
  exists_flat_prym_lattice_action_aux hcover hmono walks

example :
    ∃ τ : ∀ b, (periods hcover hmono walks).fiber b →+ (periods hcover hmono walks).fiber b,
      ∀ b, τ b ≠ 0 :=
  let hex := exists_flat_prym_lattice_action hcover hmono walks
  ⟨hex.choose, hex.choose_spec.1⟩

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

/-- On the full-base integral assembly, the assembled diagonal operator preserves the common
untwisted plane at every point of the printed unit slit: the consumer's plane stability from
the assembly's filtration and polarization comparisons alone.
Source: G34 v1.5, §3, proof of Lemma 3.5 (`lem:constancy`), and §8, the paragraph before
Lemma 8.3 with Lemma 8.3's "In the chosen eigenspace" (Schmid (4.12));
`exists_flat_prym_lattice_action`, `assembly_flat_operator_of_lattice_action` and
`integralData_plane_stable`. -/
theorem integralData_plane_stable_of_assembly :
    ∀ (t : marked_smoothing_domain chart) x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t) := by
  obtain ⟨τ, -, hτ, hadj⟩ := exists_flat_prym_lattice_action hcover hmono walks
  obtain ⟨T, hT, hcomm⟩ := assembly_flat_operator_of_lattice_action hcover hmono walks h τ hτ hadj
  exact integralData_plane_stable hcover hmono walks h hF hQ T hT hcomm

example (t : marked_smoothing_domain chart) :
    marked_diagonal_operator D 0 ∈ plane D t.val (hscale t) :=
  integralData_plane_stable_of_assembly hcover hmono walks h hF hQ t 0
    (plane D t.val (hscale t)).zero_mem

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStability
