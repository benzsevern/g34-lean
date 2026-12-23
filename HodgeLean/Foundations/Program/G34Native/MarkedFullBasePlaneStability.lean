module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityProofs

/-! Implication from a flat rational operator that matches the marked Prym action on the
positive slit to stability of the common untwisted plane under the assembled diagonal
operator, at every point of the printed unit slit. Implication from a flat lattice action
whose period transpose is the Prym action to such an operator on the full-base assembly. -/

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

/-- A flat rational operator that is the marked Prym action on the positive slit makes the
reference diagonal operator preserve the common plane at every slit point.
Source: G34 v1.5, §3, proof of Lemma 3.5 (`lem:constancy`: `e` and `ι` act by flat
endomorphisms), and §8, the paragraph before Lemma 8.3 with Lemma 8.3's "In the chosen
eigenspace" (Schmid (4.12)); Lemma 3.3 for `J`, Lemma 8.2 for the logarithms; Griffiths,
Periods of Integrals III,
Publ. Math. IHÉS 38 (1970), §1; Schmid, Invent. Math. 22 (1973), §4, (4.9)–(4.12);
`boundary_untwisted_stable_of_flat` and `boundary_flat_preserves_filtration_of_open`. -/
theorem plane_stable_of_flat_compare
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
      marked_diagonal_operator D x ∈ plane D t.val (hscale t) :=
  plane_stable_of_flat_compare_aux D hscale T hT hcomm

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hscale : ∀ t : marked_smoothing_domain W, pullback D t.val ∈ boundary_punctured 17)
    (T : ∀ b, Module.End ℚ (D.variation.L.fiber b))
    (hT : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : D.variation.L.fiber b),
      D.variation.L.transport γ (T b x) = T c (D.variation.L.transport γ x))
    (hcomm : ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
      D.compare b hb (T b x) =
        ((PrintedPrym).fiber (s ⟨_, D.chart_mem b hb⟩)).W.J (D.compare b hb x))
    (t : marked_smoothing_domain W) :
    marked_diagonal_operator D 0 ∈ plane D t.val (hscale t) :=
  plane_stable_of_flat_compare D hscale T hT hcomm t 0 (plane D t.val (hscale t)).zero_mem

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

/-- A flat action on the full-base Prym periods whose period transpose is the marked Prym
action dualizes to a flat rational operator matching that action under the assembly's
period-evaluation comparison on the positive slit.
Source: G34 v1.5, §3, proof of Lemma 3.5 (`lem:constancy`); Birkenhake–Lange, Complex Abelian
Varieties, 2nd ed., §1.2 (analytic and rational representations); `integralAssembly`. -/
theorem assembly_flat_operator_of_lattice_action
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
            ((integralAssembly hcover hmono walks h).choose b hb x) :=
  assembly_flat_operator_of_lattice_action_aux hcover hmono walks h τ hτ hadj

example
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
      ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
        (integralAssembly hcover hmono walks h).choose b hb (T b x) =
          ((PrintedPrym).fiber (select (point b hb))).W.J
            ((integralAssembly hcover hmono walks h).choose b hb x) :=
  let hex := assembly_flat_operator_of_lattice_action hcover hmono walks h τ hτ hadj
  ⟨hex.choose, hex.choose_spec.2⟩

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

/-- On the full-base integral assembly, a flat operator matching the Prym action under the
assembly comparison supplies the consumer's plane stability on the printed unit slit.
Source: G34 v1.5, §3, proof of Lemma 3.5 (`lem:constancy`), and §8, the paragraph before
Lemma 8.3 with Lemma 8.3's "In the chosen eigenspace" (Schmid (4.12));
`MarkedFullBasePrymTransport.integralData` (its variation and comparison are those of
`integralAssembly`) and `plane_stable_of_flat_compare`. -/
theorem integralData_plane_stable
    (T : ∀ b, Module.End ℚ ((V).L.fiber b))
    (hT : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : (V).L.fiber b),
      (V).L.transport γ (T b x) = T c ((V).L.transport γ x))
    (hcomm : ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
      (integralAssembly hcover hmono walks h).choose b hb (T b x) =
        ((PrintedPrym).fiber (select (point b hb))).W.J
          ((integralAssembly hcover hmono walks h).choose b hb x)) :
    ∀ (t : marked_smoothing_domain chart) x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t) :=
  integralData_plane_stable_aux hcover hmono walks h hF hQ T hT hcomm

example
    (T : ∀ b, Module.End ℚ ((V).L.fiber b))
    (hT : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : (V).L.fiber b),
      (V).L.transport γ (T b x) = T c ((V).L.transport γ x))
    (hcomm : ∀ b (hb : ∀ j, 0 < (b.val j).re) x,
      (integralAssembly hcover hmono walks h).choose b hb (T b x) =
        ((PrintedPrym).fiber (select (point b hb))).W.J
          ((integralAssembly hcover hmono walks h).choose b hb x))
    (t : marked_smoothing_domain chart) :
    marked_diagonal_operator D 0 ∈ plane D t.val (hscale t) :=
  integralData_plane_stable hcover hmono walks h hF hQ T hT hcomm t 0
    (plane D t.val (hscale t)).zero_mem

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStability
