module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualSlitUnipotence
public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitColumnsChecks
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryMonodromyLattice
public import HodgeLean.Foundations.Program.PeriodBoundary.SchmidPolydiscExtension

/-! # Degeneration unit U3: Schmid's extension clause at the actual slit datum

Unit U3: `schmid_polydisc_extension_aux` applied at `V := (rootData slitComparison.data).variation`,
`z₀ := fun _ ↦ (rootData ..).reference`, Hodge degree `p := 1`, centre `a := 0`, with

* unipotence `hT` from unit U1 (`g34_actual_slit_monodromy_isNilpotent`), and
* the integral lattice `Λ := (SlitD).lattice` at the reference fibre with `hΛ` from unit U2
  (`boundary_monodromy_integralLattice_of_flat`, fed with the `lattice_*` fields of the datum).

The frame length is the reference Hodge rank, eight for the full Prym fibre
(`MarkedFullSlitColumns.reference_hodge_finrank`); the conclusion is stated with `Fin 8`, in the
shape that the frame binders `U`, `hU`, `hUdisc`, `σ`, `hσ`, `hli`, `hspan` of the U4 lemma
`boundary_untwisted_inf_eigenspace_frames` take.

Stated against `SlitData`'s variation; Top, TopSplit, PeriodMap and the `hψ` binders are not
used. Assembly instrument: one application of Schmid's clause at the actual datum; it is not
evidence for the U4–U8 adapters. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native

local notation "SlitD" => MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data

set_option maxHeartbeats 400000 in
/-- U3: near the origin of the closed polydisc, the extended untwisted Hodge plane `F¹` of the
actual slit variation has eight analytic, pointwise independent frames, spanning
`boundary_untwisted (SlitD).variation zRef z 1` at every punctured point `boundary_cover 17 z` of
the neighbourhood. Source: Schmid, Variation of Hodge Structure: The Singularities of the Period
Mapping, Invent. Math. 22 (1973), (4.12), p. 233 and (4.16)–(4.17), p. 235 (citation not checked
against the text), through `schmid_polydisc_extension_aux`; G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2,
the extension paragraph after Lemma 8.2 (l.494, "ψ holomorphic on the polydisc"), checked against
source; inputs `g34_actual_slit_monodromy_isNilpotent` (U1),
`boundary_monodromy_integralLattice_of_flat` (U2) and
`MarkedFullSlitColumns.reference_hodge_finrank`. -/
theorem g34_actual_slit_schmid_frames :
    ∃ U : TopologicalSpace.Opens (Fin 17 → ℂ), (0 : Fin 17 → ℂ) ∈ U ∧
      (∀ u ∈ U, ∀ j, ‖u j‖ < 1) ∧
      ∃ σ : Fin 8 → (Fin 17 → ℂ) →
          (SlitD).variation.L.cFiber (boundary_cover 17 fun _ ↦ (SlitD).reference),
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) U) ∧
        (∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
        (∀ z, (boundary_cover 17 z).val ∈ U →
          Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover 17 z).val) =
            boundary_untwisted (SlitD).variation (fun _ ↦ (SlitD).reference) z 1) := by
  obtain ⟨U, h0, hdisc, σ, hσ, hli, hspan⟩ :=
    schmid_polydisc_extension_aux (n := 17) (by norm_num) (SlitD).variation
      (fun _ ↦ (SlitD).reference)
      ((SlitD).lattice (boundary_cover 17 fun _ ↦ (SlitD).reference))
      (boundary_monodromy_integralLattice_of_flat _ (SlitD).lattice (SlitD).lattice_fg
        (SlitD).lattice_span (SlitD).lattice_flat (fun _ ↦ (SlitD).reference))
      g34_actual_slit_monodromy_isNilpotent 1 0 (by simp)
  let e := finCongr (MarkedFullSlitColumns.reference_hodge_finrank (SlitD))
  refine ⟨U, h0, hdisc, fun i u ↦ σ (e.symm i) u, fun i ↦ hσ (e.symm i),
    fun u hu ↦ (hli u hu).comp _ e.symm.injective, fun z hz ↦ ?_⟩
  rw [← hspan z hz]
  exact congrArg (Submodule.span ℂ) (e.symm.surjective.range_comp fun i ↦ σ i _)

#print axioms g34_actual_slit_schmid_frames

end HodgeLean.Foundations.Program.G34Native
