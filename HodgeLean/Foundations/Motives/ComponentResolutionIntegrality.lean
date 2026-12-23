module

public import HodgeLean.Foundations.Library.Projective.ChartMetric.BlowupIntegral
import HodgeLean.Ported.Hironaka.Scheme.BlowUp.Glue.Trivial
public import HodgeLean.Ported.Hironaka.Scheme.BlowUpSequence.CompositeBlowUp

@[expose] public section

/-! Integrality of a nonempty source in the component-resolution route. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Motives

/-- A finite sequence of blow-ups of an integral Noetherian base with
nonempty final source has integral final source. Nonemptiness excludes the zero-ideal blow-up;
an isomorphism over a target-dense open alone would not suffice for an
arbitrary morphism.
Source: de Cataldo–Migliorini, The Chow motive of semismall resolutions,
Math. Res. Lett. 11 (2004), §2.3 (correspondence framework);
Hironaka, Annals of Mathematics 79 (1964), pp. 132–133
(a sequence as one blow-up); Stacks Project, Tag 080B. -/
theorem component_resolution_sequence_integral {X : Scheme}
    [IsIntegral X] [IsNoetherian X] (S : Scheme.BlowUpSequence X)
    (hne : Nonempty S.last) : IsIntegral S.last := by
  obtain ⟨K, _, e, _, _⟩ := exists_blowUp_composite_iso S
  have hK : K ≠ ⊥ := by
    intro hK
    subst K
    letI := Scheme.IdealSheafData.blowUp.isEmpty_bot (X := X)
    obtain ⟨x⟩ := hne
    exact isEmptyElim (e.hom x)
  letI := HodgeLean.Foundations.Library.Projective.ChartMetric.blowUp_isIntegral K hK
  exact IsIntegral.of_isIso e.inv

/-- The actual dense-open certificate of a resolution gives the
nonemptiness needed above, so its blow-up sequence has integral source.
Source: de Cataldo–Migliorini, The Chow motive of semismall resolutions,
Math. Res. Lett. 11 (2004), §2.3 (correspondence framework);
Hironaka, Annals of Mathematics 79 (1964), pp. 132–133. -/
theorem component_resolution_sequence_integral_of_dense_iso {X : Scheme}
    [IsIntegral X] [IsNoetherian X] (S : Scheme.BlowUpSequence X)
    (hbir : ∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (S.composite ∣_ U)) :
    IsIntegral S.last := by
  apply component_resolution_sequence_integral S
  obtain ⟨U, hU, hi⟩ := hbir
  letI := hi
  obtain ⟨x, hx⟩ := hU.nonempty
  exact ⟨((inv (S.composite ∣_ U)) ⟨x, hx⟩).val⟩

#print axioms component_resolution_sequence_integral
#print axioms component_resolution_sequence_integral_of_dense_iso
end HodgeLean.Foundations.Motives
