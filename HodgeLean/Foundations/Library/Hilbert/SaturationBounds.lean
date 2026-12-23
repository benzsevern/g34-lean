module

public import HodgeLean.Foundations.Library.Hilbert.TruncationMultiplication
public import HodgeLean.Foundations.Library.Hilbert.SaturationCharts

@[expose] public section

/-! # Individual annihilation bounds for irrelevant saturation -/

noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: annihilation by every form of one degree propagates to every greater
degree, by factoring homogeneous spaces through that degree.
Source: Hartshorne II.5, powers of the irrelevant ideal. -/
theorem degree_annihilation_mono (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (a : MvPolynomial (Fin (n + 1)) ℂ) (d e : ℕ) (hde : d ≤ e)
    (ha : ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d, b.1 * a ∈ I) :
    ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ e, b.1 * a ∈ I := by
  let H := homogeneousSubmodule (Fin (n + 1)) ℂ
  have hH : H e = H (e - d) * H d := by
    dsimp only [H]
    rw [← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) e,
      ← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) (e - d),
      ← homogeneousSubmodule_one_pow (R := ℂ) (σ := Fin (n + 1)) d, ← pow_add,
      Nat.sub_add_cancel hde]
  intro b
  have hb : b.1 ∈ H (e - d) * H d := hH ▸ b.2
  refine Submodule.mul_induction_on hb (fun r hr s hs => ?_) (fun r s hr hs => ?_)
  · simpa only [mul_assoc] using I.mul_mem_left r (ha ⟨s, hs⟩)
  · simpa only [add_mul] using I.add_mem hr hs

/-- Checked: membership in the actual irrelevant saturation agrees with the
all-homogeneous-forms criterion used by the ideal interfaces.
Source: Hartshorne II.5, saturation by the irrelevant ideal; Nitsure §2. -/
theorem mem_saturation_iff_degree_annihilation (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (a : MvPolynomial (Fin (n + 1)) ℂ) :
    a ∈ irrelevantSaturation n I ↔
      ∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d, b.1 * a ∈ I := by
  constructor
  · exact exists_degree_mul_mem_of_coordinate_powers n I a
  · rintro ⟨d, hd⟩ j
    have hpow : (X j ^ d : MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous d := by
      simpa only [Nat.one_mul] using (isHomogeneous_X ℂ j).pow d
    exact ⟨d, hd ⟨X j ^ d, hpow⟩⟩

/-- Checked: a single irrelevant power kills the saturation quotient of one
ideal. The bound is individual, obtained from finitely many actual generators;
there is no claimed uniform bound over a Hilbert-polynomial stratum.
Source: Hartshorne II.5, finite generation of the saturation quotient; Nitsure §2. -/
theorem saturation_individual_annihilation (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    ∃ d : ℕ, ∀ a ∈ irrelevantSaturation n I,
      ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d, b.1 * a ∈ I := by
  classical
  obtain ⟨F, hF⟩ := (irrelevantSaturation n I).fg_of_isNoetherianRing
  have hmem : ∀ f : F, f.1 ∈ irrelevantSaturation n I := by
    intro f
    rw [← hF]
    exact Ideal.subset_span f.2
  choose d hd using fun f : F =>
    (mem_saturation_iff_degree_annihilation n I f.1).mp (hmem f)
  let N := Finset.univ.sup d
  have hgen : ∀ f ∈ F, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ N, b.1 * f ∈ I := by
    intro f hf
    exact degree_annihilation_mono n I f (d ⟨f, hf⟩) N
      (Finset.le_sup (Finset.mem_univ _)) (hd ⟨f, hf⟩)
  refine ⟨N, fun a ha => ?_⟩
  rw [← hF] at ha
  induction ha using Submodule.span_induction with
  | mem a ha => exact hgen a ha
  | zero => intro b; rw [mul_zero]; exact I.zero_mem
  | add a c _ _ ha hc =>
    intro b
    rw [mul_add]
    exact I.add_mem (ha b) (hc b)
  | smul c a _ ha =>
    intro b
    change b.1 * (c * a) ∈ I
    have h := I.mul_mem_left c (ha b)
    convert h using 1 <;> ring

/-- Checked: a homogeneous ideal and its actual irrelevant saturation have the
same homogeneous equation spaces in all sufficiently large degrees. The threshold
is individual: it combines finite homogeneous generation of the saturation with
one irrelevant power annihilating the saturation quotient.
Source: Hartshorne II.5, associated ideal sheaves and saturation; Nitsure §2. -/
theorem saturation_eventual_equations (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ b : ℕ, ∀ d ≥ b,
      (irrelevantSaturation n I).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ d =
        I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ d := by
  obtain ⟨r, hr⟩ := individual_generation_bound n (irrelevantSaturation n I)
    (irrelevantSaturation_homogeneous n I hhom)
  obtain ⟨N, hN⟩ := saturation_individual_annihilation n I
  refine ⟨r + N, fun d hd => le_antisymm ?_ ?_⟩
  · rw [bounded_equations_mul n r d (irrelevantSaturation n I) (by omega) hr]
    intro a ha
    refine Submodule.mul_induction_on ha (fun q hq c hc => ?_) (fun q c hq hc => ?_)
    · refine ⟨?_, ?_⟩
      · exact degree_annihilation_mono n I c N (d - r) (by omega) (hN c hc.1) ⟨q, hq⟩
      · change (q * c).IsHomogeneous d
        have hh := (hq : q.IsHomogeneous (d - r)).mul hc.2
        simpa only [Nat.sub_add_cancel (show r ≤ d by omega)] using hh
    · exact ⟨I.add_mem hq.1 hc.1,
        (homogeneousSubmodule (Fin (n + 1)) ℂ d).add_mem hq.2 hc.2⟩
  · intro a ha
    exact ⟨le_irrelevantSaturation n I ha.1, ha.2⟩

/-- Checked: saturation preserves the actual coordinate-quotient Hilbert function
in sufficiently large natural degrees.
Source: Hartshorne II.5, saturated equations; Nitsure §2, Hilbert polynomials. -/
theorem saturation_eventual_coordinate_rank (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ b : ℕ, ∀ d ≥ b,
      Module.finrank ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸
        ((irrelevantSaturation n I).restrictScalars ℂ).comap
          (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype) =
      Module.finrank ℂ ((homogeneousSubmodule (Fin (n + 1)) ℂ d) ⧸
        (I.restrictScalars ℂ).comap (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype) := by
  obtain ⟨b, hb⟩ := saturation_eventual_equations n I hhom
  refine ⟨b, fun d hd => ?_⟩
  have hK : ((irrelevantSaturation n I).restrictScalars ℂ).comap
      (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype =
      (I.restrictScalars ℂ).comap (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype := by
    ext a
    constructor
    · intro ha
      have h : a.1 ∈ (irrelevantSaturation n I).restrictScalars ℂ ⊓
          homogeneousSubmodule (Fin (n + 1)) ℂ d := ⟨ha, a.2⟩
      rw [hb d hd] at h
      exact h.1
    · intro ha
      exact le_irrelevantSaturation n I ha
  rw [hK]

#print axioms saturation_eventual_equations
#print axioms saturation_eventual_coordinate_rank

#print axioms degree_annihilation_mono
#print axioms mem_saturation_iff_degree_annihilation
#print axioms saturation_individual_annihilation

end HodgeLean.Foundations.Library.Hilbert
