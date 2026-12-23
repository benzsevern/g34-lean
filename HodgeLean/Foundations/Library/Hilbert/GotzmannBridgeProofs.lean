module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannGrowthSteps
public import HodgeLean.Foundations.Library.Hilbert.HyperplaneSections
public import HodgeLean.Foundations.Library.Hilbert.SaturationBounds

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

private theorem degreeKernelSpan_bounded (n D : ℕ)
    (K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D)) :
    let J := Ideal.span (K.map (homogeneousSubmodule (Fin (n + 1)) ℂ D).subtype : Set _)
    J = Ideal.span {f : MvPolynomial (Fin (n + 1)) ℂ |
      f ∈ J ∧ ∃ d ≤ D, f.IsHomogeneous d} := by
  intro J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
    exact Ideal.subset_span ⟨Ideal.subset_span (Submodule.mem_map_of_mem hg),
      D, le_rfl, g.2⟩
  · exact Ideal.span_le.mpr (fun _ hf => hf.1)

private theorem degreeKernelSpan_project (n D d : ℕ) (hD : D ≤ d)
    (K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D)) :
    let H := homogeneousSubmodule (Fin (n + 1)) ℂ
    let A := K.map (H D).subtype
    let J := Ideal.span (A : Set _)
    J.restrictScalars ℂ ⊓ H d = H (d - D) * A := by
  classical
  intro H A J
  have hproj : ∀ a ∈ J, ∀ r : MvPolynomial (Fin (n + 1)) ℂ,
      (DirectSum.decompose H (r * a) d : MvPolynomial (Fin (n + 1)) ℂ) ∈
        H (d - D) * A := by
    intro a ha
    change a ∈ Submodule.span _ (A : Set _) at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      intro r
      have haD : a ∈ H D := by
        obtain ⟨g, _, rfl⟩ := Submodule.mem_map.mp ha
        exact g.2
      rw [DirectSum.coe_decompose_mul_of_right_mem_of_le H haD hD]
      exact Submodule.mul_mem_mul (DirectSum.decompose H r (d - D)).2 ha
    | zero =>
      intro r
      rw [mul_zero, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
      exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      intro r
      rw [mul_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact Submodule.add_mem _ (ha r) (hb r)
    | smul c a _ ha =>
      intro r
      change (DirectSum.decompose H (r * (c * a)) d : MvPolynomial (Fin (n + 1)) ℂ) ∈ _
      rw [← mul_assoc]
      exact ha (r * c)
  apply le_antisymm
  · intro a ha
    have hp := hproj a ha.1 1
    rw [one_mul, DirectSum.decompose_of_mem_same H ha.2] at hp
    exact hp
  · intro a ha
    refine Submodule.mul_induction_on ha (fun r hr f hf => ?_) (fun f g hf hg => ?_)
    · obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
      refine ⟨J.mul_mem_left r (Ideal.subset_span hf), ?_⟩
      change (r * g.1).IsHomogeneous d
      simpa only [Nat.sub_add_cancel hD] using (hr : r.IsHomogeneous (d - D)).mul g.2
    · exact ⟨J.add_mem hf.1 hg.1, (H d).add_mem hf.2 hg.2⟩

theorem degreeKernelSpan_equations_aux (n D : ℕ)
    (K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D)) :
    let J := Ideal.span (K.map (homogeneousSubmodule (Fin (n + 1)) ℂ D).subtype : Set _)
    J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      equationSpace n J D = K ∧
      equationSpace n J (D + 1) =
        (homogeneousSubmodule (Fin (n + 1)) ℂ 1 *
          K.map (homogeneousSubmodule (Fin (n + 1)) ℂ D).subtype).comap
            (homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1)).subtype := by
  intro J
  have hproject := degreeKernelSpan_project n D D le_rfl K
  dsimp only at hproject
  rw [Nat.sub_self, homogeneousSubmodule_zero, one_mul] at hproject
  have hfirst : equationSpace n J D = K := by
    ext g
    change g.1 ∈ J.restrictScalars ℂ ↔ g ∈ K
    have hg : g.1 ∈ J.restrictScalars ℂ ↔
        g.1 ∈ J.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ D :=
      ⟨fun hf => ⟨hf, g.2⟩, fun hf => hf.1⟩
    rw [hg, hproject]
    constructor
    · intro hg
      obtain ⟨q, hq, heq⟩ := Submodule.mem_map.mp hg
      exact (Subtype.ext heq : q = g) ▸ hq
    · exact Submodule.mem_map_of_mem
  refine ⟨Ideal.homogeneous_span (homogeneousSubmodule (Fin (n + 1)) ℂ) _
    (fun f hf => ?_), hfirst, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
    exact ⟨D, g.2⟩
  · have hproject' := degreeKernelSpan_project n D (D + 1) (Nat.le_succ D) K
    dsimp only at hproject'
    rw [show D + 1 - D = 1 by omega] at hproject'
    ext g
    change g.1 ∈ J.restrictScalars ℂ ↔ _
    exact ⟨fun hg => hproject' ▸ (show g.1 ∈ J.restrictScalars ℂ ⊓
      homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) from ⟨hg, g.2⟩),
      fun hg => (show g.1 ∈ J.restrictScalars ℂ ⊓
        homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) from hproject'.symm ▸ hg).1⟩

theorem hilbertFunction_eq_of_gotzmann_growth_aux (n D s : ℕ) (P : Polynomial ℚ)
    (a : Fin s → ℕ) (ha : Antitone a) (hD : s ≤ D) (hpos : 0 < D)
    (hP : ∀ d ≥ D, (gotzmannExpansionValue a d : ℚ) = P.eval (d : ℚ))
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ d ≤ D, f.IsHomogeneous d})
    (hstart : quotientHilbertFunction n J D = gotzmannExpansionValue a D)
    (hnext : gotzmannExpansionValue a (D + 1) ≤ quotientHilbertFunction n J (D + 1)) :
    ∀ d ≥ D, (quotientHilbertFunction n J d : ℚ) = P.eval (d : ℚ) := by
  have hfirst : quotientHilbertFunction n J (D + 1) = gotzmannExpansionValue a (D + 1) :=
    le_antisymm (quotientHilbertFunction_le_succ_of_gotzmann_expansion
      n D s a ha hD hpos J hhom hstart) hnext
  have hpersist : ∀ d ≥ D,
      quotientHilbertFunction n J d = gotzmannExpansionValue a d ∧
      quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1) := by
    intro d hDd
    induction d, hDd using Nat.le_induction with
    | base => exact ⟨hstart, hfirst⟩
    | succ d hDd ih =>
      have hgen' : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e} := by
        apply le_antisymm
        · calc
            J = _ := hgen
            _ ≤ _ := Ideal.span_mono (by
              intro f hf
              obtain ⟨hfJ, e, he, hfe⟩ := hf
              exact ⟨hfJ, e, he.trans hDd, hfe⟩)
        · exact Ideal.span_le.mpr (fun _ hf => hf.1)
      exact ⟨ih.2, quotientHilbertFunction_succ_succ_of_maximal_growth
        n d s a ha (hD.trans hDd) (hpos.trans_le hDd) J hhom hgen' ih.1 ih.2⟩
  intro d hd
  rw [(hpersist d hd).1]
  exact hP d hd

theorem saturation_equationSpace_eq_of_postulation_aux (n D : ℕ) (P : Polynomial ℚ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hP : ∀ d ≥ D, (quotientHilbertFunction n J d : ℚ) = P.eval (d : ℚ))
    (hpost : ∀ I : SaturatedIdeal n,
      (∃ b : ℕ, ∀ d ≥ b, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      (quotientHilbertFunction n I.ideal D : ℚ) = P.eval (D : ℚ)) :
    (∃ b : ℕ, ∀ d ≥ b,
      (quotientHilbertFunction n (irrelevantSaturation n J) d : ℚ) = P.eval (d : ℚ)) ∧
      equationSpace n (irrelevantSaturation n J) D = equationSpace n J D := by
  let I : SaturatedIdeal n :=
    ⟨irrelevantSaturation n J, irrelevantSaturation_homogeneous n J hhom,
      irrelevantSaturation_saturated n J⟩
  obtain ⟨b, hb⟩ := saturation_eventual_coordinate_rank n J hhom
  have hevent : ∃ c : ℕ, ∀ d ≥ c,
      (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ) := by
    refine ⟨max b D, fun d hd => ?_⟩
    have hr : quotientHilbertFunction n I.ideal d = quotientHilbertFunction n J d :=
      hb d (le_trans (le_max_left b D) hd)
    rw [hr, hP d (le_trans (le_max_right b D) hd)]
  letI : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (σ := Fin (n + 1)) (R := ℂ) D)
  refine ⟨hevent, Eq.symm (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · intro g hg
    exact le_irrelevantSaturation n J hg
  · have hr : quotientHilbertFunction n I.ideal D = quotientHilbertFunction n J D := by
      exact_mod_cast (hpost I hevent).trans (hP D le_rfl).symm
    have hJ := Submodule.finrank_quotient_add_finrank (equationSpace n J D)
    have hI := Submodule.finrank_quotient_add_finrank (equationSpace n I.ideal D)
    change Module.finrank ℂ (_ ⧸ equationSpace n I.ideal D) =
      Module.finrank ℂ (_ ⧸ equationSpace n J D) at hr
    change Module.finrank ℂ (equationSpace n J D) =
      Module.finrank ℂ (equationSpace n I.ideal D)
    omega

theorem degreeKernel_realized_of_gotzmann_growth_aux
    (n D k s r : ℕ) (P : Polynomial ℚ)
    (a : Fin r → ℕ) (ha : Antitone a) (hD : r ≤ D) (hpos : 0 < D)
    (hP : ∀ d ≥ D, (gotzmannExpansionValue a d : ℚ) = P.eval (d : ℚ))
    (hk : k = gotzmannExpansionValue a D)
    (hs : s = gotzmannExpansionValue a (D + 1))
    (hpost : ∀ I : SaturatedIdeal n,
      (∃ b : ℕ, ∀ d ≥ b, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      (quotientHilbertFunction n I.ideal D : ℚ) = P.eval (D : ℚ))
    (K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D))
    (hstart : Module.finrank ℂ (_ ⧸ K) = k)
    (hnext : s ≤ Module.finrank ℂ
      (_ ⧸ (⨆ j : Fin (n + 1),
        K.map (linearFormMul n D ⟨X j, isHomogeneous_X ℂ j⟩)))) :
    ∃ I : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) ∧
      equationSpace n I.ideal D = K := by
  let H := homogeneousSubmodule (Fin (n + 1)) ℂ
  let A : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) := K.map (H D).subtype
  let J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (A : Set _)
  let L := ⨆ j : Fin (n + 1), K.map (linearFormMul n D ⟨X j, isHomogeneous_X ℂ j⟩)
  obtain ⟨hhom, hfirst, hsecond⟩ := degreeKernelSpan_equations_aux n D K
  have hprod : (H 1 * A).comap (H (D + 1)).subtype = L := by
    have hle : H 1 * A ≤ L.map (H (D + 1)).subtype := by
      intro f hf
      refine Submodule.mul_induction_on hf (fun l hl a ha => ?_) (fun f g hf hg => ?_)
      · obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp ha
        change l ∈ homogeneousSubmodule (Fin (n + 1)) ℂ 1 at hl
        rw [homogeneousSubmodule_one_eq_span_X] at hl
        induction hl using Submodule.span_induction with
        | mem l hl =>
          obtain ⟨j, rfl⟩ := hl
          refine Submodule.mem_map.mpr ⟨linearFormMul n D ⟨X j, isHomogeneous_X ℂ j⟩ g,
            (le_iSup (fun j : Fin (n + 1) =>
              K.map (linearFormMul n D ⟨X j, isHomogeneous_X ℂ j⟩)) j)
              (Submodule.mem_map_of_mem hg), ?_⟩
          exact mul_comm _ _
        | zero => rw [zero_mul]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
      · exact Submodule.add_mem _ hf hg
    apply le_antisymm
    · have hh := Submodule.comap_mono (f := (H (D + 1)).subtype) hle
      rwa [Submodule.comap_map_eq_of_injective Subtype.val_injective] at hh
    · refine iSup_le (fun j => ?_)
      intro f hf
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
      change g.1 * X j ∈ H 1 * A
      rw [mul_comm g.1]
      exact Submodule.mul_mem_mul (isHomogeneous_X ℂ j) (Submodule.mem_map_of_mem hg)
  have hrank : quotientHilbertFunction n J D = gotzmannExpansionValue a D := by
    change Module.finrank ℂ (_ ⧸ equationSpace n J D) = _
    rw [hfirst, hstart, hk]
  have hm : gotzmannExpansionValue a (D + 1) ≤ quotientHilbertFunction n J (D + 1) := by
    change _ ≤ Module.finrank ℂ (_ ⧸ equationSpace n J (D + 1))
    rw [hsecond, hprod, ← hs]
    exact hnext
  have hpersist := hilbertFunction_eq_of_gotzmann_growth_aux n D r P a ha hD hpos hP J
    hhom (degreeKernelSpan_bounded n D K) hrank hm
  obtain ⟨hevent, heq⟩ := saturation_equationSpace_eq_of_postulation_aux n D P J hhom
    hpersist hpost
  exact ⟨⟨irrelevantSaturation n J, irrelevantSaturation_homogeneous n J hhom,
    irrelevantSaturation_saturated n J⟩, hevent, heq.trans hfirst⟩

#print axioms degreeKernelSpan_equations_aux
#print axioms saturation_equationSpace_eq_of_postulation_aux
#print axioms degreeKernel_realized_of_gotzmann_growth_aux

end HodgeLean.Foundations.Library.Hilbert
