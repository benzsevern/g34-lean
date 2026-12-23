module

public import HodgeLean.Foundations.Program.G34Native.RiemannAppendixAffineCutDefs
public import HodgeLean.Foundations.Program.G34Native.RiemannExplicitMarkingDefs
import HodgeLean.Foundations.Program.G34Native.RiemannExplicitMarking
import HodgeLean.Foundations.Program.RiemannRochProofs.Part05Part2

@[expose] public section

noncomputable section
open Manifold Topology
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitPresentation

open AppendixAffineCut
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- The transported slit basis and the outer lasso in the reference coordinate.
Source: G34 v1.5, Appendix A; `peripheral_presentation_in_ordered_coordinate`. -/
def OnAffineBase (y : ↥(Set.range affineBranch)ᶜ)
    (γ : Fin 20 → FundamentalGroup ↥(Set.range affineBranch)ᶜ y) : Prop :=
  ∃ (C : Coordinate) (hy : y = C.o) (S : SlitBasis C)
    (F : FundamentalGroup ↥(Set.range affineBranch)ᶜ C.o ≃*
      FundamentalGroup ↥(Set.range slitBranch)ᶜ (C.e C.o)),
    (∀ p : Path C.o C.o,
      F (FundamentalGroup.fromPath ⟦p⟧) =
        FundamentalGroup.fromPath ⟦p.map C.e.continuous⟧) ∧
    (∀ j, F ((hy ▸ γ : Fin 20 → FundamentalGroup ↥(Set.range affineBranch)ᶜ C.o) j) =
      S.gamma j) ∧
    ∃ L : PeripheralLasso (Set.range slitBranch) (C.e C.o) (slitBranch 0),
      FundamentalGroup.fromPath ⟦L.loop⟧ = S.gamma 0 ∧
      (∀ t, ((L.stem t : OnePoint ℂ)) ∈ upperSlitComplement (Set.range slitPoint)) ∧
      ∃ R : ℝ, 0 < R ∧ (∀ j, ‖slitPoint j‖ < R) ∧
        ∀ t, ((L.circle t : OnePoint ℂ)) =
          ((Complex.exp (((-((t : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) * (R : ℂ) :
            ℂ) : OnePoint ℂ)

/-- The prescribed coordinate and slit generators for the reference branch set.
Source: `peripheral_presentation_in_ordered_coordinate` and G34 v1.5, Appendix A. -/
def ReferenceSlits (B : Set (OnePoint ℂ)) (y : ↥Bᶜ)
    (γ : Fin 20 → FundamentalGroup ↥Bᶜ y) : Prop :=
  ∃ h : B = Set.range affineBranch,
    (h.symm ▸ OnAffineBase : ∀ z : ↥Bᶜ, (Fin 20 → FundamentalGroup ↥Bᶜ z) → Prop) y γ

private def referenceInversion : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (Homeomorph.addRight (-19 : ℂ)).onePointCongr.trans b4cov_sphInvHomeo

private theorem referenceInversion_coe (z : ℂ) (hz : z ≠ 19) :
    referenceInversion (z : OnePoint ℂ) = ((1 / (z - 19) : ℂ) : OnePoint ℂ) := by
  change b4cov_sphInv ((z + -19 : ℂ) : OnePoint ℂ) = _
  rw [← sub_eq_add_neg, b4cov_sphInv_coe (sub_ne_zero.mpr hz), one_div]

private theorem referenceInversion_branches :
    referenceInversion ∘ (affineBranch ∘ Fin.rev) = slitBranch := by
  funext j
  refine Fin.cases ?_ (fun i : Fin 19 ↦ ?_) j
  · change b4cov_sphInv ((19 + -19 : ℂ) : OnePoint ℂ) = OnePoint.infty
    rw [add_neg_cancel, b4cov_sphInv_zero]
  · change referenceInversion ((((i.succ.rev).val : ℕ) : ℂ) : OnePoint ℂ) =
      (slitPoint i : OnePoint ℂ)
    have hi : i.succ.rev.val + (i.val + 1) = 19 := by
      simp only [Fin.val_rev, Fin.val_succ]
      omega
    have hz : (i.succ.rev.val : ℂ) - 19 = -((i.val : ℂ) + 1) := by
      have hcast : (i.succ.rev.val : ℂ) + ((i.val : ℂ) + 1) = 19 := by exact_mod_cast hi
      linear_combination hcast
    have hne : (i.succ.rev.val : ℂ) ≠ 19 := by
      intro h
      have hn : i.succ.rev.val = 19 := by exact_mod_cast h
      omega
    rw [referenceInversion_coe _ hne, hz]
    congr 1
    rw [slitPoint, div_neg, neg_div]

private theorem slitPoint_re (i : Fin 19) : (slitPoint i).re = -1 / ((i.val : ℝ) + 1) := by
  rw [slitPoint]
  norm_cast

private theorem slitPoint_im (i : Fin 19) : (slitPoint i).im = 0 := by
  have h : slitPoint i = ((-1 / ((i.val : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, Complex.ofReal_im]

private theorem slitPoint_strictMono : StrictMono (fun i ↦ (slitPoint i).re) := by
  intro i j hij
  change (slitPoint i).re < (slitPoint j).re
  simp only [slitPoint_re]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith

private theorem infty_not_mem_affine : (OnePoint.infty : OnePoint ℂ) ∉ Set.range affineBranch := by
  rintro ⟨i, hi⟩
  exact OnePoint.coe_ne_infty _ hi

private def referenceCoordinate : Coordinate where
  o := ⟨OnePoint.infty, infty_not_mem_affine⟩
  ho := rfl
  e := referenceInversion.subtype (fun z ↦ by
    change z ∉ Set.range affineBranch ↔ referenceInversion z ∉ Set.range slitBranch
    rw [← referenceInversion_branches, Set.range_comp, Fin.rev_surjective.range_comp]
    exact not_congr referenceInversion.injective.mem_set_image.symm)
  hzero := rfl
  hinv := by
    intro x z hx
    change referenceInversion (x : OnePoint ℂ) = _
    rw [hx]
    apply referenceInversion_coe
    intro hz
    apply x.2
    refine ⟨19, ?_⟩
    change ((19 : ℂ) : OnePoint ℂ) = (x : OnePoint ℂ)
    rw [hx, hz]

private theorem reference_slit_basepoint :
    (referenceCoordinate.e referenceCoordinate.o : OnePoint ℂ) ∈
      upperSlitComplement (Set.range slitPoint) := by
  refine ⟨0, referenceCoordinate.hzero, ?_⟩
  rintro _ ⟨i, rfl⟩ hi
  rw [Complex.zero_re, slitPoint_re] at hi
  have hneg : (-1 : ℝ) / (i.val + 1) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact ((ne_of_lt hneg) hi.symm).elim

/-- Use the reversed branch order so that the prescribed slit generators are exactly
the input generators of the cover construction.
Source: `peripheral_presentation_in_ordered_coordinate`. -/
theorem exists_reference :
    ∃ (y : ↥(Set.range affineBranch)ᶜ)
      (γ : Fin 20 → FundamentalGroup ↥(Set.range affineBranch)ᶜ y),
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin 20 → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup ↥(Set.range affineBranch)ᶜ y →* H, ∀ j, φ (γ j) = v j) ∧
      (∀ j, ∃ L : PeripheralLasso (Set.range affineBranch) y (affineBranch j.rev),
        FundamentalGroup.fromPath ⟦L.loop⟧ = γ j) ∧
      ReferenceSlits (Set.range affineBranch) y γ := by
  let b := affineBranch ∘ Fin.rev
  let C := referenceCoordinate
  have slitData (B : Set (OnePoint ℂ)) (hB : B = Set.range b)
      (d : Fin 20 → OnePoint ℂ) (hd : d = referenceInversion ∘ b)
      (y : ↥Bᶜ) (E : ↥Bᶜ ≃ₜ ↥(Set.range d)ᶜ)
      (hE : ∀ z, (E z : OnePoint ℂ) = referenceInversion z)
      (hy : (E y : OnePoint ℂ) ∈ upperSlitComplement (Set.range slitPoint)) :
      ∃ (γ : Fin 20 → FundamentalGroup ↥Bᶜ y)
        (L : ∀ j, PeripheralLasso B y (b j))
        (W : ∀ j, PeripheralLasso (Set.range d) (E y) (d j)),
        (List.ofFn γ).prod = 1 ∧
        (∀ (H : Type) [Group H] (v : Fin 20 → H), (List.ofFn v).prod = 1 →
          ∃! φ : FundamentalGroup ↥Bᶜ y →* H, ∀ j, φ (γ j) = v j) ∧
        (∀ j, FundamentalGroup.fromPath ⟦(L j).loop⟧ = γ j ∧
          (L j).loop.map E.continuous = (W j).loop ∧
          ∀ t, ((W j).stem t : OnePoint ℂ) ∈ upperSlitComplement (Set.range slitPoint)) ∧
        (∀ i : Fin 19, ∃ u : ℂ, u ≠ 0 ∧
          (∀ j, j ≠ i → ‖u‖ < |(slitPoint j).re - (slitPoint i).re|) ∧
          ∀ t, ((W i.succ).circle t : OnePoint ℂ) =
            ((slitPoint i + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) *
              u : ℂ) : OnePoint ℂ)) ∧
        ∃ R : ℝ, 0 < R ∧ (∀ j, ‖slitPoint j‖ < R) ∧
          ∀ t, ((W 0).circle t : OnePoint ℂ) =
            ((Complex.exp (((-((t : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) * (R : ℂ) :
              ℂ) : OnePoint ℂ) := by
    subst B
    subst d
    exact peripheral_presentation_in_ordered_coordinate b referenceInversion
      (RiemannRochTop_sphere_inversion_holomorphic.comp
        (RiemannRochTop_sphere_translation_holomorphic (-19)))
      slitPoint slitPoint_strictMono referenceInversion_branches y E hE hy
  obtain ⟨γ, L, W, hp, hu, hL, hc, houter⟩ :=
    slitData _ (Fin.rev_surjective.range_comp affineBranch).symm _ referenceInversion_branches.symm
      C.o C.e (fun _ ↦ rfl) reference_slit_basepoint
  obtain ⟨F, hF⟩ := RiemannRochTop_homeomorph_pi1_map C.e C.o
  have hrep (j : Fin 20) : FundamentalGroup.fromPath ⟦(W j).loop⟧ = F (γ j) := by
    rw [← (hL j).2.1, ← hF, (hL j).1]
  let S : SlitBasis C := {
    gamma := fun j ↦ F (γ j)
    relation := by
      simpa only [map_list_prod, List.map_ofFn, Function.comp_def, map_one] using congrArg F hp
    lasso := fun i ↦ W i.succ
    represents := fun i ↦ hrep i.succ
    stem := fun i t ↦ by
      obtain ⟨z, hz, hstem⟩ := (hL i.succ).2.2 t
      exact ⟨z, hz, fun j hj ↦ slitPoint_im j ▸ hstem _ (Set.mem_range_self j) hj⟩
    circle := hc }
  exact ⟨C.o, γ, hp, hu, fun j ↦ ⟨L j, (hL j).1⟩,
    rfl, C, rfl, S, F, hF, fun _ ↦ rfl, W 0, hrep 0, (hL 0).2.2, houter⟩

#print axioms exists_reference

end HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitPresentation
