module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitPresentation
import all HodgeLean.Foundations.Program.G34Native.RiemannAppendixAffineCutProofs
import HodgeLean.Foundations.Program.G34Native.PeripheralBasedLoopMap
import Mathlib.GroupTheory.Perm.Basic

noncomputable section

open Topology HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianDetector

open AppendixAffineCut
open MarkedFullBaseTransportedSlits
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)

set_option maxHeartbeats 400000 in
private theorem slit_finite_word_map {G : Type} [Group G] (v : Fin 19 → G) :
    ∃ ρ : FundamentalGroup SlitComplement slitOrigin →* G,
      ∀ i, ρ (FundamentalGroup.fromPath ⟦appendixFiniteSlitLoop i⟧) = v i := by
  obtain ⟨e, he⟩ := exists_slit_plane_chart
  let x : SlitPlane := e.symm slitOrigin
  have hx : x ∈ slitStemRegion :=
    zero_mem_slitStemRegion (slit_plane_chart_symm_coe e he slitOrigin 0 rfl)
  let B := Set.range slitPoint
  have hi : Set.InjOn Complex.re B := by
    rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩ hjl
    exact congrArg slitPoint (slitPoint_strictMono.injective hjl)
  let J : Fin 19 ≃ B := Equiv.ofInjective slitPoint
    (fun _ _ h ↦ slitPoint_strictMono.injective (congrArg Complex.re h))
  obtain ⟨γ, hγ, _, hu⟩ := RiemannRochTop_positive_circles_universal_property
    B (Set.finite_range slitPoint) hi x hx
  obtain ⟨φ, hφ, _⟩ := hu G (v ∘ J.symm)
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map e.symm slitOrigin
  refine ⟨φ.comp g.toMonoidHom, fun i ↦ ?_⟩
  obtain ⟨r, w, hw, hwr, hdisk, y, k, c, hk, hc, hclass⟩ := hγ (J i)
  have hgap (j : Fin 19) (hj : j ≠ i) : ‖w‖ < |(slitPoint j).re - (slitPoint i).re| := by
    apply hwr.trans_le
    rw [← norm_sub_slitPoint]
    apply le_of_not_gt
    intro h
    have hn : slitPoint j - slitPoint i ≠ 0 :=
      sub_ne_zero.mpr (fun heq ↦ hj (slitPoint_strictMono.injective (congrArg Complex.re heq)))
    exact hdisk _ h hn ⟨j, by change slitPoint j = slitPoint i + (slitPoint j - slitPoint i); ring⟩
  let L := appendixFiniteSlitLasso i
  let k' := L.stem.map e.symm.continuous
  let c' := L.circle.map e.symm.continuous
  let u : ℂ := -(↑(1 / 400 : ℝ) : ℂ) * Complex.I
  have hugap (j : Fin 19) (hj : j ≠ i) : ‖u‖ < |(slitPoint j).re - (slitPoint i).re| := by
    rw [← norm_sub_slitPoint]
    have hn : ‖u‖ = 1 / 400 := by
      dsimp only [u]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_I, mul_one]
    rw [hn]
    exact (by norm_num : (1 / 400 : ℝ) < 1 / 361).trans_le (appendixSlitRadius_gap i j hj)
  have hk' (t : unitInterval) : k' t ∈ slitStemRegion := by
    let z := finiteSlitCirclePoint i (1 / 400) 0
    have hz : (k' t : ℂ) = (t : ℝ) • z :=
      slit_plane_chart_symm_coe e he _ _ rfl
    rcases t.property.1.eq_or_lt with ht | ht
    · apply zero_mem_slitStemRegion
      rw [hz, ← ht, zero_smul]
    · apply below_mem_slitStemRegion
      rw [hz, Complex.smul_im]
      exact mul_neg_of_pos_of_neg ht (finiteSlitCirclePoint_start_im i _ (by norm_num))
  have hc' (t : unitInterval) : (c' t : ℂ) = slitPoint i + positivePhase t * u :=
    slit_plane_chart_symm_coe e he _ _ rfl
  have hm := (finite_circles_based_homotopic i k k' c c' w u hw hgap hugap hk hk' hc hc').symm
  have heq : (appendixFiniteSlitLoop i).map e.symm.continuous = k'.trans (c'.trans k'.symm) := by
    simp only [appendixFiniteSlitLoop, PeripheralLasso.loop, Path.map_trans, Path.map_symm, L, k', c']
  have hgen : g (FundamentalGroup.fromPath ⟦appendixFiniteSlitLoop i⟧) = γ (J i) := by
    rw [hg, heq, ← hclass]
    exact congrArg FundamentalGroup.fromPath
      (Quotient.sound (hm.trans (Path.Homotopic.trans_assoc k c k.symm).symm))
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hgen, hφ]
  exact congrArg v (J.symm_apply_apply i)

/-- Assign arbitrary detector values to the nineteen finite slit lassos
after their literal transport to the powered reference fibre.
Source: `RiemannRochTop_positive_circles_universal_property` and G34 v1.5, Appendix A. -/
public theorem powered_appendix_finite_word_map {G : Type} [Group G] (v : Fin 19 → G) :
    ∃ ρ : FundamentalGroup (centreCover referenceParameter).puncturedBase
      (centreInfinity referenceParameter) →* G, ∀ i, ρ (poweredAppendixClasses i.succ.rev) = v i := by
  let C := MarkedCoverSlitPresentation.referenceCoordinate
  let E := C.e.symm.trans poweredReferencePuncturedChart
  have hbase : E slitOrigin = centreInfinity referenceParameter :=
    (congrArg poweredReferencePuncturedChart ((C.e.eq_symm_apply).2 appendixCoordinate_infty).symm).trans
      poweredReferencePuncturedChart_infty
  obtain ⟨g, hg⟩ := peripheral_pi1_equivOfEq E slitOrigin _ hbase
  obtain ⟨φ, hφ⟩ := slit_finite_word_map v
  refine ⟨φ.comp g.symm.toMonoidHom, fun i ↦ ?_⟩
  have hpath : poweredReferenceAppendixPath i.succ.rev =
      (((appendixFiniteSlitLoop i).map E.continuous).cast hbase.symm hbase.symm) := by
    unfold poweredReferenceAppendixPath appendixSourceLoop
    rw [Fin.rev_rev]
    rfl
  have hmark : g (FundamentalGroup.fromPath ⟦appendixFiniteSlitLoop i⟧) =
      poweredAppendixClasses i.succ.rev := by
    change g.toMonoidHom
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (appendixFiniteSlitLoop i))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (poweredReferenceAppendixPath i.succ.rev))
    rw [hg, hpath]
    exact FundamentalGroup.mapOfEq_apply ⟨E, E.continuous⟩ hbase _
  rw [← hmark, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.symm_apply_apply]
  exact hφ i

-- Keep the exterior copies among the nineteen free generators. This
-- construction does not need a value prescribed at the outer lasso.
private def finiteDetectorValue (j : Fin 20) : Equiv.Perm (Fin 5) :=
  if j = 0 ∨ j = 18 then Equiv.swap 0 1 else
  if j = 1 ∨ j = 17 then Equiv.swap 1 2 else
  if j = 2 ∨ j = 16 then Equiv.swap 2 3 else
  if j = 3 ∨ j = 15 then Equiv.swap 3 4 else 1

example : ∃ ρ : FundamentalGroup (centreCover referenceParameter).puncturedBase
    (centreInfinity referenceParameter) →* Equiv.Perm (Fin 5),
    ρ (poweredAppendixClasses 0) = Equiv.swap 0 1 ∧
    ρ (poweredAppendixClasses 18) = Equiv.swap 0 1 ∧
    ρ (poweredAppendixClasses 17) = Equiv.swap 1 2 ∧
    ρ (poweredAppendixClasses 16) = Equiv.swap 2 3 ∧
    ρ (poweredAppendixClasses 15) = Equiv.swap 3 4 := by
  obtain ⟨ρ, hρ⟩ := powered_appendix_finite_word_map
    (fun i ↦ finiteDetectorValue i.succ.rev)
  exact ⟨ρ, hρ 18, hρ 0, hρ 1, hρ 2, hρ 3⟩

#print axioms powered_appendix_finite_word_map

set_option quotPrecheck false in
local notation "Fibre" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)

private theorem label_zero_detector :
    ∃ ρ : Fibre →* Equiv.Perm (Fin 5),
      (∀ j : Fin 20, j ≠ 19 → ρ (poweredAppendixClasses j) = finiteDetectorValue j) ∧
      ρ (poweredSlitConjugator poweredAppendixClasses 0 0) =
        poweredSlitConjugator finiteDetectorValue 0 0 := by
  obtain ⟨ρ, hρ⟩ := powered_appendix_finite_word_map
    (fun i ↦ finiteDetectorValue i.succ.rev)
  have hgen (j : Fin 20) (hj : j ≠ 19) :
      ρ (poweredAppendixClasses j) = finiteDetectorValue j := by
    have hz : j.rev ≠ 0 := by
      intro h
      apply hj
      rw [← Fin.rev_rev j, h]
      rfl
    simpa only [Fin.succ_pred, Fin.rev_rev] using hρ (j.rev.pred hz)
  refine ⟨ρ, hgen, ?_⟩
  let l : Fin 20 := Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft 0 - 1)
  let r : Fin 20 := Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight 0 - 1)
  have hmem : l ≤ 0 ∧ (0 : Fin 20) ≤ r := by decide
  have hword : ρ (peripheralIntervalProduct poweredAppendixClasses l r) =
      peripheralIntervalProduct finiteDetectorValue l r := by
    unfold peripheralIntervalProduct
    rw [map_list_prod, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro j hj
    apply hgen
    intro he
    subst j
    rw [List.mem_reverse, List.mem_filter] at hj
    exact (by decide : ¬ ((19 : Fin 20) ≤ r)) (of_decide_eq_true hj.2).2
  have hconj {G : Type} [Group G] (v : Fin 20 → G) :
      poweredSlitConjugator v 0 0 =
        (peripheralIntervalProduct v l r ^ markedRootPlumbingExponent 0)⁻¹ :=
    if_pos hmem
  rw [hconj poweredAppendixClasses, hconj finiteDetectorValue, map_inv, map_pow, hword]

-- The two words in the actual fibre use the same unit change of marking.
set_option maxHeartbeats 400000 in
example :
    let γ := poweredAppendixClasses
    let p := poweredSlitConjugator γ 0 0
    let c : Fibre := 1
    ∃ ρ : Fibre →* Equiv.Perm (Fin 5),
      ρ (γ 0) 1 = 0 ∧
      ρ ((c * p) * γ 0 * (c * p)⁻¹) 1 = 2 ∧
      ρ ((c * p⁻¹) * γ 0 * (c * p⁻¹)⁻¹) 1 = 1 := by
  obtain ⟨ρ, hγ, hp⟩ := label_zero_detector
  dsimp only
  refine ⟨ρ, ?_⟩
  simp only [one_mul, map_mul, map_inv, hγ 0 (by decide), hp]
  decide +kernel

#print axioms label_zero_detector

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianDetector
