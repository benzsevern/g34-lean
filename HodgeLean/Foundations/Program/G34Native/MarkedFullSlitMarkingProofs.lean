module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitMarkingDefs

import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProductCover
import HodgeLean.Foundations.Program.G34Native.BoundaryMonodromyCertificate

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs
open scoped BigOperators Matrix UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullSlitMarking

open MarkedFullSlitFrame (embed plane pullback)

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "root" => (hp_embed QuadraticAlgebra.omega)
local notation "fibreRoot" => (2 * hp_embed g34b_ω + 1)
local notation "chartL" => marked_root_limit_chart true

private theorem printedUntwist_surjective (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) :
    Function.Surjective (printedUntwist ε c t) := by
  let A : Fin 17 → Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := fun j ↦
    (Complex.log (t j) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε c j
  let L := Matrix.toLin' (∑ j, A j)
  have hpair (i j : Fin 17) : A i * A j = 0 := by
    have hN : (g34b_N i).map hp_embed * (g34b_N j).map hp_embed = 0 := by
      change hp_embed.mapMatrix (g34b_N i) * hp_embed.mapMatrix (g34b_N j) = 0
      rw [← map_mul, g34b_h1 i j, map_zero]
    simp only [A, g34b_Mlog, smul_mul_assoc, mul_smul_comm, hN, smul_zero]
  have hsq : L.comp L = 0 := by
    dsimp only [L]
    rw [← Matrix.toLin'_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, hpair, Finset.sum_const_zero, map_zero]
  let coords := LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ
  intro x
  let y := (chartL).symm x
  refine ⟨coords (y + L y), ?_⟩
  change chartL (coords.symm (coords (y + L y)) - L (coords.symm (coords (y + L y)))) = x
  have hzero : L (L y) = 0 :=
    congrArg (fun f : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ) ↦ f y) hsq
  rw [coords.symm_apply_apply, map_add, hzero, add_zero, add_sub_cancel_right]
  exact (chartL).apply_symm_apply x

private theorem lifted_map_forward (V : d1_PolarizedVHS Base (boundary_punctured 17))
    (z₀ z : Fin 17 → ℍ) (b : boundary_punctured 17) (h : boundary_cover 17 z = b) :
    (boundary_lifted V z₀ z 1).map
      ((V.L.transport (Path.Homotopic.Quotient.mk
        (((PathConnectedSpace.somePath z₀ z).map (boundary_cover 17).continuous).cast
          rfl h.symm))).toLinearMap.baseChange ℂ) = V.F 1 b := by
  subst b
  let := boundary_productCover_simplyConnected (Fin 17)
  let γ := (PathConnectedSpace.somePath z₀ z).map (boundary_cover 17).continuous
  let g := Path.Homotopic.Quotient.mk γ
  have hg : Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath z z₀).map (boundary_cover 17).continuous) = g.symm := by
    change _ = Path.Homotopic.Quotient.mk γ.symm
    dsimp only [γ]
    exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic
      (PathConnectedSpace.somePath z z₀) (PathConnectedSpace.somePath z₀ z).symm).map
        (boundary_cover 17))
  change ((V.F 1 (boundary_cover 17 z)).map
    ((V.L.transport (Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath z z₀).map (boundary_cover 17).continuous))).toLinearMap.baseChange ℂ)).map
      ((V.L.transport g).toLinearMap.baseChange ℂ) = _
  rw [hg, LimitMixedHodgeTop3.transport_symm]
  let e := LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport g)
  change ((V.F 1 (boundary_cover 17 z)).map
    (LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport g).symm).toLinearMap).map e.toLinearMap = _
  rw [LinearEquiv.baseChange_symm]
  change ((V.F 1 (boundary_cover 17 z)).map e.symm.toLinearMap).map e.toLinearMap = _
  rw [← Submodule.map_comp, e.comp_symm, Submodule.map_id]

set_option maxHeartbeats 400000 in
theorem full_slit_marking_of_square_aux
    {W : TopologicalSpace.Opens Base}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hscale : ∀ t : marked_smoothing_domain W, pullback D t.val ∈ boundary_punctured 17)
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1))
    (ε : ℤ) (c : Fin 17 → ℕ)
    (hSquare : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      referenceComparison D b hb ∘ₗ embed D true ∘ₗ
        printedUntwist ε c (chartPoint D b hb).val =
          printedInclusion (s := s) (chartPoint D b hb)) :
    ∀ t : marked_smoothing_domain W,
      (printedPlane (s := s) ε c t).map (embed D true) =
        plane D t.val (hscale t) ⊓ (marked_diagonal_operator D).eigenspace root := by
  intro t
  let b : boundary_punctured 17 := ⟨pullback D t.val, hscale t⟩
  have hb (j : Fin 17) : 0 < (b.val j).re := by
    have ht : ∀ j, 0 < (t.val j).re := t.property.2
    change 0 < (t.val j / (D.radius : ℂ)).re
    rw [Complex.div_ofReal_re]
    exact div_pos (ht j) D.radius_pos
  let τ := chartPoint D b hb
  have ht : τ = t := by
    apply Subtype.ext
    funext j
    change (D.radius : ℂ) * (t.val j / (D.radius : ℂ)) = t.val j
    have hr : (D.radius : ℂ) ≠ 0 := by exact_mod_cast D.radius_pos.ne'
    rw [mul_comm, div_mul_cancel₀ _ hr]
  let z₀ : Fin 17 → ℍ := fun _ ↦ D.reference
  let z := boundary_principalLift b
  let γ := (((PathConnectedSpace.somePath z₀ z).map (boundary_cover 17).continuous).cast
    rfl (boundary_cover_principalLift b).symm)
  let G := LinearEquiv.baseChange ℚ ℂ _ _ (D.variation.L.transport (Path.Homotopic.Quotient.mk γ))
  let C := LinearEquiv.baseChange ℚ ℂ _ _ (D.compare b hb)
  let N := ∑ j, (z j : ℂ) •
    (e1_monodromyLog (boundary_monodromy D.variation z₀ j).toLinearMap).baseChange ℂ
  have hN : IsNilpotent N := boundary_simultaneous_log_nilpotent D.variation z₀ hu _
  have hcancel : e1_expNil (-N) ∘ₗ e1_expNil N = LinearMap.id :=
    PeriodDomainGeometryGeo_expNil_neg_mul hN
  let F := referenceComparison D b hb
  have hinv : Function.LeftInverse (e1_expNil N) (e1_expNil (-N)) := by
    intro x
    exact congrArg (fun f : Module.End ℂ _ ↦ f x)
      (PeriodDomainGeometryGeo_expNil_mul_neg hN)
  have hFi : Function.Injective F := C.injective.comp (G.injective.comp hinv.injective)
  have hF : F = C.toLinearMap ∘ₗ G.toLinearMap ∘ₗ e1_expNil (-N) := rfl
  let P := b60c_F (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s τ))
  have hplane : (plane D t.val (hscale t)).map F = P := by
    change ((boundary_lifted D.variation z₀ z 1).map (e1_expNil N)).map F = P
    erw [hF, Submodule.map_comp, Submodule.map_comp,
      ← Submodule.map_comp (e1_expNil N) (e1_expNil (-N)), hcancel, Submodule.map_id]
    erw [show (boundary_lifted D.variation z₀ z 1).map G.toLinearMap = D.variation.F 1 b
      from lifted_map_forward D.variation z₀ z b (boundary_cover_principalLift b)]
    exact D.compare_filtration b hb
  let E := (marked_diagonal_operator D).eigenspace root
  let B := embed D true
  let I := printedInclusion (s := s) τ
  let U := printedUntwist ε c τ.val
  have hB : LinearMap.range B = E := by
    change LinearMap.range (E.subtype ∘ₗ (MarkedFullSlitFrame.mark D true).toLinearMap) = E
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]
  have hsq : F ∘ₗ B ∘ₗ U = I := hSquare b hb
  have hE : E.map F = LinearMap.range I := by
    rw [← hsq, LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
        (printedUntwist_surjective ε c τ.val)), hB]
  apply Submodule.map_injective_of_injective hFi
  change ((printedPlane (s := s) ε c t).map B).map F =
    (plane D t.val (hscale t) ⊓ E).map F
  erw [Submodule.map_inf _ hFi, hplane, hE, ← show printedPlane (s := s) ε c τ =
      printedPlane (s := s) ε c t from congrArg (printedPlane (s := s) ε c) ht]
  change (((P.comap I).map U).map B).map F = _
  erw [← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_assoc, hsq,
    Submodule.map_comap_eq, inf_comm]

#print axioms full_slit_marking_of_square_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullSlitMarking
