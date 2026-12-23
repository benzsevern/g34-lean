module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportApply
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiPaperScopeDefs

import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistedEigenSplit
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProductCover
import HodgeLean.Foundations.Program.G34Native.BoundaryMonodromyCertificate
import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryRetainedSplitRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators Matrix UpperHalfPlane TensorProduct
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportPaperProofs

open MarkedPrintedUnitSlit (chart select)
open MarkedFullSlitFrame
open MarkedFullSlitMarking

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "root" => (hp_embed QuadraticAlgebra.omega)
local notation "fibreRoot" => (2 * hp_embed g34b_ω + 1)
local notation "chartL" => marked_root_limit_chart true

set_option maxHeartbeats 400000 in
/-- `split_of_common_columns` at a single point of the slit, from its hypotheses at that point.
Source: the proof of `MarkedFullSlitFrame.split_of_common_columns_aux`. -/
theorem split_at
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (hcols : HasColumns D)
    (hscale : ∀ t : marked_smoothing_domain W, pullback D t.val ∈ boundary_punctured 17)
    (hne : hp_embed QuadraticAlgebra.omega ≠ -hp_embed QuadraticAlgebra.omega)
    (hs : ∀ left, Function.Surjective (head (projected D hcols left 0)))
    (t : marked_smoothing_domain W)
    (hstable : ∀ x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t))
    (hrank : ∀ left,
      Module.finrank ℂ (LinearMap.range (projected D hcols left t.val).toLinearMap) ≤ 4)
    (hunit : ∀ left,
      IsUnit (head (boundary_reduceFrameAt 0 (projected D hcols left) (hs left) t.val))) :
    let frame := fun left ↦ boundary_reduceFrameAt 0 (projected D hcols left) (hs left)
    plane D t.val (hscale t) =
      (LinearMap.range (frame true t.val).toLinearMap).map (embed D true) ⊔
      (LinearMap.range (frame false t.val).toLinearMap).map (embed D false) := by
  intro frame
  let P := plane D t.val (hscale t)
  let A : Module.End ℂ (D.variation.L.cFiber (boundary_cover 17 (fun _ ↦ D.reference))) :=
    marked_diagonal_operator D
  let a := hp_embed QuadraticAlgebra.omega
  let S := synthesis D hcols t.val
  let σ := hcols.choose_spec.2.2.choose
  let z := boundary_principalLift ⟨pullback D t.val, hscale t⟩
  have hz : (boundary_cover 17 z).val = pullback D t.val :=
    congrArg Subtype.val (boundary_cover_principalLift ⟨_, hscale t⟩)
  have hspan : Submodule.span ℂ (Set.range fun i ↦ σ i (pullback D t.val)) = P := by
    have hmem : (boundary_cover 17 z).val ∈ hcols.choose := by
      rw [hz]
      exact hcols.choose_spec.2.1 t
    have heq := hcols.choose_spec.2.2.choose_spec.2.2 z hmem
    rw [hz] at heq
    exact heq
  have hS (c : _) : S c = ∑ i, c i • σ i (pullback D t.val) := by
    simp only [S, synthesis, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, σ]
  have hsource : LinearMap.range S = P := by
    rw [← hspan]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      rw [hS]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      classical
      refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
      simp only [hS, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hstableP : ∀ x ∈ P, A x ∈ P := hstable
  have hsplit := submodule_eq_sup_inf_eigenspaces_of_quadratic A a (-a) hne P hstableP
    (fun x _ ↦ marked_root_reference_quadratic D hp_embed x)
  have hsigned (left : Bool) :
      (LinearMap.range (frame left t.val).toLinearMap).map (embed D left) =
        P ⊓ A.eigenspace (if left then a else -a) := by
    let F := projected D hcols left
    let R := frame left t.val
    let b := if left then a else -a
    let Q := marked_root_limit_projector D b
    have hb : b - (-b) ≠ 0 := by
      apply sub_ne_zero.mpr
      cases left
      · simpa only [b, Bool.false_eq_true, ite_false, neg_neg] using Ne.symm hne
      · exact hne
    have hinj : Function.Injective R.toLinearMap := by
      intro x y hxy
      exact (ContinuousLinearMap.isUnit_iff_bijective.mp (hunit left)).1
        (congrArg Prod.fst hxy)
    have hle : LinearMap.range R.toLinearMap ≤ LinearMap.range (F t.val).toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    have hrange : LinearMap.range R.toLinearMap = LinearMap.range (F t.val).toLinearMap := by
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
      simpa only [Module.finrank_self, mul_one, Fintype.card_fin] using hrank left
    change (LinearMap.range R.toLinearMap).map (embed D left) = P ⊓ A.eigenspace b
    rw [hrange]
    have happly (c : _) : embed D left (F t.val c) = Q (S c) := by
      change ((mark D left) ((mark D left).symm ⟨Q (S c), projector_mem D left (S c)⟩)).val =
        Q (S c)
      rw [LinearEquiv.apply_symm_apply]
    apply le_antisymm
    · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      change embed D left (F t.val c) ∈ P ⊓ A.eigenspace b
      rw [happly c]
      have hc : S c ∈ P := by
        rw [← hsource]
        exact LinearMap.mem_range_self S c
      exact ⟨P.smul_mem _ (P.sub_mem (hstableP _ hc) (P.smul_mem _ hc)),
        projector_mem D left (S c)⟩
    · intro x hx
      have hxS : x ∈ LinearMap.range S := by
        rw [hsource]
        exact hx.1
      obtain ⟨c, hc⟩ := hxS
      refine ⟨F t.val c, LinearMap.mem_range_self _ _, ?_⟩
      rw [happly c, hc]
      have heig : A x = b • x := Module.End.mem_eigenspace_iff.mp hx.2
      change (b - (-b))⁻¹ • (A x - (-b) • x) = x
      rw [heig, ← sub_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
  calc
    P = (P ⊓ A.eigenspace a) ⊔ (P ⊓ A.eigenspace (-a)) := hsplit
    _ = _ := congrArg₂ (· ⊔ ·) (hsigned true).symm (hsigned false).symm

/-- The untwist is surjective.
Source: the proof of `MarkedFullSlitMarking.full_slit_marking_of_square_aux`. -/
theorem printedUntwist_surjective (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) :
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

/-- Transport of the lifted filtration along the principal lift.
Source: the proof of `MarkedFullSlitMarking.full_slit_marking_of_square_aux`. -/
theorem lifted_map_forward (V : d1_PolarizedVHS Base (boundary_punctured 17))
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
/-- `full_slit_marking_of_square` at a single point of the slit, from the square at the
rescaled base point.
Source: the proof of `MarkedFullSlitMarking.full_slit_marking_of_square_aux`. -/
theorem marking_at
    {W : TopologicalSpace.Opens Base}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hscale : ∀ t : marked_smoothing_domain W, pullback D t.val ∈ boundary_punctured 17)
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1))
    (ε : ℤ) (c : Fin 17 → ℕ) (t : marked_smoothing_domain W)
    (marking : ∀ t : marked_smoothing_domain W, (Block × Block) ≃ₗ[ℂ]
      Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) fibreRoot)
    (hSquare : ∀ hb : ∀ j, 0 < (((⟨pullback D t.val, hscale t⟩ : boundary_punctured 17)).val j).re,
      referenceComparison D ⟨pullback D t.val, hscale t⟩ hb ∘ₗ embed D true ∘ₗ
        printedUntwist ε c (chartPoint D ⟨pullback D t.val, hscale t⟩ hb).val =
          (Module.End.eigenspace ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber
            (s (chartPoint D ⟨pullback D t.val, hscale t⟩ hb))).W.J.baseChange ℂ) fibreRoot).subtype ∘ₗ
            (marking (chartPoint D ⟨pullback D t.val, hscale t⟩ hb)).toLinearMap) :
    ((marked_smoothing_plane (s t) fibreRoot (marking t)).map (printedUntwist ε c t.val)).map
        (embed D true) =
      plane D t.val (hscale t) ⊓ (marked_diagonal_operator D).eigenspace root := by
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
  let I := (Module.End.eigenspace
    ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s τ)).W.J.baseChange ℂ)
    fibreRoot).subtype ∘ₗ (marking τ).toLinearMap
  let U := printedUntwist ε c τ.val
  have hB : LinearMap.range B = E := by
    change LinearMap.range (E.subtype ∘ₗ (MarkedFullSlitFrame.mark D true).toLinearMap) = E
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]
  have hsq : F ∘ₗ B ∘ₗ U = I := hSquare hb
  have hE : E.map F = LinearMap.range I := by
    rw [← hsq, LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
        (printedUntwist_surjective ε c τ.val)), hB]
  apply Submodule.map_injective_of_injective hFi
  let Q := fun t' : marked_smoothing_domain W ↦
    (marked_smoothing_plane (s t') fibreRoot (marking t')).map (printedUntwist ε c t'.val)
  change ((Q t).map B).map F = (plane D t.val (hscale t) ⊓ E).map F
  erw [Submodule.map_inf _ hFi, hplane, hE, ← show Q τ = Q t from congrArg Q ht]
  change (((P.comap I).map U).map B).map F = _
  erw [← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_assoc, hsq,
    Submodule.map_comap_eq, inf_comm]

/-- `marked_smoothing_forward_of_inverse_range` at a single point of the slit.
Source: the proof of `marked_smoothing_forward_of_inverse_range_aux`. -/
theorem forward_at
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (eigenvalue : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) eigenvalue))
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (head tail : (Fin 17 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (t : marked_smoothing_domain W)
    (hback : (marked_smoothing_plane (s t) eigenvalue (mark t)).map
        (chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap) =
        LinearMap.range ((Matrix.toLin' (head t)).prod (Matrix.toLin' (tail t)))) :
    (LinearMap.range ((Matrix.toLin' (head t)).prod (Matrix.toLin' (tail t)))).map
        ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ
          (LinearMap.id + Matrix.toLin'
            (∑ j, (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog ι ε c j)) ∘ₗ
          chartCoords.symm.toLinearMap) =
        marked_smoothing_plane (s t) eigenvalue (mark t) := by
  let printed := LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ
  let A : Fin 17 → Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := fun j ↦
    (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog ι ε c j
  let L := Matrix.toLin' (∑ j, A j)
  have hpair (i j : Fin 17) : A i * A j = 0 := by
    have hN : (g34b_N i).map ι * (g34b_N j).map ι = 0 := by
      change ι.mapMatrix (g34b_N i) * ι.mapMatrix (g34b_N j) = 0
      rw [← map_mul, g34b_h1 i j, map_zero]
    simp only [A, g34b_Mlog, smul_mul_assoc, mul_smul_comm, hN, smul_zero]
  have hsq : L.comp L = 0 := by
    dsimp only [L]
    rw [← Matrix.toLin'_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, hpair, Finset.sum_const_zero, map_zero]
  let inverse := chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
    printed.symm.toLinearMap
  let forward := printed.toLinearMap ∘ₗ (LinearMap.id + L) ∘ₗ chartCoords.symm.toLinearMap
  have hcancel : forward.comp inverse = LinearMap.id := by
    apply LinearMap.ext
    intro x
    let plus : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ) := LinearMap.id + L
    let minus : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ) := LinearMap.id - L
    change printed (plus (chartCoords.symm (chartCoords (minus (printed.symm x))))) = x
    rw [chartCoords.symm_apply_apply]
    let y := printed.symm x
    have hzero : L (L y) = 0 :=
      congrArg (fun f : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ) ↦ f y) hsq
    have hy : plus (minus y) = y := by
      change (y - L y) + L (y - L y) = y
      rw [map_sub, hzero, sub_zero, sub_add_cancel]
    change printed (plus (minus y)) = x
    exact (congrArg printed hy).trans (printed.apply_symm_apply x)
  change (LinearMap.range ((Matrix.toLin' (head t)).prod (Matrix.toLin' (tail t)))).map
    forward = marked_smoothing_plane (s t) eigenvalue (mark t)
  rw [← hback]
  change ((marked_smoothing_plane (s t) eigenvalue (mark t)).map inverse).map forward = _
  rw [← Submodule.map_comp, hcancel, Submodule.map_id]

set_option maxHeartbeats 400000 in
/-- The consumer's printed forward comparison at a single point of the slit, from its
hypotheses at that point.
Source: the proof of `MarkedFullBasePrymTransportApply.full_base_printed_forward_of_columns_aux`. -/
theorem printedForward_at
    (D : MarkedDiagonalIntegralData chart select)
    (hscale : ∀ t : marked_smoothing_domain chart, pullback D t.val ∈ boundary_punctured 17)
    (hcols : HasColumns D)
    (hs : ∀ left, Function.Surjective (head (projected D hcols left 0)))
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap - 1))
    (ε : ℤ) (c : Fin 17 → ℕ) (t : marked_smoothing_domain chart)
    (hstable : ∀ x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t))
    (hrank : ∀ left,
      Module.finrank ℂ (LinearMap.range (projected D hcols left t.val).toLinearMap) ≤ 4)
    (hunit : ∀ left,
      IsUnit (head (boundary_reduceFrameAt 0 (projected D hcols left) (hs left) t.val)))
    (marking : ∀ t : marked_smoothing_domain chart, (Block × Block) ≃ₗ[ℂ]
      Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (select t)).W.J.baseChange ℂ) fibreRoot)
    (hSquare : ∀ hb : ∀ j, 0 < (((⟨pullback D t.val, hscale t⟩ : boundary_punctured 17)).val j).re,
      referenceComparison D ⟨pullback D t.val, hscale t⟩ hb ∘ₗ embed D true ∘ₗ
        printedUntwist ε c (chartPoint D ⟨pullback D t.val, hscale t⟩ hb).val =
          (Module.End.eigenspace ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber
            (select (chartPoint D ⟨pullback D t.val, hscale t⟩ hb))).W.J.baseChange ℂ) fibreRoot).subtype ∘ₗ
            (marking (chartPoint D ⟨pullback D t.val, hscale t⟩ hb)).toLinearMap) :
    let frame := boundary_reduceFrameAt 0 (projected D hcols true) (hs true)
    let headMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.fst ℂ Block Block).comp (frame t)).toLinearMap)
    let tailMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.snd ℂ Block Block).comp (frame t)).toLinearMap)
    (LinearMap.range ((Matrix.toLin' (headMatrix t)).prod (Matrix.toLin' (tailMatrix t)))).map
        ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ
          (LinearMap.id + Matrix.toLin'
            (∑ j, (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε c j)) ∘ₗ
          (chartL).symm.toLinearMap) =
        marked_smoothing_plane (select t) fibreRoot (marking t) := by
  intro frame headMatrix tailMatrix
  have hroot : root = Complex.I * (Real.sqrt 3 : ℂ) := by
    simp [hp_embed]
  have hne : root ≠ -root := by
    intro he
    have him := congrArg Complex.im he
    rw [hroot, Complex.neg_im] at him
    have hp : 0 < (Complex.I * (Real.sqrt 3 : ℂ)).im := by
      simpa only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        zero_mul, one_mul, zero_add] using Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)
    linarith
  have hSplit := split_at D hcols hscale hne hs t hstable hrank hunit
  have hMark := marking_at D hscale hu ε c t marking hSquare
  refine forward_at chart select fibreRoot
    marking hp_embed ε c chartL headMatrix tailMatrix t ?_
  dsimp only [headMatrix, tailMatrix]
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  have hframe :
      (((ContinuousLinearMap.fst ℂ Block Block).comp (frame t)).toLinearMap).prod
        (((ContinuousLinearMap.snd ℂ Block Block).comp (frame t)).toLinearMap) =
      (frame t).toLinearMap := by
    ext x <;> rfl
  rw [hframe]
  let rightFrame := boundary_reduceFrameAt 0 (projected D hcols false) (hs false)
  let R := (LinearMap.range (rightFrame t).toLinearMap).map
    (embed D false)
  have hR : R ≤ (Module.End.eigenspace (marked_diagonal_operator D) (-root)) := by
    rintro _ ⟨v, _, rfl⟩
    exact ((mark D false) v).property
  exact boundary_retained_range_of_split
    ((Module.End.eigenspace (marked_diagonal_operator D) root)) ((Module.End.eigenspace (marked_diagonal_operator D) (-root)))
    (mark D true) (plane D t.val (hscale t))
    R ((marked_smoothing_plane (select t) fibreRoot (marking t)).map (printedUntwist ε c t.val))
    (LinearMap.range (frame t).toLinearMap)
    ((Module.End.eigenspaces_iSupIndep (marked_diagonal_operator D)).pairwiseDisjoint hne)
    hR hSplit hMark

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportPaperProofs

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportPaper

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedUnitSlit (chart select point pullback_mem)
open MarkedFullBasePrymTransport (periods filtration form integralAssembly integralData)
open MarkedFullSlitFrame (HasColumns pullback plane head projected embed mark)
open MarkedFullSlitMarking (chartPoint referenceComparison printedUntwist)
open MarkedPaperBase (rootPolydisc)
open MarkedPhiPaperScope (rootInclusion)

local notation "Block" => (Fin 4 → ℂ)
local notation "fibreRoot" => (2 * hp_embed g34b_ω + 1)
local notation "chartL" => marked_root_limit_chart true

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily

variable
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks))
    (hF : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      ((b2b_vhs (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks) h).F 1 b).map
        (((integralAssembly hcover hmono walks h).choose b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((PrintedPrym).fiber (select (point b hb))))
    (hQ : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks h).choose b hb
      (b2b_vhs (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks) h).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((PrintedPrym).fiber k).X) ((PrintedPrym).nondegenerate k)
          (compare x) (compare y))

local notation "data" => integralData hcover hmono walks h hF hQ
local notation "D" => Subtype.val (data)
local notation "hscale" => pullback_mem (W := chart) (s := select) D
  (Subtype.property (data)) (inf_le_right : chart ≤ boundary_punctured 17)

set_option maxHeartbeats 400000 in
theorem paper_root_printed_forward_of_columns_aux
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcols : HasColumns D)
    (hstable : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re) x,
      x ∈ plane D (point (rootInclusion hr1 w) hw).val (hscale (point (rootInclusion hr1 w) hw)) →
        marked_diagonal_operator D x ∈
          plane D (point (rootInclusion hr1 w) hw).val (hscale (point (rootInclusion hr1 w) hw)))
    (hs : ∀ left, Function.Surjective (head (projected D hcols left 0)))
    (hrank : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re) left,
      Module.finrank ℂ
        (LinearMap.range (projected D hcols left (point (rootInclusion hr1 w) hw).val).toLinearMap) ≤ 4)
    (hunit : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re) left,
      IsUnit (head (boundary_reduceFrameAt 0 (projected D hcols left) (hs left)
        (point (rootInclusion hr1 w) hw).val)))
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap - 1))
    (ε : ℤ) (c : Fin 17 → ℕ)
    (marking : ∀ t : marked_smoothing_domain chart, (Block × Block) ≃ₗ[ℂ]
      Module.End.eigenspace (((PrintedPrym).fiber (select t)).W.J.baseChange ℂ) fibreRoot)
    (hSquare : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re),
      referenceComparison D (rootInclusion hr1 w) hw ∘ₗ embed D true ∘ₗ
        printedUntwist ε c (chartPoint D (rootInclusion hr1 w) hw).val =
          (Module.End.eigenspace (((PrintedPrym).fiber
            (select (chartPoint D (rootInclusion hr1 w) hw))).W.J.baseChange ℂ) fibreRoot).subtype ∘ₗ
            (marking (chartPoint D (rootInclusion hr1 w) hw)).toLinearMap) :
    let frame := boundary_reduceFrameAt 0 (projected D hcols true) (hs true)
    let headMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.fst ℂ Block Block).comp (frame t)).toLinearMap)
    let tailMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.snd ℂ Block Block).comp (frame t)).toLinearMap)
    ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re),
      let t := point (rootInclusion hr1 w) hw
      (LinearMap.range ((Matrix.toLin' (headMatrix t)).prod (Matrix.toLin' (tailMatrix t)))).map
        ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ
          (LinearMap.id + Matrix.toLin'
            (∑ j, (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε c j)) ∘ₗ
          (chartL).symm.toLinearMap) =
        marked_smoothing_plane (select t) fibreRoot (marking t) := by
  intro frame headMatrix tailMatrix w hw
  let t := point (rootInclusion hr1 w) hw
  have hrad : (D).radius = markedRootPlumbingRadius := Subtype.property (data)
  have hbase : (⟨pullback D t.val, hscale t⟩ : boundary_punctured 17) = rootInclusion hr1 w := by
    apply Subtype.ext
    funext j
    change (markedRootPlumbingRadius : ℂ) * w.val j / (((D).radius : ℝ) : ℂ) = w.val j
    rw [hrad]
    simp only [markedRootPlumbingRadius, Complex.ofReal_one, one_mul, div_one]
  have hkey : ∀ b : boundary_punctured 17, b = rootInclusion hr1 w →
      ∀ hb : ∀ j, 0 < (b.val j).re,
        referenceComparison D b hb ∘ₗ embed D true ∘ₗ
          printedUntwist ε c (chartPoint D b hb).val =
            (Module.End.eigenspace (((PrintedPrym).fiber
              (select (chartPoint D b hb))).W.J.baseChange ℂ) fibreRoot).subtype ∘ₗ
              (marking (chartPoint D b hb)).toLinearMap := by
    rintro b rfl hb
    exact hSquare w hb
  exact MarkedFullBasePrymTransportPaperProofs.printedForward_at D hscale hcols hs hu ε c t
    (hstable w hw) (hrank w hw) (hunit w hw) marking (hkey _ hbase)

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportPaper
