module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootLimitProjectorsDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriodsDefs
import HodgeLean.Foundations.Program.G34Native.MarkedRootLimitTransport

import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFlatLimit
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistedEigenSplit
import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryLocalPeriodAndEigenTransport
import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPrincipalLift
import HodgeLean.Foundations.Program.LimitMixedHodgeBor2Polar
import HodgeLean.Foundations.Program.WeilPeriod.WeilChartHermitian
import HodgeLean.Foundations.Program.WeilPeriod.WeilRationalTransport
import Mathlib.Analysis.Complex.MeanValue
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCommutingLogs
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryMarkedEndomorphisms
import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions
import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriods

@[expose] public section

noncomputable section
open Filter Topology Manifold Module HodgeBlocks HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped UpperHalfPlane TensorProduct BigOperators Manifold ComplexConjugate Real

namespace HodgeLean.Foundations.Program.G34Native

local notation "Base" => (Fin 17 → ℂ)
local notation "root" => (hp_embed QuadraticAlgebra.omega)

private lemma embeddingRoot_mul_self (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) :
    ι QuadraticAlgebra.omega * ι QuadraticAlgebra.omega = (-3 : ℂ) := by
  rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp only [map_add, map_mul, map_zero, zero_mul, add_zero, map_neg, map_ofNat]

private lemma markedDiagonal_square
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (x : D.variation.L.cFiber (boundary_cover 17 (fun _ ↦ D.reference))) :
    marked_diagonal_operator D (marked_diagonal_operator D x) = (-3 : ℂ) • x := by
  let b := boundary_cover 17 (fun _ ↦ D.reference)
  let P := markedPrintedGeometricPrymFamily.toPrymFamily.fiber
    (s ⟨_, D.chart_mem b D.reference_pos⟩)
  let e := LinearEquiv.baseChange ℚ ℂ _ _ (D.compare b D.reference_pos)
  have hA (y) : marked_diagonal_operator D y = e.symm (P.W.Jc (e y)) := rfl
  have he (y) : e (marked_diagonal_operator D y) = P.W.Jc (e y) :=
    (congrArg e (hA y)).trans (e.apply_symm_apply _)
  have hJ : P.W.Jc (P.W.Jc (e x)) = (-3 : ℂ) • e x := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, Rat.cast_ofNat]
      using LinearMap.congr_fun P.W.Jc_sq (e x)
  apply e.injective
  exact (he (marked_diagonal_operator D x)).trans <|
    (congrArg (fun y ↦ P.W.Jc y) (he x)).trans <|
      hJ.trans (map_smul e (-3 : ℂ) x).symm

private lemma quadratic_of_square
    {H : Type*} [AddCommGroup H] [Module ℂ H] (A : Module.End ℂ H)
    (hs : ∀ x, A (A x) = (-3 : ℂ) • x) (a : ℂ) (ha : a * a = -3) (x : H) :
    A (A x - (-a) • x) = a • (A x - (-a) • x) := by
  have hleft : A (A x - (-a) • x) = (-3 : ℂ) • x + a • A x := calc
    _ = A (A x) - (-a) • A x := by rw [map_sub, map_smul]
    _ = (-3 : ℂ) • x - (-(a • A x)) :=
      congrArg₂ (fun y z : H ↦ y - z) (hs x) (neg_smul a (A x))
    _ = _ := sub_neg_eq_add _ _
  have hscalar : a * (-a) = -(-3 : ℂ) :=
    (mul_neg a a).trans (congrArg Neg.neg ha)
  have hright : a • (A x - (-a) • x) = a • A x + (-3 : ℂ) • x := calc
    _ = a • A x - a • ((-a) • x) := smul_sub _ _ _
    _ = a • A x - (a * (-a)) • x := congrArg (fun y : H ↦ a • A x - y) (smul_smul a (-a) x)
    _ = a • A x - (-((-3 : ℂ) • x)) :=
      congrArg (fun y : H ↦ a • A x - y)
        ((congrArg (fun c : ℂ ↦ c • x) hscalar).trans (neg_smul (-3 : ℂ) x))
    _ = _ := sub_neg_eq_add _ _
  exact hleft.trans ((add_comm _ _).trans hright.symm)

theorem marked_root_reference_quadratic_aux
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) :
    let A := marked_diagonal_operator D
    let a := ι QuadraticAlgebra.omega
    ∀ x, A (A x - (-a) • x) = a • (A x - (-a) • x) := by
  dsimp only
  exact quadratic_of_square _ (markedDiagonal_square D) _ (embeddingRoot_mul_self ι)

private lemma markedDiagonal_quasiUnipotent
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hunip : ∀ j, IsNilpotent ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1)) :
    ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T (marked_diagonal_variation D) D.reference ^ m - 1) := by
  let V := marked_diagonal_variation D
  let z₀ : Fin 17 → ℍ := fun _ ↦ D.reference
  let T (j : Fin 17) := (boundary_monodromy D.variation z₀ j).toLinearMap
  have hT : IsNilpotent (e1_T V D.reference - 1) := by
    rw [← boundary_diagonal_T D.variation D.weight_one D.effective D.reference]
    apply boundary_unipotent_list_prod (List.ofFn T)
    · intro A hA
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
      exact hunip j
    · intro A hA B hB
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hB
      exact boundary_actual_monodromy_commute D.variation z₀ j k
  exact ⟨1, one_pos, by simpa only [pow_one] using hT⟩

private lemma markedDiagonal_limitFrame
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hunip : ∀ j, IsNilpotent ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1)) :
    e1_SubspaceTendsto (fun z ↦ e1_untwisted (marked_diagonal_variation D) D.reference z 1)
      UpperHalfPlane.atImInfty (e1_limitHodge (marked_diagonal_variation D) D.reference 1) := by
  let V := marked_diagonal_variation D
  have hex := e1bor_limit_exists V D.reference D.weight_one (fun b ↦ D.effective _)
    (fun z ↦ e1_periodMap_vadd V D.reference z 1) (markedDiagonal_quasiUnipotent D hunip) 1
  rw [e1_limitHodge, dite_eq_left hex]
  exact hex.choose_spec

-- An independent basis of the projected limit can be lifted to fixed combinations
-- of the original frame columns. Those same combinations stay independent nearby.
private lemma projectedLimit_finrank_le
    {X H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    {G : X → Submodule ℂ H} {l : Filter X} [l.NeBot] {L : Submodule ℂ H}
    (h : e1_SubspaceTendsto G l L) (P : Module.End ℂ H) (d : ℕ)
    (hd : ∀ᶠ x in l, Module.finrank ℂ ((G x).map P) = d) :
    Module.finrank ℂ (L.map P) ≤ d := by
  classical
  obtain ⟨r, u, u₀, hu₀, hspan, huG, hu⟩ := h
  let B := Module.finBasis ℂ (L.map P)
  have hmap : Submodule.span ℂ (Set.range (P ∘ u₀)) = L.map P := by
    rw [← hspan, Submodule.map_span, Set.range_comp]
  have hpre : ∀ i, ∃ c : Fin r → ℂ, ∑ j, c j • P (u₀ j) = (B i : H) := by
    intro i
    have hi : (B i : H) ∈ Submodule.span ℂ (Set.range (P ∘ u₀)) := by
      rw [hmap]
      exact (B i).property
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hi
  choose c hc using hpre
  let v i x := ∑ j, c i j • P (u j x)
  have hli : LinearIndependent ℂ (fun i ↦ (B i : H)) :=
    B.linearIndependent.map' (L.map P).subtype (Submodule.ker_subtype _)
  let T := (d1_coord H).toLinearMap ∘ₗ P ∘ₗ (d1_coord H).symm.toLinearMap
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have hp j : Tendsto (fun x ↦ d1_coord H (P (u j x))) l (𝓝 (d1_coord H (P (u₀ j)))) := by
    simpa only [T, Function.comp_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using hT.continuousAt.tendsto.comp (hu j)
  have hv i : Tendsto (fun x ↦ d1_coord H (v i x)) l (𝓝 (d1_coord H (B i : H))) := by
    rw [← hc i]
    simp only [v, map_sum, map_smul]
    exact tendsto_finsetSum _ fun j _ ↦ (hp j).const_smul _
  obtain ⟨x, hx, hdx, hix⟩ :=
    (huG.and (hd.and (LimitMixedHodgeTop2.eventually_linearIndependent hli hv))).exists
  have hle : Submodule.span ℂ (Set.range fun i ↦ v i x) ≤ (G x).map P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.mem_map.mpr
      ⟨u j x, hx ▸ Submodule.subset_span (Set.mem_range_self j), rfl⟩)
  simpa only [finrank_span_eq_card hix, Fintype.card_fin, hdx] using Submodule.finrank_mono hle

private lemma mapInfEigenspace
    {H K : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
    (e : H ≃ₗ[ℂ] K) (A : Module.End ℂ H) (B : Module.End ℂ K)
    (he : ∀ x, e (A x) = B (e x)) (F : Submodule ℂ H) (a : ℂ) :
    (F ⊓ Module.End.eigenspace A a).map e.toLinearMap = F.map e.toLinearMap ⊓ Module.End.eigenspace B a := by
  rw [Submodule.map_inf _ e.injective]
  congr 1
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change B (e x) = a • e x
    exact (he x).symm.trans
      ((congrArg e (Module.End.mem_eigenspace_iff.mp hx)).trans (map_smul e a x))
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    refine ⟨x, Module.End.mem_eigenspace_iff.mpr (e.injective ?_), rfl⟩
    rw [he, map_smul]
    exact Module.End.mem_eigenspace_iff.mp hy

private lemma mappedProjector_eq_inf
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A : Module.End ℂ H) (F : Submodule ℂ H) (a : ℂ) (ha : a ≠ -a)
    (hstable : ∀ x ∈ F, A x ∈ F)
    (hquad : ∀ x, A (A x - (-a) • x) = a • (A x - (-a) • x)) :
    F.map ((a - (-a))⁻¹ • (A - (-a) • LinearMap.id)) = F ⊓ Module.End.eigenspace A a := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change (a - (-a))⁻¹ • (A x - (-a) • x) ∈ F ⊓ Module.End.eigenspace A a
    refine ⟨F.smul_mem _ (F.sub_mem (hstable x hx) (F.smul_mem _ hx)), ?_⟩
    apply Module.End.mem_eigenspace_iff.mpr
    rw [map_smul, hquad, smul_comm]
  · intro x hx
    refine ⟨x, hx.1, ?_⟩
    change (a - (-a))⁻¹ • (A x - (-a) • x) = x
    rw [Module.End.mem_eigenspace_iff.mp hx.2, ← sub_smul, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.mpr ha), one_smul]

private def referenceActionEquiv {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A : Module.End ℂ H) (hs : ∀ x, A (A x) = (-3 : ℂ) • x) : H ≃ₗ[ℂ] H :=
  LinearEquiv.ofLinear A ((-3 : ℂ)⁻¹ • A)
    (by ext x; simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hs,
      smul_smul, inv_mul_cancel₀ (by norm_num : (-3 : ℂ) ≠ 0), one_smul, LinearMap.id_apply])
    (by ext x; simp only [LinearMap.comp_apply, LinearMap.smul_apply, hs,
      smul_smul, inv_mul_cancel₀ (by norm_num : (-3 : ℂ) ≠ 0), one_smul, LinearMap.id_apply])

private lemma stableMap_eq
    {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    (A : H ≃ₗ[ℂ] H) (F : Submodule ℂ H) (hF : ∀ x ∈ F, A x ∈ F) :
    F.map A.toLinearMap = F := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x, hx, rfl⟩
    exact hF x hx
  · exact (A.finrank_map_eq F).ge

private lemma projectedLimit_rank
    {X H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    {G : X → Submodule ℂ H} {l : Filter X} [l.NeBot] {L : Submodule ℂ H}
    (h : e1_SubspaceTendsto G l L) (A : H ≃ₗ[ℂ] H) (a : ℂ) (ha : a ≠ -a)
    (hquad : ∀ b ∈ ({a, -a} : Set ℂ), ∀ x, A (A x - (-b) • x) = b • (A x - (-b) • x))
    (hG : ∀ᶠ x in l, (∀ v ∈ G x, A v ∈ G x) ∧
      Module.finrank ℂ ↥(G x ⊓ Module.End.eigenspace A.toLinearMap a) = 4 ∧
      Module.finrank ℂ ↥(G x ⊓ Module.End.eigenspace A.toLinearMap (-a)) = 4) :
    ∀ b ∈ ({a, -a} : Set ℂ),
      let P : Module.End ℂ H := (b - (-b))⁻¹ • (A.toLinearMap - (-b) • LinearMap.id)
      L.map P = L ⊓ Module.End.eigenspace A.toLinearMap b ∧ Module.finrank ℂ (L.map P) = 4 := by
  have hLmap := boundary_limit_flat_invariant h A
    (hG.mono fun x hx ↦ stableMap_eq A (G x) hx.1)
  have hL : ∀ x ∈ L, A x ∈ L := fun x hx ↦
    hLmap ▸ Submodule.mem_map_of_mem hx
  have ha₁ : -a ≠ -(-a) := by simpa only [neg_neg] using ha.symm
  have hira : a ∈ ({a, -a} : Set ℂ) := Set.mem_insert _ _
  have hirb : -a ∈ ({a, -a} : Set ℂ) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hd (F : Submodule ℂ H) (hf : ∀ x ∈ F, A x ∈ F) :
      Module.finrank ℂ F =
        Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace A.toLinearMap a) +
        Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace A.toLinearMap (-a)) := by
    have hs := submodule_eq_sup_inf_eigenspaces_of_quadratic A.toLinearMap a (-a) ha F
      hf (fun x _ ↦ hquad a hira x)
    have hdisj := ((Module.End.eigenspaces_iSupIndep A.toLinearMap).pairwiseDisjoint ha).mono
      (inf_le_right : F ⊓ Module.End.eigenspace A.toLinearMap a ≤ _) (inf_le_right : F ⊓ Module.End.eigenspace A.toLinearMap (-a) ≤ _)
    have hr := Submodule.finrank_sup_add_finrank_inf_eq
      (F ⊓ Module.End.eigenspace A.toLinearMap a) (F ⊓ Module.End.eigenspace A.toLinearMap (-a))
    rw [← hs, hdisj.eq_bot, finrank_bot, add_zero] at hr
    exact hr
  have htotal : Module.finrank ℂ L = 8 :=
    LimitMixedHodgeTop2.finrank_eq_of_subspaceTendsto h (hG.mono fun x hx ↦
      (hd (G x) hx.1).trans (by rw [hx.2.1, hx.2.2]))
  have hl (b : ℂ) (hb : b ∈ ({a, -a} : Set ℂ)) (hbn : b ≠ -b)
      (hr : ∀ᶠ x in l, Module.finrank ℂ ↥(G x ⊓ Module.End.eigenspace A.toLinearMap b) = 4) :
      Module.finrank ℂ ↥(L ⊓ Module.End.eigenspace A.toLinearMap b) ≤ 4 := by
    let P : Module.End ℂ H := (b - (-b))⁻¹ • (A.toLinearMap - (-b) • LinearMap.id)
    have heq := mappedProjector_eq_inf A.toLinearMap L b hbn hL (hquad b hb)
    rw [← heq]
    exact projectedLimit_finrank_le h P 4 ((hG.and hr).mono fun x hx ↦
      (congrArg (fun F : Submodule ℂ H ↦ Module.finrank ℂ F)
        (mappedProjector_eq_inf A.toLinearMap (G x) b hbn hx.1.1 (hquad b hb))).trans hx.2)
  have h₁ := hl a hira ha (hG.mono fun _ hx ↦ hx.2.1)
  have h₂ := hl (-a) hirb ha₁ (hG.mono fun _ hx ↦ hx.2.2)
  have hsum := hd L hL
  have finish (b : ℂ) (hb : b ∈ ({a, -a} : Set ℂ)) (hbn : b ≠ -b)
      (hfb : Module.finrank ℂ ↥(L ⊓ Module.End.eigenspace A.toLinearMap b) = 4) :
      let P : Module.End ℂ H := (b - (-b))⁻¹ • (A.toLinearMap - (-b) • LinearMap.id)
      L.map P = L ⊓ Module.End.eigenspace A.toLinearMap b ∧ Module.finrank ℂ (L.map P) = 4 := by
    intro P
    have heq := mappedProjector_eq_inf A.toLinearMap L b hbn hL (hquad b hb)
    exact ⟨heq, (congrArg (fun F : Submodule ℂ H ↦ Module.finrank ℂ F) heq).trans hfb⟩
  intro b hb
  rcases Set.mem_insert_iff.mp hb with hba | hb
  · rw [hba]
    exact finish a hira ha (by omega)
  · rw [Set.mem_singleton_iff.mp hb]
    exact finish (-a) hirb ha₁ (by omega)

set_option maxHeartbeats 400000 in
private lemma markedSlit_ranks
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    let A := (marked_slit_rational_operator D b hb).baseChange ℂ
    Module.finrank ℂ ↥(D.variation.F 1 b ⊓ Module.End.eigenspace A root) = 4 ∧
      Module.finrank ℂ ↥(D.variation.F 1 b ⊓ Module.End.eigenspace A (-root)) = 4 := by
  let t : marked_smoothing_domain W := ⟨_, D.chart_mem b hb⟩
  let family := markedPrintedGeometricPrymFamily.toPrymFamily
  let P := family.fiber (s t)
  let c := LinearEquiv.baseChange ℚ ℂ _ _ (D.compare b hb)
  let A := (marked_slit_rational_operator D b hb).baseChange ℂ
  have hc (x) : c (A x) = P.W.Jc (c x) := by
    unfold A marked_slit_rational_operator
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
    change c (c.symm (P.W.Jc (c x))) = _
    exact c.apply_symm_apply _
  have hF : (D.variation.F 1 b).map c.toLinearMap = b60c_F P := D.compare_filtration b hb
  have hr (a : ℂ) :
      Module.finrank ℂ ↥(D.variation.F 1 b ⊓ Module.End.eigenspace A a) =
        Module.finrank ℂ ↥(Module.End.eigenspace P.W.Jc a ⊓ b60c_F P) := by
    rw [← c.finrank_map_eq (D.variation.F 1 b ⊓ Module.End.eigenspace A a),
      mapInfEigenspace c A P.W.Jc hc, hF, inf_comm]
  have hroot : root = HodgeBlocks.WeilAction.omegaC 3 := by
    simp [hp_embed, HodgeBlocks.WeilAction.omegaC]
  have hd := weil_member_hodge_dimensions P (g34h_fiber_polarized family (s t))
  exact ⟨(hr root).trans (by rw [hroot]; exact hd.2.1),
    (hr (-root)).trans (by rw [hroot]; exact hd.2.2)⟩

private lemma chosenTransport_intertwines
    {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B) (b₀ : B)
    (A₀ : Module.End ℚ (L.fiber b₀))
    (chosen : ∀ b, Path.Homotopic.Quotient b₀ b)
    (hloop : ∀ (γ : Path.Homotopic.Quotient b₀ b₀) x,
      L.transport γ (A₀ x) = A₀ (L.transport γ x))
    {b d : B} (γ : Path.Homotopic.Quotient b d) (x : L.fiber b) :
    let e := L.transport (chosen b)
    let f := L.transport (chosen d)
    L.transport γ (e (A₀ (e.symm x))) = f (A₀ (f.symm (L.transport γ x))) := by
  intro e f
  apply f.symm.injective
  have h := hloop (((chosen b).trans γ).trans (chosen d).symm) (e.symm x)
  simp only [L.d1per_transport_trans, LimitMixedHodgeTop3.transport_symm] at h
  change f.symm (L.transport γ (e (A₀ (e.symm x)))) =
    A₀ (f.symm (L.transport γ (e (e.symm x)))) at h
  simpa only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using h

private lemma slitOperator_eq_of_transport
    {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B) {b₀ b : B}
    (J : ∀ d, Module.End ℚ (L.fiber d))
    (A₀ : Module.End ℚ (L.fiber b₀)) (A : Module.End ℚ (L.fiber b))
    (hJ : ∀ {c d} (γ : Path.Homotopic.Quotient c d) x,
      L.transport γ (J c x) = J d (L.transport γ x))
    (hJ₀ : J b₀ = A₀) (γ : Path.Homotopic.Quotient b₀ b)
    (hγ : ∀ x, L.transport γ (A₀ x) = A (L.transport γ x)) : J b = A := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (L.transport γ).surjective y
  exact (hJ γ x).symm.trans <|
    (congrArg (L.transport γ) (LinearMap.congr_fun hJ₀ x)).trans (hγ x)

set_option maxHeartbeats 400000 in
private lemma markedUntwisted_slitDimensions
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hunip : ∀ j, IsNilpotent ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1))
    (J : ∀ b, Module.End ℚ (D.variation.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) x,
      D.variation.L.transport γ (J b x) = J d (D.variation.L.transport γ x))
    (hA : (J (boundary_cover 17 (fun _ ↦ D.reference))).baseChange ℂ = marked_diagonal_operator D)
    (z : ℍ) (hz : ∀ j, 0 < ((boundary_cover 17 (fun _ ↦ z)).val j).re)
    (hslit : J (boundary_cover 17 (fun _ ↦ z)) =
      marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ z)) hz) :
    let A := marked_diagonal_operator D
    let G := e1_untwisted (marked_diagonal_variation D) D.reference z 1
    (∀ x ∈ G, A x ∈ G) ∧
      Module.finrank ℂ ↥(G ⊓ Module.End.eigenspace A root) = 4 ∧
      Module.finrank ℂ ↥(G ⊓ Module.End.eigenspace A (-root)) = 4 := by
  dsimp only
  let V := D.variation
  let z₀ : Fin 17 → ℍ := fun _ ↦ D.reference
  let ζ : Fin 17 → ℍ := fun _ ↦ z
  let q := boundary_cover 17
  let b₀ := q z₀
  let b := q ζ
  letI := boundary_simplyConnected_pi (fun _ : Fin 17 ↦ ℍ)
  have hP : boundary_untwisted V z₀ ζ 1 =
      e1_untwisted (marked_diagonal_variation D) D.reference z 1 :=
    boundary_diagonal_untwisted V D.weight_one D.effective D.reference z hunip 1
  rw [← hP, ← hA]
  have hF : ∀ x ∈ V.F 1 b, (J b).baseChange ℂ x ∈ V.F 1 b := by
    rw [hslit]
    exact marked_slit_rational_operator_preserves D b hz
  let e := LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking V.L q z₀ ζ)
  let N := ∑ j, (ζ j : ℂ) •
    (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ
  have hnil : IsNilpotent N := by
    apply Commute.isNilpotent_sum
    · intro j _
      exact ((e1_monodromyLog_isNilpotent (boundary_monodromy V z₀ j).toLinearMap).map
        (Module.End.baseChangeHom ℚ ℂ _)).smul (ζ j : ℂ)
    · intro i j _ _
      have commLog {A B : Module.End ℚ (V.L.fiber b₀)} (h : Commute A B) :
          Commute A (e1_monodromyLog B) := by
        unfold e1_monodromyLog
        split
        · exact (boundary_commute_log_right (h.pow_right _)).smul_right _
        · exact Commute.zero_right _
      have hc := (commLog (commLog (boundary_actual_monodromy_commute V z₀ i j)).symm).symm
      exact ((hc.map (Module.End.baseChangeHom ℚ ℂ _)).smul_left (ζ i : ℂ)).smul_right (ζ j : ℂ)
  have hExp : Function.Injective (e1_expNil N) :=
    ((Module.End.isUnit_iff _).mp (LimitMixedHodgeTop2.expNil_isUnit hnil)).injective
  have transportRank (a : ℂ) :
      Module.finrank ℂ ↥(boundary_untwisted V z₀ ζ 1 ⊓ Module.End.eigenspace ((J b₀).baseChange ℂ) a) =
      Module.finrank ℂ ↥(V.F 1 b ⊓ Module.End.eigenspace ((J b).baseChange ℂ) a) := by
    rw [boundary_untwisted_inf_eigenspace_of_flat V J hJ 1 z₀ ζ a]
    rw [LimitMixedHodgeTop2.finrank_map_of_injective (e1_expNil N) hExp]
    change Module.finrank ℂ ↥((V.F 1 b).map e.toLinearMap ⊓ _) = _
    rw [← mapInfEigenspace e _ _ (boundary_marking_flatEnd_complex V.L q J hJ z₀ ζ),
      e.finrank_map_eq]
  have hw (a : ℂ) :
      Module.finrank ℂ ↥(V.F 1 b ⊓ Module.End.eigenspace ((J b).baseChange ℂ) a) =
      Module.finrank ℂ ↥(V.F 1 b ⊓ Module.End.eigenspace
        ((marked_slit_rational_operator D b hz).baseChange ℂ) a) :=
    congrArg (fun T : Module.End ℚ (V.L.fiber b) ↦
      Module.finrank ℂ ↥(V.F 1 b ⊓ Module.End.eigenspace (T.baseChange ℂ) a)) hslit
  have hr := markedSlit_ranks D b hz
  exact ⟨boundary_untwisted_stable_of_flat V J hJ 1 z₀ ζ hF,
    (transportRank root).trans ((hw root).trans hr.1),
    (transportRank (-root)).trans ((hw (-root)).trans hr.2)⟩

set_option maxHeartbeats 400000 in
theorem marked_root_limit_projected_rank_aux
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hloop : ∀ (γ : Path.Homotopic.Quotient
      (boundary_cover 17 (fun _ ↦ D.reference)) (boundary_cover 17 (fun _ ↦ D.reference))) x,
      D.variation.L.transport γ
          (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos x) =
        marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos
          (D.variation.L.transport γ x))
    (hcompare : ∀ b (hb : ∀ j, 0 < (b.val j).re),
      ∃ γ : Path.Homotopic.Quotient (boundary_cover 17 (fun _ ↦ D.reference)) b,
        ∀ x, D.variation.L.transport γ
          (marked_slit_rational_operator D (boundary_cover 17 (fun _ ↦ D.reference)) D.reference_pos x) =
          marked_slit_rational_operator D b hb (D.variation.L.transport γ x))
    (hunip : ∀ j, IsNilpotent ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1)) :
    let L := e1_limitHodge (marked_diagonal_variation D) D.reference 1
    let A := marked_diagonal_operator D
    ∀ sign : Bool,
      let a := if sign then root else -root
      L.map (marked_root_limit_projector D a) = L ⊓ A.eigenspace a ∧
        Module.finrank ℂ (L.map (marked_root_limit_projector D a)) = 4 := by
  dsimp only
  let V := D.variation
  let z₀ : Fin 17 → ℍ := fun _ ↦ D.reference
  let q := boundary_cover 17
  let b₀ := q z₀
  let A₀ : Module.End ℚ (V.L.fiber b₀) := marked_slit_rational_operator D b₀ D.reference_pos
  let A := marked_diagonal_operator D
  letI := boundary_simplyConnected_pi (fun _ : Fin 17 ↦ ℍ)
  letI : PathConnectedSpace (boundary_punctured 17) :=
    (show Function.Surjective q from
      fun u ↦ ⟨boundary_principalLift u, boundary_cover_principalLift u⟩).pathConnectedSpace
        q.continuous
  classical
  let chosen (b : boundary_punctured 17) : Path.Homotopic.Quotient b₀ b :=
    Path.Homotopic.Quotient.mk
      (if h : b₀ = b then h ▸ Path.refl b₀ else PathConnectedSpace.somePath b₀ b)
  let e (b : boundary_punctured 17) := V.L.transport (chosen b)
  let J (b : boundary_punctured 17) : Module.End ℚ (V.L.fiber b) :=
    (e b).toLinearMap ∘ₗ A₀ ∘ₗ (e b).symm.toLinearMap
  have hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) x,
      V.L.transport γ (J b x) = J d (V.L.transport γ x) := by
    intro b d γ x
    exact chosenTransport_intertwines V.L b₀ A₀ chosen hloop γ x
  have hJ₀ : J b₀ = A₀ := by
    have he (x) : e b₀ x = x := by
      simp only [e, chosen, dite_eq_left rfl]
      exact V.L.d1per_transport_refl b₀ x
    apply LinearMap.ext
    intro x
    change e b₀ (A₀ ((e b₀).symm x)) = A₀ x
    rw [he, show (e b₀).symm x = x from
      (e b₀).injective (((e b₀).apply_symm_apply x).trans (he x).symm)]
  have hA : (J b₀).baseChange ℂ = A := by
    rw [hJ₀]
    exact marked_slit_rational_operator_reference D
  have hslit (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
      J b = marked_slit_rational_operator D b hb := by
    obtain ⟨γ, hγ⟩ := hcompare b hb
    have hγ' : ∀ x : V.L.fiber b₀, V.L.transport γ (A₀ x) =
        marked_slit_rational_operator D b hb (V.L.transport γ x) := by
      dsimp only [V, A₀, b₀, q, z₀]
      exact hγ
    exact slitOperator_eq_of_transport V.L (b₀ := b₀) (b := b) J A₀
      (marked_slit_rational_operator D b hb) hJ hJ₀ γ hγ'
  let ray (x : ℝ) : ℍ := ⟨⟨0, max x 1⟩, zero_lt_one.trans_le (le_max_right x 1)⟩
  let l : Filter ℍ := Filter.map ray atTop
  letI : l.NeBot := inferInstance
  have hl : l ≤ UpperHalfPlane.atImInfty := by
    intro U hU
    obtain ⟨C, hC⟩ := (UpperHalfPlane.atImInfty_mem U).mp hU
    exact eventually_atTop.mpr ⟨C, fun x hx ↦ hC (ray x) (hx.trans (le_max_left x 1))⟩
  have hsl : ∀ᶠ z in l, ∀ j, 0 < ((q (fun _ ↦ z)).val j).re := by
    apply Filter.eventually_map.mpr
    refine Eventually.of_forall fun x j ↦ ?_
    change 0 < (Function.Periodic.qParam 1 (ray x : ℂ)).re
    have hz : (ray x : ℂ) = ((max x 1 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · change 0 = (((max x 1 : ℝ) : ℂ) * Complex.I).re
        simp only [Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero]
      · change max x 1 = (((max x 1 : ℝ) : ℂ) * Complex.I).im
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
          mul_one, zero_mul, add_zero]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (ray x : ℂ) / ((1 : ℝ) : ℂ) =
        ((-2 * Real.pi * max x 1 : ℝ) : ℂ) := by
      rw [hz]
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * (max x 1 : ℝ)) * Complex.I_mul_I
    rw [Function.Periodic.qParam, harg, ← Complex.ofReal_exp, Complex.ofReal_re]
    exact Real.exp_pos _
  let G (z : ℍ) := e1_untwisted (marked_diagonal_variation D) D.reference z 1
  have hlim : e1_SubspaceTendsto G l
      (e1_limitHodge (marked_diagonal_variation D) D.reference 1) := by
    obtain ⟨r, u, u₀, hli, h0, hu, ht⟩ := markedDiagonal_limitFrame D hunip
    exact ⟨r, u, u₀, hli, h0, hu.filter_mono hl, fun i ↦ (ht i).mono_left hl⟩
  let E := referenceActionEquiv A (markedDiagonal_square D)
  have hG : ∀ᶠ z in l, (∀ x ∈ G z, A x ∈ G z) ∧
      Module.finrank ℂ ↥(G z ⊓ Module.End.eigenspace A root) = 4 ∧
      Module.finrank ℂ ↥(G z ⊓ Module.End.eigenspace A (-root)) = 4 := by
    filter_upwards [hsl] with z hz
    exact markedUntwisted_slitDimensions D hunip J hJ hA z hz (hslit _ hz)
  have hsq := embeddingRoot_mul_self hp_embed
  have hne : root ≠ -root := by
    intro h
    rw [CharZero.eq_neg_self_iff.mp h, zero_mul] at hsq
    norm_num at hsq
  have hquad (a : ℂ) (ha : a ∈ ({root, -root} : Set ℂ)) :
      ∀ x, A (A x - (-a) • x) = a • (A x - (-a) • x) := by
    apply quadratic_of_square A (markedDiagonal_square D)
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact hsq
    · rw [Set.mem_singleton_iff.mp ha, neg_mul_neg]
      exact hsq
  have result := projectedLimit_rank hlim E root hne hquad hG
  intro sign
  cases sign
  · exact result (-root) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · exact result root (Set.mem_insert _ _)

-- Removing real translation drift produces a single-valued holomorphic function on
-- the disk. Its imaginary part on the circle at height y is bounded below by -c*y/m.
set_option maxHeartbeats 400000 in
private lemma scalarLimit_im_nonneg {f : ℍ → ℍ} {m c : ℝ}
    (hm : 0 < m) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : ℂ)))
    (hper : ∀ z : ℍ, (f (m +ᵥ z) : ℂ) = f z + c)
    {ℓ : ℂ} (hℓ : Tendsto (fun z : ℍ ↦ (f z : ℂ) - (c / m) * z)
      UpperHalfPlane.atImInfty (𝓝 ℓ)) : 0 ≤ ℓ.im := by
  let g (z : ℍ) : ℂ := (f z : ℂ) - (c / m) * z
  let F := e1bor_ext g
  have hFg : ∀ w : ℂ, ∀ hw : 0 < w.im, F w = g ⟨w, hw⟩ :=
    fun _ hw ↦ e1bor_ext_coe' hw
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g :=
    hf.sub (mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe)
  have hFper : Function.Periodic F m := by
    intro w
    rcases lt_or_ge 0 w.im with hw | hw
    · have hw' : 0 < (w + m).im := by simpa only [Complex.add_im, Complex.ofReal_im, add_zero]
          using hw
      rw [hFg _ hw', hFg _ hw]
      have hv : (⟨w + m, hw'⟩ : ℍ) = m +ᵥ (⟨w, hw⟩ : ℍ) := by
        apply UpperHalfPlane.ext
        change w + (m : ℂ) = (m : ℂ) + w
        exact add_comm _ _
      change (f ⟨w + m, hw'⟩ : ℂ) - (c / m) * (w + m) =
        (f ⟨w, hw⟩ : ℂ) - (c / m) * w
      rw [hv, hper]
      field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne'] <;> ring
    · have hw' : (w + m).im ≤ 0 := by
        simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hw
      exact (e1bor_ext_of_im_nonpos _ hw').trans (e1bor_ext_of_im_nonpos _ hw).symm
  have hhol : ∀ᶠ w in comap Complex.im atTop, DifferentiableAt ℂ F w := by
    filter_upwards [e1bor_eventually_im_ge 1] with w hw
    exact e1bor_ext_differentiableAt hg (zero_lt_one.trans_le hw)
  have hFt : Tendsto F (comap Complex.im atTop) (𝓝 ℓ) := by
    rw [Metric.tendsto_nhds] at hℓ ⊢
    intro ε hε
    obtain ⟨C, hC⟩ := (UpperHalfPlane.atImInfty_mem _).mp (hℓ ε hε)
    filter_upwards [e1bor_eventually_im_ge (max C 1)] with w hw
    have hw' : 0 < w.im := zero_lt_one.trans_le ((le_max_right C 1).trans hw)
    rw [hFg w hw']
    exact hC ⟨w, hw'⟩ ((le_max_left C 1).trans hw)
  have hb := hFt.isBigO_one ℝ
  let G := Function.Periodic.cuspFunction m F
  have h0 : G 0 = ℓ := by
    letI : (comap Complex.im atTop).NeBot :=
      comap_neBot fun t ht ↦ by
        obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
        exact ⟨⟨0, a⟩, ha a le_rfl⟩
    exact tendsto_nhds_unique (Function.Periodic.tendsto_at_I_inf hm hFper hhol hb) hFt
  have hD : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    intro q hq
    by_cases hq0 : q = 0
    · subst q
      exact (Function.Periodic.differentiableAt_cuspFunction_zero hm hFper hhol hb).differentiableWithinAt
    · have hq' : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq
      apply DifferentiableAt.differentiableWithinAt
      rw [← Function.Periodic.qParam_right_inv hm.ne' hq0]
      exact Function.Periodic.differentiableAt_cuspFunction hm.ne' hFper
        (e1bor_ext_differentiableAt hg
          (Function.Periodic.im_invQParam_pos_of_norm_lt_one hm hq' hq0))
  have hbound (y : ℝ) (hy : 0 < y) : -(c / m) * y ≤ ℓ.im := by
    let r := Real.exp (-2 * Real.pi * y / m)
    have hr : 0 < r := Real.exp_pos _
    have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy) hm)
    have hs := Metric.closedBall_subset_ball (x := (0 : ℂ)) hr'
    have hDc : DiffContOnCl ℂ G (Metric.ball 0 |r|) := by
      rw [abs_of_pos hr]
      exact hD.diffContOnCl_ball hs
    have hcont : ContinuousOn G (Metric.sphere 0 r) :=
      hD.continuousOn.mono (Metric.sphere_subset_closedBall.trans hs)
    have hIm : CircleIntegrable (Complex.im ∘ G) 0 r :=
      (Complex.continuous_im.comp_continuousOn hcont).circleIntegrable hr.le
    have havg : Real.circleAverage (Complex.im ∘ G) 0 r = ℓ.im := by
      change Real.circleAverage (Complex.imCLM ∘ G) 0 r = Complex.imCLM ℓ
      rw [Complex.imCLM.circleAverage_comp_comm (hcont.circleIntegrable hr.le),
        hDc.circleAverage, h0]
    rw [← havg, ← Real.circleAverage_const (-(c / m) * y) (0 : ℂ) r]
    apply Real.circleAverage_mono (circleIntegrable_const _ _ _) hIm
    intro q hq
    have hn : ‖q‖ = r := by
      simpa only [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] using hq
    have hq0 : q ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
    let w := Function.Periodic.invQParam m q
    have hw : w.im = y := by
      rw [Function.Periodic.im_invQParam, hn]
      dsimp only [r]
      rw [Real.log_exp]
      field_simp [hm.ne', Real.pi_ne_zero] <;> ring
    have hw' : 0 < w.im := hw.symm ▸ hy
    have hGq : G q = g ⟨w, hw'⟩ :=
      (Function.Periodic.cuspFunction_eq_of_ne_zero m F hq0).trans (hFg w hw')
    change -(c / m) * y ≤ (G q).im
    rw [hGq]
    have hpos : 0 < (f (⟨w, hw'⟩ : ℍ) : ℂ).im := (f (⟨w, hw'⟩ : ℍ)).im_pos
    change -(c / m) * y ≤ ((f (⟨w, hw'⟩ : ℍ) : ℂ) - (c / m) * w).im
    rw [Complex.sub_im, Complex.mul_im, ← Complex.ofReal_div, Complex.ofReal_re,
      Complex.ofReal_im, hw, zero_mul, add_zero]
    calc
      -(c / m) * y = (0 : ℝ) - (c / m) * y := by rw [neg_mul, zero_sub]
      _ ≤ _ := sub_le_sub_right hpos.le _
  have ht : Tendsto (fun y : ℝ ↦ -(c / m) * y) (𝓝[>] 0) (𝓝 (-(c / m) * 0)) :=
    (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
  rw [mul_zero] at ht
  have hnear : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  exact le_of_tendsto ht (hnear.mono fun y hy ↦ hbound y hy)

set_option maxHeartbeats 400000 in
private lemma limitHodge_hq_nonneg
    (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (hqu : ∃ m : ℕ, 0 < m ∧ IsNilpotent (e1_T V z₀ ^ m - 1)) :
    ∀ x ∈ e1_limitHodge V z₀ 1, 0 ≤ e1bor_hq (V.Q (e1_cover z₀)) x := by
  let hvadd := fun z ↦ e1_periodMap_vadd V z₀ z 1
  obtain ⟨m₀, hm₀, hN2, hTm, hskew, hNN⟩ := e1bor_N_spec V z₀ hw h0 hvadd hqu
  have hQ := e1bor_antisymm V hw (e1_cover z₀)
  have hnd := (e1bor_polarized_one V hw (e1_cover z₀)).nondegenerate
  set Qc := (V.Q (e1_cover z₀)).baseChange ℂ
  set N := e1_N V z₀
  set Nc := N.baseChange ℂ
  have hskc := e1bor_skew_baseChange hskew
  have hNNc := e1bor_NN_baseChange hNN
  set Φ : ℍ → Submodule ℂ (V.L.cFiber (e1_cover z₀)) := fun z ↦ e1_periodMap V z₀ z 1
  have hS : ∀ z, e1bor_IsSiegelPoint (V.Q (e1_cover z₀)) (Φ z) :=
    e1bor_siegel_periodMap V z₀ hw h0
  have hdim : finrank ℂ (V.L.cFiber (e1_cover z₀)) ≠ 1 := by
    have h := (hS z₀).two_mul_finrank
    intro h1
    change finrank ℂ (ℂ ⊗[ℚ] V.L.fiber (e1_cover z₀)) = 1 at h1
    omega
  obtain ⟨L, hL, hIL, hLK, _, _, _⟩ := e1bor2_limit_polarized V z₀ hw h0 hvadd hqu
  have hNV : ∀ v, Nc v ∈ L := fun v ↦ hIL ⟨v, rfl⟩
  have hNL : ∀ ℓ ∈ L, Nc ℓ = 0 := fun ℓ hℓ ↦ hLK hℓ
  -- the untwisted map is `(1 + zN) Φ(z)`
  have hΨ : ∀ z : ℍ, e1_untwisted V z₀ z 1 = (Φ z).map (1 + (z : ℂ) • Nc) := by
    intro z
    rw [e1_untwisted, e1bor_twist_eq hN2 hdim]
  have hcΦ : ∀ z, IsCompl (Φ z) L := fun z ↦ (hS z).isCompl_realLagrangian hL
  have hcΨ : ∀ z, IsCompl (e1_untwisted V z₀ z 1) L := fun z ↦ by
    rw [hΨ]; exact e1bor_isCompl_map_twist (hcΦ z) hNV _
  have hisoΨ : ∀ z, ∀ x ∈ e1_untwisted V z₀ z 1, ∀ y ∈ e1_untwisted V z₀ z 1, Qc x y = 0 := by
    intro z
    rw [hΨ]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, map_add,
      map_smul, smul_eq_mul]
    rw [(hS z).isotropic a ha b hb, hNNc a b]
    linear_combination (z : ℂ) * hskc a b
  -- projections onto twisted subspaces
  have hproj : ∀ (F : Submodule ℂ (V.L.cFiber (e1_cover z₀))) (hF : IsCompl F L) (t : ℂ)
      (F' : Submodule ℂ (V.L.cFiber (e1_cover z₀))) (hF' : IsCompl F' L)
      (hFF : F' = F.map (1 + t • Nc)) (v : V.L.cFiber (e1_cover z₀)),
      Qc v (F'.projection L hF' v) = Qc v (F.projection L hF v) + t * Qc v (Nc v) := by
    intro F hF t F' hF' hFF v
    have h1 : F'.projection L hF' v = (1 + t • Nc) (F.projection L hF v) := by
      refine e1bor_projection_eq hF' (hFF ▸ ⟨_, Submodule.projection_apply_mem _ _, rfl⟩)
        (L.sub_mem (e1bor_sub_proj_mem hF v) (L.smul_mem t (hNV (F.projection L hF v)))) ?_
      simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply]
      abel
    have h2 : Nc (F.projection L hF v) = Nc v := by
      have := hNL _ (e1bor_sub_proj_mem hF v)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    rw [h1]
    simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, map_add,
      map_smul, smul_eq_mul, h2]
  -- `Φ(z + m₀) = (1 - m₀ N) Φ(z)`
  have hΦm : ∀ z : ℍ, Φ ((m₀ : ℝ) +ᵥ z) = (Φ z).map (1 + (-(m₀ : ℂ)) • Nc) := by
    intro z
    simp only [Φ]
    rw [e1bor_periodMap_vadd_nat V z₀ hvadd, e1bor_S_pow_eq V z₀ hN2 hTm]
    congr 1
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_one, LinearMap.baseChange_smul,
      neg_smul, ← sub_eq_add_neg]
    congr 1
    simp only [Nat.cast_smul_eq_nsmul, Nc, N]
  have hscalar (v) (hv : sigmaQ _ v = v) (hvL : v ∉ L) :
      ∃ (f : ℍ → ℍ) (c : ℝ),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : ℂ)) ∧
        (∀ z : ℍ, (f ((m₀ : ℝ) +ᵥ z) : ℂ) = f z + c) ∧
        ∀ z : ℍ, (f z : ℂ) - (c : ℂ) / (m₀ : ℝ) * z =
          Qc v ((e1_untwisted V z₀ z 1).projection L (hcΨ z) v) := by
    let f : ℍ → ℍ := fun z ↦ e1bor_siegelFun hQ (hS z) hL hv hvL
    have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : ℂ)) :=
      e1bor_mdifferentiable_projection Φ (e1bor_periodMap_holomorphicFamily V z₀ 1) L hcΦ
        (Qc v) v
    have hreal : (Qc v (Nc v)).im = 0 := by
      have heq : starRingEnd ℂ (Qc v (Nc v)) = Qc v (Nc v) := by
        rw [← e1bor_qc_sigma, hv, ← e1bor_baseChange_sigma, hv]
      exact Complex.conj_eq_iff_im.mp heq
    have hre : ((Qc v (Nc v)).re : ℂ) = Qc v (Nc v) := by
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [Complex.ofReal_im, hreal]
    let c : ℝ := -(m₀ : ℝ) * (Qc v (Nc v)).re
    refine ⟨f, c, hf, ?_, ?_⟩
    · intro z
      change Qc v ((Φ _).projection L _ v) = Qc v ((Φ z).projection L _ v) + _
      rw [hproj _ (hcΦ z) _ _ (hcΦ _) (hΦm z) v]
      simp only [c]
      push_cast
      rw [hre]
    · intro z
      rw [hproj _ (hcΦ z) _ _ (hcΨ z) (hΨ z) v]
      change Qc v _ - _ = _
      simp only [c]
      push_cast
      rw [hre]
      field_simp [show (m₀ : ℂ) ≠ 0 by exact_mod_cast hm₀.ne'] <;> ring
  have hconv : ∀ v, sigmaQ _ v = v → ∃ ℓ, e1bor_ExpConv (m₀ : ℝ)
      (fun z ↦ Qc v ((e1_untwisted V z₀ z 1).projection L (hcΨ z) v)) ℓ := by
    intro v hv
    by_cases hvL : v ∈ L
    · refine ⟨0, 0, 0, fun z _ ↦ ?_⟩
      dsimp only
      rw [Submodule.projection_apply_of_mem_right _ hvL, map_zero, sub_zero, norm_zero, zero_mul]
    · obtain ⟨f, c, hf, hper, hval⟩ := hscalar v hv hvL
      obtain ⟨ℓ, C, R, hb⟩ := e1bor_orbit_scalar hf (m := (m₀ : ℝ)) (by positivity) hper
      refine ⟨ℓ, C, R, fun z hz ↦ ?_⟩
      have hz' := hb z hz
      rw [hval] at hz'
      exact hz'
  obtain ⟨C, G, hGL, hG, hGiso, hlim⟩ := e1bor2_limit_of_conv hQ hnd hL
    (fun z ↦ e1_untwisted V z₀ z 1) hcΨ hisoΨ hconv (by exact_mod_cast hm₀)
  -- `G` is the limit Hodge filtration
  have hT := e1bor_subspaceTendsto_of_approx hG
    (e1bor_tendsto_exp_atImInfty (by exact_mod_cast hm₀ : (0 : ℝ) < m₀) C)
  have hex : ∃ G', e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z 1)
      UpperHalfPlane.atImInfty G' := ⟨G, hT⟩
  have hGlim : e1_limitHodge V z₀ 1 = G := by
    rw [e1_limitHodge, dite_eq_left hex]
    exact e1bor_subspaceTendsto_unique hex.choose_spec hT
  have hposreal (v) (hv : sigmaQ _ v = v) :
      0 ≤ e1bor_hq (V.Q (e1_cover z₀)) (G.projection L hGL v) := by
    by_cases hvL : v ∈ L
    · rw [Submodule.projection_apply_of_mem_right _ hvL]
      simp only [e1bor_hq, map_zero, LinearMap.zero_apply, mul_zero, Complex.zero_re, le_refl]
    · obtain ⟨f, c, hf, hper, hval⟩ := hscalar v hv hvL
      have ht : Tendsto (fun z : ℍ ↦ (f z : ℂ) - (c / (m₀ : ℝ)) * z)
          UpperHalfPlane.atImInfty (𝓝 (Qc v (G.projection L hGL v))) := by
        simp only [hval]
        exact hlim v v
      have hnonneg := scalarLimit_im_nonneg (by positivity : (0 : ℝ) < m₀) hf hper ht
      have him := e1bor_im_siegelFun hQ hL hv (e1bor_sub_proj_mem hGL v)
        (by abel : v = G.projection L hGL v + (v - G.projection L hGL v))
      linarith
  intro x hx
  rw [hGlim] at hx
  let proj := G.projection L hGL
  let a₁ := (1 / 2 : ℂ) • (x + sigmaQ _ x)
  let a₂ := (-Complex.I / 2) • (x - sigmaQ _ x)
  have hσ1 : sigmaQ _ a₁ = a₁ := by
    simp only [a₁, LinearMap.map_smulₛₗ, map_add, sigmaQ_involutive]
    rw [show conj (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat], add_comm]
  have hσ2 : sigmaQ _ a₂ = a₂ := by
    simp only [a₂, LinearMap.map_smulₛₗ, map_sub, sigmaQ_involutive]
    rw [show conj (-Complex.I / 2) = -(-Complex.I / 2) by
      rw [map_div₀, map_neg, Complex.conj_I, map_ofNat]; ring, neg_smul,
      ← smul_neg, neg_sub]
  have hdecomp : x = a₁ + Complex.I • a₂ := by
    simp only [a₁, a₂, smul_smul]
    rw [show Complex.I * (-Complex.I / 2) = 1 / 2 by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]]
    rw [← smul_add]
    rw [show x + sigmaQ _ x + (x - sigmaQ _ x) = (2 : ℂ) • x by rw [two_smul]; abel,
      smul_smul]
    norm_num
  have hprojx : proj x = x := Submodule.projection_apply_of_mem_left _ hx
  have hsplit : e1bor_hq (V.Q (e1_cover z₀)) x =
      e1bor_hq (V.Q (e1_cover z₀)) (proj a₁) + e1bor_hq (V.Q (e1_cover z₀)) (proj a₂) := by
    rw [← e1bor2_hq_proj_add hQ hL hGL hGiso hσ1 hσ2, ← map_smul, ← map_add, ← hdecomp]
    exact congrArg (e1bor_hq (V.Q (e1_cover z₀))) hprojx.symm
  rw [hsplit]
  exact add_nonneg (hposreal a₁ hσ1) (hposreal a₂ hσ2)

namespace MarkedRootLimitProjectorsProofs

/-- Identify the two chosen marked coordinates after complexifying the reference comparison.
Source: `marked_diagonal_reference_eigenmarkings`, the two chosen coefficient equations. -/
theorem referenceCoefficientTransport_aux
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (sign : Bool)
    (u : Fin 4 ⊕ Fin 4 → ℂ) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let v : D.variation.L.cFiber b := if sign then (marked_root_limit_left_mark D u).val
      else (marked_root_limit_right_mark D u).val
    let x := ∑ i, u i • weil_period_eigen (weil_period_normalization 3 1)
      (if sign then -1 else 1) i
    let υ : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let h := marked_slit_common_rational_marking W s υ
    let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
    let c := (D.compare b D.reference_pos).toLinearMap
    let e := (h.choose t).toLinearMap
    let m := weil_period_homologyEquiv 3 1 (by norm_num) υ
    c.baseChange ℂ v = e.baseChange ℂ (m x) := by
  cases sign <;> intro b v x υ h t c e m
  · let marks :=
      marked_diagonal_reference_eigenmarkings W s υ h.choose h.choose_spec.1 h.choose_spec.2 D
    have hv : v = (marks.choose_spec.choose u).val := by
      change (marked_root_limit_right_mark D u).val = (marks.choose_spec.choose u).val
      dsimp only [marked_root_limit_right_mark, marks, h, υ]
    exact (congrArg (c.baseChange ℂ) hv).trans (marks.choose_spec.choose_spec.2 u)
  · let marks :=
      marked_diagonal_reference_eigenmarkings W s υ h.choose h.choose_spec.1 h.choose_spec.2 D
    have hv : v = (marks.choose u).val := by
      change (marked_root_limit_left_mark D u).val = (marks.choose u).val
      dsimp only [marked_root_limit_left_mark, marks, h, υ]
    exact (congrArg (c.baseChange ℂ) hv).trans (marks.choose_spec.choose_spec.1 u)

/-- Use the signed coefficient comparison to transport the Hermitian value.
Source: `MarkedDiagonalIntegralData.compare_polarization`, `weil_complex_polarization_isometry`,
`weil_period_marking_form`, and their conjugation identities. -/
theorem referencePairing_ofCoefficients_aux
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (sign : Bool)
    (u : Fin 4 ⊕ Fin 4 → ℂ)
    (hcoeff :
      let b := boundary_cover 17 (fun _ ↦ D.reference)
      let v : D.variation.L.cFiber b := if sign then (marked_root_limit_left_mark D u).val
        else (marked_root_limit_right_mark D u).val
      let x := ∑ i, u i • weil_period_eigen (weil_period_normalization 3 1)
        (if sign then -1 else 1) i
      let υ : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
      let h := marked_slit_common_rational_marking W s υ
      let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
      let c := (D.compare b D.reference_pos).toLinearMap
      let e := (h.choose t).toLinearMap
      let m := weil_period_homologyEquiv 3 1 (by norm_num) υ
      c.baseChange ℂ v = e.baseChange ℂ (m x)) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let v : D.variation.L.cFiber b := if sign then (marked_root_limit_left_mark D u).val
      else (marked_root_limit_right_mark D u).val
    let x := ∑ i, u i • weil_period_eigen (weil_period_normalization 3 1)
      (if sign then -1 else 1) i
    Complex.I * (D.variation.Q b).baseChange ℂ v (sigmaQ _ v) =
      Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ x (b2_conj _ x) := by
  intro b v x
  have hV := referenceVhsHermitian D v
  have hM := referenceModelHermitian D x
  let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
  let family := markedPrintedGeometricPrymFamily.toPrymFamily
  let P := family.fiber (s t)
  let QP := polarizationForm (torusCohomology_cupProductOf P.X) (family.nondegenerate (s t))
  have hmiddle := congrArg
    (fun y ↦ Complex.I * QP.baseChange ℂ y (sigmaQ _ y)) hcoeff
  exact hV.trans (hmiddle.trans hM)

set_option maxHeartbeats 400000 in
/-- Transport the marked reference Hermitian pairing to the signed normalized lattice.
Source: `marked_diagonal_reference_eigenmarkings`, `MarkedDiagonalIntegralData.compare_polarization`,
and `weil_period_marking_form`. -/
theorem referencePairing
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (sign : Bool)
    (u : Fin 4 ⊕ Fin 4 → ℂ) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let v : D.variation.L.cFiber b := if sign then (marked_root_limit_left_mark D u).val
      else (marked_root_limit_right_mark D u).val
    let x := ∑ i, u i • weil_period_eigen (weil_period_normalization 3 1)
      (if sign then -1 else 1) i
    Complex.I * (D.variation.Q b).baseChange ℂ v (sigmaQ _ v) =
      Complex.I * (weil_period_E (weil_period_diag 3 1)).baseChange ℂ x (b2_conj _ x) :=
  referencePairing_ofCoefficients_aux D sign u (referenceCoefficientTransport_aux D sign u)

end MarkedRootLimitProjectorsProofs

set_option maxHeartbeats 400000 in
private lemma vertical_hq_neg
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) (sign : Bool)
    (v : D.variation.L.cFiber (boundary_cover 17 (fun _ ↦ D.reference)))
    (hv : v ∈ marked_root_limit_vertical D sign) (hv0 : v ≠ 0) :
    e1bor_hq (D.variation.Q (boundary_cover 17 (fun _ ↦ D.reference))) v < 0 := by
  let b := boundary_cover 17 (fun _ ↦ D.reference)
  let mark (u : Fin 4 ⊕ Fin 4 → ℂ) : D.variation.L.cFiber b :=
    if sign then (marked_root_limit_left_mark D u).val else (marked_root_limit_right_mark D u).val
  obtain ⟨w, hw⟩ : ∃ w : Fin 4 → ℂ,
      mark ((marked_root_limit_chart sign).symm (0, w)) = v := by
    cases sign
    · exact hv
    · exact hv
  have hm0 : mark 0 = 0 := by
    cases sign
    · change (marked_root_limit_right_mark D 0).val = 0
      exact congrArg Subtype.val (map_zero (marked_root_limit_right_mark D))
    · change (marked_root_limit_left_mark D 0).val = 0
      exact congrArg Subtype.val (map_zero (marked_root_limit_left_mark D))
  have hw0 : w ≠ 0 := by
    intro h
    have hz : (marked_root_limit_chart sign).symm (0, w) = 0 := by
      rw [h]
      exact map_zero (marked_root_limit_chart sign).symm
    exact hv0 (hw.symm.trans ((congrArg mark hz).trans hm0))
  let u := (marked_root_limit_chart sign).symm (0, w)
  have hl (j : Fin 4) : u (Sum.inl j) = if sign then 0 else w j := by cases sign <;> rfl
  have hr (j : Fin 4) : u (Sum.inr j) = if sign then w j else 0 := by cases sign <;> rfl
  have hs : 0 < ∑ j, Complex.normSq (w j) := by
    apply Finset.sum_pos'
    · exact fun j _ ↦ Complex.normSq_nonneg _
    · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw0 (funext h)
      exact ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hj⟩
  let a : ℂ := if sign then -1 else 1
  have ha : a = 1 ∨ a = -1 := by cases sign <;> simp [a]
  have hPair := MarkedRootLimitProjectorsProofs.referencePairing D sign u
  dsimp only at hPair
  change Complex.I * (D.variation.Q b).baseChange ℂ (mark u) (sigmaQ _ (mark u)) = _ at hPair
  rw [weil_chart_eigen_sum_hermitian (weil_period_diag 3 1) (weil_period_normalization 3 1)
    (weil_period_normalization_sign 3 1 (by norm_num)) a ha u] at hPair
  have hvalue :
      (-a) * (2 / (Real.sqrt 3 : ℂ)) *
          (∑ i, Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ -1) i * (Complex.normSq (u i) : ℂ)) =
        -(2 / (Real.sqrt 3 : ℂ)) * ∑ j, (Complex.normSq (w j) : ℂ) := by
    rw [Fintype.sum_sum_type]
    cases sign <;>
      simp [a, hl, hr, Finset.sum_neg_distrib]
  rw [← hw, e1bor_hq, hPair, hvalue, ← Complex.ofReal_sum, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsqrt : 0 < Real.sqrt 3 := by positivity
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (by norm_num) hsqrt)) hs

theorem marked_root_limit_prescribed_heads_aux
    {W : TopologicalSpace.Opens Base} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hunip : ∀ j, IsNilpotent ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1)) :
    ∀ sign : Bool, Disjoint (e1_limitHodge (marked_diagonal_variation D) D.reference 1)
      (marked_root_limit_vertical D sign) := by
  let V := marked_diagonal_variation D
  have hqu := markedDiagonal_quasiUnipotent D hunip
  have hpos := limitHodge_hq_nonneg V D.reference D.weight_one
    (fun b ↦ D.effective _) hqu
  intro sign
  refine Submodule.disjoint_def.mpr fun v hv hv' ↦ ?_
  by_contra hv0
  exact (not_lt_of_ge (hpos v hv)) (vertical_hq_neg D sign v hv' hv0)

end HodgeLean.Foundations.Program.G34Native
