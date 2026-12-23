module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiNamedDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliersDefs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodRationalMarking

@[expose] public section

noncomputable section
open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily.fiber
local notation "Model" => (weil_period_fibre 3 1 (by norm_num))
local notation "root" => (2 * hp_embed g34b_ω + 1)

set_option maxHeartbeats 400000 in
theorem marked_slit_common_rational_marking_aux
    (W : TopologicalSpace.Opens Base) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4) :
    ∃ e₀ : ∀ t, HQ (Model υ).X 1 ≃ₗ[ℚ] HQ (Prym (s t)).X 1,
      (∀ t x, e₀ t ((Model υ).W.J x) = (Prym (s t)).W.J (e₀ t x)) ∧
      (∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (Model υ).X) (Model υ).pol) =
        polarizationVec (torusCohomology_cupProductOf (Prym (s t)).X) (Prym (s t)).pol) := by
  classical
  let P := markedPrintedGeometricPrymFamily.toPrymFamily
  have supply (t : marked_smoothing_domain W) : ∃ e : HQ (Model υ).X 1 ≃ₗ[ℚ] HQ (Prym (s t)).X 1,
      (∀ x, e ((Model υ).W.J x) = (Prym (s t)).W.J (e x)) ∧
      exteriorPower.map 2 e.toLinearMap
        (polarizationVec (torusCohomology_cupProductOf (Model υ).X) (Model υ).pol) =
        polarizationVec (torusCohomology_cupProductOf (Prym (s t)).X) (Prym (s t)).pol := by
    have hP : wtr_IsMember 4 1 (P.fiber (s t)) :=
      ⟨g34h_fiber_polarized P (s t), g34b_fiber_disc P.fiber (g34h_fiber_polarized P)
        marked_geometric_parabolic_polarization (s t)⟩
    apply weil_period_rational_marking 3 1 (by norm_num) υ (P.fiber (s t))
    have hclass : (-1 : ℚˣ) ^ (3 + 1) * 1 = 1 := by
      apply Units.ext
      norm_num
    rw [hclass]
    exact hP
  choose e₀ hJ hpol using supply
  exact ⟨e₀, hJ, hpol⟩

set_option maxHeartbeats 400000 in
theorem marked_slit_normalized_graph_coordinates_aux
    (W : TopologicalSpace.Opens Base) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (Model υ).X 1 ≃ₗ[ℚ] HQ (Prym (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((Model υ).W.J x) = (Prym (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (Model υ).X) (Model υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (Prym (s t)).X) (Prym (s t)).pol) :
    ∃ mark : ∀ t : marked_smoothing_domain W,
      (Block × Block) ≃ₗ[ℂ] Module.End.eigenspace ((Prym (s t)).W.J.baseChange ℂ) root,
      (∀ t v, (mark t v : ℂ ⊗[ℚ] HQ (Prym (s t)).X 1) =
        ((e₀ t).toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap)
          ((∑ j, v.1 j • weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inl j)) +
            ∑ j, v.2 j • weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inr j))) ∧
      (∀ t, Module.finrank ℂ (marked_smoothing_plane (s t) root (mark t)) = 4) ∧
      (∀ t v, v ∈ marked_smoothing_plane (s t) root (mark t) → v ≠ 0 →
        ∑ j, Complex.normSq (v.2 j) < ∑ j, Complex.normSq (v.1 j)) ∧
      ∀ t : marked_smoothing_domain W, marked_smoothing_plane (s t) root (mark t) =
        (Matrix.toLin' (wtr_toMat 4
          ((marked_normalized_positive_slit_period W s υ e₀ hJ hpol).val t))).graph := by
  classical
  have heigenvalue : root = Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [parabolic_embedding_omega, skelg34_omega]
    ring
  have supply (t : marked_smoothing_domain W) :=
    weil_normalized_eigenspace_graph_marking 3 1 (by norm_num) (Prym (s t))
      υ (e₀ t) (hJ t) (hpol t)
      (g34h_fiber_polarized markedPrintedGeometricPrymFamily.toPrymFamily (s t))
  have chooseMark (t : marked_smoothing_domain W) := supply t
  dsimp only at chooseMark
  rw [← heigenvalue] at chooseMark
  choose mark hmark hdim hpos _hframe using chooseMark
  refine ⟨mark, hmark, hdim, hpos, ?_⟩
  intro t
  let Z := wtr_toMat 4 ((marked_normalized_positive_slit_period W s υ e₀ hJ hpol).val t)
  let r := weil_period_normalization 3 1
  let g := (weil_period_homologyEquiv 3 1 (by norm_num) υ).trans
    (LinearEquiv.baseChange ℚ ℂ _ _ (e₀ t))
  have hframe : (weil_period_F r Z).map g.toLinearMap = b60c_F (Prym (s t)) :=
    (marked_normalized_positive_slit_period W s υ e₀ hJ hpol).property.2 t
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro v hv
    have hv' : v.2 = Z *ᵥ v.1 := (LinearMap.mem_graph_iff (Matrix.toLin' Z) v).mp hv
    have hexpand :
        (∑ i, v.1 i • weil_period_eigen r (-1) (Sum.inl i)) +
          ∑ j, v.2 j • weil_period_eigen r (-1) (Sum.inr j) =
        ∑ i, v.1 i • weil_period_frame r Z (Sum.inl i) := by
      simp only [weil_period_frame, Sum.elim_inl, smul_add, Finset.sum_add_distrib,
        Finset.smul_sum, smul_smul]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_smul, hv']
      congr 1
      simp only [Matrix.mulVec, dotProduct, mul_comm]
    change (mark t v : ℂ ⊗[ℚ] HQ (Prym (s t)).X 1) ∈ b60c_F (Prym (s t))
    rw [hmark t v, hexpand, ← hframe]
    exact Submodule.mem_map_of_mem ((weil_period_F r Z).sum_mem fun i _ =>
      (weil_period_F r Z).smul_mem _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
  · rw [show Module.finrank ℂ (marked_smoothing_plane (s t) root (mark t)) = 4 from hdim t]
    let f := Matrix.toLin' Z
    let graphMap : Block →ₗ[ℂ] Block × Block := LinearMap.id.prod f
    have hrange : f.graph = LinearMap.range graphMap := by
      ext v
      constructor
      · intro hv
        exact ⟨v.1, Prod.ext rfl ((LinearMap.mem_graph_iff f v).mp hv).symm⟩
      · rintro ⟨v, rfl⟩
        exact (LinearMap.mem_graph_iff f _).mpr rfl
    have hinj : Function.Injective graphMap := fun _ _ h => congrArg Prod.fst h
    change 4 ≤ Module.finrank ℂ f.graph
    rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

set_option maxHeartbeats 400000 in
private theorem signed_marking {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V)
    (g : (ℂ ⊗[ℤ] weil_period_Lattice (Fin 4 ⊕ Fin 4)) ≃ₗ[ℂ] V)
    (hg : ∀ x, g (weil_period_omegaC x) = -A (g x)) (k : Fin 2) (a : ℂ)
    (ha : (if k = 0 then (-1 : ℂ) else 1) * Complex.I * (Real.sqrt 3 : ℂ) = -a) :
    ∃ e : Ambient ≃ₗ[ℂ] A.eigenspace a,
      ∀ v, (e v).val = g (∑ j, v j • weil_period_eigen
        (weil_period_normalization 3 1) (if k = 0 then -1 else 1) j) := by
  classical
  let r := weil_period_normalization 3 1
  let hr := weil_period_normalization_ne 3 1 (by norm_num)
  let B := weil_chart_eigenBasis r hr
  let E : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice (Fin 4 ⊕ Fin 4)) :=
    Module.End.eigenspace weil_period_omegaC (-a)
  let f := Fintype.linearCombination ℂ (fun j => B (k, j))
  have hf (v : Ambient) : f v ∈ E := by
    rw [Fintype.linearCombination_apply]
    exact E.sum_mem fun j _ => E.smul_mem _ (Module.End.mem_eigenspace_iff.mpr
      (by rw [← ha]; exact weil_chart_omega_eigenBasis r hr (k, j)))
  have hmap : E.map g.toLinearMap = A.eigenspace a :=
    weil_chart_marking_eigenspaces _ A g hg a
  let F := (g.toLinearMap ∘ₗ f).codRestrict (A.eigenspace a)
    (fun v => hmap ▸ Submodule.mem_map_of_mem (hf v))
  have hF : Function.Bijective F := by
    constructor
    · intro u v huv
      have heq : f u = f v := g.injective (congrArg Subtype.val huv)
      funext j
      have hcoord (w : Ambient) : B.repr (f w) (k, j) = w j := by
        simp only [f, Fintype.linearCombination_apply, map_sum, map_smul, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq,
          true_and, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
      simpa only [hcoord] using congrArg (fun x => B.repr x (k, j)) heq
    · intro y
      have hy : y.val ∈ E.map g.toLinearMap := hmap.symm ▸ y.property
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
      have hrec := weil_chart_eigen_reconstruction r hr k x
        (by rw [ha]; exact Module.End.mem_eigenspace_iff.mp hx)
      refine ⟨fun j => B.repr x (k, j), Subtype.ext ?_⟩
      change g (f _) = y.val
      rw [Fintype.linearCombination_apply, ← hrec]
      exact hxy
  refine ⟨LinearEquiv.ofBijective F hF, fun v => ?_⟩
  change g (f v) = _
  apply congrArg g
  change Fintype.linearCombination ℂ (fun j => B (k, j)) v = _
  rw [Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (v j • ·) (weil_chart_eigenBasis_apply r hr (k, j))

set_option maxHeartbeats 400000 in
theorem marked_diagonal_reference_eigenmarkings_aux
    (W : TopologicalSpace.Opens Base) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (υ : wtr_Domain 4)
    (e₀ : ∀ t, HQ (Model υ).X 1 ≃ₗ[ℚ] HQ (Prym (s t)).X 1)
    (hJ : ∀ t x, e₀ t ((Model υ).W.J x) = (Prym (s t)).W.J (e₀ t x))
    (hpol : ∀ t, exteriorPower.map 2 (e₀ t).toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (Model υ).X) (Model υ).pol) =
      polarizationVec (torusCohomology_cupProductOf (Prym (s t)).X) (Prym (s t)).pol)
    (D : MarkedDiagonalIntegralData W s) :
    let b := boundary_cover 17 (fun _ ↦ D.reference)
    let t : marked_smoothing_domain W := ⟨_, D.chart_mem b D.reference_pos⟩
    let g := ((e₀ t).toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap)
    ∃ (i : Ambient ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace
        (hp_embed QuadraticAlgebra.omega))
      (rightMark : Ambient ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace
        (-hp_embed QuadraticAlgebra.omega)),
      (∀ v, (D.compare b D.reference_pos).toLinearMap.baseChange ℂ (i v).val =
        g (∑ j, v j • weil_period_eigen (weil_period_normalization 3 1) (-1) j)) ∧
      (∀ v, (D.compare b D.reference_pos).toLinearMap.baseChange ℂ (rightMark v).val =
        g (∑ j, v j • weil_period_eigen (weil_period_normalization 3 1) 1 j)) := by
  intro b t g
  let P := Prym (s t)
  let eC := LinearEquiv.baseChange ℚ ℂ _ _ (e₀ t)
  let m := weil_period_homologyEquiv 3 1 (by norm_num) υ
  let c := LinearEquiv.baseChange ℚ ℂ _ _ (D.compare b D.reference_pos)
  let G := (m.trans eC).trans c.symm
  have hcompare (x) : c (G x) = g x := c.apply_symm_apply _
  have haction (x) : G (weil_period_omegaC x) = -(marked_diagonal_operator D) (G x) := by
    change c.symm (eC (m (weil_period_omegaC x))) =
      -(c.symm (P.W.J.baseChange ℂ (c (G x))))
    rw [hcompare, ← map_neg c.symm]
    apply congrArg c.symm
    change eC (m (weil_period_omegaC x)) = -(P.W.J.baseChange ℂ (eC (m x)))
    rw [show m (weil_period_omegaC x) = -((Model υ).W.J.baseChange ℂ) (m x) from
      weil_period_marking_action 3 1 (by norm_num) υ x, map_neg]
    exact congrArg Neg.neg (b60c_complex_action_intertwines (Model υ) P (e₀ t) (hJ t) _)
  have hroot : hp_embed QuadraticAlgebra.omega = Complex.I * (Real.sqrt 3 : ℂ) := by
    simp [hp_embed]
  have left := signed_marking (marked_diagonal_operator D) G haction 0
    (hp_embed QuadraticAlgebra.omega) (by
      rw [if_pos rfl, hroot]
      ring)
  have right := signed_marking (marked_diagonal_operator D) G haction 1
    (-hp_embed QuadraticAlgebra.omega) (by
      rw [if_neg (show (1 : Fin 2) ≠ 0 by decide), one_mul, neg_neg, hroot])
  simp only [if_pos (rfl : (0 : Fin 2) = 0)] at left
  simp only [if_neg (show (1 : Fin 2) ≠ 0 by decide)] at right
  obtain ⟨i, hi⟩ := left
  obtain ⟨rightMark, hright⟩ := right
  refine ⟨i, rightMark, ?_, ?_⟩
  · intro v
    change c (i v).val = _
    exact (congrArg c (hi v)).trans (hcompare _)
  · intro v
    change c (rightMark v).val = _
    exact (congrArg c (hright v)).trans (hcompare _)

end HodgeLean.Foundations.Program.G34Native
