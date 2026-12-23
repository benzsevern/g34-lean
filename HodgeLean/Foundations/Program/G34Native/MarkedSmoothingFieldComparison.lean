module

public import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingFieldComparisonProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedInteriorSmoothing

/-! Implications from a rational marking and a comparison to the retained frame at a specified
period, and from a square-zero increment and a uniform loop convention. The isogeny and embedding
comparisons use the same rational marking. The geometric comparison of the moving frame and the
comparison from actual smoothing loops are not proved in this file. -/

@[expose] public section

noncomputable section
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

/-- Transport the rational marking to the specified coordinate and realize it by an isogeny.
Source: van Geemen, LNM 1594, §§5.7–5.11; `weil_period_fibreMarking_comparison`;
`weil_period_marking_F`; `boundary_isogeny_at_marked_period`. -/
theorem weil_isogeny_at_marked_period
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Variety (m + 1))
    (υ τ : wtr_Domain (m + 1))
    (e₀ : HQ (weil_period_fibre m q hq υ).X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e₀ ((weil_period_fibre m q hq υ).W.J x) = P.W.J (e₀ x))
    (hpol : exteriorPower.map 2 e₀.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre m q hq υ).X)
        (weil_period_fibre m q hq υ).pol) =
      polarizationVec (torusCohomology_cupProductOf P.X) P.pol)
    (hframe : (weil_period_F (weil_period_normalization m q) (wtr_toMat (m + 1) τ)).map
      ((e₀.toLinearMap.baseChange ℂ) ∘ₗ (weil_period_homologyEquiv m q hq υ).toLinearMap) =
        b60c_F P) :
    wtr_KIsog P (weil_period_fibre m q hq τ) :=
  weil_isogeny_at_marked_period_aux m q hq P υ τ e₀ hJ hpol hframe

/-- At the reference fibre itself the full frame comparison is the marking theorem. -/
example (υ : wtr_Domain 4) :
    wtr_KIsog (weil_period_fibre 3 1 (by norm_num) υ)
      (weil_period_fibre 3 1 (by norm_num) υ) := by
  apply weil_isogeny_at_marked_period 3 1 (by norm_num) _ υ υ (LinearEquiv.refl ℚ _)
  · intro x
    rfl
  · simp
  · simpa using weil_period_marking_F 3 1 (by norm_num) υ

/-- The graph supplied by the chart has the pointwise isogeny type of the boundary record
when the full frame comparison is given for that graph. -/
example
    (W : TopologicalSpace.Opens (Fin 17 → ℂ)) (s : marked_smoothing_domain W → PrintedCoverIndex)
    (eigenvalue : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) eigenvalue))
    (hdim : ∀ t, Module.finrank ℂ (marked_smoothing_plane (s t) eigenvalue (mark t)) = 4)
    (hpos : ∀ t, ∀ v ∈ marked_smoothing_plane (s t) eigenvalue (mark t), v ≠ 0 →
      ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i))
    (t : marked_smoothing_domain W) (υ : wtr_Domain 4)
    (e₀ : HQ (weil_period_fibre 3 1 (by norm_num) υ).X 1 ≃ₗ[ℚ]
      HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X 1)
    (hJ : ∀ x, e₀ ((weil_period_fibre 3 1 (by norm_num) υ).W.J x) =
      (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J (e₀ x))
    (hpol : exteriorPower.map 2 e₀.toLinearMap
      (polarizationVec (torusCohomology_cupProductOf (weil_period_fibre 3 1 (by norm_num) υ).X)
        (weil_period_fibre 3 1 (by norm_num) υ).pol) =
      polarizationVec (torusCohomology_cupProductOf
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).X)
        (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).pol)
    (hframe : ∀ Z : Matrix (Fin 4) (Fin 4) ℂ,
      marked_smoothing_plane (s t) eigenvalue (mark t) = (Matrix.toLin' Z).graph →
      (weil_period_F (weil_period_normalization 3 1) Z).map
        (e₀.toLinearMap.baseChange ℂ ∘ₗ (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap) =
        b60c_F (markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t))) :
    ∃ (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
      (mapsTo : Set.MapsTo period (marked_smoothing_domain W : Set (Fin 17 → ℂ))
        (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ))),
      (∀ u : marked_smoothing_domain W, marked_smoothing_plane (s u) eigenvalue (mark u) =
        (Matrix.toLin' (wtr_toMat 4 (period u))).graph) ∧
      ∃ i : PrintedCoverIndex, wtr_KIsog (markedPrintedGeometricPrymFamily.toPrymFamily.fiber i)
        (boundary_g34_universalFamily.univ ⟨period t, mapsTo t.property⟩) := by
  obtain ⟨period, mapsTo, graph⟩ := marked_smoothing_graph_period W s eigenvalue mark hdim hpos
  refine ⟨period, mapsTo, graph, ?_⟩
  rw [boundary_g34_universalFamily_fibres]
  exact ⟨s t, weil_isogeny_at_marked_period 3 1 (by norm_num) _ υ
    ⟨period t, mapsTo t.property⟩ e₀ hJ hpol (hframe _ (graph t))⟩

/-- A nonzero perturbation in the period domain gives a different plane under the same marking. -/
example (υ : wtr_Domain 4) :
    ∃ τ : wtr_Domain 4,
      (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 τ)).map
        (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap ≠
      (weil_period_F (weil_period_normalization 3 1) 0).map
        (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap := by
  let k : Fin (4 ^ 2) := Fin.cast (sq 4).symm (finProdFinEquiv (0, 0))
  let path : ℂ → Fin (4 ^ 2) → ℂ := fun a => a • Pi.single k 1
  have hc : Continuous path := continuous_id.smul continuous_const
  have hU : IsOpen (path ⁻¹' (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ))) :=
    (wtr_Domain 4).isOpen.preimage hc
  have h0 : path 0 ∈ wtr_Domain 4 := by
    simpa only [path, zero_smul] using wtr_zero_mem 4
  obtain ⟨a, haU, ha⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ hU ⟨0, h0⟩
  refine ⟨⟨path a, haU⟩, ?_⟩
  let r := weil_period_normalization 3 1
  let g := weil_period_homologyEquiv 3 1 (by norm_num) υ
  let Z := wtr_toMat 4 (path a)
  let L := weil_period_spectral (ι := Fin 4 ⊕ Fin 4) (-1) (Sum.inr 0)
  have hle : weil_period_F r 0 ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change L (weil_period_frame r 0 i) = 0
    cases i <;> simp [L, weil_period_frame, weil_period_spectral_eigen]
  intro heq
  change (weil_period_F r Z).map g.toLinearMap = (weil_period_F r 0).map g.toLinearMap at heq
  have hmem : weil_period_frame r Z (Sum.inl 0) ∈ weil_period_F r Z :=
    Submodule.subset_span ⟨_, rfl⟩
  have hmap : g (weil_period_frame r Z (Sum.inl 0)) ∈ (weil_period_F r 0).map g.toLinearMap := by
    rw [← heq]
    exact Submodule.mem_map_of_mem hmem
  obtain ⟨v, hv, hvEq⟩ := Submodule.mem_map.mp hmap
  have hv' : v = weil_period_frame r Z (Sum.inl 0) := g.injective hvEq
  have hz : L (weil_period_frame r Z (Sum.inl 0)) = 0 := hle (hv' ▸ hv)
  have hentry : Z 0 0 = a := by simp [Z, wtr_toMat, k, path]
  have hr : (r (Sum.inr 0) : ℂ) ≠ 0 := by
    exact_mod_cast weil_period_normalization_ne 3 1 (by norm_num) (Sum.inr 0)
  have hval : L (weil_period_frame r Z (Sum.inl 0)) = a * ((r (Sum.inr 0) : ℂ) * 2) := by
    simp only [L, weil_period_frame, Sum.elim_inl, map_add, map_sum, map_smul,
      weil_period_spectral_eigen, reduceCtorEq, if_false, zero_add]
    rw [Finset.sum_eq_single 0]
    · norm_num [hentry, smul_eq_mul]
    · intro j _ hj
      simp [hj]
    · simp
  rw [hval] at hz
  exact (mul_ne_zero (show a ≠ 0 from ha) (mul_ne_zero hr (by norm_num))) hz

example
    (P : wtr_Variety 4) (υ : wtr_Domain 4)
    (e₀ : HQ (weil_period_fibre 3 1 (by norm_num) υ).X 1 ≃ₗ[ℚ] HQ P.X 1)
    (hJ : ∀ x, e₀ ((weil_period_fibre 3 1 (by norm_num) υ).W.J x) = P.W.J (e₀ x)) :
    (Module.End.eigenspace weil_period_omegaC (-Complex.I * (Real.sqrt 3 : ℂ))).map
      ((e₀.toLinearMap.baseChange ℂ) ∘ₗ
        (weil_period_homologyEquiv 3 1 (by norm_num) υ).toLinearMap) =
      Module.End.eigenspace (P.W.J.baseChange ℂ) (2 * hp_embed g34b_ω + 1) := by
  let eC := LinearEquiv.baseChange ℚ ℂ _ _ e₀
  let g := (weil_period_homologyEquiv 3 1 (by norm_num) υ).trans eC
  have hg : ∀ x, g (weil_period_omegaC x) = -(P.W.J.baseChange ℂ) (g x) := by
    intro x
    change eC (weil_period_homologyEquiv 3 1 (by norm_num) υ (weil_period_omegaC x)) = _
    rw [weil_period_marking_action]
    change eC (-((weil_period_fibre 3 1 (by norm_num) υ).W.J.baseChange ℂ)
      (weil_period_homologyEquiv 3 1 (by norm_num) υ x)) = _
    rw [map_neg]
    exact congrArg Neg.neg (b60c_complex_action_intertwines
      (weil_period_fibre 3 1 (by norm_num) υ) P e₀ hJ _)
  have hEigenvalue : 2 * hp_embed g34b_ω + 1 = Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [parabolic_embedding_omega, skelg34_omega]
    ring
  rw [hEigenvalue, neg_mul]
  exact weil_chart_marking_eigenspaces _ _ g hg _

/-- A nonzero vector from the opposite block cannot carry the printed eigenvalue. -/
example :
    ∃ v : ℂ ⊗[ℤ] weil_period_Lattice (Fin 4 ⊕ Fin 4), v ≠ 0 ∧
      v ∈ Module.End.eigenspace weil_period_omegaC (Complex.I * (Real.sqrt 3 : ℂ)) ∧
      v ∉ Module.End.eigenspace weil_period_omegaC (-(2 * hp_embed g34b_ω + 1)) := by
  let r := weil_period_normalization 3 1
  let v := weil_period_frame r 0 (Sum.inr (0 : Fin 4))
  have hv : v ≠ 0 :=
    (weil_period_frame_independent r (weil_period_normalization_ne 3 1 (by norm_num)) 0).ne_zero _
  have hpos : weil_period_omegaC v = (Complex.I * (Real.sqrt 3 : ℂ)) • v :=
    weil_period_omegaC_frame r 0 (Sum.inr (0 : Fin 4))
  have hEigenvalue : 2 * hp_embed g34b_ω + 1 = Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [parabolic_embedding_omega, skelg34_omega]
    ring
  refine ⟨v, hv, Module.End.mem_eigenspace_iff.mpr hpos, ?_⟩
  rw [hEigenvalue, Module.End.mem_eigenspace_iff]
  intro hneg
  have hzero := sub_eq_zero.mpr (hpos.symm.trans hneg)
  rw [← sub_smul, sub_neg_eq_add] at hzero
  have hdouble : (2 * (Complex.I * (Real.sqrt 3 : ℂ))) • v = 0 := by
    simpa only [two_mul] using hzero
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))
  exact (smul_eq_zero.mp hdouble).elim
    (mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero hs)) hv

/-- Signed powers of an element represented by a square-zero increment.
Source: the binomial identity for a square-zero increment and the inverse pair
`1 + N`, `1 - N`; G34 v1.5, Lemma 8.2 uses this identity. -/
theorem oriented_pow_sub_one_of_sq_zero
    {G R : Type*} [Group G] [Ring R] (ρ : G →* R)
    (g : G) (N : R) (hρ : ρ g = 1 + N) (hN : N * N = 0)
    (c : ℕ) (reverse : Bool) :
    ρ ((if reverse then g⁻¹ else g) ^ c) - 1 =
      ((if reverse then -1 else 1 : ℤ) * (c : ℤ)) • N :=
  oriented_pow_sub_one_of_sq_zero_aux ρ g N hρ hN c reverse

example
    {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ)
    (positive meridian : Fin 17 → G)
    (c : Fin 17 → ℕ) (reverse : Bool) (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ)
    (hpositive : ∀ j, ρ (positive j) = 1 + (g34b_N j).map ι)
    (horiented : ∀ j, meridian j = (if reverse then (positive j)⁻¹ else positive j) ^ c j) :
    ∃ ε : ℤ, ε = (if reverse then -1 else 1) ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ j, ρ (meridian j) - 1 = g34b_Mlog ι ε c j := by
  refine ⟨(if reverse then -1 else 1), rfl, ?_, ?_⟩
  · cases reverse <;> simp
  · intro j
    have hN : (g34b_N j).map ι * (g34b_N j).map ι = 0 := by
      change ι.mapMatrix (g34b_N j) * ι.mapMatrix (g34b_N j) = 0
      rw [← map_mul, g34b_h1 j j, map_zero]
    rw [horiented j]
    simpa only [g34b_Mlog, Int.cast_smul_eq_zsmul ℂ] using
      oriented_pow_sub_one_of_sq_zero ρ (positive j) _ (hpositive j) hN (c j) reverse

/-- The sixth deposited generator changes sign at multiplicity two. -/
example (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) :
    g34b_Mlog ι 1 (fun _ => 2) 5 (Sum.inl 2) (Sum.inr 2) = 4 ∧
    g34b_Mlog ι (-1) (fun _ => 2) 5 (Sum.inl 2) (Sum.inr 2) = -4 := by
  have h : g34b_N 5 (Sum.inl 2) (Sum.inr 2) = 2 := rfl
  have hmap : (g34b_N 5).map ι (Sum.inl 2) (Sum.inr 2) = (2 : ℂ) := by
    change ι (g34b_N 5 (Sum.inl 2) (Sum.inr 2)) = 2
    rw [h, map_ofNat]
  constructor <;>
    simp only [g34b_Mlog, Matrix.smul_apply, hmap, smul_eq_mul] <;> norm_num

/-- The next diagonal coordinate of the same block is zero. -/
example : g34b_N 5 (Sum.inl 3) (Sum.inr 3) = 0 := rfl

end HodgeLean.Foundations.Program.G34Native
