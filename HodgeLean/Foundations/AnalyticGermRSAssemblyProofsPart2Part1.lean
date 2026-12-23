module

public import HodgeLean.Foundations.AnalyticGermRSAssemblyDefs
public import HodgeLean.Foundations.AnalyticGermLyingOver
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.DerivedSet
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.Module.Submodule.Union
public import HodgeLean.Foundations.AnalyticGermRSAssemblyProofsPart1

@[expose] public section


/-! # Homogeneous cone projection and vertex extension

Implication from punctured homogeneous analytic cone data to a finite pure
cover of the cone, from a pure cone to a surjective finite proper whole-cone
projection, and from such a projection to vertex analyticity, glued over the
finite cover. The six confinement and sheet interfaces and the attained
dimension projection are preserved.
-/

noncomputable section
open Set Filter Topology Polynomial
open HodgeLean.Foundations.AnalyticDivisorAlgebraic6
open scoped NNReal ENNReal MeasureTheory
namespace HodgeLean.Foundations

theorem adim9_cone_finite_fibres_of_proper (n d : ℕ) (C : Set (Fin n → ℂ))
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (L : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (hproper : IsProperMap (fun z : {z : Fin n → ℂ // z ∈ insert 0 C} ↦ L z.val))
    (hcentral : (L ⁻¹' {0}) ∩ insert 0 C = {0}) :
    ∀ w, {z : Fin n → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite := by
  intro w
  by_cases hw : w = 0
  · subst w
    have heq : {z : Fin n → ℂ | z ∈ insert 0 C ∧ L z = 0} = {0} := by
      rw [← hcentral]
      ext z
      exact and_comm
    rw [heq]
    exact finite_singleton 0
  have hK : IsCompact {z : Fin n → ℂ | z ∈ insert 0 C ∧ L z = w} := by
    have h := (hproper.isCompact_preimage (isCompact_singleton (x := w))).image
      continuous_subtype_val
    convert h using 1
    ext z
    simp only [mem_image, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hLz⟩
      exact ⟨⟨z, hz⟩, hLz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
  apply adim9_compact_analytic_finite_aux n _ hK
  intro x hx
  have hxC : x ∈ C := by
    rcases hx.1 with rfl | hxC
    · exact False.elim (hw (by simpa using hx.2.symm))
    · exact hxC
  obtain ⟨U, hU, hxU, hU0, m, f, hf, hCf⟩ := hloc x hxC
  refine ⟨U, hU, hxU, m + d, Fin.append f (fun j z ↦ L z j - w j), ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [Fin.append_left] using hf i
    · rw [Fin.append_right]
      intro y hy
      exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).comp L).analyticAt y).sub
        analyticAt_const
  · intro z hz
    simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right, sub_eq_zero]
    change (z ∈ insert 0 C ∧ L z = w) ↔ (∀ j, f j z = 0) ∧ ∀ j, L z j = w j
    rw [← hCf z hz, ← funext_iff]
    constructor
    · rintro ⟨rfl | hzC, hLz⟩
      · exact False.elim ((hU0 hz) rfl)
      · exact ⟨hzC, hLz⟩
    · rintro ⟨hzC, hLz⟩
      exact ⟨mem_insert_of_mem _ hzC, hLz⟩

private theorem adim9_extend_disjoint_center (n : ℕ) (C : Set (Fin n → ℂ))
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (K : Submodule ℂ (Fin n → ℂ)) (hK : ∀ z ∈ C, z ∉ K)
    (v : Fin n → ℂ)
    (hv : v ∉ {z | ∃ c ∈ insert 0 C, ∃ k ∈ K, z = c + k}) :
    (∀ z ∈ C, z ∉ K ⊔ Submodule.span ℂ {v}) ∧
      Module.finrank ℂ ↥(K ⊔ Submodule.span ℂ {v}) = Module.finrank ℂ K + 1 := by
  have hvK : v ∉ K := by
    intro h
    exact hv ⟨0, mem_insert _ _, v, h, (zero_add v).symm⟩
  refine ⟨?_, Submodule.finrank_sup_span_singleton hvK⟩
  intro z hz hmem
  obtain ⟨k, hk, y, hy, heq⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
  by_cases ht : t = 0
  · subst t
    simp only [zero_smul, add_zero] at heq
    exact hK z hz (heq ▸ hk)
  · apply hv
    refine ⟨t⁻¹ • z, mem_insert_of_mem _ (hscale _ (inv_ne_zero ht) z hz),
      -(t⁻¹ • k), K.neg_mem (K.smul_mem _ hk), ?_⟩
    rw [← heq, smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul]
    abel

theorem adim9_cone_dimension_maximum (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0)) :
    ∃ r : ℕ, r ≤ n ∧
      (∀ x ∈ C,
        ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
          ringKrullDim (AnalyticGerm (n + 1) ⧸ P) ≤ ((r + 1 : ℕ) : WithBot ℕ∞)) ∧
      (∃ x ∈ C, ∃ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((r + 1 : ℕ) : WithBot ℕ∞)) := by
  classical
  have hdim : ∀ x ∈ C,
      ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ n + 1 ∧
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞) := by
    intro x hx P hP
    obtain ⟨U, hU, hxU, _, m, f, hf, hCf⟩ := hloc x hx
    obtain ⟨F, hF, _, hcomp⟩ := adim7_component_comparison n C x hx U hU hxU m f hf hCf
      (adim3_cone_lower_bound n C hzero hclosed hscale hloc x hx)
    have hPF : P ∈ F := by rw [← hF] at hP; exact hP
    obtain ⟨_, d, π, θ, hd, hdn, _, _, _, heq⟩ := hcomp P hPF
    exact ⟨d, hd, hdn, heq⟩
  let D : Finset ℕ := (Finset.range (n + 2)).filter fun d ↦ ∃ x ∈ C,
    ∃ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞)
  have hD : D.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have hI : adim2_ideal (n + 1) (adim2_germ (n + 1) C x) ≠ ⊤ := by
      intro heq
      have hone : (1 : AnalyticGerm (n + 1)) ∈
          adim2_ideal (n + 1) (adim2_germ (n + 1) C x) := by rw [heq]; trivial
      change ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), x + z ∈ C → (1 : ℂ) = 0 at hone
      exact one_ne_zero (hone.self_of_nhds (by simpa using hx))
    obtain ⟨P, hP⟩ := Set.nonempty_iff_ne_empty.mpr
      (mt (Ideal.minimalPrimes_eq_empty_iff _).mp hI)
    obtain ⟨d, _, hd, heq⟩ := hdim x hx P hP
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), x, hx, P, hP, heq⟩⟩
  obtain ⟨d, hdD, hmax⟩ := Finset.exists_max_image D id hD
  obtain ⟨hdn, x, hx, P, hP, heq⟩ := Finset.mem_filter.mp hdD
  obtain ⟨e, he, _, heq'⟩ := hdim x hx P hP
  have hed : e = d := by exact_mod_cast heq'.symm.trans heq
  have hdpos : 1 ≤ d := hed ▸ he
  refine ⟨d - 1, ?_, ?_, ?_⟩
  · have := Finset.mem_range.mp hdn
    omega
  · intro y hy Q hQ
    obtain ⟨e, _, hen, heq'⟩ := hdim y hy Q hQ
    have heD : e ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), y, hy, Q, hQ, heq'⟩
    have hed : e ≤ d := hmax e heD
    rw [heq', Nat.sub_add_cancel hdpos]
    exact_mod_cast hed
  · rw [Nat.sub_add_cancel hdpos]
    exact ⟨x, hx, P, hP, heq⟩

theorem adim9_projection_of_disjoint_center (n d : ℕ)
    (C : Set (Fin n → ℂ)) (K : Submodule ℂ (Fin n → ℂ))
    (hdim : Module.finrank ℂ K + d = n) (hK : ∀ z ∈ C, z ∉ K) :
    ∃ L : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ),
      Function.Surjective L ∧ (L ⁻¹' {0}) ∩ insert 0 C = {0} := by
  have hquot : Module.finrank ℂ ((Fin n → ℂ) ⧸ K) = Module.finrank ℂ (Fin d → ℂ) := by
    have h := K.finrank_quotient_add_finrank
    simp only [Module.finrank_pi, Fintype.card_fin] at h ⊢
    omega
  let e := LinearEquiv.ofFinrankEq ((Fin n → ℂ) ⧸ K) (Fin d → ℂ) hquot
  let L : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ) :=
    (e.toLinearMap.comp K.mkQ).toContinuousLinearMap
  have hL : ∀ z, L z = 0 ↔ z ∈ K := by
    intro z
    change e (K.mkQ z) = 0 ↔ z ∈ K
    rw [e.map_eq_zero_iff]
    change z ∈ LinearMap.ker K.mkQ ↔ z ∈ K
    rw [K.ker_mkQ]
  refine ⟨L, ?_, ?_⟩
  · exact e.surjective.comp (LinearMap.range_eq_top.mp K.range_mkQ)
  · ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hL, mem_insert_iff]
    constructor
    · rintro ⟨hzK, rfl | hzC⟩
      · rfl
      · exact False.elim (hK z hzC hzK)
    · rintro rfl
      exact ⟨K.zero_mem, Or.inl rfl⟩

private theorem adim9_dense_compl_chart_sums (n d k : ℕ) (hd : d + k < n)
    (U : ℕ → Set (Fin d → ℂ))
    (f : ℕ → (Fin d → ℂ) → (Fin n → ℂ))
    (hf : ∀ i, DifferentiableOn ℝ (f i) (U i))
    (M : (Fin k → ℂ) →L[ℂ] (Fin n → ℂ)) :
    Dense {z : Fin n → ℂ | ∃ i, ∃ x ∈ U i, ∃ y, z = f i x + M y}ᶜ := by
  let g : ℕ → ((Fin d → ℂ) × (Fin k → ℂ)) → (Fin n → ℂ) :=
    fun i p ↦ f i p.1 + M p.2
  have hg (i : ℕ) : DifferentiableOn ℝ (g i) (U i ×ˢ univ) := by
    have hfst : MapsTo Prod.fst (U i ×ˢ (univ : Set (Fin k → ℂ))) (U i) :=
      fun _ hp ↦ hp.1
    exact ((hf i).comp differentiable_fst.differentiableOn hfst).add
      ((M.restrictScalars ℝ).differentiable.comp differentiable_snd).differentiableOn
  have hdim : ∀ i, dimH (g i '' (U i ×ˢ univ)) ≤ (2 * (d + k) : ℕ) := by
    intro i
    calc
      dimH (g i '' (U i ×ˢ univ)) ≤ dimH (U i ×ˢ (univ : Set (Fin k → ℂ))) :=
        (hg i).dimH_image_le
      _ ≤ dimH (univ : Set ((Fin d → ℂ) × (Fin k → ℂ))) := dimH_mono (subset_univ _)
      _ = (2 * (d + k) : ℕ) := by
        rw [Real.dimH_univ_eq_finrank]
        congr 1
        simp [Module.finrank_prod, finrank_real_of_complex]
        <;> omega
  have heq : {z : Fin n → ℂ | ∃ i, ∃ x ∈ U i, ∃ y, z = f i x + M y} =
      ⋃ i, g i '' (U i ×ˢ univ) := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨i, x, hx, y, rfl⟩
      exact ⟨i, (x, y), hx, rfl⟩
    · rintro ⟨i, p, hp, rfl⟩
      exact ⟨i, p.1, hp, p.2, rfl⟩
  rw [heq]
  apply dense_compl_of_dimH_lt_finrank
  rw [dimH_iUnion]
  apply lt_of_le_of_lt (iSup_le hdim)
  have hn : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
    simp [finrank_real_of_complex]
  rw [hn]
  exact_mod_cast (by omega : 2 * (d + k) < 2 * n)

private theorem adim9_center_of_countable_charts (n d : ℕ) (hd : d ≤ n)
    (C : Set (Fin n → ℂ)) (hzero : (0 : Fin n → ℂ) ∉ C)
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (U : ℕ → Set (Fin d → ℂ))
    (f : ℕ → (Fin d → ℂ) → (Fin n → ℂ))
    (hf : ∀ i, DifferentiableOn ℝ (f i) (U i))
    (hcover : insert 0 C ⊆ ⋃ i, f i '' U i) :
    ∃ K : Submodule ℂ (Fin n → ℂ),
      Module.finrank ℂ K + d = n ∧ ∀ z ∈ C, z ∉ K := by
  have hind : ∀ j, j ≤ n - d → ∃ K : Submodule ℂ (Fin n → ℂ),
      Module.finrank ℂ K = j ∧ ∀ z ∈ C, z ∉ K := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⊥, by simp, ?_⟩
      intro z hz hzK
      have hz0 : z = 0 := by simpa using hzK
      exact hzero (hz0 ▸ hz)
    | succ j ih =>
      intro hj
      obtain ⟨K, hKdim, hK⟩ := ih (by omega)
      have hedim : Module.finrank ℂ (Fin j → ℂ) = Module.finrank ℂ K := by
        simpa only [Module.finrank_pi, Fintype.card_fin] using hKdim.symm
      let e := LinearEquiv.ofFinrankEq (Fin j → ℂ) K hedim
      let M : (Fin j → ℂ) →L[ℂ] (Fin n → ℂ) :=
        (K.subtype.comp e.toLinearMap).toContinuousLinearMap
      obtain ⟨v, hv⟩ := (adim9_dense_compl_chart_sums n d j (by omega) U f hf M).nonempty
      have hvsum : v ∉ {z | ∃ c ∈ insert 0 C, ∃ k ∈ K, z = c + k} := by
        rintro ⟨c, hc, k, hk, hvck⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hc)
        obtain ⟨x, hx, rfl⟩ := hi
        obtain ⟨y, hy⟩ := e.surjective ⟨k, hk⟩
        apply hv
        refine ⟨i, x, hx, y, ?_⟩
        have hMy : M y = k := congrArg Subtype.val hy
        simpa only [hMy] using hvck
      obtain ⟨havoid, hdim⟩ := adim9_extend_disjoint_center n C hscale K hK v hvsum
      exact ⟨K ⊔ Submodule.span ℂ {v}, by omega, havoid⟩
  obtain ⟨K, hKdim, hK⟩ := hind (n - d) le_rfl
  exact ⟨K, by omega, hK⟩

private theorem adim9_dimH_le_of_local {X : Type*} [EMetricSpace X] [SecondCountableTopology X]
    (S : Set X) (a : ℝ≥0∞) (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, dimH (S ∩ U) ≤ a) :
    dimH S ≤ a := by
  choose! U hU hdim using h
  obtain ⟨t, hts, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x ↦ S ∩ U x) (s := S) (fun x hx ↦ inter_mem_nhdsWithin S (hU x hx))
  calc
    dimH S ≤ dimH (⋃ x ∈ t, S ∩ U x) := dimH_mono hcover
    _ = ⨆ x ∈ t, dimH (S ∩ U x) := dimH_bUnion htc _
    _ ≤ a := iSup₂_le fun x hx ↦ hdim x (hts hx)

private theorem adim9_dimH_le_of_approximatesLinearOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {f' : E ≃L[ℂ] F} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f (f' : E →L[ℂ] F) s c)
    (hc : Subsingleton E ∨ c < ‖(f'.symm : F →L[ℂ] E)‖₊⁻¹) (t : Set E) (hts : t ⊆ s) :
    dimH t ≤ dimH (f '' t) := by
  have hanti := hf.antilipschitzWith hc
  have h := hanti.le_dimH_image {p : s | p.val ∈ t}
  have hval : Subtype.val '' {p : s | p.val ∈ t} = t := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hx
      exact ⟨⟨x, hts hx⟩, hx, rfl⟩
  have himg : s.domRestrict f '' {p : s | p.val ∈ t} = f '' t := by
    conv_rhs => rw [← hval, image_image]
    rfl
  calc
    dimH t = dimH {p : s | p.val ∈ t} := by
      rw [← (isometry_subtype_coe (s := s)).dimH_image, hval]
    _ ≤ dimH (s.domRestrict f '' {p : s | p.val ∈ t}) := h
    _ = dimH (f '' t) := by rw [himg]

theorem adim9_finrank_real_pi (d : ℕ) : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
  simp [finrank_real_of_complex]

private theorem adim9_dimH_regular_zero_set (d : ℕ) (F : (Fin d → ℂ) × ℂ → ℂ)
    (H : Set ((Fin d → ℂ) × ℂ))
    (hH : ∀ p ∈ H, F p = 0 ∧ HasStrictFDerivAt F (fderiv ℂ F p) p ∧
      deriv (fun t ↦ F (p.1, t)) p.2 ≠ 0) :
    dimH H ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
  apply adim9_dimH_le_of_local
  intro p hp
  obtain ⟨_, hF, hD⟩ := hH p hp
  set A := fderiv ℂ F p with hA
  set b := A (0, 1) with hbdef
  have hb : b ≠ 0 := by
    have h1 : HasDerivAt (fun t : ℂ ↦ ((p.1, t) : (Fin d → ℂ) × ℂ)) ((0 : Fin d → ℂ), (1 : ℂ)) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := hF.hasFDerivAt.comp_hasDerivAt p.2 h1
    have h3 : deriv (fun t ↦ F (p.1, t)) p.2 = b := h2.deriv
    rwa [h3] at hD
  have hsplit : ∀ u : Fin d → ℂ, ∀ s : ℂ, A (u, s) = A (u, 0) + s * b := by
    intro u s
    have : ((u, s) : (Fin d → ℂ) × ℂ) = (u, 0) + s • ((0 : Fin d → ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  let f₁ : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).prod A
  let f₂ : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).prod (b⁻¹ • (ContinuousLinearMap.snd ℂ _ _ -
      (A.comp (ContinuousLinearMap.inl ℂ _ _)).comp (ContinuousLinearMap.fst ℂ _ _)))
  have h21 : ∀ q, f₂ (f₁ q) = q := by
    intro q
    obtain ⟨u, s⟩ := q
    simp only [f₁, f₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit u s]
    ext
    · rfl
    · simp only
      field_simp
      ring
  have h12 : ∀ q, f₁ (f₂ q) = q := by
    intro q
    obtain ⟨u, y⟩ := q
    simp only [f₁, f₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit]
    ext
    · rfl
    · simp only
      field_simp
      ring
  let Φ' := ContinuousLinearEquiv.equivOfInverse f₁ f₂ h21 h12
  let Φ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun q ↦ (q.1, F q)
  have hΦ : HasStrictFDerivAt Φ (Φ' : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) p :=
    hasStrictFDerivAt_fst.prodMk hF
  set N := ‖(Φ'.symm : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ))‖₊ with hN
  have hN0 : N ≠ 0 := by
    intro h0
    have h := congrArg (fun T : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) ↦
      T ((0 : Fin d → ℂ), (1 : ℂ))) (nnnorm_eq_zero.mp h0)
    simp only [ContinuousLinearEquiv.coe_coe] at h
    have := congrArg Prod.snd (Φ'.symm.injective (h.trans (map_zero Φ'.symm).symm))
    simp at this
  have hcpos : 0 < N⁻¹ / 2 := by
    apply div_pos (inv_pos.mpr (pos_iff_ne_zero.mpr hN0)) two_pos
  obtain ⟨s, hs, happrox⟩ := hΦ.approximates_deriv_on_nhds (Or.inr hcpos)
  refine ⟨s, hs, ?_⟩
  calc
    dimH (H ∩ s) ≤ dimH (Φ '' (H ∩ s)) :=
      adim9_dimH_le_of_approximatesLinearOn happrox
        (Or.inr (NNReal.half_lt_self (inv_pos.mpr (pos_iff_ne_zero.mpr hN0)).ne')) _
        inter_subset_right
    _ ≤ dimH (range (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ℂ)) := by
      apply dimH_mono
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q.1, by simp [Φ, (hH q hq.1).1]⟩
    _ ≤ Module.finrank ℝ (Fin d → ℂ) :=
      (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ℂ).differentiable.dimH_range_le
    _ = ((2 * d : ℕ) : ℝ≥0∞) := by rw [adim9_finrank_real_pi]

private theorem adim9_kernel_projection (n d : ℕ) (K : Submodule ℂ (Fin n → ℂ))
    (hdim : Module.finrank ℂ K + d = n) :
    ∃ L : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ),
      Function.Surjective L ∧ ∀ z, L z = 0 ↔ z ∈ K := by
  have hquot : Module.finrank ℂ ((Fin n → ℂ) ⧸ K) = Module.finrank ℂ (Fin d → ℂ) := by
    have h := K.finrank_quotient_add_finrank
    simp only [Module.finrank_pi, Fintype.card_fin] at h ⊢
    omega
  let e := LinearEquiv.ofFinrankEq ((Fin n → ℂ) ⧸ K) (Fin d → ℂ) hquot
  let L : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ) :=
    (e.toLinearMap.comp K.mkQ).toContinuousLinearMap
  refine ⟨L, e.surjective.comp (LinearMap.range_eq_top.mp K.range_mkQ), ?_⟩
  intro z
  change e (K.mkQ z) = 0 ↔ z ∈ K
  rw [e.map_eq_zero_iff]
  change z ∈ LinearMap.ker K.mkQ ↔ z ∈ K
  rw [K.ker_mkQ]

theorem adim9_center_of_dimH (n d : ℕ) (hd : d ≤ n)
    (C : Set (Fin n → ℂ)) (hzero : (0 : Fin n → ℂ) ∉ C)
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hdim : dimH (insert 0 C) ≤ ((2 * d : ℕ) : ℝ≥0∞)) :
    ∃ K : Submodule ℂ (Fin n → ℂ),
      Module.finrank ℂ K + d = n ∧ ∀ z ∈ C, z ∉ K := by
  have hind : ∀ j, j ≤ n - d → ∃ K : Submodule ℂ (Fin n → ℂ),
      Module.finrank ℂ K = j ∧ ∀ z ∈ C, z ∉ K := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⊥, by simp, ?_⟩
      intro z hz hzK
      have hz0 : z = 0 := by simpa using hzK
      exact hzero (hz0 ▸ hz)
    | succ j ih =>
      intro hj
      obtain ⟨K, hKdim, hK⟩ := ih (by omega)
      obtain ⟨L, hLsurj, hLker⟩ := adim9_kernel_projection n (n - j) K (by omega)
      have hlt : dimH (L '' insert 0 C) < Module.finrank ℝ (Fin (n - j) → ℂ) := by
        rw [adim9_finrank_real_pi]
        calc
          dimH (L '' insert 0 C) ≤ dimH (insert 0 C) := L.lipschitzWith.dimH_image_le _
          _ ≤ ((2 * d : ℕ) : ℝ≥0∞) := hdim
          _ < ((2 * (n - j) : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 2 * d < 2 * (n - j))
      obtain ⟨y, hy⟩ := (dense_compl_of_dimH_lt_finrank hlt).nonempty
      obtain ⟨v, rfl⟩ := hLsurj y
      have hvsum : v ∉ {z | ∃ c ∈ insert 0 C, ∃ k ∈ K, z = c + k} := by
        rintro ⟨c, hc, k, hk, rfl⟩
        apply hy
        refine ⟨c, hc, ?_⟩
        rw [map_add, (hLker k).mpr hk, add_zero]
      obtain ⟨havoid, hdim⟩ := adim9_extend_disjoint_center n C hscale K hK v hvsum
      exact ⟨K ⊔ Submodule.span ℂ {v}, by omega, havoid⟩
  obtain ⟨K, hKdim, hK⟩ := hind (n - d) le_rfl
  exact ⟨K, by omega, hK⟩

theorem adim9_krullDim_drop {R : Type*} [CommRing R] (P Q : Ideal R) [P.IsPrime]
    (hPQ : P ≤ Q) (b : R) (hbP : b ∉ P) (hbQ : b ∈ Q) :
    ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim (R ⧸ P) := by
  have hb : Ideal.Quotient.mk P b ∈ nonZeroDivisors (R ⧸ P) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem])
  let f : (R ⧸ P) ⧸ Ideal.span {Ideal.Quotient.mk P b} →+* R ⧸ Q :=
    Ideal.Quotient.lift _ (Ideal.Quotient.factor hPQ) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hbQ, mul_zero])
  have hf : Function.Surjective f :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ (Ideal.Quotient.factor_surjective hPQ)
  calc
    ringKrullDim (R ⧸ Q) + 1 ≤
        ringKrullDim ((R ⧸ P) ⧸ Ideal.span {Ideal.Quotient.mk P b}) + 1 := by
      gcongr
      exact ringKrullDim_le_of_surjective f hf
    _ ≤ ringKrullDim (R ⧸ P) := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hb

theorem adim9_le_pred_of_succ_le (x : WithBot ℕ∞) (d : ℕ) (h : x + 1 ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) :
    x ≤ (d : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ + 1 : ℕ∞) : WithBot ℕ∞) ≤ (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := h
      rw [WithBot.coe_le_coe] at h'
      simp at h'
    | coe k =>
      have : k + 1 ≤ d + 1 := by exact_mod_cast h
      exact_mod_cast (by omega : k ≤ d)

theorem adim9_vanish_of_mem_span (n : ℕ) (G : Finset (AnalyticGerm n))
    (rep : AnalyticGerm n → (Fin n → ℂ) → ℂ) (hrep : ∀ g, Germ.ofFun (rep g) = g.val)
    (b : AnalyticGerm n) (hb : b ∈ Ideal.span (G : Set (AnalyticGerm n)))
    (B : (Fin n → ℂ) → ℂ) (hB : Germ.ofFun B = b.val) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (∀ g ∈ G, rep g z = 0) → B z = 0 := by
  classical
  obtain ⟨f, -, hsum⟩ := Submodule.mem_span_finset.mp hb
  have hval : b.val = Germ.ofFun (fun z ↦ ∑ g ∈ G, rep (f g) z * rep g z) := by
    rw [← hsum]
    change (analyticGermSubring n).subtype (∑ g ∈ G, f g • g) = _
    rw [map_sum]
    simp only [smul_eq_mul, map_mul, Subring.subtype_apply, ← hrep]
    change (∑ g ∈ G, Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (rep (f g)) *
      Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (rep g)) = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) _
    simp only [← map_mul, ← map_sum]
    congr 1
    funext z
    simp [Finset.sum_apply]
  have heq : B =ᶠ[𝓝 (0 : Fin n → ℂ)] fun z ↦ ∑ g ∈ G, rep (f g) z * rep g z :=
    Germ.coe_eq.mp (hB.trans hval)
  filter_upwards [heq] with z hz hzero
  rw [hz]
  exact Finset.sum_eq_zero fun g hg ↦ by rw [hzero g hg, mul_zero]

private theorem adim9_poly_rep (d : ℕ) (T : Polynomial (AnalyticGerm d)) :
    ∃ t : Polynomial ((Fin d → ℂ) → ℂ), ∀ i, AnalyticAt ℂ (t.coeff i) 0 ∧
      Germ.ofFun (t.coeff i) = (T.coeff i).val := by
  classical
  choose a ha hrep using fun i ↦ (T.coeff i).property
  let t : Polynomial ((Fin d → ℂ) → ℂ) :=
    T.sum fun i _ ↦ Polynomial.monomial i (a i)
  refine ⟨t, fun i ↦ ?_⟩
  have hcoeff : t.coeff i = if i ∈ T.support then a i else 0 := by
    simp only [t, Polynomial.sum_def, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial_apply, Finset.sum_ite_eq']
  rw [hcoeff]
  by_cases hi : i ∈ T.support
  · rw [ite_eq_left hi]
    exact ⟨ha i, hrep i⟩
  · have hTi : T.coeff i = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hi
    rw [ite_eq_right hi, hTi]
    exact ⟨analyticAt_const, rfl⟩

private theorem adim9_eval_germ (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (ℓ : (Fin n → ℂ) →L[ℂ] ℂ) (v : AnalyticGerm n)
    (hv : v.val = Germ.ofFun (fun z ↦ ℓ z))
    (T : Polynomial (AnalyticGerm d)) (t : Polynomial ((Fin d → ℂ) → ℂ))
    (ht : ∀ i, AnalyticAt ℂ (t.coeff i) 0 ∧ Germ.ofFun (t.coeff i) = (T.coeff i).val) :
    ∃ b : AnalyticGerm n, b.val = Germ.ofFun (fun z ↦
        t.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) (π z)) (ℓ z)) ∧
      T.eval₂ θ (Ideal.Quotient.mk P v) = Ideal.Quotient.mk P b := by
  classical
  set N := max T.natDegree t.natDegree + 1 with hN
  let bi : ℕ → AnalyticGerm n := fun i ↦
    ⟨Germ.ofFun (fun z ↦ t.coeff i (π z)), _,
      (ht i).1.comp_of_eq (π.analyticAt 0) (map_zero π), rfl⟩
  refine ⟨∑ i ∈ Finset.range N, bi i * v ^ i, ?_, ?_⟩
  · change (analyticGermSubring n).subtype (∑ i ∈ Finset.range N, bi i * v ^ i) = _
    rw [map_sum]
    simp only [map_mul, map_pow, Subring.subtype_apply, hv]
    change (∑ i ∈ Finset.range N, Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))
      (fun z ↦ t.coeff i (π z)) * (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (fun z ↦ ℓ z)) ^ i) =
        Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) _
    simp only [← map_mul, ← map_pow, ← map_sum]
    congr 1
    funext z
    rw [Polynomial.eval₂_eq_sum_range' _ (by omega : t.natDegree < N)]
    simp [Finset.sum_apply]
  · rw [Polynomial.eval₂_eq_sum_range' _ (by omega : T.natDegree < N), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_pow,
      hcomp (T.coeff i) (t.coeff i) (ht i).1 (ht i).2 (bi i) rfl]

private theorem adim9_poly_coeff_analytic_eventually (d : ℕ) (t : Polynomial ((Fin d → ℂ) → ℂ))
    (ht : ∀ i, AnalyticAt ℂ (t.coeff i) 0) :
    ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ i, AnalyticAt ℂ (t.coeff i) w := by
  classical
  have hs : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ i ∈ t.support, AnalyticAt ℂ (t.coeff i) w := by
    rw [Finset.eventually_all]
    exact fun i _ ↦ (ht i).eventually_analyticAt
  filter_upwards [hs] with w hw i
  by_cases hi : i ∈ t.support
  · exact hw i hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    exact analyticAt_const

private theorem adim9_poly_eval_analyticAt (d : ℕ) (t : Polynomial ((Fin d → ℂ) → ℂ))
    (p₀ : (Fin d → ℂ) × ℂ) (h : ∀ i, AnalyticAt ℂ (t.coeff i) p₀.1) :
    AnalyticAt ℂ (fun p : (Fin d → ℂ) × ℂ ↦
      t.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) p.1) p.2) p₀ := by
  simp only [Polynomial.eval₂_eq_sum_range, Pi.evalRingHom_apply]
  have := Finset.analyticAt_sum (f := fun i (p : (Fin d → ℂ) × ℂ) ↦ t.coeff i p.1 * p.2 ^ i)
    (c := p₀) (Finset.range (t.natDegree + 1))
    (fun i _ ↦ ((h i).comp analyticAt_fst).mul (analyticAt_snd.pow i))
  convert this using 1
  funext p
  simp [Finset.sum_apply]

private theorem adim9_poly_deriv (d : ℕ) (t : Polynomial ((Fin d → ℂ) → ℂ)) (w : Fin d → ℂ) (s : ℂ) :
    deriv (fun s : ℂ ↦ t.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) s) s =
      t.derivative.eval₂ (Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w) s := by
  simp only [← Polynomial.eval_map, Polynomial.deriv, Polynomial.derivative_map]

private theorem adim9_off_discriminant_dimH (n d : ℕ) (P : Ideal (AnalyticGerm n))
    (hP : P.IsPrime) (π : (Fin n → ℂ) →L[ℂ] (Fin d → ℂ))
    (θ : AnalyticGerm d →+* (AnalyticGerm n ⧸ P))
    (hfinite : θ.Finite) (hinj : Function.Injective θ)
    (hcomp : ∀ (a : AnalyticGerm d) (h : (Fin d → ℂ) → ℂ),
      AnalyticAt ℂ h 0 → Germ.ofFun h = a.val → ∀ b : AnalyticGerm n,
      Germ.ofFun (fun z ↦ h (π z)) = b.val → θ a = Ideal.Quotient.mk P b)
    (G : Finset (AnalyticGerm n)) (hG : Ideal.span (G : Set (AnalyticGerm n)) = P)
    (rep : AnalyticGerm n → (Fin n → ℂ) → ℂ) (hrep : ∀ g, Germ.ofFun (rep g) = g.val) :
    ∃ (δ : AnalyticGerm d) (Δ : (Fin d → ℂ) → ℂ), δ ≠ 0 ∧ AnalyticAt ℂ Δ 0 ∧
      Germ.ofFun Δ = δ.val ∧ ∃ W ∈ 𝓝 (0 : Fin n → ℂ),
        dimH {z | z ∈ W ∧ (∀ g ∈ G, rep g z = 0) ∧ Δ (π z) ≠ 0} ≤
          ((2 * d : ℕ) : ℝ≥0∞) := by
  classical
  let ev : (Fin d → ℂ) → ((Fin d → ℂ) → ℂ) →+* ℂ := fun w ↦
    Pi.evalRingHom (fun _ : Fin d → ℂ ↦ ℂ) w
  let c : Fin n → AnalyticGerm n := fun i ↦
    ⟨Germ.ofFun (fun z : Fin n → ℂ ↦ z i), fun z ↦ z i,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0, rfl⟩
  have hc : ∀ i, (c i).val = Germ.ofFun (fun z : Fin n → ℂ ↦ z i) := fun _ ↦ rfl
  obtain ⟨ℓ, v, Q, δ, R, B, Cb, hv, -, -, hδ, hbez, hmin, hcoord⟩ :=
    adim7_primitive_form n d P hP π θ hfinite hinj hcomp c hc
  obtain ⟨q, hq⟩ := adim9_poly_rep d Q
  obtain ⟨b, hb⟩ := adim9_poly_rep d B
  obtain ⟨cb, hcb⟩ := adim9_poly_rep d Cb
  choose r hr using fun i ↦ adim9_poly_rep d (R i)
  obtain ⟨Δ, hΔ, hΔrep⟩ := δ.property
  refine ⟨δ, Δ, hδ, hΔ, hΔrep, ?_⟩
  -- the primitive relation vanishes on the component
  have hQzero : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (∀ g ∈ G, rep g z = 0) →
      q.eval₂ (ev (π z)) (ℓ z) = 0 := by
    obtain ⟨bq, hbq, hQe⟩ := adim9_eval_germ n d P π θ hcomp ℓ v hv Q q hq
    have hmem : bq ∈ Ideal.span (G : Set (AnalyticGerm n)) := by
      rw [hG, ← Ideal.Quotient.eq_zero_iff_mem, ← hQe]
      exact (hmin Q).mpr dvd_rfl
    exact adim9_vanish_of_mem_span n G rep hrep bq hmem _ hbq.symm
  -- the coordinates are reconstructed on the component
  let bΔ : AnalyticGerm n := ⟨Germ.ofFun (fun z ↦ Δ (π z)), _,
    hΔ.comp_of_eq (π.analyticAt 0) (map_zero π), rfl⟩
  have hθδ : θ δ = Ideal.Quotient.mk P bΔ := hcomp δ Δ hΔ hΔrep bΔ rfl
  have hcoordzero : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ i, (∀ g ∈ G, rep g z = 0) →
      Δ (π z) * z i - (r i).eval₂ (ev (π z)) (ℓ z) = 0 := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨br, hbr, hRe⟩ := adim9_eval_germ n d P π θ hcomp ℓ v hv (R i) (r i) (hr i)
    have hmem : bΔ * c i - br ∈ Ideal.span (G : Set (AnalyticGerm n)) := by
      rw [hG, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← hθδ, hcoord i, hRe,
        sub_self]
    apply adim9_vanish_of_mem_span n G rep hrep _ hmem
    rw [show (bΔ * c i - br).val = bΔ.val * (c i).val - br.val from rfl, hbr]
    rfl
  -- the Bezout identity holds near the origin
  have hbezout : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ s : ℂ,
      b.eval₂ (ev w) s * q.eval₂ (ev w) s + cb.eval₂ (ev w) s * q.derivative.eval₂ (ev w) s =
        Δ w := by
    have hmap (F : Polynomial ((Fin d → ℂ) → ℂ)) (T : Polynomial (AnalyticGerm d))
        (hFT : ∀ i, AnalyticAt ℂ (F.coeff i) 0 ∧ Germ.ofFun (F.coeff i) = (T.coeff i).val) :
        F.map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
          T.map (analyticGermSubring d).subtype := by
      ext i
      simpa only [Polynomial.coeff_map, Germ.coe_coeRingHom, Subring.subtype_apply] using
        (hFT i).2
    have heq : (b * q + cb * q.derivative).map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) =
        (Polynomial.C Δ).map (Germ.coeRingHom (𝓝 (0 : Fin d → ℂ))) := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        ← Polynomial.derivative_map, hmap b B hb, hmap q Q hq, hmap cb Cb hcb,
        Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
        ← Polynomial.map_add, hbez, Polynomial.map_C, Polynomial.map_C]
      congr 1
      exact hΔrep.symm
    filter_upwards [adim9_polynomial_representatives_eq d _ _ heq] with w hw s
    have := congrArg (fun a : Polynomial ℂ ↦ a.eval s) hw
    simp only [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C] at this
    exact this
  -- an open parameter neighbourhood with analytic data
  have hnear : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      (∀ s : ℂ, b.eval₂ (ev w) s * q.eval₂ (ev w) s +
        cb.eval₂ (ev w) s * q.derivative.eval₂ (ev w) s = Δ w) ∧
      AnalyticAt ℂ Δ w ∧ (∀ i, AnalyticAt ℂ (q.coeff i) w) ∧
      ∀ j i, AnalyticAt ℂ ((r j).coeff i) w := by
    have hrall : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ j i, AnalyticAt ℂ ((r j).coeff i) w := by
      rw [Filter.eventually_all]
      exact fun j ↦ adim9_poly_coeff_analytic_eventually d (r j) (fun i ↦ (hr j i).1)
    filter_upwards [hbezout, hΔ.eventually_analyticAt,
      adim9_poly_coeff_analytic_eventually d q (fun i ↦ (hq i).1), hrall] with w h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨V, hVsub, hVopen, hV0⟩ := mem_nhds_iff.mp hnear
  let H : Set ((Fin d → ℂ) × ℂ) :=
    {p | p.1 ∈ V ∧ Δ p.1 ≠ 0 ∧ q.eval₂ (ev p.1) p.2 = 0}
  have hHdim : dimH H ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    apply adim9_dimH_regular_zero_set d (fun p ↦ q.eval₂ (ev p.1) p.2) H
    rintro ⟨w, s⟩ ⟨hwV, hΔw, hqs⟩
    obtain ⟨hB, -, hqa, -⟩ := hVsub hwV
    refine ⟨hqs, (adim9_poly_eval_analyticAt d q (w, s) hqa).hasStrictFDerivAt, ?_⟩
    change deriv (fun s : ℂ ↦ q.eval₂ (ev w) s) s ≠ 0
    rw [adim9_poly_deriv]
    intro h0
    apply hΔw
    rw [← hB s, hqs, h0, mul_zero, mul_zero, add_zero]
  let Gm : (Fin d → ℂ) × ℂ → (Fin n → ℂ) := fun p i ↦ (r i).eval₂ (ev p.1) p.2 / Δ p.1
  have hGm : DifferentiableOn ℂ Gm H := by
    rintro ⟨w, s⟩ ⟨hwV, hΔw, -⟩
    obtain ⟨-, hΔa, -, hra⟩ := hVsub hwV
    apply DifferentiableAt.differentiableWithinAt
    rw [differentiableAt_pi]
    intro i
    show DifferentiableAt ℂ (fun p : (Fin d → ℂ) × ℂ ↦ (r i).eval₂ (ev p.1) p.2 / Δ p.1) (w, s)
    exact ((adim9_poly_eval_analyticAt d (r i) (w, s) (hra i)).div
      (hΔa.comp_of_eq analyticAt_fst rfl) hΔw).differentiableAt
  have hW : π ⁻¹' V ∈ 𝓝 (0 : Fin n → ℂ) :=
    π.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hVopen.mem_nhds hV0)
  refine ⟨_, inter_mem (hQzero.and hcoordzero) hW, ?_⟩
  calc
    dimH _ ≤ dimH (Gm '' H) := by
      apply dimH_mono
      rintro z ⟨⟨⟨hzq, hzc⟩, hzV⟩, hzG, hzΔ⟩
      refine ⟨(π z, ℓ z), ⟨hzV, hzΔ, hzq hzG⟩, ?_⟩
      funext i
      have := hzc i hzG
      change (r i).eval₂ (ev (π z)) (ℓ z) / Δ (π z) = z i
      rw [div_eq_iff hzΔ]
      linear_combination -this
    _ ≤ dimH H := hGm.dimH_image_le
    _ ≤ _ := hHdim

theorem adim9_point_germ (n : ℕ) (A : Set (Fin n → ℂ))
    (P : Ideal (AnalyticGerm n)) (hP : P ∈ (adim2_ideal n (adim2_germ n A 0)).minimalPrimes)
    (hdim : ringKrullDim (AnalyticGerm n ⧸ P) < 1) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ A → z = 0 := by
  classical
  let I := adim2_ideal n (adim2_germ n A 0)
  let : IsLocalRing (AnalyticGerm n) := by
    apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
    intro a b hab
    rw [analyticGerm_isUnit_iff] at hab
    simp only [map_add] at hab
    by_cases ha : analyticGermValue n a = 0
    · right
      rw [analyticGerm_isUnit_iff]
      simpa [ha] using hab
    · left
      rwa [analyticGerm_isUnit_iff]
  let : P.IsPrime := hP.isPrime
  have hPm : P.IsMaximal := by
    apply (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr
    let : Ring.KrullDimLE 0 (AnalyticGerm n ⧸ P) := Ring.krullDimLE_iff.mpr <|
      le_of_not_gt (fun hpos ↦
        not_lt_of_ge ((WithBot.one_le_iff_pos _).mpr hpos) hdim)
    exact Ring.KrullDimLE.isField_of_isDomain
  have hPeq : P = IsLocalRing.maximalIdeal (AnalyticGerm n) :=
    IsLocalRing.eq_maximalIdeal hPm
  have hIP : I = P := by
    have hunique : ∀ Q ∈ I.minimalPrimes, Q = P := by
      intro Q hQ
      have hQP : Q ≤ P := hPeq.symm ▸ IsLocalRing.le_maximalIdeal hQ.isPrime.ne_top
      exact hQP.antisymm (hP.2 hQ.1 hQP)
    have hrad : I.radical = I := adim2_radical n _
    rw [← hrad, ← Ideal.sInf_minimalPrimes]
    apply le_antisymm (sInf_le hP)
    exact le_sInf fun Q hQ ↦ (hunique Q hQ).ge
  have hmax : (analyticGermMaximalIdeal n).IsMaximal := by
    apply RingHom.ker_isMaximal_of_surjective
    intro c
    exact ⟨⟨Germ.ofFun (fun _ ↦ c), fun _ ↦ c, analyticAt_const, rfl⟩, rfl⟩
  have hPval : P = analyticGermMaximalIdeal n :=
    hPeq.trans (IsLocalRing.eq_maximalIdeal hmax).symm
  have hcoord : ∀ i : Fin n, ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ A → z i = 0 := by
    intro i
    let c : AnalyticGerm n := ⟨Germ.ofFun (fun z : Fin n → ℂ ↦ z i), fun z ↦ z i,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0, rfl⟩
    have hc : c ∈ I := by
      rw [hIP, hPval]
      exact rfl
    change ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), 0 + z ∈ A → z i = 0 at hc
    simpa using hc
  filter_upwards [Filter.eventually_all.mpr hcoord] with z hz hzA
  funext i
  exact hz i hzA

theorem adim9_zeroSet_eq (n : ℕ) (rep : AnalyticGerm n → (Fin n → ℂ) → ℂ)
    (hrep : ∀ g, Germ.ofFun (rep g) = g.val) (P : Ideal (AnalyticGerm n)) :
    adim2_zeroSet n P = Germ.ofFun (fun z ↦ ∀ g ∈ adim2_generators n P, rep g z = 0) := by
  classical
  unfold adim2_zeroSet
  induction adim2_generators n P using Finset.induction_on with
  | empty => simp; rfl
  | insert g s hg ih =>
    rw [Finset.inf_insert, ih]
    have hz : adim2_zero n g = Germ.ofFun (fun z ↦ rep g z = 0) := by
      unfold adim2_zero
      rw [← hrep g]
      rfl
    rw [hz]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z ↦ by simp

private theorem adim9_sup_zeroSet_eq (n : ℕ) (rep : AnalyticGerm n → (Fin n → ℂ) → ℂ)
    (hrep : ∀ g, Germ.ofFun (rep g) = g.val) (F : Finset (Ideal (AnalyticGerm n))) :
    F.sup (adim2_zeroSet n) = Germ.ofFun (fun z ↦
      ∃ P ∈ F, ∀ g ∈ adim2_generators n P, rep g z = 0) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp; rfl
  | insert P s hP ih =>
    rw [Finset.sup_insert, ih, adim9_zeroSet_eq n rep hrep P]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z ↦ by simp

theorem adim9_span_generators (n : ℕ) (P : Ideal (AnalyticGerm n)) :
    Ideal.span (adim2_generators n P : Set (AnalyticGerm n)) = P :=
  ((isNoetherianRing_iff_ideal_fg _).mp (adim_noetherian n) P).choose_spec

private theorem adim9_mem_ideal_of_vanish (n : ℕ) (A : Set (Fin n → ℂ)) (g : AnalyticGerm n)
    (G : (Fin n → ℂ) → ℂ) (hG : Germ.ofFun G = g.val) (h : ∀ z ∈ A, G z = 0) :
    g ∈ adim2_ideal n (adim2_germ n A 0) := by
  change adim2_germ n A 0 ≤ g.val.map (· = 0)
  rw [← hG]
  apply Germ.coe_le.mpr
  exact Eventually.of_forall fun z hz ↦ h z (by simpa using hz)

private theorem adim9_local_dimH (n e : ℕ) : ∀ (A : Set (Fin (n + 1) → ℂ)),
    (∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ (0 : Fin (n + 1) → ℂ) ∈ U ∧
      ∃ s : Finset ((Fin (n + 1) → ℂ) → ℂ), (∀ f ∈ s, AnalyticOnNhd ℂ f U) ∧
        ∀ z ∈ U, (z ∈ A ↔ ∀ f ∈ s, f z = 0)) →
    (∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A 0)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) ≤ (e : WithBot ℕ∞)) →
    ∃ W ∈ 𝓝 (0 : Fin (n + 1) → ℂ), dimH (A ∩ W) ≤ ((2 * e : ℕ) : ℝ≥0∞) := by
  classical
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro A ⟨U, hU, hU0, s, hs, hAs⟩ hdim
  choose rep hrepa hrep using fun g : AnalyticGerm (n + 1) ↦ g.property
  -- away from the set
  by_cases hA0 : (0 : Fin (n + 1) → ℂ) ∉ A
  · obtain ⟨f, hf, hf0⟩ : ∃ f ∈ s, f 0 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hA0 ((hAs 0 hU0).mpr hcon)
    have hev : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), f z ≠ 0 :=
      ((hs f hf 0 hU0).continuousAt).eventually_ne hf0
    refine ⟨_, inter_mem hev (hU.mem_nhds hU0), ?_⟩
    have hempty : A ∩ ({z | f z ≠ 0} ∩ U) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hzA hfz hzU
      exact hfz ((hAs z hzU).mp hzA f hf)
    rw [hempty, dimH_empty]
    exact bot_le
  push Not at hA0
  -- a zero-dimensional component makes the germ a point
  by_cases hpt : ∃ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A 0)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) < 1
  · obtain ⟨P, hP, hlt⟩ := hpt
    refine ⟨_, adim9_point_germ (n + 1) A P hP hlt, ?_⟩
    calc
      dimH (A ∩ {z | z ∈ A → z = 0}) ≤ dimH ({0} : Set (Fin (n + 1) → ℂ)) :=
        dimH_mono fun z hz ↦ hz.2 hz.1
      _ = 0 := dimH_singleton _
      _ ≤ _ := bot_le
  push Not at hpt
  -- component comparison
  let m := s.card
  let f : Fin m → (Fin (n + 1) → ℂ) → ℂ := fun j ↦ (s.equivFin.symm j).val
  have hf : ∀ j, AnalyticOnNhd ℂ (f j) U := fun j ↦ hs _ (s.equivFin.symm j).property
  have hAf : ∀ z ∈ U, (z ∈ A ↔ ∀ j, f j z = 0) := by
    intro z hz
    rw [hAs z hz]
    constructor
    · intro h j
      exact h _ (s.equivFin.symm j).property
    · intro h g hg
      have := h (s.equivFin ⟨g, hg⟩)
      simpa [f] using this
  obtain ⟨F, hF, hcover, hcomp⟩ :=
    adim7_component_comparison n A 0 hA0 U hU hU0 m f hf hAf hpt
  rw [adim9_sup_zeroSet_eq (n + 1) rep hrep F] at hcover
  have hcov : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), z ∈ A →
      ∃ P ∈ F, ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0 := by
    have h := Germ.coe_eq.mp hcover
    filter_upwards [h] with z hz hzA
    have : (0 : Fin (n + 1) → ℂ) + z ∈ A := by simpa using hzA
    exact (show _ = _ from hz) ▸ this
  -- each component has small dimension near the origin
  have hpiece : ∀ P ∈ F, ∃ W ∈ 𝓝 (0 : Fin (n + 1) → ℂ),
      dimH ({z | ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0} ∩ W) ≤
        ((2 * e : ℕ) : ℝ≥0∞) := by
    intro P hPF
    have hPmin : P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A 0)).minimalPrimes := by
      rw [← hF]
      exact hPF
    have hPprime : P.IsPrime := hPmin.isPrime
    obtain ⟨-, d, π, θ, hd1, -, hfin, hinj, hcompat, hdimP⟩ := hcomp P hPF
    have hde : d ≤ e := by
      have h := hdim P hPmin
      rw [hdimP] at h
      exact_mod_cast h
    set Gs := adim2_generators (n + 1) P with hGs
    obtain ⟨δ, Δ, hδ, hΔ, hΔrep, W₁, hW₁, hW₁dim⟩ :=
      adim9_off_discriminant_dimH (n + 1) d P hPprime π θ hfin hinj hcompat Gs
        (adim9_span_generators (n + 1) P) rep hrep
    -- an open neighbourhood where the equations are analytic
    have hΔπ : AnalyticAt ℂ (fun z ↦ Δ (π z)) (0 : Fin (n + 1) → ℂ) :=
      hΔ.comp_of_eq (π.analyticAt 0) (map_zero π)
    have hnear : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ),
        AnalyticAt ℂ (fun z ↦ Δ (π z)) z ∧ ∀ g ∈ Gs, AnalyticAt ℂ (rep g) z := by
      refine hΔπ.eventually_analyticAt.and ?_
      rw [Finset.eventually_all]
      exact fun g _ ↦ (hrepa g).eventually_analyticAt
    obtain ⟨U₀, hU₀sub, hU₀, hU₀0⟩ := mem_nhds_iff.mp hnear
    let D : Set (Fin (n + 1) → ℂ) :=
      {z | z ∈ U₀ ∧ (∀ g ∈ Gs, rep g z = 0) ∧ Δ (π z) = 0}
    let bΔ : AnalyticGerm (n + 1) := ⟨Germ.ofFun (fun z ↦ Δ (π z)), _, hΔπ, rfl⟩
    have hθδ : θ δ = Ideal.Quotient.mk P bΔ := hcompat δ Δ hΔ hΔrep bΔ rfl
    have hbΔP : bΔ ∉ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hθδ]
      intro h0
      exact hδ (hinj (h0.trans (map_zero θ).symm))
    have hPD : P ≤ adim2_ideal (n + 1) (adim2_germ (n + 1) D 0) := by
      rw [← adim9_span_generators (n + 1) P, Ideal.span_le]
      intro g hg
      exact adim9_mem_ideal_of_vanish (n + 1) D g (rep g) (hrep g)
        (fun z hz ↦ hz.2.1 g hg)
    have hbΔD : bΔ ∈ adim2_ideal (n + 1) (adim2_germ (n + 1) D 0) :=
      adim9_mem_ideal_of_vanish (n + 1) D bΔ _ rfl (fun z hz ↦ hz.2.2)
    have hDdim : ∀ Q ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) D 0)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ Q) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
      intro Q hQ
      apply adim9_le_pred_of_succ_le
      rw [Nat.sub_add_cancel hd1, ← hdimP]
      exact adim9_krullDim_drop P Q (hPD.trans hQ.1.2) bΔ hbΔP (hQ.1.2 hbΔD)
    have hDloc : ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ (0 : Fin (n + 1) → ℂ) ∈ U ∧
        ∃ s : Finset ((Fin (n + 1) → ℂ) → ℂ), (∀ f ∈ s, AnalyticOnNhd ℂ f U) ∧
          ∀ z ∈ U, (z ∈ D ↔ ∀ f ∈ s, f z = 0) := by
      refine ⟨U₀, hU₀, hU₀0, insert (fun z ↦ Δ (π z)) (Gs.image rep), ?_, ?_⟩
      · intro φ hφ z hz
        rcases Finset.mem_insert.mp hφ with rfl | hφ
        · exact (hU₀sub hz).1
        · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hφ
          exact (hU₀sub hz).2 g hg
      · intro z hz
        simp only [D, Finset.forall_mem_insert, Finset.forall_mem_image, mem_ofPred_eq]
        tauto
    obtain ⟨W₂, hW₂, hW₂dim⟩ := ih (d - 1) (by omega) D hDloc hDdim
    refine ⟨W₁ ∩ W₂ ∩ U₀, inter_mem (inter_mem hW₁ hW₂) (hU₀.mem_nhds hU₀0), ?_⟩
    calc
      dimH ({z | ∀ g ∈ Gs, rep g z = 0} ∩ (W₁ ∩ W₂ ∩ U₀)) ≤
          dimH ({z | z ∈ W₁ ∧ (∀ g ∈ Gs, rep g z = 0) ∧ Δ (π z) ≠ 0} ∪ D ∩ W₂) := by
        apply dimH_mono
        rintro z ⟨hzG, ⟨hz₁, hz₂⟩, hz₀⟩
        by_cases hzΔ : Δ (π z) = 0
        · exact Or.inr ⟨⟨hz₀, hzG, hzΔ⟩, hz₂⟩
        · exact Or.inl ⟨hz₁, hzG, hzΔ⟩
      _ = max (dimH {z | z ∈ W₁ ∧ (∀ g ∈ Gs, rep g z = 0) ∧ Δ (π z) ≠ 0})
          (dimH (D ∩ W₂)) := dimH_union _ _
      _ ≤ ((2 * e : ℕ) : ℝ≥0∞) := by
        apply max_le
        · exact hW₁dim.trans (by exact_mod_cast (by omega : 2 * d ≤ 2 * e))
        · exact hW₂dim.trans (by exact_mod_cast (by omega : 2 * (d - 1) ≤ 2 * e))
  choose! W hW hWdim using hpiece
  refine ⟨(⋂ P ∈ F, W P) ∩ {z | z ∈ A → ∃ P ∈ F, ∀ g ∈ adim2_generators (n + 1) P,
      rep g z = 0}, inter_mem ((Filter.biInter_finset_mem F).mpr hW) hcov, ?_⟩
  calc
    dimH (A ∩ ((⋂ P ∈ F, W P) ∩ {z | z ∈ A → ∃ P ∈ F,
        ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0})) ≤
        dimH (⋃ P ∈ (F : Set (Ideal (AnalyticGerm (n + 1)))),
          {z | ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0} ∩ W P) := by
      apply dimH_mono
      rintro z ⟨hzA, hzW, hzc⟩
      obtain ⟨P, hPF, hzP⟩ := hzc hzA
      exact mem_biUnion (Finset.mem_coe.mpr hPF) ⟨hzP, mem_iInter₂.mp hzW P hPF⟩
    _ = ⨆ P ∈ (F : Set (Ideal (AnalyticGerm (n + 1)))),
        dimH ({z | ∀ g ∈ adim2_generators (n + 1) P, rep g z = 0} ∩ W P) :=
      dimH_bUnion F.countable_toSet _
    _ ≤ _ := iSup₂_le fun P hP ↦ hWdim P hP

theorem adim9_analytic_dimH_le (n e : ℕ) (A : Set (Fin (n + 1) → ℂ))
    (hloc : ∀ x ∈ A, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ A ↔ ∀ j, f j z = 0))
    (hbound : ∀ x ∈ A,
        ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A x)).minimalPrimes,
          ringKrullDim (AnalyticGerm (n + 1) ⧸ P) ≤ (e : WithBot ℕ∞)) :
    dimH A ≤ ((2 * e : ℕ) : ℝ≥0∞) := by
  classical
  apply adim9_dimH_le_of_local
  intro x hx
  obtain ⟨U, hU, hxU, m, f, hf, hCf⟩ := hloc x hx
  let A' : Set (Fin (n + 1) → ℂ) := {z | x + z ∈ A}
  have htrans : Continuous (fun z : Fin (n + 1) → ℂ ↦ x + z) := continuous_const.add continuous_id
  have hAloc : ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ (0 : Fin (n + 1) → ℂ) ∈ U ∧
      ∃ s : Finset ((Fin (n + 1) → ℂ) → ℂ), (∀ f ∈ s, AnalyticOnNhd ℂ f U) ∧
        ∀ z ∈ U, (z ∈ A' ↔ ∀ f ∈ s, f z = 0) := by
    refine ⟨(fun z ↦ x + z) ⁻¹' U, hU.preimage htrans, by simpa using hxU,
      Finset.univ.image (fun j z ↦ f j (x + z)), ?_, ?_⟩
    · intro φ hφ z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hφ
      exact (hf j (x + z) hz).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
    · intro z hz
      simp only [A', mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff]
      exact hCf (x + z) hz
  have hgerm : adim2_germ (n + 1) A' 0 = adim2_germ (n + 1) A x := by
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z ↦ by simp [A']
  obtain ⟨W, hW, hWdim⟩ := adim9_local_dimH n e A' hAloc (by rw [hgerm]; exact hbound x hx)
  refine ⟨(fun y ↦ y - x) ⁻¹' W,
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hW), ?_⟩
  have himg : A ∩ (fun y ↦ y - x) ⁻¹' W = (fun z ↦ x + z) '' (A' ∩ W) := by
    ext y
    constructor
    · rintro ⟨hyC, hyW⟩
      exact ⟨y - x, ⟨by simpa [A'] using hyC, hyW⟩, by simp⟩
    · rintro ⟨z, ⟨hzA, hzW⟩, rfl⟩
      exact ⟨hzA, by simpa using hzW⟩
  have hiso : Isometry (fun z : Fin (n + 1) → ℂ ↦ x + z) := (IsometryEquiv.addLeft x).isometry
  rw [himg, hiso.dimH_image]
  exact hWdim

theorem adim9_cone_dimH_le (n r : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (hbound : ∀ x ∈ C,
        ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
          ringKrullDim (AnalyticGerm (n + 1) ⧸ P) ≤ ((r + 1 : ℕ) : WithBot ℕ∞)) :
    dimH (insert 0 C) ≤ ((2 * (r + 1) : ℕ) : ℝ≥0∞) := by
  have hC := adim9_analytic_dimH_le n (r + 1) C (fun x hx ↦ by
    obtain ⟨U, hU, hxU, -, h⟩ := hloc x hx
    exact ⟨U, hU, hxU, h⟩) hbound
  rw [insert_eq, dimH_union, dimH_singleton]
  exact max_le bot_le hC

private theorem adim9_volume_zero_of_dimH_lt (m : ℕ) (S : Set (Fin m → ℂ))
    (h : dimH S < ((2 * m : ℕ) : ℝ≥0∞)) : MeasureTheory.volume S = 0 := by
  let e : (Fin m → ℂ) ≃L[ℝ] (Fin (2 * m) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [adim9_finrank_real_pi, Module.finrank_fin_fun])
  have h₀ : μH[(((2 * m : ℕ) : ℝ≥0) : ℝ)] (e '' S) = 0 :=
    hausdorffMeasure_of_dimH_lt (by rw [e.dimH_image]; exact_mod_cast h)
  have hpi : (μH[(((2 * m : ℕ) : ℝ≥0) : ℝ)] : MeasureTheory.Measure (Fin (2 * m) → ℝ)) =
      MeasureTheory.volume := by
    have := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin (2 * m))
    simp only [Fintype.card_fin] at this
    simpa using this
  have h₁ : MeasureTheory.volume (e '' S) = 0 := by rw [← hpi]; exact h₀
  let μ : MeasureTheory.Measure (Fin m → ℂ) := MeasureTheory.Measure.map e.symm MeasureTheory.volume
  have hμ : μ.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map _
  have hμS : μ S = 0 := by
    have heq : μ = MeasureTheory.Measure.map e.symm.toHomeomorph.toMeasurableEquiv
        MeasureTheory.volume := rfl
    rw [heq, MeasurableEquiv.map_apply]
    convert h₁ using 2
    exact (e.toEquiv.image_eq_preimage_symm S).symm
  rw [MeasureTheory.Measure.isAddLeftInvariant_eq_smul MeasureTheory.volume μ]
  simp [hμS]

/-- A linear image of an analytic set whose germ components have dimension at most `e`
has Hausdorff dimension at most `2e`. When `e < m` it is Lebesgue null in `ℂ^m`, so its
complement is dense.
Source: Chirka, Complex Analytic Sets, §§3--4, local parametrization and dimension;
Falconer, Fractal Geometry, Corollary 2.4, Lipschitz images and Hausdorff dimension. -/
theorem adim9_analytic_linear_image_null (n e m : ℕ) (he : e < m)
    (A : Set (Fin (n + 1) → ℂ))
    (hloc : ∀ x ∈ A, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      ∃ (k : ℕ) (f : Fin k → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ A ↔ ∀ j, f j z = 0))
    (hbound : ∀ x ∈ A,
        ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) A x)).minimalPrimes,
          ringKrullDim (AnalyticGerm (n + 1) ⧸ P) ≤ (e : WithBot ℕ∞))
    (L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin m → ℂ)) :
    dimH (L '' A) ≤ ((2 * e : ℕ) : ℝ≥0∞) ∧ MeasureTheory.volume (L '' A) = 0 ∧
      Dense (L '' A)ᶜ := by
  have hdim : dimH (L '' A) ≤ ((2 * e : ℕ) : ℝ≥0∞) :=
    (L.lipschitzWith.dimH_image_le A).trans (adim9_analytic_dimH_le n e A hloc hbound)
  have hlt : dimH (L '' A) < ((2 * m : ℕ) : ℝ≥0∞) :=
    hdim.trans_lt (by exact_mod_cast (by omega : 2 * e < 2 * m))
  refine ⟨hdim, adim9_volume_zero_of_dimH_lt m _ hlt, ?_⟩
  apply dense_compl_of_dimH_lt_finrank
  rwa [adim9_finrank_real_pi]

/-- The target dimension is the attained maximum of the local component dimensions.
The projection is defined on the whole cone, including its vertex.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Chapter 1 §3,
proof of Chow's theorem by linear projection of a homogeneous cone;
Chirka, Complex Analytic Sets, §§3--4, dimension and generic projections. -/
theorem adim9_cone_finite_projection_aux (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C) (hne : C.Nonempty)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0)) :
    ∃ r : ℕ, r ≤ n ∧
      (∀ x ∈ C,
        ∀ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
          ringKrullDim (AnalyticGerm (n + 1) ⧸ P) ≤ ((r + 1 : ℕ) : WithBot ℕ∞)) ∧
      (∃ x ∈ C, ∃ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = ((r + 1 : ℕ) : WithBot ℕ∞)) ∧
      ∃ L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ),
        Function.Surjective L ∧
        IsProperMap (fun z : {z : Fin (n + 1) → ℂ // z ∈ insert 0 C} ↦ L z.val) ∧
        (∀ w, {z : Fin (n + 1) → ℂ | z ∈ insert 0 C ∧ L z = w}.Finite) ∧
        (L ⁻¹' {0}) ∩ insert 0 C = {0} := by
  obtain ⟨r, hr, hle, hatt⟩ :=
    adim9_cone_dimension_maximum n C hzero hne hclosed hscale hloc
  obtain ⟨K, hK, hKC⟩ := adim9_center_of_dimH (n + 1) (r + 1) (by omega) C hzero hscale
    (adim9_cone_dimH_le n r C hloc hle)
  obtain ⟨L, hsurj, hcentral⟩ := adim9_projection_of_disjoint_center (n + 1) (r + 1) C K hK hKC
  have hproper := adim9_cone_proper_of_central (n + 1) (r + 1) C hzero hne hclosed hscale L hcentral
  exact ⟨r, hr, hle, hatt, L, hsurj, hproper,
    adim9_cone_finite_fibres_of_proper (n + 1) (r + 1) C hloc L hproper hcentral, hcentral⟩

/-- Local irreducible components of a punctured analytic cone have an attained
dimension in the ambient range.
Source: Gunning--Rossi, III.B--C, local parametrization and dimension. -/
theorem adim9_component_dimension_exists_aux (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (x : Fin (n + 1) → ℂ) (hx : x ∈ C)
    (P : Ideal (AnalyticGerm (n + 1)))
    (hP : P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ n + 1 ∧
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞) := by
  obtain ⟨U, hU, hxU, -, m, f, hf, hC⟩ := hloc x hx
  have hdim := adim3_cone_lower_bound n C hzero hclosed hscale hloc
  obtain ⟨F, hF, -, hcomponents⟩ :=
    adim7_component_comparison n C x hx U hU hxU m f hf hC (hdim x hx)
  have hPF : P ∈ F := by
    rw [← Finset.mem_coe, hF]
    exact hP
  obtain ⟨-, d, -, -, hdpos, hdle, -, -, -, hdeq⟩ := hcomponents P hPF
  exact ⟨d, hdpos, hdle, hdeq⟩

/-- Only finitely many dimensions occur among the local irreducible components
of a punctured analytic cone.
Source: Gunning--Rossi, III.B--C, local dimension. -/
theorem adim9_component_dimensions_finite_aux (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0)) :
    {d : ℕ | ∃ x ∈ C,
      ∃ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
        ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞)}.Finite := by
  apply (Set.finite_Icc 1 (n + 1)).subset
  rintro d ⟨x, hx, P, hP, hd⟩
  obtain ⟨e, hepos, hele, he⟩ :=
    adim9_component_dimension_exists_aux n C hzero hclosed hscale hloc x hx P hP
  have hed : e = d := by
    exact_mod_cast he.symm.trans hd
  simpa [hed] using And.intro hepos hele

/-- The points where at least one local irreducible component has the given dimension.
Source: Gunning--Rossi, III.B--C, local irreducible components and dimension. -/
def adim9_componentDimensionPart (n : ℕ) (C : Set (Fin (n + 1) → ℂ))
    (d : ℕ) : Set (Fin (n + 1) → ℂ) :=
  {x | x ∈ C ∧
    ∃ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
      ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞)}

theorem adim9_mem_componentDimensionPart_iff (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ)) (d : ℕ) (x : Fin (n + 1) → ℂ) :
    x ∈ adim9_componentDimensionPart n C d ↔
      x ∈ C ∧
        ∃ P ∈ (adim2_ideal (n + 1) (adim2_germ (n + 1) C x)).minimalPrimes,
          ringKrullDim (AnalyticGerm (n + 1) ⧸ P) = (d : WithBot ℕ∞) := by
  rfl

theorem adim9_componentDimensionPart_subset (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ)) (d : ℕ) :
    adim9_componentDimensionPart n C d ⊆ C := by
  intro x hx
  exact hx.1

theorem adim9_zero_not_mem_componentDimensionPart (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ)) (hzero : (0 : Fin (n + 1) → ℂ) ∉ C)
    (d : ℕ) :
    (0 : Fin (n + 1) → ℂ) ∉ adim9_componentDimensionPart n C d := by
  exact fun h ↦ hzero h.1

theorem adim9_nonempty_componentDimensionParts_finite (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0)) :
    {d : ℕ | (adim9_componentDimensionPart n C d).Nonempty}.Finite := by
  apply (adim9_component_dimensions_finite_aux n C hzero hclosed hscale hloc).subset
  rintro d ⟨x, hx⟩
  exact ⟨x, hx.1, hx.2⟩

theorem adim9_nonempty_componentDimensionPart_bounds (n : ℕ)
    (C : Set (Fin (n + 1) → ℂ))
    (hzero : (0 : Fin (n + 1) → ℂ) ∉ C)
    (hclosed : IsClosed {z : {z : Fin (n + 1) → ℂ // z ≠ 0} | z.val ∈ C})
    (hscale : ∀ (t : ℂ), t ≠ 0 → ∀ z ∈ C, t • z ∈ C)
    (hloc : ∀ x ∈ C, ∃ U : Set (Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      U ⊆ {z | z ≠ 0} ∧ ∃ (m : ℕ) (f : Fin m → (Fin (n + 1) → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (f j) U) ∧
        ∀ z ∈ U, (z ∈ C ↔ ∀ j, f j z = 0))
    (d : ℕ) (hd : (adim9_componentDimensionPart n C d).Nonempty) :
    1 ≤ d ∧ d ≤ n + 1 := by
  obtain ⟨x, hxC, P, hP, hdim⟩ := hd
  obtain ⟨e, hepos, hele, hedim⟩ :=
    adim9_component_dimension_exists_aux n C hzero hclosed hscale hloc x hxC P hP
  have hed : e = d := by
    exact_mod_cast hedim.symm.trans hdim
  simpa [hed] using And.intro hepos hele

theorem adim9b_dimH_le_of_local {X : Type*} [EMetricSpace X] [SecondCountableTopology X]
    (S : Set X) (a : ℝ≥0∞) (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, dimH (S ∩ U) ≤ a) :
    dimH S ≤ a := by
  choose! U hU hdim using h
  obtain ⟨t, hts, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x ↦ S ∩ U x) (s := S) (fun x hx ↦ inter_mem_nhdsWithin S (hU x hx))
  calc
    dimH S ≤ dimH (⋃ x ∈ t, S ∩ U x) := dimH_mono hcover
    _ = ⨆ x ∈ t, dimH (S ∩ U x) := dimH_bUnion htc _
    _ ≤ a := iSup₂_le fun x hx ↦ hdim x (hts hx)

theorem adim9b_dimH_le_of_approximatesLinearOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {f' : E ≃L[ℂ] F} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f (f' : E →L[ℂ] F) s c)
    (hc : Subsingleton E ∨ c < ‖(f'.symm : F →L[ℂ] E)‖₊⁻¹) (t : Set E) (hts : t ⊆ s) :
    dimH t ≤ dimH (f '' t) := by
  have hanti := hf.antilipschitzWith hc
  have h := hanti.le_dimH_image {p : s | p.val ∈ t}
  have hval : Subtype.val '' {p : s | p.val ∈ t} = t := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hx
      exact ⟨⟨x, hts hx⟩, hx, rfl⟩
  have himg : s.domRestrict f '' {p : s | p.val ∈ t} = f '' t := by
    conv_rhs => rw [← hval, image_image]
    rfl
  calc
    dimH t = dimH {p : s | p.val ∈ t} := by
      rw [← (isometry_subtype_coe (s := s)).dimH_image, hval]
    _ ≤ dimH (s.domRestrict f '' {p : s | p.val ∈ t}) := h
    _ = dimH (f '' t) := by rw [himg]

theorem adim9b_finrank_real_pi (d : ℕ) : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
  simp [finrank_real_of_complex]

theorem adim9b_dimH_regular_zero_set (d : ℕ) (F : (Fin d → ℂ) × ℂ → ℂ)
    (H : Set ((Fin d → ℂ) × ℂ))
    (hH : ∀ p ∈ H, F p = 0 ∧ HasStrictFDerivAt F (fderiv ℂ F p) p ∧
      deriv (fun t ↦ F (p.1, t)) p.2 ≠ 0) :
    dimH H ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
  apply adim9b_dimH_le_of_local
  intro p hp
  obtain ⟨_, hF, hD⟩ := hH p hp
  set A := fderiv ℂ F p with hA
  set b := A (0, 1) with hbdef
  have hb : b ≠ 0 := by
    have h1 : HasDerivAt (fun t : ℂ ↦ ((p.1, t) : (Fin d → ℂ) × ℂ)) ((0 : Fin d → ℂ), (1 : ℂ)) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := hF.hasFDerivAt.comp_hasDerivAt p.2 h1
    have h3 : deriv (fun t ↦ F (p.1, t)) p.2 = b := h2.deriv
    rwa [h3] at hD
  have hsplit : ∀ u : Fin d → ℂ, ∀ s : ℂ, A (u, s) = A (u, 0) + s * b := by
    intro u s
    have : ((u, s) : (Fin d → ℂ) × ℂ) = (u, 0) + s • ((0 : Fin d → ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  let f₁ : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).prod A
  let f₂ : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).prod (b⁻¹ • (ContinuousLinearMap.snd ℂ _ _ -
      (A.comp (ContinuousLinearMap.inl ℂ _ _)).comp (ContinuousLinearMap.fst ℂ _ _)))
  have h21 : ∀ q, f₂ (f₁ q) = q := by
    intro q
    obtain ⟨u, s⟩ := q
    simp only [f₁, f₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit u s]
    ext
    · rfl
    · simp only
      field_simp
      ring
  have h12 : ∀ q, f₁ (f₂ q) = q := by
    intro q
    obtain ⟨u, y⟩ := q
    simp only [f₁, f₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit]
    ext
    · rfl
    · simp only
      field_simp
      ring
  let Φ' := ContinuousLinearEquiv.equivOfInverse f₁ f₂ h21 h12
  let Φ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun q ↦ (q.1, F q)
  have hΦ : HasStrictFDerivAt Φ (Φ' : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) p :=
    hasStrictFDerivAt_fst.prodMk hF
  set N := ‖(Φ'.symm : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ))‖₊ with hN
  have hN0 : N ≠ 0 := by
    intro h0
    have h := congrArg (fun T : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) ↦
      T ((0 : Fin d → ℂ), (1 : ℂ))) (nnnorm_eq_zero.mp h0)
    simp only [ContinuousLinearEquiv.coe_coe] at h
    have := congrArg Prod.snd (Φ'.symm.injective (h.trans (map_zero Φ'.symm).symm))
    simp at this
  have hcpos : 0 < N⁻¹ / 2 := by
    apply div_pos (inv_pos.mpr (pos_iff_ne_zero.mpr hN0)) two_pos
  obtain ⟨s, hs, happrox⟩ := hΦ.approximates_deriv_on_nhds (Or.inr hcpos)
  refine ⟨s, hs, ?_⟩
  calc
    dimH (H ∩ s) ≤ dimH (Φ '' (H ∩ s)) :=
      adim9b_dimH_le_of_approximatesLinearOn happrox
        (Or.inr (NNReal.half_lt_self (inv_pos.mpr (pos_iff_ne_zero.mpr hN0)).ne')) _
        inter_subset_right
    _ ≤ dimH (range (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ℂ)) := by
      apply dimH_mono
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q.1, by simp [Φ, (hH q hq.1).1]⟩
    _ ≤ Module.finrank ℝ (Fin d → ℂ) :=
      (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ℂ).differentiable.dimH_range_le
    _ = ((2 * d : ℕ) : ℝ≥0∞) := by rw [adim9b_finrank_real_pi]

theorem adim9b_krullDim_drop {R : Type*} [CommRing R] (P Q : Ideal R) [P.IsPrime]
    (hPQ : P ≤ Q) (b : R) (hbP : b ∉ P) (hbQ : b ∈ Q) :
    ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim (R ⧸ P) := by
  have hb : Ideal.Quotient.mk P b ∈ nonZeroDivisors (R ⧸ P) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem])
  let f : (R ⧸ P) ⧸ Ideal.span {Ideal.Quotient.mk P b} →+* R ⧸ Q :=
    Ideal.Quotient.lift _ (Ideal.Quotient.factor hPQ) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hbQ, mul_zero])
  have hf : Function.Surjective f :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ (Ideal.Quotient.factor_surjective hPQ)
  calc
    ringKrullDim (R ⧸ Q) + 1 ≤
        ringKrullDim ((R ⧸ P) ⧸ Ideal.span {Ideal.Quotient.mk P b}) + 1 := by
      gcongr
      exact ringKrullDim_le_of_surjective f hf
    _ ≤ ringKrullDim (R ⧸ P) := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hb

theorem adim9b_le_pred_of_succ_le (x : WithBot ℕ∞) (d : ℕ) (h : x + 1 ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) :
    x ≤ (d : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ + 1 : ℕ∞) : WithBot ℕ∞) ≤ (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := h
      rw [WithBot.coe_le_coe] at h'
      simp at h'
    | coe k =>
      have : k + 1 ≤ d + 1 := by exact_mod_cast h
      exact_mod_cast (by omega : k ≤ d)

theorem adim9b_vanish_of_mem_span (n : ℕ) (G : Finset (AnalyticGerm n))
    (rep : AnalyticGerm n → (Fin n → ℂ) → ℂ) (hrep : ∀ g, Germ.ofFun (rep g) = g.val)
    (b : AnalyticGerm n) (hb : b ∈ Ideal.span (G : Set (AnalyticGerm n)))
    (B : (Fin n → ℂ) → ℂ) (hB : Germ.ofFun B = b.val) :
    ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (∀ g ∈ G, rep g z = 0) → B z = 0 := by
  classical
  obtain ⟨f, -, hsum⟩ := Submodule.mem_span_finset.mp hb
  have hval : b.val = Germ.ofFun (fun z ↦ ∑ g ∈ G, rep (f g) z * rep g z) := by
    rw [← hsum]
    change (analyticGermSubring n).subtype (∑ g ∈ G, f g • g) = _
    rw [map_sum]
    simp only [smul_eq_mul, map_mul, Subring.subtype_apply, ← hrep]
    change (∑ g ∈ G, Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (rep (f g)) *
      Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (rep g)) = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) _
    simp only [← map_mul, ← map_sum]
    congr 1
    funext z
    simp [Finset.sum_apply]
  have heq : B =ᶠ[𝓝 (0 : Fin n → ℂ)] fun z ↦ ∑ g ∈ G, rep (f g) z * rep g z :=
    Germ.coe_eq.mp (hB.trans hval)
  filter_upwards [heq] with z hz hzero
  rw [hz]
  exact Finset.sum_eq_zero fun g hg ↦ by rw [hzero g hg, mul_zero]

end HodgeLean.Foundations
end
