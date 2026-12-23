module

public import Mathlib.Algebra.Module.ZLattice.Basic

import Mathlib.Algebra.Order.Round
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! # Proofs for local continuation of a full kernel basis -/

public section

open Filter
open scoped Topology

namespace HodgeLean.Foundations.Library.Families


open Module
open scoped BigOperators

private theorem eventually_kernel_frame_det_ne_zero
    {B V ι : Type*} [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] [DecidableEq ι] {b₀ : B} (e : Basis ι ℝ V) (s : ι → B → V)
    (hs : ∀ i, ContinuousAt (s i) b₀) (hs₀ : ∀ i, s i b₀ = e i) :
    ∀ᶠ b in 𝓝 b₀, e.det (fun i ↦ s i b) ≠ 0 := by
  have hmatrix : ContinuousAt (fun b ↦ e.toMatrix (fun i ↦ s i b)) b₀ := by
    change ContinuousAt (fun b : B ↦ fun i j ↦ e.toMatrix (fun k ↦ s k b) i j) b₀
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    simp only [Basis.toMatrix_apply]
    have hrepr : ContinuousAt (fun v : V ↦ e.equivFunL v i) (s j b₀) :=
      (continuousAt_apply i (e.equivFunL (s j b₀))).comp e.equivFunL.continuous.continuousAt
    have hcoord (v : V) : e.equivFunL v i = e.repr v i := by
      change e.equivFun v i = e.repr v i
      rw [Basis.equivFun_apply]
    simpa only [Function.comp_def, hcoord] using hrepr.comp (hs j)
  have hdet : ContinuousAt (fun A : Matrix ι ι ℝ ↦ A.det)
      (e.toMatrix (fun i ↦ s i b₀)) :=
    (continuous_id.matrix_det :
      Continuous fun A : Matrix ι ι ℝ ↦ (id A).det).continuousAt
  have hne : e.det (fun i ↦ s i b₀) ≠ 0 := by
    rw [show (fun i ↦ s i b₀) = e from funext hs₀, Basis.det_self]
    exact one_ne_zero
  rw [Basis.det_apply] at hne
  have hcontDet : ContinuousAt (fun b ↦ (e.toMatrix (fun i ↦ s i b)).det) b₀ :=
    ContinuousAt.comp (f := fun b ↦ e.toMatrix (fun i ↦ s i b)) (x := b₀) hdet hmatrix
  simpa only [Basis.det_apply] using hcontDet.eventually_ne hne

private theorem kernel_box_centre_eq_zero
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {L : Submodule ℤ V} (β : Basis ι ℤ L) (e : Basis ι ℝ V)
    (he : ∀ i, e i = (β i : V)) {c : ι → ℝ}
    (hc : ∀ i, c i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hL : (∑ i, c i • e i) ∈ L) :
    (∑ i, c i • e i) = 0 := by
  let v : L := ⟨∑ i, c i • e i, hL⟩
  let n : ι → ℤ := β.repr v
  have hsum : (∑ i, (n i : ℝ) • e i) = (v : V) := by
    have hv := congrArg (fun x : L ↦ (x : V)) (β.sum_repr v)
    simpa only [n, he, Int.cast_smul_eq_zsmul, Submodule.coe_sum, Submodule.coe_smul] using hv
  have hcast : (fun i ↦ (n i : ℝ)) = c := e.equivFun.symm.injective (by
    simpa only [Basis.equivFun_symm_apply] using hsum)
  have hn (i : ι) : n i = 0 := by
    have hi : (n i : ℝ) = c i := congrFun hcast i
    obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp (hc i)
    have hneg : (-1 : ℝ) < (n i : ℝ) := by
      rw [hi]
      linarith
    have hpos : (n i : ℝ) < 1 := by
      rw [hi]
      linarith
    have hnlo : (-1 : ℤ) < n i := by exact_mod_cast hneg
    have hnhi : n i < 1 := by exact_mod_cast hpos
    omega
  have hc₀ (i : ι) : c i = 0 := by
    rw [← congrFun hcast i, hn i, Int.cast_zero]
  simp only [hc₀, zero_smul, Finset.sum_const_zero]

private theorem eventually_kernel_box_eq_zero
    {B V ι : Type*} [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] {b₀ : B} (K : B → Submodule ℤ V)
    (β : Basis ι ℤ (K b₀)) (e : Basis ι ℝ V) (he : ∀ i, e i = (β i : V))
    (hclosed : IsClosed {p : B × V | p.2 ∈ K p.1})
    (hzero : ∀ᶠ p : B × V in 𝓝 (b₀, (0 : V)), p.2 ∈ K p.1 → p.2 = 0)
    (s : ι → B → V) (hs : ∀ i, ContinuousAt (s i) b₀) (hs₀ : ∀ i, s i b₀ = e i) :
    ∀ᶠ b in 𝓝 b₀, ∀ c : ι → ℝ, (∀ i, c i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) →
      (∑ i, c i • s i b) ∈ K b → (∑ i, c i • s i b) = 0 := by
  let box : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let H (p : B × (ι → ℝ)) : B × V := (p.1, ∑ i, p.2 i • s i p.1)
  have hH (c : ι → ℝ) : ContinuousAt H (b₀, c) := by
    have hcoeff (i : ι) : ContinuousAt (fun p : B × (ι → ℝ) ↦ p.2 i) (b₀, c) :=
      ContinuousAt.comp (f := Prod.snd) (g := fun x : ι → ℝ ↦ x i) (x := (b₀, c))
        (continuousAt_apply i c) continuous_snd.continuousAt
    have hsection (i : ι) : ContinuousAt (fun p : B × (ι → ℝ) ↦ s i p.1) (b₀, c) :=
      ContinuousAt.comp (f := Prod.fst) (g := s i) (x := (b₀, c)) (hs i)
        continuous_fst.continuousAt
    have hsum : ContinuousAt (fun p : B × (ι → ℝ) ↦ ∑ i, p.2 i • s i p.1) (b₀, c) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ ((hcoeff i).smul (hsection i)).tendsto
    exact (continuous_fst.continuousAt :
      ContinuousAt (Prod.fst : B × (ι → ℝ) → B) (b₀, c)).prodMk hsum
  have hcompact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  -- At a central box point, either zero isolation or closedness gives a neighbourhood.
  have hlocal : ∀ c ∈ box, ∀ᶠ p : B × (ι → ℝ) in 𝓝 (b₀, c),
      (H p).2 ∈ K p.1 → (H p).2 = 0 := by
    intro c hc
    have hbound (i : ι) : c i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      Set.mem_pi.mp hc i (Set.mem_univ i)
    by_cases hmem : (H (b₀, c)).2 ∈ K b₀
    · have hsum : (∑ i, c i • e i) ∈ K b₀ := by
        simpa only [H, hs₀] using hmem
      have hcentre : H (b₀, c) = (b₀, 0) := by
        refine Prod.ext rfl ?_
        simpa only [H, hs₀] using kernel_box_centre_eq_zero β e he hbound hsum
      have ht := (hH c).tendsto
      rw [hcentre] at ht
      exact ht.eventually hzero
    · have havoid : ∀ᶠ p : B × V in 𝓝 (H (b₀, c)),
          p ∈ {q : B × V | q.2 ∈ K q.1}ᶜ := hclosed.isOpen_compl.mem_nhds hmem
      filter_upwards [(hH c).tendsto.eventually havoid] with p hp h
      exact (hp h).elim
  have hnear := hcompact.eventually_forall_of_forall_eventually
    (P := fun b c ↦ (H (b, c)).2 ∈ K b → (H (b, c)).2 = 0) hlocal
  filter_upwards [hnear] with b hb c hc
  exact hb c (Set.mem_pi.mpr fun i _ ↦ hc i)

private theorem kernel_span_eq_top_of_round
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {L : Submodule ℤ V} (e : Basis ι ℝ V) (s : ι → L)
    (he : ∀ i, e i = (s i : V))
    (hbox : ∀ c : ι → ℝ, (∀ i, c i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) →
      (∑ i, c i • e i) ∈ L → (∑ i, c i • e i) = 0) :
    Submodule.span ℤ (Set.range s) = ⊤ := by
  apply top_unique
  intro x _
  -- Subtract the integral combination with nearest-integer coefficients.
  let n (i : ι) : ℤ := round (e.repr (x : V) i)
  let c (i : ι) : ℝ := e.repr (x : V) i - (n i : ℝ)
  let y : L := ∑ i, n i • s i
  have hy : y ∈ Submodule.span ℤ (Set.range s) :=
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (n i) (Submodule.subset_span ⟨i, rfl⟩)
  have hc (i : ι) : c i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    abs_le.mp (abs_sub_round (e.repr (x : V) i))
  have hsum : (∑ i, c i • e i) = ((x - y : L) : V) := by
    simp only [c, y, sub_smul, Finset.sum_sub_distrib, Basis.sum_repr, Submodule.coe_sub,
      Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
    simp only [he]
  have hz : (∑ i, c i • e i) = 0 := hbox c hc (by
    rw [hsum]
    exact (x - y).property)
  have hxy : x - y = 0 := Subtype.ext (hsum.symm.trans hz)
  exact (sub_eq_zero.mp hxy).symm ▸ hy

theorem exists_fibrewiseKernelBasis_aux
    {B V ι : Type*} [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] {b₀ : B} (K : B → Submodule ℤ V)
    (β : Module.Basis ι ℤ (K b₀)) (βReal : Module.Basis ι ℝ V)
    (hβ : ∀ i, βReal i = (β i : V))
    (hclosed : IsClosed {p : B × V | p.2 ∈ K p.1})
    (hzero : ∀ᶠ p : B × V in 𝓝 (b₀, (0 : V)), p.2 ∈ K p.1 → p.2 = 0)
    (hextend : ∀ i, ∃ (W : Set B) (s : B → V), IsOpen W ∧ b₀ ∈ W ∧
      ContinuousOn s W ∧ s b₀ = (β i : V) ∧ ∀ b ∈ W, s b ∈ K b) :
    ∃ (W : Set B) (_ : IsOpen W) (h₀ : b₀ ∈ W)
        (βZ : ∀ b : W, Module.Basis ι ℤ (K b))
        (βR : W → Module.Basis ι ℝ V),
      (∀ i, Continuous fun b : W ↦ (βZ b i : V)) ∧
      (∀ i, βZ ⟨b₀, h₀⟩ i = β i) ∧
      ∀ b i, βR b i = (βZ b i : V) := by
  classical
  choose U s hU hb₀ hs hs₀ hmem using hextend
  let U₀ := ⋂ i, U i
  have hU₀ : IsOpen U₀ := isOpen_iInter_of_finite hU
  have hb₀U₀ : b₀ ∈ U₀ := Set.mem_iInter.mpr hb₀
  have hsAt (i : ι) : ContinuousAt (s i) b₀ := (hs i).continuousAt ((hU i).mem_nhds (hb₀ i))
  have hsFrame (i : ι) : s i b₀ = βReal i := (hs₀ i).trans (hβ i).symm
  have hdet := eventually_kernel_frame_det_ne_zero βReal s hsAt hsFrame
  have hbox := eventually_kernel_box_eq_zero K β βReal hβ hclosed hzero s hsAt hsFrame
  have hev : ∀ᶠ b in 𝓝 b₀, b ∈ U₀ ∧ βReal.det (fun i ↦ s i b) ≠ 0 ∧
      ∀ c : ι → ℝ, (∀ i, c i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) →
        (∑ i, c i • s i b) ∈ K b → (∑ i, c i • s i b) = 0 :=
    (show ∀ᶠ b in 𝓝 b₀, b ∈ U₀ from hU₀.mem_nhds hb₀U₀).and (hdet.and hbox)
  obtain ⟨W, hWsub, hW, h₀⟩ := mem_nhds_iff.mp hev
  have hselected (b : W) : LinearIndependent ℝ (fun i ↦ s i b) ∧
      Submodule.span ℝ (Set.range fun i ↦ s i b) = ⊤ :=
    βReal.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (hWsub b.property).2.1)
  let βR (b : W) : Basis ι ℝ V := Basis.mk (hselected b).1 (hselected b).2.ge
  have hβR (b : W) (i : ι) : βR b i = s i b :=
    Basis.mk_apply (hselected b).1 (hselected b).2.ge i
  have hWU (b : W) (i : ι) : (b : B) ∈ U i := Set.mem_iInter.mp (hWsub b.property).1 i
  let integralSection (b : W) (i : ι) : K b := ⟨s i b, hmem i b (hWU b i)⟩
  have hind (b : W) : LinearIndependent ℤ (integralSection b) :=
    LinearIndependent.of_comp (K b).subtype ((hselected b).1.restrict_scalars (by
      intro m n h
      exact Int.cast_injective (by simpa only [zsmul_one] using h)))
  have hspan (b : W) : Submodule.span ℤ (Set.range (integralSection b)) = ⊤ := by
    apply kernel_span_eq_top_of_round (βR b) (integralSection b) (hβR b)
    simpa only [hβR] using (hWsub b.property).2.2
  let βZ (b : W) : Basis ι ℤ (K b) := Basis.mk (hind b) (hspan b).ge
  have hβZ (b : W) (i : ι) : βZ b i = integralSection b i :=
    Basis.mk_apply (hind b) (hspan b).ge i
  refine ⟨W, hW, h₀, βZ, βR, ?_, ?_, ?_⟩
  · intro i
    simp only [hβZ]
    exact ((hs i).mono (fun b hb ↦ hWU ⟨b, hb⟩ i)).domRestrict
  · intro i
    rw [hβZ]
    exact Subtype.ext (hs₀ i)
  · intro b i
    rw [hβR, hβZ]

end HodgeLean.Foundations.Library.Families
