module
-- shake: keep-all

public import HodgeLean.Foundations.Program.VariationHodgeDefs
import HodgeLean.Foundations.Program.VariationHodgePeriod
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

noncomputable section
open Manifold Set Filter Topology
open scoped ContDiff

namespace HodgeLean.Foundations.Program

namespace BoundaryHolomorphicFamilyIdentityProofs

section
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]

private theorem continue_zero_locus (U S : Set B) (hU : IsOpen U) (hS : IsOpen S)
    (hc : IsPreconnected U) (hne : S.Nonempty) (hSU : S ⊆ U)
    (Z : Set B) (hZS : S ⊆ Z)
    (hlocal : ∀ x ∈ U, ∃ W : Set B, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ (ι : Type) (f : ι → B → ℂ),
        (∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (f i) W) ∧
        ∀ y ∈ W, y ∈ Z ↔ ∀ i, f i y = 0) :
    U ⊆ Z := by
  let I := U ∩ interior Z
  have hI : I ⊆ Z := fun _ hx ↦ interior_subset hx.2
  have hIo : IsOpen I := hU.inter isOpen_interior
  have hSI : S ⊆ I := fun _ hx ↦ ⟨hSU hx, interior_maximal hZS hS hx⟩
  have hclosure : ∀ x ∈ U, x ∈ closure I → x ∈ I := by
    intro x hxU hx
    obtain ⟨W, hW, hxW, _, ι, f, hf, hZ⟩ := hlocal x hxU
    let e := chartAt E x
    have hT : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.isOpen_inter_preimage_symm hW
    have hxe : x ∈ e.source := mem_chart_source E x
    have hxT : e x ∈ e.target ∩ e.symm ⁻¹' W :=
      ⟨e.map_source hxe, by simpa only [mem_preimage, e.left_inv hxe] using hxW⟩
    obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hT _ hxT
    let D := Metric.ball (e x) r
    let N := e.source ∩ e ⁻¹' D
    have hN : IsOpen N := e.isOpen_inter_preimage Metric.isOpen_ball
    have hxN : x ∈ N := ⟨hxe, Metric.mem_ball_self hr⟩
    have hNW : N ⊆ W := fun y hy ↦ by
      have hh := (hrT hy.2).2
      simpa only [mem_preimage, e.left_inv hy.1] using hh
    obtain ⟨y, hyN, hyI⟩ := mem_closure_iff.1 hx N hN hxN
    have hvan (i : ι) : EqOn (fun z ↦ f i (e.symm z)) 0 D := by
      have he : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm e.target := by
        exact contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x)
      have hm : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (f i ∘ e.symm) D :=
        (hf i).comp (he.mono (fun _ hz ↦ (hrT hz).1)) (fun _ hz ↦ (hrT hz).2)
      rw [contMDiffOn_iff_contDiffOn] at hm
      have hD : IsOpen D := Metric.isOpen_ball
      have ha := hD.analyticOn_iff_analyticOnNhd.mp
        ((contDiffOn_omega_iff_analyticOn hD.uniqueDiffOn).mp hm)
      refine ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (e x) r).isPreconnected hyN.2 ?_
      have hmem : e '' (N ∩ I) ∈ 𝓝 (e y) :=
        e.image_mem_nhds hyN.1 ((hN.inter hIo).mem_nhds ⟨hyN, hyI⟩)
      filter_upwards [hmem]
      rintro _ ⟨v, ⟨hvN, hvI⟩, rfl⟩
      change f i (e.symm (e v)) = 0
      rw [e.left_inv hvN.1]
      exact (hZ v (hNW hvN)).mp (hI hvI) i
    refine ⟨hxU, interior_maximal ?_ hN hxN⟩
    intro v hv
    refine (hZ v (hNW hv)).2 fun i ↦ ?_
    simpa only [e.left_inv hv.1, Pi.zero_apply] using hvan i hv.2
  have hcov : U ⊆ I ∪ (closure I)ᶜ := fun x hx ↦ by
    by_cases hh : x ∈ closure I
    · exact Or.inl (hclosure x hx hh)
    · exact Or.inr hh
  have hdis : U ∩ (I ∩ (closure I)ᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    exact fun _ hx ↦ hx.2.2 (subset_closure hx.2.1)
  rcases isPreconnected_iff_subset_of_disjoint.1 hc I (closure I)ᶜ
    hIo isClosed_closure.isOpen_compl hcov hdis with h | h
  · exact fun x hx ↦ hI (h hx)
  · obtain ⟨x, hx⟩ := hne
    exact False.elim (h (hSU hx) (subset_closure (hSI hx)))

variable {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- Inclusion after a fixed linear map continues from an open patch, using local
quotient equations obtained from holomorphic frames and fixed complements. -/
theorem mapped_le_of_open
    (A : H →ₗ[ℂ] H) (P Q : B → Submodule ℂ H) (U S : Set B)
    (hU : IsOpen U) (hc : IsPreconnected U) (hS : IsOpen S) (hne : S.Nonempty) (hSU : S ⊆ U)
    (hP : d1_IsHolomorphicFamilyOn E P U) (hQ : d1_IsHolomorphicFamilyOn E Q U)
    (hseed : ∀ b ∈ S, (P b).map A ≤ Q b) :
    ∀ b ∈ U, (P b).map A ≤ Q b := by
  classical
  apply continue_zero_locus (E := E) U S hU hS hc hne hSU
    {b | (P b).map A ≤ Q b} hseed
  intro x hx
  obtain ⟨W, hW, hxW, hWU, r, σ, hσ, hframe⟩ := hQ x hx
  obtain ⟨V, hV, hxV, _, m, τ, hτ, hsource⟩ := hP x hx
  obtain ⟨K, hK⟩ := (Q x).exists_isCompl
  obtain ⟨hcK, hspanK⟩ := d1per_finBasis_span K
  let c := fun j ↦ (Module.finBasis ℂ K j : H)
  have hsplit : IsCompl (Submodule.span ℂ (Set.range fun j ↦ σ j x))
      (Submodule.span ℂ (Set.range c)) := by
    rw [(hframe x hxW).2, hspanK]
    exact hK
  obtain ⟨hli, hrk⟩ := d1per_linearIndependent_of_isCompl (hframe x hxW).1 hcK hsplit
  let β := Module.finBasis ℂ H
  let w := fun b j ↦ Sum.elim (fun l ↦ σ l b) c (d1per_sumEquiv hrk j)
  let M := fun b ↦ β.toMatrix (w b)
  have hM := d1per_frame_entries hrk hσ c
  let O := (W ∩ V) ∩ (fun b ↦ (M b).det) ⁻¹' {0}ᶜ
  have hO : IsOpen O :=
    ((d1per_contMDiffOn_det hM).continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
      (hW.inter hV) isOpen_compl_singleton
  have hxO : x ∈ O :=
    ⟨⟨hxW, hxV⟩, d1per_linearIndependent_iff_det.mp
      ((linearIndependent_equiv (d1per_sumEquiv hrk)).mpr hli)⟩
  have hdet : ∀ b ∈ O, (M b).det ≠ 0 := fun _ hb ↦ hb.2
  have hcompl (b : B) (hb : b ∈ O) : IsCompl (Q b) K := by
    have hw := (linearIndependent_equiv (d1per_sumEquiv hrk)).mp
      (d1per_linearIndependent_iff_det.mpr (hdet b hb))
    have hh := d1per_isCompl_of_linearIndependent hw hrk
    rwa [(hframe b hb.1.1).2, hspanK] at hh
  let D : Matrix _ _ ℂ := Matrix.diagonal
    (fun j ↦ if (d1per_sumEquiv hrk j).isLeft then 1 else 0)
  let T := fun b ↦ M b * D * (M b)⁻¹
  have hT : ∀ j k, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun b ↦ T b j k) O := by
    have hMO : ∀ j k, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun b ↦ M b j k) O :=
      fun j k ↦ (hM j k).mono fun _ hb ↦ hb.1.1
    exact d1per_contMDiffOn_mul (d1per_contMDiffOn_mul hMO
      (fun _ _ ↦ contMDiffOn_const)) (d1per_contMDiffOn_inv hMO hdet)
  let v := fun i b ↦ A (τ i b)
  let f := fun ij : Fin m × Fin (Module.finrank ℂ H) ↦ fun b ↦
    ((T b).mulVec (fun k ↦ β.repr (v ij.1 b) k)) ij.2 - β.repr (v ij.1 b) ij.2
  refine ⟨O, hO, hxO, fun _ hb ↦ hWU hb.1.1, _, f, ?_, ?_⟩
  · intro ⟨i, j⟩
    have hv := contMDiffOn_pi_space.mp (d1per_isHolomorphicOn_linear E A (hτ i))
    have hcoord (k : Fin (Module.finrank ℂ H)) :
        ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun b ↦ β.repr (v i b) k) O :=
      (hv k).mono fun _ hb ↦ hb.1.2
    change ContMDiffOn _ _ _ (fun b ↦ (∑ k, T b j k * β.repr (v i b) k) -
      β.repr (v i b) j) O
    exact (contMDiffOn_finsetSum fun k _ ↦ (hT j k).mul (hcoord k)).sub (hcoord j)
  · intro b hb
    have hG (j : Fin (Module.finrank ℂ H)) (hj : (d1per_sumEquiv hrk j).isLeft) :
        w b j ∈ Q b := by
      obtain ⟨l, hl⟩ := Sum.isLeft_iff.mp hj
      rw [← (hframe b hb.1.1).2]
      simp only [w, hl, Sum.elim_inl]
      exact Submodule.subset_span ⟨l, rfl⟩
    have hC (j : Fin (Module.finrank ℂ H)) (hj : ¬ (d1per_sumEquiv hrk j).isLeft) :
        w b j ∈ K := by
      obtain ⟨l, hl⟩ := Sum.isRight_iff.mp (Sum.not_isLeft.mp hj)
      simp only [w, hl, Sum.elim_inr]
      exact (Module.finBasis ℂ K l).property
    let L := (Q b).subtype ∘ₗ (Q b).projectionOnto K (hcompl b hb)
    have hL : LinearMap.toMatrix β β L = T b :=
      d1per_toMatrix_projection (hcompl b hb)
        (d1per_linearIndependent_iff_det.mpr (hdet b hb)) _ hG hC
    have key (i : Fin m) (j : Fin (Module.finrank ℂ H)) :
        f (i, j) b = β.repr (L (v i b)) j - β.repr (v i b) j := by
      change ((T b).mulVec (fun k ↦ β.repr (v i b) k)) j - _ = _
      rw [← hL]
      exact congrArg (fun a : ℂ ↦ a - β.repr (v i b) j)
        (congrFun (LinearMap.toMatrix_mulVec_repr (v₁ := β) (v₂ := β) L (v i b)) j)
    change (P b).map A ≤ Q b ↔ _
    rw [← (hsource b hb.1.2).2, Submodule.map_span, ← Set.range_comp, Submodule.span_le]
    constructor
    · intro h ⟨i, j⟩
      have hi : v i b ∈ Q b := h ⟨i, rfl⟩
      have he : L (v i b) = v i b := by
        change ((Q b).projectionOnto K (hcompl b hb) (v i b) : H) = v i b
        rw [Submodule.projectionOnto_apply_of_mem_left (hcompl b hb) hi]
      rw [key, he, sub_self]
    · rintro h _ ⟨i, rfl⟩
      have he : L (v i b) = v i b := by
        apply β.repr.injective
        ext j
        exact sub_eq_zero.mp ((key i j).symm.trans (h (i, j)))
      rw [show (A ∘ fun j ↦ τ j b) i = v i b from rfl, ← he]
      exact ((Q b).projectionOnto K (hcompl b hb) (v i b)).property

end

end BoundaryHolomorphicFamilyIdentityProofs

theorem boundary_holomorphicFamily_eqOn_of_open_aux
    {E B H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    (P Q : B → Submodule ℂ H)
    (U S : Set B) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hS : IsOpen S) (hne : S.Nonempty) (hSU : S ⊆ U)
    (hP : d1_IsHolomorphicFamilyOn E P U) (hQ : d1_IsHolomorphicFamilyOn E Q U)
    (heq : Set.EqOn P Q S) :
    Set.EqOn P Q U := by
  intro b hb
  apply le_antisymm
  · have h := BoundaryHolomorphicFamilyIdentityProofs.mapped_le_of_open
      (LinearMap.id : H →ₗ[ℂ] H) P Q U S hU hconn hS hne hSU hP hQ
      (fun b hb ↦ by rw [Submodule.map_id, heq hb]) b hb
    simpa only [Submodule.map_id] using h
  · have h := BoundaryHolomorphicFamilyIdentityProofs.mapped_le_of_open
      (LinearMap.id : H →ₗ[ℂ] H) Q P U S hU hconn hS hne hSU hQ hP
      (fun b hb ↦ by rw [Submodule.map_id, heq hb]) b hb
    simpa only [Submodule.map_id] using h

#print axioms boundary_holomorphicFamily_eqOn_of_open_aux

end HodgeLean.Foundations.Program
