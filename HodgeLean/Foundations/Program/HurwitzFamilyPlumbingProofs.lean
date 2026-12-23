module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyAtlas
public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesPlumbingDefs
public import HodgeLean.Foundations.Program.HurwitzFamilyTrivialisation

import HodgeLean.Foundations.Program.HurwitzFamilyOuterData
import HodgeLean.Foundations.Program.PieceCoverAssembly
import HodgeLean.Foundations.Program.HurwitzFamilyMovingRoot
import HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssembly

public section

noncomputable section

open scoped Manifold ContDiff Topology
open Set Manifold
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.HurwitzFamilyPlumbingProofs

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

theorem exists_outerData_aux [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) :
    ∃ (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
      (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
      (idx : Fin D.m → Fin r),
      D.r = ρ ∧
      (∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k)) ∧
      (∀ k, (D.P.chart (D.ann k)).source ⊆ connectedComponentIn
          (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (3 * ρ))) (ram k).val ∧
        ∀ y ∈ (D.P.chart (D.ann k)).source,
          f c y = ((D.c k + D.P.chart (D.ann k) y ^ D.deg k : ℂ) : OnePoint ℂ)) ∧
      ∀ i, (D.P.chart i).source ⊆ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) := by
  classical
  let O := outerRegion f (fun b ↦ p (β b)) c ρ
  let S := outerRegion f (fun b ↦ p (β b)) c (ρ / 2)
  have hO : IsOpen O := (A.outerRegion_isOpen_injOn c hρ.le).1
  have hS : IsOpen S := (A.outerRegion_isOpen_injOn c (by positivity : 0 ≤ ρ / 2)).1
  have hKS : closure O ⊆ S := by
    intro y hy j z hz
    let T := f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (p (β c) j) ρ)
    have hT : IsOpen T :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).preimage (A.cover_continuous c)
    have hOT : O ⊆ Tᶜ := by
      rintro x hx ⟨w, hw, he⟩
      exact (not_lt_of_ge (hx j w he.symm).le) hw
    have hyn := closure_minimal hOT hT.isClosed_compl hy
    have hdist : ρ ≤ dist z (p (β c) j) :=
      le_of_not_gt fun h ↦ hyn ⟨z, h, hz.symm⟩
    linarith
  let charts (x : closure O) := (chartAt ℂ x.val).restr S
  have hchartSource (x : closure O) : (charts x).source = (chartAt ℂ x.val).source ∩ S := by
    simp [charts, hS.interior_eq]
  obtain ⟨Q, hQ⟩ := rf7_pieceCover_of_compact_closure O hO isClosed_closure.isCompact charts
    (fun x ↦ ⟨by rw [hchartSource]; exact ⟨mem_chart_source ℂ x.val, hKS x.property⟩,
      restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x.val) hS⟩)
  let Z := {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)}
  letI : Fintype Z := (A.ramification_finite c).fintype
  let m := Fintype.card Z
  let ram : Fin m ≃ Z := (Fintype.equivFin Z).symm
  choose idx hidx using fun k : Fin m ↦ (ram k).property
  have roots (k : Fin m) := A.disc_root_of_covering c hρ hsep (ram k).val (idx k)
    (hidx k) (A.disc_covering c hρ hsep (idx k))
  choose n u hn hu hus hut hpow using roots
  let a (k : Fin m) := (u k).restr S
  let piece (k : Fin m) := b63r_annulus (n k) ρ
  have has (k : Fin m) : (a k).source = (u k).source ∩ S := by
    simp [a, hS.interior_eq]
  have bounds (k : Fin m) : closure (piece k) ⊆ rf4_closedAnnulus (n k) ρ :=
    closure_minimal (rf4_annulus_subset_closed _ _) (rf4_closedAnnulus_isCompact (hn k) _).isClosed
  have root_value (k : Fin m) {z : ℂ} (hz : z ∈ (u k).target) {w : ℂ}
      (hw : f c ((u k).symm z) = (w : OnePoint ℂ)) :
      w = p (β c) (idx k) + z ^ n k := by
    rw [hpow k _ ((u k).map_target hz), (u k).right_inv hz] at hw
    exact (OnePoint.coe_injective hw).symm
  have away (k : Fin m) (z : ℂ) (j : Fin r) (hj : j ≠ idx k) (hz : ‖z‖ ^ n k ≤ 2 * ρ) :
      ρ < dist (p (β c) (idx k) + z ^ n k) (p (β c) j) := by
    have h := dist_triangle (p (β c) (idx k)) (p (β c) (idx k) + z ^ n k) (p (β c) j)
    rw [dist_comm (p (β c) (idx k)) (p (β c) (idx k) + z ^ n k),
      dist_eq_norm (p (β c) (idx k) + z ^ n k)
      (p (β c) (idx k)), add_sub_cancel_left, norm_pow] at h
    have hsep' := hsep (idx k) j (Ne.symm hj)
    rw [← dist_eq_norm] at hsep'
    linarith
  have hat (k : Fin m) : closure (piece k) ⊆ (a k).target := by
    intro z hz
    have hb : ρ ≤ ‖z‖ ^ n k ∧ ‖z‖ ^ n k ≤ 2 * ρ := bounds k hz
    have hzu : z ∈ (u k).target := by rw [hut]; exact lt_of_le_of_lt hb.2 (by linarith)
    have hzS : (u k).symm z ∈ S := by
      intro j w hw
      rw [root_value k hzu hw]
      by_cases hj : j = idx k
      · rw [hj, dist_eq_norm, add_sub_cancel_left, norm_pow]
        linarith [hb.1]
      · exact (by linarith : ρ / 2 < ρ).trans (away k z j hj hb.2)
    have h := (a k).map_source (show (u k).symm z ∈ (a k).source by
      rw [has]; exact ⟨(u k).map_target hzu, hzS⟩)
    simpa [a, (u k).right_inv hzu] using h
  have hao (k : Fin m) : (a k).symm '' piece k ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩ j w hw
    have hb : ρ < ‖z‖ ^ n k ∧ ‖z‖ ^ n k < 2 * ρ := hz
    have hzu : z ∈ (u k).target := by rw [hut]; exact hb.2.trans (by linarith)
    change f c ((u k).symm z) = (w : OnePoint ℂ) at hw
    rw [root_value k hzu hw]
    by_cases hj : j = idx k
    · rw [hj, dist_eq_norm, add_sub_cancel_left, norm_pow]
      exact hb.1
    · exact away k z j hj hb.2.le
  let R := rf7_appendPieceCover Q m a piece (fun k ↦ restr_mem_maximalAtlas _ (hu k) hS)
    (fun k ↦ rf4_annulus_isOpen _ _)
    (fun k ↦ (rf4_closedAnnulus_isCompact (hn k) _).of_isClosed_subset isClosed_closure (bounds k))
    hat hao
  let D : rf4_OuterData (C c) O :=
    { P := R, r := ρ, hr := hρ, m := m, deg := n, hdeg := hn, c := fun k ↦ p (β c) (idx k),
      ann := Fin.natAdd Q.n, hann := fun k ↦ by simp [R, rf7_appendPieceCover, piece] }
  refine ⟨D, ram, idx, rfl, fun k ↦ ⟨hidx k, rfl⟩, ?_, ?_⟩
  · intro k
    have hh : (R.chart (Fin.natAdd Q.n k)) = a k := by simp [R, rf7_appendPieceCover]
    change (R.chart (Fin.natAdd Q.n k)).source ⊆
      connectedComponentIn
        (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (p (β c) (idx k)) (3 * ρ))) (ram k).val ∧
      ∀ y ∈ (R.chart (Fin.natAdd Q.n k)).source,
        f c y = ((p (β c) (idx k) + R.chart (Fin.natAdd Q.n k) y ^ n k : ℂ) : OnePoint ℂ)
    rw [hh]
    refine ⟨?_, fun y hy ↦ hpow k y ((has k ▸ hy).1)⟩
    rw [← hus k, has]
    exact inter_subset_left
  · intro i
    change (R.chart i).source ⊆ S
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
    · obtain ⟨x, hx⟩ := hQ k
      simpa [R, rf7_appendPieceCover, hx, hchartSource] using
        (inter_subset_right : (chartAt ℂ x.val).source ∩ S ⊆ S)
    · simpa [R, rf7_appendPieceCover, has] using (inter_subset_right : (u k).source ∩ S ⊆ S)


theorem exists_outer_trivialisation_aux [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) :
    ∃ V : Set B, IsOpen V ∧ c ∈ V ∧ IsPreconnected V ∧
      (∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) ∧
      ∃ Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
          {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
            ρ / 2 < dist z (p (β c) j)},
        (∀ q, π (Ψ q).val = q.1.val) ∧ ∀ q, σ (Ψ q).val = f c q.2.val :=
  HurwitzFamilyTrivialisation.exists_outer_trivialisation_of_leaves A hβ hπ c hρ hsep

theorem trivialisation_of_outer_aux [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V) (hVc : IsPreconnected V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
      {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
        ρ / 2 < dist z (p (β c) j)})
    (hΨπ : ∀ q, π (Ψ q).val = q.1.val) (hΨσ : ∀ q, σ (Ψ q).val = f c q.2.val) :
    ∃ V' : Set B, IsOpen V' ∧ c ∈ V' ∧ V' ⊆ V ∧
      ∃ Φ : ↥V' × C c ≃ₜ {x : X // π x ∈ V'},
        (∀ q, π (Φ q).val = q.1.val) ∧
        ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) →
          σ (Φ q).val = f c q.2 :=
  HurwitzFamilyTrivialisation.trivialisation_of_outer_of_leaves A hβ hπ c hρ hsep hV hcV hsmall Ψ
    hΨπ hΨσ

open HurwitzFamilyPlumbingAssembly in
theorem atlasFamilyPlumbing_of_trivialisation_aux [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
    (idx : Fin D.m → Fin r) (hDr : D.r = ρ)
    (hram : ∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k))
    (hann : ∀ k, (D.P.chart (D.ann k)).source ⊆ connectedComponentIn
        (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (3 * ρ))) (ram k).val ∧
      ∀ y ∈ (D.P.chart (D.ann k)).source,
        f c y = ((D.c k + D.P.chart (D.ann k) y ^ D.deg k : ℂ) : OnePoint ℂ))
    (hsrc : ∀ i, (D.P.chart i).source ⊆ outerRegion f (fun b ↦ p (β b)) c (ρ / 2))
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (hΦπ : ∀ q, π (Φ q).val = q.1.val)
    (hΦσ : ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (Φ q).val = f c q.2) :
    ∃ U : Set B, IsOpen U ∧ c ∈ U ∧ U ⊆ V ∧
      ∃ F : HolomorphicRelativeFrames.AtlasFamilyPlumbing A.toHolomorphicFamilyAtlas U D,
        ∀ u k, F.ε u k = p u (idx k) - p (β c) (idx k) := by
  classical
  have hwindows := fun k ↦ HurwitzFamilyMovingRoot.plumbing_moving_root_aligned
    A hβ hπ c hρ hsep D ram idx hDr hram hann hsrc hV hcV hsmall Φ hΦπ hΦσ k
  choose N hN hcN W wT hW _ hwAnalytic hfibre using hwindows
  let U := V ∩ ⋂ k, N k
  have hcU : c ∈ U := ⟨hcV, mem_iInter.2 hcN⟩
  let toV (b : U) : V := ⟨b.val, b.property.1⟩
  have hf (b : U) (k : Fin D.m) :=
    hfibre k (toV b) (mem_iInter.1 b.property.2 k)
  choose w hwMem hwSource hwEq hwTarget hwImage hwGlue using hf
  let K (k : Fin D.m) := connectedComponentIn
    (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (2 * ρ))) (ram k).val
  let ε := familyPlumbingShift p (β c) idx
  let S (b : U) : rf4_Plumbing D (ε (β b.val)) (C b.val) := by
    let h := plumbingFibreMap (e := e) Φ hΦπ (toV b)
    have himage (k : Fin D.m) :
        (w b k).symm '' rf4_innerDisc (D.deg k) D.r (ε (β b.val) k) = h '' K k :=
      hwImage b k
    refine
      { h := h
        stationary := outer_stationary A c hρ D hsrc hsmall Φ hΦπ hΦσ (toV b)
        small := ?_
        w := w b
        w_mem := hwMem b
        w_target := ?_
        cover := ?_
        disjoint := ?_
        overlap := ?_
        glue := ?_ }
    · intro k
      change ‖p (β b.val) (idx k) - p (β c) (idx k)‖ < D.r
      rw [hDr]
      exact (hsmall b b.property.1 (idx k)).trans (by linarith)
    · intro k
      have hclosed : IsClosed
          {v : ℂ | ‖v ^ D.deg k + ε (β b.val) k‖ ≤ 2 * D.r} :=
        isClosed_le ((continuous_id.pow _).add continuous_const).norm continuous_const
      apply (closure_minimal ?_ hclosed).trans (hwTarget b k)
      intro v hv
      change ‖v ^ D.deg k + ε (β b.val) k‖ < 2 * D.r at hv
      exact le_of_lt hv
    · intro y
      rcases inner_cover A c hρ hsep D ram idx hram (h.symm y) with hy | ⟨k, hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨k, (himage k).symm ▸ ⟨h.symm y, hy, h.apply_symm_apply y⟩⟩
    · intro k l hkl
      rw [himage k, himage l]
      exact (inner_disjoint A c hρ hsep D ram idx hram hkl).image
        (u := Set.univ) h.injective.injOn (subset_univ _) (subset_univ _)
    · intro k
      rw [himage k, ← Set.image_inter h.injective]
      exact congrArg (fun T : Set (C c) ↦ h '' T)
        (inner_overlap A c hρ hsep D ram idx hDr hram hann k)
    · intro k a ha
      have hg := hwGlue b k a ha
      have heq :
          (e b.val (h ((D.P.chart (D.ann k)).symm a))).val =
            (Φ (toV b, (D.P.chart (D.ann k)).symm a)).val :=
        plumbingFibreMap_val Φ hΦπ (toV b) _
      have hy : (e b.val (h ((D.P.chart (D.ann k)).symm a))).val ∈ W k :=
        heq.symm ▸ hg.1
      have hs := (hwSource b k _).2 hy
      refine ⟨hs, (hwEq b k _ hs).trans ?_⟩
      rw [heq]
      exact hg.2
  have hπcont : Continuous π := hπ.continuous
  refine ⟨U, hV.inter (isOpen_iInter_of_finite hN), hcU, inter_subset_left, ?_⟩
  refine ⟨{
    ε := ε
    ε_analytic := ?_
    S := S
    outerTot := fun i ↦ familyPlumbingOuterCoordinate Φ (D.P.chart i)
    outerSrc := fun i ↦ familyPlumbingOuterSource Φ (D.P.chart i)
    outerSrc_open := ?_
    outer_analytic := outer_analytic A hβ c hρ D hsrc hV hsmall Φ hΦπ hΦσ
    outer_source := ?_
    outer_eq := ?_
    wTot := wT
    wSrc := W
    wSrc_open := hW
    w_analytic := hwAnalytic
    w_source := hwSource
    w_eq := hwEq }, fun _ _ ↦ rfl⟩
  · rintro u ⟨b, _, rfl⟩
    exact analyticAt_pi_iff.2 fun k ↦
      ((analyticAt_pi_iff.1 (A.branch_analytic (β b) ⟨b, rfl⟩)) (idx k)).sub analyticAt_const
  · intro i
    have hopen := (hV.preimage hπcont).isOpenMap_subtype_val.comp Φ.isOpenMap
    convert hopen _ ((D.P.chart i).open_source.preimage continuous_snd) using 1
    ext x
    constructor
    · rintro ⟨hx, hsrcx⟩
      exact ⟨Φ.symm ⟨x, hx⟩, hsrcx, congrArg Subtype.val (Φ.apply_symm_apply ⟨x, hx⟩)⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(Φ q).property, ?_⟩
      change (Φ.symm (Φ q)).2 ∈ (D.P.chart i).source
      rwa [Φ.symm_apply_apply]
  · intro b i y
    rw [show (S b).h.symm y = _ from plumbingFibreMap_symm Φ hΦπ (toV b) y]
    exact (mem_familyPlumbingOuterSource Φ (D.P.chart i) _ (by
      rw [(e b.val y).property]
      exact b.property.1)).symm
  · intro b i y _
    rw [show (S b).h.symm y = _ from plumbingFibreMap_symm Φ hΦπ (toV b) y]
    exact (familyPlumbingOuterCoordinate_apply Φ (D.P.chart i) _ (by
      rw [(e b.val y).property]
      exact b.property.1)).symm

#print axioms atlasFamilyPlumbing_of_trivialisation_aux

end HodgeLean.Foundations.Program.HurwitzFamilyPlumbingProofs
