module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyPlumbingDatumDefs
public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesPlumbingDefs


import HodgeLean.Foundations.Program.HurwitzFamilyAtlas
import HodgeLean.Foundations.Program.HurwitzFamilyOuterDataProofs
import HodgeLean.Foundations.Program.HurwitzFamilyTrivialisation
import HodgeLean.Foundations.Program.RelativeFramePlumbing
import HodgeLean.Foundations.Program.HurwitzFamilyAnalyticB62bBranchRoot
import HodgeLean.Foundations.Program.RelativeFrameAssembly
import HodgeLean.Foundations.Program.RelativeFrameFamilyMovingTopology
import HodgeLean.Foundations.Program.RelativeFrameFamilyCovering

public section

noncomputable section

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.HurwitzFamilyMovingRootProofs

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

/-- A closed collar contained in the stationary region has the same preimage
in product coordinates near the reference fibre. The reference trivialisation
may permute sheets.
Source: G34 v1.5 §8.1, proof of Lemma 8.2 (local model, TeX lines 475–480, checked against source);
the collar argument uses compact-fibre closed projection. -/
theorem stationary_collar_preimage {T Y Z : Type*}
    [TopologicalSpace T] [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z]
    (c₀ : T) (g : Y → Z) (G : T × Y → Z) (hG : Continuous G)
    (H : Y ≃ₜ Y) (hH : ∀ y, G (c₀, y) = g (H y))
    (O : Set Y) (hO : IsOpen O) (K : Set Z) (hK : IsClosed K)
    (hKO : g ⁻¹' K ⊆ O) (hfin : ∀ z ∈ K, Finite {y : Y // g y = z})
    (hstat : ∀ t y, y ∈ O → G (t, y) = g y) :
    ∃ N : Set T, IsOpen N ∧ c₀ ∈ N ∧
      ∀ t ∈ N, ∀ y, G (t, y) ∈ K ↔ g y ∈ K := by
  have hcentre (y : Y) (hy : G (c₀, y) ∈ K) : y ∈ O := by
    let z := g (H y)
    have hz : z ∈ K := by
      change g (H y) ∈ K
      rwa [hH y] at hy
    letI : Finite {a : Y // g a = z} := hfin z hz
    have hinside (a : {a : Y // g a = z}) : a.val ∈ O := by
      apply hKO
      change g a.val ∈ K
      rw [a.property]
      exact hz
    let lift (a : {a : Y // g a = z}) : {a : Y // g a = z} :=
      ⟨H a.val, (hH a.val).symm.trans ((hstat c₀ a.val (hinside a)).trans a.property)⟩
    have hinj : Function.Injective lift := fun a b hab ↦
      Subtype.ext (H.injective (congrArg Subtype.val hab))
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj ⟨H y, rfl⟩
    have hay : a.val = y := H.injective (congrArg Subtype.val ha)
    rw [← hay]
    exact hinside a
  let bad : Set (T × Y) := Prod.snd ⁻¹' Oᶜ ∩ G ⁻¹' K
  have hbad : IsClosed bad :=
    (hO.isClosed_compl.preimage continuous_snd).inter (hK.preimage hG)
  refine ⟨(Prod.fst '' bad)ᶜ, (isClosedMap_fst_of_compactSpace _ hbad).isOpen_compl,
    ?_, ?_⟩
  · rintro ⟨⟨t, y⟩, ⟨hy, hGy⟩, rfl⟩
    exact hy (hcentre y hGy)
  · intro t ht y
    constructor
    · intro hGy
      have hy : y ∈ O := by
        by_contra hy
        exact ht ⟨(t, y), ⟨hy, hGy⟩, rfl⟩
      exact hstat t y hy ▸ hGy
    · intro hy
      exact (hstat t y (hKO hy)).symm ▸ hy

#print axioms stationary_collar_preimage

/-- The fibre trivialisation identifies the full inverse images of the reference
circle of radius `2ρ` near the reference parameter.
Source: G34 v1.5 §8.1, proof of Lemma 8.2 (local model, TeX lines 475–480, checked against source). -/
theorem stationary_disc_boundary [TopologicalSpace B] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hcV : c ∈ V)
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (hΦπ : ∀ q, π (Φ q).val = q.1.val)
    (hΦσ : ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (Φ q).val = f c q.2)
    (j : Fin r) :
    ∃ N : Set V, IsOpen N ∧ (⟨c, hcV⟩ : V) ∈ N ∧
      ∀ t ∈ N, ∀ y : C c,
        f t.val (plumbingFibreMap (e := e) Φ hΦπ t y) ∈
            ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (p (β c) j) (2 * ρ) ↔
        f c y ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (p (β c) j) (2 * ρ) := by
  letI := A.chart
  let K := ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (p (β c) j) (2 * ρ)
  let O := outerRegion f (fun b ↦ p (β b)) c (ρ / 2)
  have hO : IsOpen O := by
    have heq : O = (⋃ i : Fin r, f c ⁻¹'
        (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (p (β c) i) (ρ / 2)))ᶜ := by
      ext y
      constructor
      · intro hy hbad
        obtain ⟨i, z, hz, he⟩ := Set.mem_iUnion.mp hbad
        exact (not_lt_of_ge (Metric.mem_closedBall.mp hz)) (hy i z he.symm)
      · intro hy i z hz
        apply lt_of_not_ge
        intro hd
        exact hy (Set.mem_iUnion.mpr ⟨i, z, Metric.mem_closedBall.mpr hd, hz.symm⟩)
    rw [heq]
    exact (isClosed_iUnion_of_finite (fun i ↦
      ((isCompact_closedBall (p (β c) i) (ρ / 2)).image
        OnePoint.continuous_coe).isClosed.preimage (A.cover_continuous c))).isOpen_compl
  have hK : IsClosed K :=
    ((isCompact_sphere (p (β c) j) (2 * ρ)).image OnePoint.continuous_coe).isClosed
  have hKO : f c ⁻¹' K ⊆ O := by
    intro y hy i z hz
    obtain ⟨u, hu, he⟩ := hy
    have huz := OnePoint.coe_injective (he.trans hz)
    subst u
    have hd := Metric.mem_sphere.mp hu
    by_cases hij : i = j
    · subst i
      linarith
    · have hs := hsep i j hij
      rw [← dist_eq_norm] at hs
      have ht := dist_triangle (p (β c) i) z (p (β c) j)
      rw [dist_comm (p (β c) i) z, hd] at ht
      linarith
  let G : V × C c → OnePoint ℂ := fun q ↦ σ (Φ q).val
  have hG : Continuous G :=
    A.sphere_holomorphic.continuous.comp (continuous_subtype_val.comp Φ.continuous)
  have hcompare (t : V) (y : C c) :
      G (t, y) = f t.val (plumbingFibreMap (e := e) Φ hΦπ t y) := by
    rw [← A.sphere_fibre t.val, plumbingFibreMap_val]
  obtain ⟨N, hN, hcN, hboundary⟩ := stationary_collar_preimage
    (⟨c, hcV⟩ : V) (f c) G hG (plumbingFibreMap (e := e) Φ hΦπ ⟨c, hcV⟩)
    (hcompare ⟨c, hcV⟩) O hO K hK hKO
    (fun z _ ↦ (HurwitzFamilyOuterDataProofs.cover_fibre_finite A c z).to_subtype)
    (fun t y hy ↦ hΦσ (t, y) hy)
  refine ⟨N, hN, hcN, fun t ht y ↦ ?_⟩
  rw [← hcompare t y]
  exact hboundary t ht y

#print axioms stationary_disc_boundary

end HodgeLean.Foundations.Program.HurwitzFamilyMovingRootProofs

namespace HodgeLean.Foundations.Program.HurwitzFamilyMovingRootWindowProofs

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

private theorem fibre_root_contMDiffOn [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (t : B) (j : Fin r)
    {n : ℕ} (hn : 1 ≤ n) {W : Set X} (hW : IsOpen W)
    (wT : X → ℂ) (hwT : ContinuousOn wT W)
    (hσ : ∀ x ∈ W, σ x = ((p (β (π x)) j + wT x ^ n : ℂ) : OnePoint ℂ)) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : C t ↦ wT (e t y).val)
      {y | (e t y).val ∈ W} := by
  letI := A.chart
  letI := A.manifold
  let i : C t → X := fun y ↦ (e t y).val
  let S := i ⁻¹' W
  let g := wT ∘ i
  have hi : Continuous i := continuous_subtype_val.comp (e t).continuous
  have hS : IsOpen S := hW.preimage hi
  have hg : ContinuousOn g S := hwT.comp hi.continuousOn (fun _ hy ↦ hy)
  have hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (σ ∘ i) :=
    A.sphere_holomorphic.comp (A.holomorphic_fibre t)
  intro y hy
  let φ := chartAt ℂ y
  let U := φ.target ∩ φ.symm ⁻¹' S
  have hU : IsOpen U := φ.isOpen_inter_preimage_symm hS
  have hφ := IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (chart_mem_atlas ℂ y)
  have hyφ : y ∈ φ.source := mem_chart_source ℂ y
  have hyU : φ y ∈ U := ⟨φ.map_source hyφ, by
    change φ.symm (φ y) ∈ S
    rwa [φ.left_inv hyφ]⟩
  have hpow : DifferentiableOn ℂ (fun z ↦ (g ∘ φ.symm) z ^ n) U := by
    intro z hz
    have hzT : z ∈ φ.target := hz.1
    have hzS : φ.symm z ∈ S := hz.2
    have hvalue : σ (i (φ.symm z)) =
        ((p (β t) j + g (φ.symm z) ^ n : ℂ) : OnePoint ℂ) := by
      have h := hσ _ hzS
      rw [show π (i (φ.symm z)) = t from (e t (φ.symm z)).property] at h
      exact h
    have hfiniteMem : σ (i (φ.symm z)) ∈ (chartAt ℂ ((0 : ℂ) : OnePoint ℂ)).source := by
      rw [b4cov_chartAt_coe, b4cov_chart0_source, hvalue]
      exact ⟨_, rfl⟩
    have hfinite := (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω)
      (x := ((0 : ℂ) : OnePoint ℂ))).contMDiffAt
      ((chartAt ℂ ((0 : ℂ) : OnePoint ℂ)).open_source.mem_nhds hfiniteMem)
    have hcoord := hfinite.comp z
      ((hf (φ.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas hφ hzT))
    have hd : DifferentiableAt ℂ
        (fun u ↦ b4cov_chart0 (σ (i (φ.symm u))) - p (β t) j) z := by
      exact ((contMDiffAt_iff_contDiffAt.mp hcoord).differentiableAt (by simp)).sub
        (differentiableAt_const (p (β t) j))
    have heq : EqOn (fun u ↦ (g ∘ φ.symm) u ^ n)
        (fun u ↦ b4cov_chart0 (σ (i (φ.symm u))) - p (β t) j) U := by
      intro u hu
      have huS : φ.symm u ∈ S := hu.2
      have hv := hσ _ huS
      rw [show π (i (φ.symm u)) = t from (e t (φ.symm u)).property] at hv
      change g (φ.symm u) ^ n = b4cov_chart0 (σ (i (φ.symm u))) - p (β t) j
      have hv' : σ (i (φ.symm u)) =
          ((p (β t) j + g (φ.symm u) ^ n : ℂ) : OnePoint ℂ) := hv
      have hcoordEq := (congrArg (fun q : OnePoint ℂ ↦ b4cov_chart0 q) hv').trans
        (b4cov_chart0_coe (p (β t) j + g (φ.symm u) ^ n))
      exact ((congrArg (fun q : ℂ ↦ q - p (β t) j) hcoordEq).trans
        (add_sub_cancel_left (p (β t) j) (g (φ.symm u) ^ n))).symm
    exact hd.differentiableWithinAt.congr heq (heq hz)
  have hgφ := hg.comp (φ.continuousOn_symm.mono inter_subset_left)
    (show MapsTo φ.symm U S from fun _ hz ↦ hz.2)
  have hana := ((rf3_root_differentiable U hU n hn _ hgφ hpow).analyticOnNhd hU)
    (φ y) hyU
  have hloc := (hana.contDiffAt.contMDiffAt).comp y
    ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := y)).contMDiffAt
      (φ.open_source.mem_nhds hyφ))
  refine (hloc.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [φ.open_source.mem_nhds hyφ] with u hu
  change g u = g (φ.symm (φ u))
  rw [φ.left_inv hu]

private theorem component_of_open_partition {Y I : Type} [TopologicalSpace Y]
    {P : Set Y} {W : I → Set Y} (ho : ∀ i, IsOpen (W i))
    (hd : Pairwise (fun i j ↦ Disjoint (W i) (W j)))
    (hc : P ⊆ ⋃ i, W i) (i : I) (hconn : IsPreconnected (P ∩ W i))
    {y : Y} (hy : y ∈ P ∩ W i) :
    connectedComponentIn P y = P ∩ W i := by
  classical
  let Q := ⋃ j : {j : I // j ≠ i}, W j.val
  have hQ : IsOpen Q := isOpen_iUnion fun j ↦ ho j.val
  have hdisj : Disjoint (W i) Q := by
    refine disjoint_left.mpr ?_
    intro v hv hvQ
    obtain ⟨j, hj⟩ := mem_iUnion.mp hvQ
    exact disjoint_left.mp (hd j.property.symm) hv hj
  have hcover : P ⊆ W i ∪ Q := by
    intro v hv
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hc hv)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  refine subset_antisymm ?_ (hconn.subset_connectedComponentIn hy inter_subset_left)
  intro v hv
  have hmem : (connectedComponentIn P y ∩ W i).Nonempty :=
    ⟨y, mem_connectedComponentIn hy.1, hy.2⟩
  have hsub := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (ho i) hQ hdisj ((connectedComponentIn_subset P y).trans hcover) hmem
  exact ⟨connectedComponentIn_subset P y hv, hsub hv⟩

/-- The fixed-centre power domain containing the moving branch value is preconnected. -/
private theorem power_domain_preconnected (a b : ℂ) {R : ℝ} (hb : ‖b - a‖ < R)
    {n : ℕ} (hn : 0 < n) : IsPreconnected {v : ℂ | ‖b + v ^ n - a‖ < R} := by
  have h0 : (0 : ℂ) ∈ {v : ℂ | ‖b + v ^ n - a‖ < R} := by
    simpa only [mem_setOf_eq, zero_pow hn.ne', add_zero] using hb
  exact ((rf7_power_domain_star a b R hb n).isPathConnected h0).isConnected.isPreconnected

private theorem component_image_of_boundary
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (H : Y ≃ₜ Z) {F : Y → OnePoint ℂ} {G : Z → OnePoint ℂ}
    (hF : Continuous F) (hG : Continuous G) (a : ℂ) (R : ℝ)
    (hboundary : ∀ y, G (H y) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere a R ↔
      F y ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere a R)
    (y : Y) (hy : F y ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball a R)
    (hHy : G (H y) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.ball a R) :
    H '' connectedComponentIn (F ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball a R)) y =
      connectedComponentIn (G ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball a R)) (H y) := by
  let I := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball a R
  let K := ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall a R
  let L := ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere a R
  have hI : IsOpen I := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hK : IsClosed K := ((isCompact_closedBall a R).image OnePoint.continuous_coe).isClosed
  have hIK : I ⊆ K := image_mono Metric.ball_subset_closedBall
  have hdisj : Disjoint I Kᶜ := disjoint_left.mpr (fun _ hi hk ↦ hk (hIK hi))
  have hcover : ∀ z ∉ L, z ∈ I ∪ Kᶜ := by
    intro z hz
    by_cases hzK : z ∈ K
    · obtain ⟨v, hv, rfl⟩ := hzK
      have hne : dist v a ≠ R := fun he ↦ hz ⟨v, Metric.mem_sphere.mpr he, rfl⟩
      exact Or.inl ⟨v, Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).lt_of_ne hne), rfl⟩
    · exact Or.inr hzK
  have havoid : Disjoint I L := by
    apply disjoint_left.mpr
    rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, he⟩
    have huv := OnePoint.coe_injective he
    subst u
    exact (Metric.mem_ball.mp hv).ne (Metric.mem_sphere.mp hu)
  have hside {T : Type} [TopologicalSpace T] {q : T → OnePoint ℂ} (hq : Continuous q)
      {S : Set T} (hS : IsPreconnected S) {s : T} (hs : s ∈ S) (hqs : q s ∈ I)
      (hSL : ∀ u ∈ S, q u ∉ L) : S ⊆ q ⁻¹' I := by
    have hqS := hS.image q hq.continuousOn
    have hsub : q '' S ⊆ I ∪ Kᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      exact hcover _ (hSL u hu)
    obtain h | h := IsPreconnected.subset_or_subset hI hK.isOpen_compl hdisj hsub hqS
    · exact fun u hu ↦ h ⟨u, hu, rfl⟩
    · exact False.elim (h ⟨s, hs, rfl⟩ (hIK hqs))
  let S := connectedComponentIn (F ⁻¹' I) y
  let T := connectedComponentIn (G ⁻¹' I) (H y)
  have hyS : y ∈ S := mem_connectedComponentIn hy
  have hHyT : H y ∈ T := mem_connectedComponentIn hHy
  have hfwd : H '' S ⊆ T := by
    have hS : IsPreconnected S := isPreconnected_connectedComponentIn
    have hsub : S ⊆ (G ∘ H) ⁻¹' I := hside (hG.comp H.continuous) hS hyS hHy
      (by
        intro u hu hb
        have huI : F u ∈ I := connectedComponentIn_subset (F ⁻¹' I) y hu
        exact disjoint_left.mp havoid huI ((hboundary u).mp hb))
    exact (hS.image H H.continuous.continuousOn).subset_connectedComponentIn
      ⟨y, hyS, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hsub hu)
  have hrev : H.symm '' T ⊆ S := by
    have hT : IsPreconnected T := isPreconnected_connectedComponentIn
    have hsub : T ⊆ (F ∘ H.symm) ⁻¹' I := hside (hF.comp H.symm.continuous) hT hHyT
      (show F (H.symm (H y)) ∈ I by rwa [H.symm_apply_apply]) (by
        intro u hu hb
        have he := (hboundary (H.symm u)).mpr hb
        rw [H.apply_symm_apply] at he
        have huI : G u ∈ I := connectedComponentIn_subset (G ⁻¹' I) (H y) hu
        exact disjoint_left.mp havoid huI he)
    exact (hT.image H.symm H.symm.continuous.continuousOn).subset_connectedComponentIn
      ⟨H y, hHyT, H.symm_apply_apply y⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hsub hu)
  exact subset_antisymm hfwd (fun u hu ↦ ⟨H.symm u, hrev ⟨u, hu, rfl⟩, H.apply_symm_apply u⟩)

private theorem component_model [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (t : B) [Nonempty (C t)] (a : ℂ) (j : Fin r)
    {m : ℕ} (W : Fin m → Set X) (hW : ∀ i, IsOpen (W i))
    (hd : Pairwise (fun i l ↦ Disjoint (W i) (W l)))
    (i : Fin m) (v : X → ℂ) (hv : ContinuousOn v (W i))
    {n : ℕ} (hn : 0 < n) {R : ℝ} (hshift : ‖p (β t) j - a‖ < R)
    (hσ : ∀ x ∈ W i, σ x = ((p (β (π x)) j + v x ^ n : ℂ) : OnePoint ℂ))
    (hinj : ∀ x ∈ W i, ∀ x' ∈ W i, π x = π x' → v x = v x' → x = x')
    (hsurj : ∀ z : ℂ, ‖p (β t) j + z ^ n - a‖ < R → ∃ x ∈ W i, π x = t ∧ v x = z)
    (hcover : ∀ y : C t, f t y ∈ rf7_sphereBall a R → ∃ l, (e t y).val ∈ W l) :
    ∃ w : OpenPartialHomeomorph (C t) ℂ,
      w ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C t) ∧
      w.source = {y | (e t y).val ∈ W i} ∧
      (∀ y ∈ w.source, w y = v (e t y).val) ∧
      {z : ℂ | ‖p (β t) j + z ^ n - a‖ < R} ⊆ w.target ∧
      ∀ y ∈ w.source, f t y ∈ rf7_sphereBall a R →
        connectedComponentIn (f t ⁻¹' rf7_sphereBall a R) y =
          (f t ⁻¹' rf7_sphereBall a R) ∩ {u | (e t u).val ∈ W i} ∧
        connectedComponentIn (f t ⁻¹' rf7_sphereBall a R) y =
          w.symm '' {z : ℂ | ‖p (β t) j + z ^ n - a‖ < R} := by
  let inc : C t → X := fun y ↦ (e t y).val
  let S (k : Fin m) := inc ⁻¹' W k
  let P := f t ⁻¹' rf7_sphereBall a R
  let g := v ∘ inc
  let M := {z : ℂ | ‖p (β t) j + z ^ n - a‖ < R}
  have ho (k : Fin m) : IsOpen (S k) :=
    (hW k).preimage (continuous_subtype_val.comp (e t).continuous)
  have hginj : InjOn g (S i) := by
    intro y hy y' hy' h
    apply (e t).injective
    apply Subtype.ext
    exact hinj _ hy _ hy' ((e t y).property.trans (e t y').property.symm) h
  obtain ⟨w, hws, hwt, hwe, hwm⟩ :=
    rf8_chart_of_injOn (S i) (ho i) g (fibre_root_contMDiffOn A t j hn (hW i) v hv hσ) hginj
  have hval (y : C t) (hy : y ∈ S i) :
      f t y = ((p (β t) j + g y ^ n : ℂ) : OnePoint ℂ) := by
    rw [← A.sphere_fibre t y]
    have h := hσ (inc y) hy
    rw [show π (inc y) = t from (e t y).property] at h
    exact h
  have hq (y : C t) (hy : y ∈ S i) : y ∈ P ↔ g y ∈ M := by
    change f t y ∈ rf7_sphereBall a R ↔ _
    rw [hval y hy]
    constructor
    · rintro ⟨z, hz, he⟩
      rw [OnePoint.coe_injective he, Metric.mem_ball, dist_eq_norm] at hz
      exact hz
    · exact fun hz ↦ ⟨_, Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz), rfl⟩
  have hM : M ⊆ w.target := by
    intro z hz
    obtain ⟨x, hx, hxt, hvx⟩ := hsurj z hz
    let y := (e t).symm ⟨x, hxt⟩
    have he : inc y = x := congrArg Subtype.val ((e t).apply_symm_apply ⟨x, hxt⟩)
    rw [hwt]
    exact ⟨y, show inc y ∈ W i from he.symm ▸ hx, (congrArg v he).trans hvx⟩
  have himage : w.symm '' M = P ∩ S i := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hwy := w.map_target (hM hz)
      have hy : w.symm z ∈ S i := hws ▸ hwy
      refine ⟨(hq _ hy).mpr ?_, hy⟩
      rwa [← hwe _ hy, w.right_inv (hM hz)]
    · rintro ⟨hyP, hy⟩
      exact ⟨g y, (hq y hy).mp hyP, by rw [← hwe _ hy, w.left_inv (hws.symm ▸ hy)]⟩
  have hconn : IsPreconnected (P ∩ S i) := by
    rw [← himage]
    exact (power_domain_preconnected a (p (β t) j) hshift hn).image _
      (w.continuousOn_symm.mono hM)
  refine ⟨w, hwm, hws, fun y hy ↦ hwe y (hws ▸ hy), hM, fun y hy hyP ↦ ?_⟩
  have hcomp := component_of_open_partition ho
    (fun k l hkl ↦ Disjoint.preimage _ (hd hkl))
    (show P ⊆ ⋃ k, S k from fun x hx ↦ mem_iUnion.mpr (hcover x hx))
    i hconn (show y ∈ P ∩ S i from ⟨hyP, hws ▸ hy⟩)
  exact ⟨hcomp, hcomp.trans himage.symm⟩

private theorem collar_preimage_of_power_chart {Y : Type} [TopologicalSpace Y]
    (F : Y → OnePoint ℂ) (a : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (w : OpenPartialHomeomorph Y ℂ) (n : ℕ)
    (hpower : ∀ y ∈ w.source, F y = ((a + w y ^ n : ℂ) : OnePoint ℂ))
    {K : Set Y}
    (hK : K = w.symm '' {z : ℂ | ‖z ^ n‖ < 3 * ρ})
    (hT : {z : ℂ | ‖z ^ n‖ < 3 * ρ} ⊆ w.target) :
    K ∩ F ⁻¹' rf7_sphereAnnulus a ρ (2 * ρ) = w.symm '' b63r_annulus n ρ := by
  have han : b63r_annulus n ρ ⊆ {z : ℂ | ‖z ^ n‖ < 3 * ρ} := by
    intro z hz
    rw [mem_setOf_eq, norm_pow]
    exact hz.2.trans (by linarith)
  have hadd (z : ℂ) : dist (a + z ^ n) a = ‖z‖ ^ n := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_pow]
  rw [hK]
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, b, hb, he⟩
    have hp := hpower _ (w.map_target (hT hz))
    rw [w.right_inv (hT hz)] at hp
    have hbz := OnePoint.coe_injective (he.trans hp)
    change ρ < dist b a ∧ dist b a < 2 * ρ at hb
    rw [hbz, hadd] at hb
    exact ⟨z, hb, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hp := hpower _ (w.map_target (hT (han hz)))
    rw [w.right_inv (hT (han hz))] at hp
    refine ⟨⟨z, han hz, rfl⟩, a + z ^ n, ?_, hp.symm⟩
    change ρ < dist (a + z ^ n) a ∧ dist (a + z ^ n) a < 2 * ρ
    rwa [hadd]

private theorem collar_eq_chart_image {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (F : Y → OnePoint ℂ) (a : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 1 ≤ n)
    (u : OpenPartialHomeomorph Y ℂ)
    (hT : closure (b63r_annulus n ρ) ⊆ u.target)
    (hcompact : IsCompact (closure (b63r_annulus n ρ)))
    {K : Set Y} (huK : u.source ⊆ K)
    (hpower : ∀ y ∈ u.source, F y = ((a + u y ^ n : ℂ) : OnePoint ℂ))
    (hconn : IsPreconnected (K ∩ F ⁻¹' rf7_sphereAnnulus a ρ (2 * ρ))) :
    K ∩ F ⁻¹' rf7_sphereAnnulus a ρ (2 * ρ) = u.symm '' b63r_annulus n ρ := by
  let S := b63r_annulus n ρ
  let L := K ∩ F ⁻¹' rf7_sphereAnnulus a ρ (2 * ρ)
  have hsub : S ⊆ u.target := subset_closure.trans hT
  have hpow (z : ℂ) (hz : z ∈ u.target) :
      F (u.symm z) = ((a + z ^ n : ℂ) : OnePoint ℂ) := by
    rw [hpower _ (u.map_target hz), u.right_inv hz]
  have hadd (z : ℂ) : dist (a + z ^ n) a = ‖z‖ ^ n := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_pow]
  have hopen : IsOpen (u.symm '' S) :=
    u.symm.isOpen_image_of_subset_source (rf4_annulus_isOpen n ρ) hsub
  have hclosed : IsClosed (u.symm '' closure S) :=
    (hcompact.image_of_continuousOn (u.continuousOn_symm.mono hT)).isClosed
  have hleft : u.symm '' S ⊆ L := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨huK (u.map_target (hsub hz)), a + z ^ n, ?_, (hpow z (hsub hz)).symm⟩
    change ρ < dist (a + z ^ n) a ∧ dist (a + z ^ n) a < 2 * ρ
    rwa [hadd]
  have he : L ∩ (u.symm '' closure S) = u.symm '' S := by
    refine subset_antisymm ?_ (fun y hy ↦ ⟨hleft hy, image_mono subset_closure hy⟩)
    rintro y ⟨⟨-, b, hb, hby⟩, z, hz, rfl⟩
    have h := OnePoint.coe_injective (hby.trans (hpow z (hT hz)))
    change ρ < dist b a ∧ dist b a < 2 * ρ at hb
    rw [h, hadd] at hb
    exact ⟨z, hb, rfl⟩
  refine subset_antisymm ?_ hleft
  have hcover : L ⊆ (u.symm '' S) ∪ (u.symm '' closure S)ᶜ := by
    intro y hy
    by_cases hc : y ∈ u.symm '' closure S
    · exact Or.inl (he ▸ (show y ∈ L ∩ (u.symm '' closure S) from ⟨hy, hc⟩))
    · exact Or.inr hc
  have hd : Disjoint (u.symm '' S) (u.symm '' closure S)ᶜ :=
    disjoint_left.mpr (fun _ hy hz ↦ hz (image_mono subset_closure hy))
  have hne := (rf8_annulus_isConnected hn hρ).nonempty.image u.symm
  exact hconn.subset_left_of_subset_union hopen hclosed.isOpen_compl hd hcover
    (by obtain ⟨y, hy⟩ := hne; exact ⟨y, hleft hy, hy⟩)

private theorem chart_fibre_card {Y : Type} [TopologicalSpace Y]
    (F : Y → OnePoint ℂ) (b z : ℂ) (hz : z ≠ b)
    (w : OpenPartialHomeomorph Y ℂ) {n : ℕ} (hn : 0 < n)
    (hpow : ∀ y ∈ w.source, F y = ((b + w y ^ n : ℂ) : OnePoint ℂ))
    {M : Set ℂ} (hMT : M ⊆ w.target) (hM : ∀ u : ℂ, u ^ n = z - b → u ∈ M) :
    Nat.card ↥((w.symm '' M) ∩ F ⁻¹' {((z : ℂ) : OnePoint ℂ)}) = n := by
  let P := (w.symm '' M) ∩ F ⁻¹' {((z : ℂ) : OnePoint ℂ)}
  have hsource (y : P) : y.val ∈ w.source := by
    obtain ⟨u, hu, he⟩ := y.property.1
    rw [← he]
    exact w.map_target (hMT hu)
  let root (y : P) : {u : ℂ // u ^ n = z - b} := ⟨w y.val, by
    have h := OnePoint.coe_injective ((hpow y.val (hsource y)).symm.trans y.property.2)
    linear_combination h⟩
  let inv (u : {u : ℂ // u ^ n = z - b}) : P := ⟨w.symm u.val, ⟨u.val, hM _ u.property, rfl⟩, by
    have h := hpow _ (w.map_target (hMT (hM _ u.property)))
    rw [w.right_inv (hMT (hM _ u.property)), u.property] at h
    change F (w.symm u.val) = _
    rw [h, add_comm b, sub_add_cancel]⟩
  let E : P ≃ {u : ℂ // u ^ n = z - b} :=
    ⟨root, inv, fun y ↦ Subtype.ext (w.left_inv (hsource y)),
      fun u ↦ Subtype.ext (w.right_inv (hMT (hM _ u.property)))⟩
  exact (Nat.card_congr E).trans (rf7_power_fibre_card n hn (z - b) (sub_ne_zero.mpr hz))

private theorem fibre_card_transport {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (H : Y ≃ₜ Z) (F : Y → OnePoint ℂ) (G : Z → OnePoint ℂ)
    (P : Set Y) (z : ℂ) (h : ∀ y : Y, G (H y) = (z : OnePoint ℂ) ↔ F y = (z : OnePoint ℂ)) :
    Nat.card ↥(H '' P ∩ G ⁻¹' {((z : ℂ) : OnePoint ℂ)}) =
      Nat.card ↥(P ∩ F ⁻¹' {((z : ℂ) : OnePoint ℂ)}) := by
  have he (y : Y) : y ∈ P ∩ F ⁻¹' {((z : ℂ) : OnePoint ℂ)} ↔
      H y ∈ H '' P ∩ G ⁻¹' {((z : ℂ) : OnePoint ℂ)} := by
    constructor
    · rintro ⟨hy, hz⟩
      exact ⟨⟨_, hy, rfl⟩, (h _).mpr hz⟩
    · rintro ⟨⟨x, hx, he⟩, hz⟩
      exact ⟨H.injective he ▸ hx, (h _).mp hz⟩
  exact Nat.card_congr (H.subtype he).symm.toEquiv

private def anchorWindow [TopologicalSpace B] {V : Set B} {c : B}
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (y : C c) (N : Set V) (V₁ : Set B) (W : Set X) :
    Set V :=
  N ∩ (Subtype.val ⁻¹' V₁ ∩ (fun t : V ↦ (Φ (t, y)).val) ⁻¹' W)

private theorem mem_anchorWindow [TopologicalSpace B] {V : Set B} {c : B}
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (y : C c) (N : Set V) (V₁ : Set B)
    (W : Set X) (t : V) :
    t ∈ anchorWindow Φ y N V₁ W ↔ t ∈ N ∧ t.val ∈ V₁ ∧ (Φ (t, y)).val ∈ W := Iff.rfl

set_option maxHeartbeats 400000 in
theorem plumbing_moving_root_continuous_window_aux [FiniteDimensional ℂ E] [TopologicalSpace B]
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
    (hΦσ : ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (Φ q).val = f c q.2)
    (k : Fin D.m) :
    ∃ U' : Set B, IsOpen U' ∧ c ∈ U' ∧ ∃ (W : Set X) (wT : X → ℂ), IsOpen W ∧
      ContinuousOn wT W ∧
      (∀ x ∈ W,
        σ x = ((p (β (π x)) (idx k) + wT x ^ D.deg k : ℂ) : OnePoint ℂ)) ∧
      ∀ t : V, t.val ∈ U' → ∃ w : OpenPartialHomeomorph (C t) ℂ,
        w ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C t) ∧
        (∀ y, y ∈ w.source ↔ (e t y).val ∈ W) ∧
        (∀ y ∈ w.source, w y = wT (e t y).val) ∧
        {v : ℂ | ‖v ^ D.deg k + (p (β t) (idx k) - p (β c) (idx k))‖ ≤ 2 * D.r} ⊆ w.target ∧
        w.symm '' rf4_innerDisc (D.deg k) D.r (p (β t) (idx k) - p (β c) (idx k)) =
          plumbingFibreMap (e := e) Φ hΦπ t '' connectedComponentIn
            (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (2 * ρ))) (ram k).val ∧
        ∀ a ∈ b63r_annulus (D.deg k) D.r,
          (Φ (t, (D.P.chart (D.ann k)).symm a)).val ∈ W := by
  classical
  let j := idx k
  let a := p (β c) j
  let u := D.P.chart (D.ann k)
  let n₀ := D.deg k
  let S := b63r_annulus n₀ ρ
  let x₀ := (ram k).val
  let P (t : B) (R : ℝ) := f t ⁻¹' rf7_sphereBall a R
  let H (t : V) := plumbingFibreMap (e := e) Φ hΦπ t
  have ha : D.c k = a := (hram k).2
  have fixed (t : V) (y : C c) (hy : y ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) :
      f t.val (H t y) = f c y := by
    rw [← A.sphere_fibre t.val, plumbingFibreMap_val]
    exact hΦσ (t, y) hy
  have hannRadius : b63r_annulus n₀ D.r = S := congrArg (b63r_annulus n₀) hDr
  have hpiece : D.P.piece (D.ann k) = S := (D.hann k).trans hannRadius
  have hUT : closure S ⊆ u.target := by
    rw [← hpiece]
    exact D.P.contained _
  have hUC : IsCompact (closure S) := by
    rw [← hpiece]
    exact D.P.compact _
  have hUS : S ⊆ u.target := subset_closure.trans hUT
  have hUP (y : C c) (hy : y ∈ u.source) :
      f c y = ((a + u y ^ n₀ : ℂ) : OnePoint ℂ) := by
    rw [← ha]
    exact (hann k).2 y hy
  have hU3 : u.source ⊆ connectedComponentIn (P c (3 * ρ)) x₀ := by
    simpa only [P, rf7_sphereBall, ← ha] using (hann k).1
  have hA (v : ℂ) (hv : v ∈ S) :
      f c (u.symm v) = ((a + v ^ n₀ : ℂ) : OnePoint ℂ) := by
    rw [hUP _ (u.map_target (hUS hv)), u.right_inv (hUS hv)]
  have hval2 (t : V) (v : ℂ) (hv : v ∈ S) : H t (u.symm v) ∈ P t.val (2 * ρ) := by
    refine ⟨a + v ^ n₀, Metric.mem_ball.mpr ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_pow]
      exact hv.2
    · exact ((fixed t _ (hsrc _ (u.map_target (hUS hv)))).trans (hA v hv)).symm
  obtain ⟨V₁, hV₁, hc₁, hsub, m, J, n, W, v, hW, hdisj, hσ, hu, hs, hcov⟩ :=
    HurwitzFamilyTrivialisation.HurwitzFamilyAtlas.exists_moving_discs_of_two_radius_sep A hβ hπ c (show 0 < 3 * ρ by positivity)
      (fun i l hil ↦ by linarith [hsep i l hil]) hV hcV
      (fun t ht i ↦ by linarith [hsmall t ht i])
  have hwin (t : B) (ht : t ∈ V₁) (y : C t) (R : ℝ) (hR : R ≤ 3 * ρ)
      (hy : y ∈ P t R) :
      ∃ i, J i = j ∧ (e t y).val ∈ W i := by
    obtain ⟨z, hz, he⟩ := hy
    exact hcov _ ((e t y).property.symm ▸ ht) j z
      ((A.sphere_fibre t y).trans he.symm) ((Metric.mem_ball.mp hz).trans_le hR)
  have models (t : B) [Nonempty (C t)] (ht : t ∈ V₁) (i : Fin m) (hi : J i = j)
      (R : ℝ) (hR : R ≤ 3 * ρ) (hsR : ρ / 2 ≤ R) :
      ∃ w : OpenPartialHomeomorph (C t) ℂ,
        w ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C t) ∧
        w.source = {y | (e t y).val ∈ W i} ∧
        (∀ y ∈ w.source, w y = v i (e t y).val) ∧
        {z : ℂ | ‖p (β t) j + z ^ n i - a‖ < R} ⊆ w.target ∧
        ∀ y ∈ w.source, y ∈ P t R →
          connectedComponentIn (P t R) y = P t R ∩ {y | (e t y).val ∈ W i} ∧
          connectedComponentIn (P t R) y = w.symm '' {z : ℂ | ‖p (β t) j + z ^ n i - a‖ < R} := by
    apply component_model A t a j W (fun l ↦ (hW l).2.1) hdisj i (v i) (hW i).2.2 (hW i).1
      ((hsmall t (hsub ht) j).trans_le hsR)
    · intro x hx
      simpa only [hi] using (hσ i x hx).2
    · exact hu i
    · intro z hz
      apply hs i t ht z
      simpa only [hi] using hz.trans_le hR
    · intro y hy
      obtain ⟨l, -, hl⟩ := hwin t ht y R hR hy
      exact ⟨l, hl⟩
  have hbranch (R : ℝ) (hR : 0 < R) : x₀ ∈ P c R :=
    ⟨a, Metric.mem_ball_self hR, (hram k).1.symm⟩
  obtain ⟨l, hl, hxl⟩ := hwin c hc₁ x₀ (2 * ρ) (by linarith) (hbranch _ (by positivity))
  letI : Nonempty (C c) := ⟨x₀⟩
  obtain ⟨q₃, -, hq₃s, hq₃e, hq₃t, hq₃⟩ := models c hc₁ l hl (3 * ρ) le_rfl (by linarith)
  obtain ⟨q₂, -, hq₂s, -, -, hq₂⟩ := models c hc₁ l hl (2 * ρ) (by linarith) (by linarith)
  have K₃ := hq₃ x₀ (hq₃s.symm ▸ hxl) (hbranch _ (by positivity))
  have K₂ := (hq₂ x₀ (hq₂s.symm ▸ hxl) (hbranch _ (by positivity))).1
  have hnorm₀ (z : ℂ) (d : ℕ) : p (β c) j + z ^ d - a = z ^ d :=
    add_sub_cancel_left a (z ^ d)
  have hK₃image : connectedComponentIn (P c (3 * ρ)) x₀ =
      q₃.symm '' {z : ℂ | ‖z ^ n l‖ < 3 * ρ} := by
    simpa only [hnorm₀] using K₃.2
  have hq₃target : {z : ℂ | ‖z ^ n l‖ < 3 * ρ} ⊆ q₃.target := by
    simpa only [hnorm₀] using hq₃t
  have hq₃power (y : C c) (hy : y ∈ q₃.source) :
      f c y = ((a + q₃ y ^ n l : ℂ) : OnePoint ℂ) := by
    rw [← A.sphere_fibre c y, hq₃e y hy]
    have hp := (hσ l _ (hq₃s ▸ hy)).2
    rw [show π (e c y).val = c from (e c y).property, hl] at hp
    exact hp
  have hconn : IsPreconnected (connectedComponentIn (P c (3 * ρ)) x₀ ∩
      f c ⁻¹' rf7_sphereAnnulus a ρ (2 * ρ)) := by
    rw [collar_preimage_of_power_chart (f c) a hρ q₃ (n l) hq₃power hK₃image hq₃target]
    refine (rf8_annulus_isConnected (hW l).1 hρ).isPreconnected.image _
      (q₃.continuousOn_symm.mono ?_)
    intro z hz
    apply hq₃target
    rw [mem_setOf_eq, norm_pow]
    exact hz.2.trans (by linarith)
  have hcollar := collar_eq_chart_image (f c) a hρ (D.hdeg k) u hUT hUC hU3 hUP hconn
  have hann₂ (b : ℂ) (hb : b ∈ S) : u.symm b ∈ connectedComponentIn (P c (2 * ρ)) x₀ := by
    rw [K₂]
    refine ⟨?_, (K₃.1 ▸ hU3 (u.map_target (hUS hb))).2⟩
    exact ⟨a + b ^ n₀, Metric.mem_ball.mpr (by rw [dist_eq_norm, add_sub_cancel_left, norm_pow]; exact hb.2),
      (hA b hb).symm⟩
  have hPsub : P c (2 * ρ) ⊆ P c (3 * ρ) := by
    rintro y ⟨z, hz, he⟩
    exact ⟨z, Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans (by linarith)), he⟩
  have hKsub : connectedComponentIn (P c (2 * ρ)) x₀ ⊆ connectedComponentIn (P c (3 * ρ)) x₀ := by
    rw [K₂, K₃.1]
    exact fun _ hy ↦ ⟨hPsub hy.1, hy.2⟩
  obtain ⟨b₀, hb₀⟩ := (rf8_annulus_isConnected (D.hdeg k) hρ).nonempty
  let y₀ := u.symm b₀
  let z₀ := a + b₀ ^ n₀
  let t₀ : V := ⟨c, hcV⟩
  have hzdist : dist z₀ a = ‖b₀‖ ^ n₀ := by
    dsimp [z₀]
    rw [dist_eq_norm, add_sub_cancel_left, norm_pow]
  have hzd : ρ < dist z₀ a ∧ dist z₀ a < 2 * ρ := by rwa [hzdist]
  have hza : z₀ ≠ a := by intro h; rw [h, dist_self] at hzd; linarith [hzd.1]
  obtain ⟨i, hi, hxi⟩ := hwin c hc₁ (H t₀ y₀) (2 * ρ) (by linarith) (hval2 t₀ b₀ hb₀)
  have href : ∀ t : V, t.val ∈ V₁ → (e t.val (H t y₀)).val ∈ W i →
      ∃ w : OpenPartialHomeomorph (C t.val) ℂ,
        w ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C t.val) ∧
        w.source = {y | (e t.val y).val ∈ W i} ∧
        (∀ y ∈ w.source, w y = v i (e t.val y).val) ∧
        {z : ℂ | ‖p (β t.val) j + z ^ n i - a‖ < 2 * ρ} ⊆ w.target ∧
        connectedComponentIn (P t.val (2 * ρ)) (H t y₀) =
          P t.val (2 * ρ) ∩ {y | (e t.val y).val ∈ W i} ∧
        connectedComponentIn (P t.val (2 * ρ)) (H t y₀) =
          w.symm '' {z : ℂ | ‖p (β t.val) j + z ^ n i - a‖ < 2 * ρ} := by
    intro t ht hxt
    letI : Nonempty (C t.val) := ⟨H t y₀⟩
    obtain ⟨w, hm, hws, hwe, hwt, hwp⟩ := models t.val ht i hi (2 * ρ) (by linarith) (by linarith)
    exact ⟨w, hm, hws, hwe, hwt, hwp _ (hws.symm ▸ hxt) (hval2 t b₀ hb₀)⟩
  obtain ⟨N, hN, hcN, hboundary⟩ :=
    HurwitzFamilyMovingRootProofs.stationary_disc_boundary A c hρ hsep hcV Φ hΦπ hΦσ j
  have htransport (t : V) (ht : t ∈ N) :
      H t '' connectedComponentIn (P c (2 * ρ)) x₀ =
        connectedComponentIn (P t.val (2 * ρ)) (H t y₀) := by
    have he := connectedComponentIn_eq (hann₂ b₀ hb₀)
    rw [he]
    exact component_image_of_boundary (H t) (A.cover_continuous c)
      (A.cover_continuous t.val) a (2 * ρ) (hboundary t ht) y₀
      (connectedComponentIn_subset (P c (2 * ρ)) x₀ (hann₂ b₀ hb₀)) (hval2 t b₀ hb₀)
  have hzO : f c ⁻¹' {((z₀ : ℂ) : OnePoint ℂ)} ⊆ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) := by
    intro y hy j' z hz
    have hyz : f c y = (z₀ : OnePoint ℂ) := hy
    have he : z₀ = z := OnePoint.coe_injective (hyz.symm.trans hz)
    subst z
    by_cases hj : j' = j
    · subst j'
      exact (half_lt_self hρ).trans hzd.1
    · have ht := dist_triangle (p (β c) j') z₀ a
      rw [dist_comm (p (β c) j') z₀, dist_eq_norm (p (β c) j') a] at ht
      exact by linarith [hsep j' j hj, hzd.2]
  letI := A.chart
  have hG : Continuous (fun q : V × C c ↦ σ (Φ q).val) :=
    A.sphere_holomorphic.continuous.comp (continuous_subtype_val.comp Φ.continuous)
  have hGf (t : V) (y : C c) : σ (Φ (t, y)).val = f t.val (H t y) := by
    rw [← A.sphere_fibre t.val, plumbingFibreMap_val]
  obtain ⟨N₀, -, hcN₀, hsingleton⟩ := HurwitzFamilyMovingRootProofs.stationary_collar_preimage
    t₀ (f c) (fun q : V × C c ↦ σ (Φ q).val) hG (H t₀) (hGf t₀)
    _ (A.outerRegion_isOpen_injOn c (show 0 ≤ ρ / 2 by positivity)).1
    {((z₀ : ℂ) : OnePoint ℂ)} isClosed_singleton hzO
    (fun z _ ↦ (HurwitzFamilyOuterDataProofs.cover_fibre_finite A c z).to_subtype)
    (fun t y hy ↦ hΦσ (t, y) hy)
  have hsingle (y : C c) : f c (H t₀ y) = (z₀ : OnePoint ℂ) ↔ f c y = (z₀ : OnePoint ℂ) := by
    simpa only [hGf t₀, mem_singleton_iff] using hsingleton t₀ hcN₀ y
  have hdegree : n i = n₀ := by
    obtain ⟨w, -, hws, hwe, hwt, -, hwK⟩ := href t₀ hc₁ hxi
    have hwval (y : C c) (hy : y ∈ w.source) :
        f c y = ((a + w y ^ n i : ℂ) : OnePoint ℂ) := by
      rw [← A.sphere_fibre c y, hwe y hy]
      have hp := (hσ i _ (hws ▸ hy)).2
      rw [show π (e c y).val = c from (e c y).property, hi] at hp
      exact hp
    have hncard := chart_fibre_card (f c) a z₀ hza w (hW i).1 hwval hwt
      (fun z hz ↦ by
        rw [mem_setOf_eq, hz, add_comm a, sub_add_cancel, ← dist_eq_norm]
        exact hzd.2)
    have h₀card := chart_fibre_card (f c) a z₀ hza u (by have := D.hdeg k; omega) hUP hUS
      (fun z hz ↦ by
        change ρ < ‖z‖ ^ n₀ ∧ ‖z‖ ^ n₀ < 2 * ρ
        rwa [← norm_pow, hz, ← dist_eq_norm])
    have hseam : (connectedComponentIn (P c (2 * ρ)) x₀ ∩
        f c ⁻¹' {((z₀ : ℂ) : OnePoint ℂ)}) =
        (u.symm '' S) ∩ f c ⁻¹' {((z₀ : ℂ) : OnePoint ℂ)} := by
      ext y
      constructor
      · rintro ⟨hy, hz⟩
        refine ⟨?_, hz⟩
        rw [← hcollar]
        have hyz : f c y = (z₀ : OnePoint ℂ) := hz
        exact ⟨hKsub hy, z₀, hzd, hyz.symm⟩
      · rintro ⟨⟨z, hz, rfl⟩, hfz⟩
        exact ⟨hann₂ z hz, hfz⟩
    have ht := fibre_card_transport (H t₀) (f c) (f c)
      (connectedComponentIn (P c (2 * ρ)) x₀) z₀ hsingle
    rw [htransport t₀ hcN, hwK, hseam, hncard, h₀card] at ht
    exact ht
  let L := anchorWindow Φ y₀ N V₁ (W i)
  have hL : IsOpen L := hN.inter ((hV₁.preimage continuous_subtype_val).inter
    ((hW i).2.1.preimage (continuous_subtype_val.comp
      (Φ.continuous.comp (continuous_id.prodMk continuous_const)))))
  have hcL : t₀ ∈ L := (mem_anchorWindow _ _ _ _ _ _).mpr ⟨hcN, hc₁, by
    rw [← plumbingFibreMap_val]
    exact hxi⟩
  let U' : Set B := Subtype.val '' L
  have hU' : IsOpen U' := hV.isOpenMap_subtype_val L hL
  have hwσ (x : X) (hx : x ∈ W i) :
      σ x = ((p (β (π x)) j + v i x ^ n₀ : ℂ) : OnePoint ℂ) := by
    simpa only [hi, hdegree] using (hσ i x hx).2
  refine ⟨U', hU', ⟨t₀, hcL, rfl⟩, W i, v i, (hW i).2.1, (hW i).2.2, hwσ, ?_⟩
  intro t ht
  have htL : t ∈ L := by
    obtain ⟨q, hq, hqt⟩ := ht
    exact (Subtype.ext hqt : q = t) ▸ hq
  obtain ⟨htN, htV₁, htW⟩ := (mem_anchorWindow _ _ _ _ _ _).mp htL
  have hxt : (e t.val (H t y₀)).val ∈ W i := by
    rw [plumbingFibreMap_val]
    exact htW
  obtain ⟨w, hwm, hws, hwe, -, hmatch, hmodel⟩ := href t htV₁ hxt
  have hdisc := htransport t htN
  have hnorm (z : ℂ) : p (β t.val) j + z ^ n i - a =
      z ^ n₀ + (p (β t.val) j - a) := by rw [hdegree]; abel
  have hclosed : {z : ℂ | ‖z ^ n₀ + (p (β t.val) j - a)‖ ≤ 2 * D.r} ⊆ w.target := by
    intro z hz
    have hz' : ‖p (β t.val) (J i) + z ^ n i - p (β c) (J i)‖ < 3 * ρ := by
      rw [hi]
      change ‖p (β t.val) j + z ^ n i - a‖ < 3 * ρ
      rw [hnorm]
      exact (show ‖z ^ n₀ + (p (β t.val) j - a)‖ ≤ 2 * D.r from hz).trans_lt (by rw [hDr]; linarith)
    obtain ⟨x, hx, htx, hvx⟩ := hs i t.val htV₁ z hz'
    let y := (e t.val).symm ⟨x, htx⟩
    have he : (e t.val y).val = x := congrArg Subtype.val ((e t.val).apply_symm_apply ⟨x, htx⟩)
    have hy : y ∈ w.source := by
      rw [hws]
      change (e t.val y).val ∈ W i
      rwa [he]
    rw [← hvx, ← he, ← hwe y hy]
    exact w.map_source hy
  have hinner : {z : ℂ | ‖p (β t.val) j + z ^ n i - a‖ < 2 * ρ} =
      rf4_innerDisc n₀ D.r (p (β t.val) j - a) := by
    ext z
    simp only [mem_setOf_eq, hnorm, rf4_innerDisc, hDr]
  refine ⟨w, hwm, fun y ↦ by rw [hws]; rfl, hwe, hclosed, ?_, ?_⟩
  · rw [ha, ← hinner]
    exact hmodel.symm.trans hdisc.symm
  · intro b hb
    have hbS : b ∈ S := by
      rw [← hannRadius]
      exact hb
    let K := H t '' (u.symm '' S)
    have hconnK : IsPreconnected K :=
      ((rf8_annulus_isConnected (D.hdeg k) hρ).isPreconnected.image _
        (u.continuousOn_symm.mono hUS)).image _ (H t).continuous.continuousOn
    have hsubK : K ⊆ P t.val (2 * ρ) := by
      rintro _ ⟨_, ⟨a', ha', rfl⟩, rfl⟩
      exact hval2 t a' ha'
    have hK : K ⊆ connectedComponentIn (P t.val (2 * ρ)) (H t y₀) :=
      hconnK.subset_connectedComponentIn ⟨y₀, ⟨b₀, hb₀, rfl⟩, rfl⟩ hsubK
    have hbW : (e t.val (H t (u.symm b))).val ∈ W i :=
      (hmatch ▸ hK ⟨u.symm b, ⟨b, hbS, rfl⟩, rfl⟩).2
    rw [plumbingFibreMap_val] at hbW
    exact hbW

theorem analytic_moving_power_coordinate_aux [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (j : Fin r) {n : ℕ} (hn : 0 < n) {W : Set X} (hW : IsOpen W)
    (wT : X → ℂ) (hwT : ContinuousOn wT W)
    (hσ : ∀ x ∈ W,
      σ x = ((p (β (π x)) j + wT x ^ n : ℂ) : OnePoint ℂ)) :
    ∀ φ ∈ A.chart.atlas, AnalyticOn ℂ (wT ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' W) := by
  letI := A.chart
  letI := A.manifold
  have chartInv (φ : OpenPartialHomeomorph X (E × ℂ))
      (hφ : φ ∈ A.chart.atlas) {z : E × ℂ} (hz : z ∈ φ.target) :
      ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ω φ.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ) hz
  have chartNhd (φ : OpenPartialHomeomorph X (E × ℂ)) {z : E × ℂ}
      (hz : z ∈ φ.target) (hw : φ.symm z ∈ W) :
      ∀ᶠ u in 𝓝 z, u ∈ φ.target ∧ φ.symm u ∈ W :=
    Filter.Eventually.and (φ.open_target.mem_nhds hz)
      ((φ.symm.continuousAt hz).preimage_mem_nhds (hW.mem_nhds hw))
  have rootContinuous (φ : OpenPartialHomeomorph X (E × ℂ)) {z : E × ℂ}
      (hz : z ∈ φ.target) (hw : φ.symm z ∈ W) : ContinuousAt (wT ∘ φ.symm) z :=
    (hwT.continuousAt (hW.mem_nhds hw)).comp (φ.symm.continuousAt hz)
  intro φ hφ z hz
  have hzT : z ∈ φ.target := hz.1
  have hxW : φ.symm z ∈ W := hz.2
  have hxφ := φ.map_target hzT
  have hvalue := hσ (φ.symm z) hxW
  suffices h : ContDiffAt ℂ ω (wT ∘ φ.symm) z from h.analyticAt.analyticWithinAt
  by_cases hzero : wT (φ.symm z) = 0
  · have hbranch : σ (φ.symm z) = (p (β (π (φ.symm z))) j : OnePoint ℂ) := by
      simpa only [hzero, zero_pow hn.ne', add_zero] using hvalue
    obtain ⟨ψ, hψ, hxψ, m, hm, hψpow⟩ := A.power_chart (φ.symm z) j hbranch
    have ht : ψ (φ.symm z) ∈ ψ.target := ψ.map_source hxψ
    have heq : ∀ u ∈ ψ.target, ψ.symm u ∈ W → (wT ∘ ψ.symm) u ^ n = u.2 ^ m := by
      intro u hu huW
      have hp := (hσ (ψ.symm u) huW).symm.trans (hψpow _ (ψ.map_target hu))
      have hp' := OnePoint.coe_injective hp
      rw [ψ.right_inv hu] at hp'
      exact add_left_cancel hp'
    have hw : ψ.symm (ψ (φ.symm z)) ∈ W := by
      simpa only [ψ.left_inv hxψ] using hxW
    have hsnd : (ψ (φ.symm z)).2 = 0 := by
      have hp := heq _ ht hw
      rw [Function.comp_apply, ψ.left_inv hxψ, hzero, zero_pow hn.ne'] at hp
      by_contra hne
      exact pow_ne_zero m hne hp.symm
    have hp : ContDiffAt ℂ ω (wT ∘ ψ.symm) (ψ (φ.symm z)) := by
      have hcenter : ψ (φ.symm z) = ((ψ (φ.symm z)).1, 0) := Prod.ext rfl hsnd
      rw [hcenter]
      apply b6a_contDiffAt_root_product_monomial _ _ n m hn
      · rw [← hcenter]
        filter_upwards [chartNhd ψ ht hw] with u hu
        exact rootContinuous ψ hu.1 hu.2
      · rw [← hcenter]
        filter_upwards [chartNhd ψ ht hw] with u hu
        exact heq u hu.1 hu.2
    have htrans : ContDiffAt ℂ ω (ψ ∘ φ.symm) z :=
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hψ) hxψ).comp
        z (chartInv φ hφ hzT)).contDiffAt
    apply (hp.comp z htrans).congr_of_eventuallyEq
    filter_upwards [(φ.symm.continuousAt hzT) (ψ.open_source.mem_nhds hxψ)] with u hu
    exact congrArg wT (ψ.left_inv hu).symm
  · apply b6a_contDiffAt_of_pow _ _ n hn (rootContinuous φ hzT hxW) hzero
    have hfinite : σ (φ.symm z) ∈ b4cov_chart0.source := by
      rw [hvalue, b4cov_chart0_source]
      exact ⟨_, rfl⟩
    have hsphere : ContDiffAt ℂ ω (b4cov_chart0 ∘ σ ∘ φ.symm) z := by
      have hchart : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω b4cov_chart0 (σ (φ.symm z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (by
          change b4cov_chart0 ∈ ({b4cov_chart0, b4cov_chartInf} : Set _)
          exact Set.mem_insert _ _)) hfinite
      exact (hchart.comp z ((A.sphere_holomorphic (φ.symm z)).comp z
        (chartInv φ hφ hzT))).contDiffAt
    have ha : z.1 ∈ Set.range β :=
      ⟨π (φ.symm z), by simpa only [φ.right_inv hzT] using (A.fibred φ hφ _ hxφ).symm⟩
    have hproj : ContDiff ℂ ω (fun q : Fin r → ℂ ↦ q j) :=
      contDiff_apply ℂ (fun _ : Fin r ↦ ℂ) j
    have hbranch : ContDiffAt ℂ ω (fun u : E × ℂ ↦ p u.1 j) z :=
      hproj.contDiffAt.fun_comp z ((A.branch_analytic z.1 ha).contDiffAt.comp z contDiffAt_fst)
    apply (hsphere.sub hbranch).congr_of_eventuallyEq
    filter_upwards [chartNhd φ hzT hxW] with u hu
    have hbase := A.fibred φ hφ (φ.symm u) (φ.map_target hu.1)
    rw [φ.right_inv hu.1] at hbase
    change wT (φ.symm u) ^ n = b4cov_chart0 (σ (φ.symm u)) - p u.1 j
    rw [hσ _ hu.2, b4cov_chart0_coe, hbase, add_sub_cancel_left]

#print axioms plumbing_moving_root_continuous_window_aux
#print axioms analytic_moving_power_coordinate_aux

end HodgeLean.Foundations.Program.HurwitzFamilyMovingRootWindowProofs
