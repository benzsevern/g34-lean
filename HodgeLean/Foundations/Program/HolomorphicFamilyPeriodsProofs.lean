module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HolomorphicFamilyPeriodsDefs
public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesDefs
public import HodgeLean.Foundations.Program.AtlasPeriodTransport
public import HodgeLean.Foundations.Program.LocalPeriodKernelMatricesDefs
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cLoopRepresentatives
import HodgeLean.Foundations.Program.RelativeTorusFamily
import HodgeLean.Foundations.Program.PrymVariationFramesParamIntegral
import HodgeLean.Foundations.Program.MovingLoopSegments

/-! # Holomorphy of periods on flat cycles: proofs
The statements are for a holomorphic family atlas and the period lattice local system of a family of
curves.
-/

public section

noncomputable section

open Filter Topology AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff TensorProduct
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open HodgeLean.Foundations.Program.HolomorphicRelativeFrames
open HodgeLean.Foundations.Program.AtlasPeriodTransport
open HodgeLean.Foundations.Program.G34Native (GaloisCurveCover curvePeriodContinuation)

namespace HodgeLean.Foundations.Program.HolomorphicFamilyPeriodsProofs

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.HolomorphicFamilyPeriods

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem exists_moving_loop_integral_model_aux [FiniteDimensional ℂ E]
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    [∀ b, ConnectedSpace (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}}
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) (θ : relForm A U) {b₀ : B} (hb₀ : b₀ ∈ U)
    (γ : b3_SmoothLoop ℂ (C b₀)) :
    ∃ (N : Set B) (Γ : ∀ b, b3_SmoothLoop ℂ (C b)) (n : ℕ)
      (Φ : Fin n → E × ℂ → ℂ),
      IsOpen N ∧ b₀ ∈ N ∧ N ⊆ U ∧
      b6m_loopClass (C b₀) (Γ b₀) = b6m_loopClass (C b₀) γ ∧
      ContinuousOn (fun p : B × ℝ ↦ (e p.1 ((Γ p.1).val p.2)).val) (N ×ˢ Set.univ) ∧
      (∀ i : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ (Φ i) (β b₀, (s : ℂ))) ∧
      ∀ b ∈ N, b3_period ℂ (C b) (Γ b) (relFormAt θ b) =
        ∑ i : Fin n, ∫ s in (0 : ℝ)..1, Φ i (β b, (s : ℂ)) := by
  classical
  obtain ⟨P⟩ := MovingLoopSegments.exists_polygon A hβ hU hb₀ γ
  choose a ha hθ using fun i ↦ θ.property.2 (P.chart i) (P.chart_mem i)
  refine ⟨P.N, P.loops, P.count, fun i ↦ MovingLoopSegments.integrand (a i) (P.start i)
    (P.finish i), P.open_N, P.centre_mem, P.subset_U, P.central_class, P.continuous_loops,
    fun i ↦ MovingLoopSegments.integrand_analytic hβ hU P i (a i) (ha i), ?_⟩
  intro b hb
  rw [P.sum_paths b hb (relFormAt θ b)]
  exact Finset.sum_congr rfl fun i _ ↦
    MovingLoopSegments.segment_period hβ hU P θ i (a i) (ha i) (hθ i) b hb

theorem exists_analytic_moving_loops_aux [FiniteDimensional ℂ E]
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    [∀ b, ConnectedSpace (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}}
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) (θ : relForm A U) {b₀ : B} (hb₀ : b₀ ∈ U)
    (γ : b3_SmoothLoop ℂ (C b₀)) :
    ∃ (N : Set B) (Γ : ∀ b, b3_SmoothLoop ℂ (C b)) (f : E → ℂ),
      IsOpen N ∧ b₀ ∈ N ∧ N ⊆ U ∧ AnalyticAt ℂ f (β b₀) ∧
      b6m_loopClass (C b₀) (Γ b₀) = b6m_loopClass (C b₀) γ ∧
      ContinuousOn (fun p : B × ℝ ↦ (e p.1 ((Γ p.1).val p.2)).val) (N ×ˢ Set.univ) ∧
      ∀ b ∈ N, b3_period ℂ (C b) (Γ b) (relFormAt θ b) = f (β b) := by
  obtain ⟨N, Γ, n, Φ, hN, hbN, hNU, hclass, hcont, han, hperiod⟩ :=
    exists_moving_loop_integral_model_aux A hβ hU θ hb₀ γ
  let f : E → ℂ := fun u ↦ ∑ i : Fin n, ∫ s in (0 : ℝ)..1, Φ i (u, (s : ℂ))
  have hf : AnalyticAt ℂ f (β b₀) :=
    Finset.analyticAt_fun_sum _ (fun i _ ↦ b63e_analyticAt_intervalIntegral (han i))
  exact ⟨N, Γ, f, hN, hbN, hNU, hf, hclass, hcont, hperiod⟩

theorem loopClass_chartMove_of_continuousOn_aux {B X M : Type} [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace M] [CompactSpace M] {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] (e : ∀ b, C b ≃ₜ {x // π x = b})
    {V : Set B} (Ψ : CompactFamilyChart π V M) {N : Set B} (hNV : N ⊆ V)
    (Γ : ∀ b, b3_SmoothLoop ℂ (C b))
    (hΓ : ContinuousOn (fun p : B × ℝ ↦ (e p.1 ((Γ p.1).val p.2)).val) (N ×ˢ Set.univ))
    (b₀ b : V) (p : Path b₀.val b.val) (hp : ∀ s, p s ∈ N) :
    b6m_loopClass (C b) (Γ b) =
      b6m_H1Equiv (chartMove e Ψ b₀ b) (b6m_loopClass (C b₀) (Γ b₀)) := by
  let coord (a : V) : C a ≃ₜ M := (e a).trans (Ψ.fibreCoordinate a)
  let loop (a : V) : C(UnitAddCircle, C a) := ⟨(Γ a).2.1.lift, by
    rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    exact (Γ a).2.2.continuous⟩
  let modelLoop (a : V) : C(UnitAddCircle, M) :=
    (⟨coord a, (coord a).continuous⟩ : C(C a, M)).comp (loop a)
  let pathV (t : unitInterval) : V := ⟨p t, hNV (hp t)⟩
  let F : unitInterval × UnitAddCircle → M := fun q ↦ modelLoop (pathV q.1) q.2
  have hF : Continuous F := by
    have hq : IsOpenQuotientMap (fun t : ℝ ↦ (t : UnitAddCircle)) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    rw [← ((IsOpenQuotientMap.id (X := unitInterval)).prodMap hq).continuous_comp_iff]
    let k : unitInterval × ℝ → B × ℝ := fun q ↦ (p q.1, q.2)
    have hk : Continuous k :=
      (p.continuous.comp continuous_fst).prodMk continuous_snd
    have ht := hΓ.comp_continuous hk (fun q ↦ ⟨hp q.1, Set.mem_univ q.2⟩)
    exact continuous_snd.comp (Ψ.trivialization.continuous.comp (ht.subtype_mk _))
  let H : ContinuousMap.Homotopy (modelLoop b₀) (modelLoop b) :=
    { toFun := F
      continuous_toFun := hF
      map_zero_left := fun t ↦ congrArg (fun a ↦ modelLoop a t) (Subtype.ext p.source)
      map_one_left := fun t ↦ congrArg (fun a ↦ modelLoop a t) (Subtype.ext p.target) }
  have hc (a : V) : b6m_H1Equiv (coord a) (b6m_loopClass (C a) (Γ a)) =
      ((SingularChainComplex ℤ (TopCat.of M)).sc 1).moduleCatHomologyClass
        (HodgeLean.Adapters.loopCycle ℤ (modelLoop a)) :=
    b6m_homologyMap_loopCycle _ _
  have heq := b6m_integral_loopClass_homotopy H
  rw [← hc b₀, ← hc b] at heq
  apply (b6m_H1Equiv (coord b)).injective
  have hmove : (chartMove e Ψ b₀ b).trans (coord b) = coord b₀ := by
    ext t
    simp [chartMove, coord]
  change _ = ((b6m_H1Equiv (chartMove e Ψ b₀ b)).trans (b6m_H1Equiv (coord b)))
    (b6m_loopClass (C b₀) (Γ b₀))
  rw [b6m_H1Equiv_trans_aux, hmove]
  exact heq.symm

private theorem eventually_joinedIn_open {S : TopologicalSpace.Opens E} {W : Set S}
    (hW : IsOpen W) {a : S} (ha : a ∈ W) : ∀ᶠ b in 𝓝 a, JoinedIn W a b := by
  have hopen := S.isOpen.isOpenMap_subtype_val W hW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (a : E) ⟨a, ha, rfl⟩
  have hS : Metric.ball (a : E) r ⊆ (S : Set E) := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := hball hz
    exact x.property
  have hconn := ((convex_ball (a : E) r).isPathConnected
    (Metric.nonempty_ball.mpr hr)).preimage_coe hS
  have hsub : Subtype.val ⁻¹' Metric.ball (a : E) r ⊆ W := by
    intro b hb
    obtain ⟨x, hx, heq⟩ := hball hb
    exact (Subtype.ext heq : x = b) ▸ hx
  filter_upwards [(Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
    (show a ∈ Subtype.val ⁻¹' Metric.ball (a : E) r from Metric.mem_ball_self hr)] with b hb
  exact (hconn.joinedIn a (Metric.mem_ball_self hr) b hb).mono hsub

theorem chart_period_analyticAt_aux [FiniteDimensional ℂ E] {S : TopologicalSpace.Opens E}
    {X M : Type} [TopologicalSpace X] [TopologicalSpace M] [CompactSpace M] {π : X → S}
    {C : S → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    [∀ b, ConnectedSpace (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {W : Set S}
    (A : HolomorphicFamilyAtlas E (fun b : W ↦ (b.val : E)) (restrictProjection π W)
      (fun b : W ↦ C b.val) (fun b ↦ restrictFibre π W b (e b.val)))
    (hW : IsOpen W) {U : Set S} (hU : IsOpen U) (hUW : U ⊆ W)
    (θ : relForm A (Subtype.val ⁻¹' U))
    (P : ∀ b, b6m_H1 (C b) ≃ₗ[ℤ] b3_periodLattice ℂ (C b))
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (C b)),
      P b (b6m_loopClass (C b) γ) = b3_latticePeriod ℂ (C b) γ)
    {V : Set S} (hV : IsOpen V) (Ψ : CompactFamilyChart π V M) (b₀ : V) (hb₀ : b₀.val ∈ U)
    (y : b6m_H1 (C b₀)) :
    ∃ g : E → ℂ, AnalyticAt ℂ g (b₀.val : E) ∧
      ∀ᶠ b in 𝓝 b₀.val, ∀ (hbV : b ∈ V) (hbU : b ∈ U),
        (P b (b6m_H1Equiv (chartMove e Ψ b₀ ⟨b, hbV⟩) y) : b3_HolForm ℂ (C b) → ℂ)
          (relFormAt θ ⟨b, hUW hbU⟩) = g b := by
  classical
  let a : W := ⟨b₀.val, hUW hb₀⟩
  obtain ⟨γ, hγ⟩ := b6m_smooth_loopClass_surjective (C b₀) y
  have hβ : IsOpenEmbedding (fun b : W ↦ (b.val : E)) :=
    S.isOpen.isOpenEmbedding_subtypeVal.comp hW.isOpenEmbedding_subtypeVal
  obtain ⟨N, Γ, f, hN, ha, hNU, hf, hclass, hΓ, hperiod⟩ :=
    exists_analytic_moving_loops_aux A hβ (hU.preimage continuous_subtype_val) θ
      (b₀ := a) hb₀ γ
  let N' : Set S := Subtype.val '' N
  have hN' : IsOpen N' := hW.isOpenMap_subtype_val N hN
  have ha' : b₀.val ∈ N' := ⟨a, ha, rfl⟩
  have liftMem (b : S) (hb : b ∈ N') : b ∈ W := by
    obtain ⟨w, _, rfl⟩ := hb
    exact w.property
  have liftIn (b : S) (hb : b ∈ N') : (⟨b, liftMem b hb⟩ : W) ∈ N := by
    let bW : W := ⟨b, liftMem b hb⟩
    change bW ∈ N
    obtain ⟨w, hw, hwb⟩ := hb
    exact (Subtype.ext hwb : w = bW) ▸ hw
  let loops (b : S) : b3_SmoothLoop ℂ (C b) :=
    if hb : b ∈ W then Γ ⟨b, hb⟩
    else b3_constLoop ℂ (C b) (Classical.choice (inferInstance : Nonempty (C b)))
  have hloops (b : W) : loops b = Γ b := dif_pos b.property
  have hcont : ContinuousOn (fun p : S × ℝ ↦ (e p.1 ((loops p.1).val p.2)).val)
      ((N' ∩ V) ×ˢ Set.univ) := by
    rw [continuousOn_iff_continuous_restrict]
    let k (p : ((N' ∩ V) ×ˢ (Set.univ : Set ℝ) : Set (S × ℝ))) : W × ℝ :=
      (⟨p.val.1, liftMem p.val.1 p.property.1.1⟩, p.val.2)
    have hk : Continuous k :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have hh := hΓ.comp_continuous hk (fun p ↦ ⟨liftIn p.val.1 p.property.1.1, Set.mem_univ _⟩)
    have hx := continuous_subtype_val.comp hh
    apply hx.congr
    intro p
    change (e p.val.1 ((Γ (k p).1).val p.val.2)).val =
      (e p.val.1 ((loops p.val.1).val p.val.2)).val
    rw [hloops (k p).1]
  refine ⟨f, hf, ?_⟩
  filter_upwards [eventually_joinedIn_open (hN'.inter hV) ⟨ha', b₀.property⟩,
    hN'.mem_nhds ha'] with b hj hbN hbV hbU
  have heq := loopClass_chartMove_of_continuousOn_aux e Ψ Set.inter_subset_right loops
    hcont b₀ ⟨b, hbV⟩ hj.somePath hj.somePath_mem
  rw [hloops a, hclass, hγ] at heq
  rw [← heq, hP, hloops ⟨b, hUW hbU⟩]
  exact hperiod ⟨b, hUW hbU⟩ (liftIn b hbN)

theorem flatSection_eq_chartMove_aux {S : TopologicalSpace.Opens E} {X M : Type}
    [TopologicalSpace X] [TopologicalSpace M] [CompactSpace M]
    {G : Type} [Group G] {n : ℕ} {π : X → S} (D : S → GaloisCurveCover G n)
    (e : ∀ b, (D b).C ≃ₜ {x // π x = b})
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hmove : IsChartWalkMove D e (@move)) (products : HasOpenProducts π)
    {U : Set S} (hUo : IsOpen U) (hU : IsSimplyConnected U) {c : S} (hc : c ∈ U)
    (x : (curvePeriodContinuation D P (@move) hid (@hcomp)).fiber c)
    {V : Set S} (hV : IsOpen V) (Ψ : CompactFamilyChart π V M) (b₀ : V) (hb₀ : b₀.val ∈ U) :
    ∃ y : b6m_H1 (D b₀).C, ∀ᶠ b in 𝓝 b₀.val, ∀ (hbV : b ∈ V) (_hbU : b ∈ U),
      LocalPeriodKernelMatrices.flatSection (curvePeriodContinuation D P (@move) hid (@hcomp))
          U hU ⟨c, hc⟩ ((1 : ℂ) ⊗ₜ[ℤ] x) b =
        (1 : ℂ) ⊗ₜ[ℤ] (show (curvePeriodContinuation D P (@move) hid (@hcomp)).fiber b from
          P b (b6m_H1Equiv (chartMove e Ψ b₀ ⟨b, hbV⟩) y)) := by
  classical
  let L := curvePeriodContinuation D P (@move) hid (@hcomp)
  let a : U := ⟨b₀.val, hb₀⟩
  let c' : U := ⟨c, hc⟩
  let x₀ := (L.transport (b2_LatticeLocalSystem.classIn U hU a c')).symm x
  let y := (P b₀).symm x₀
  refine ⟨y, ?_⟩
  filter_upwards [eventually_joinedIn_open (hV.inter hUo) ⟨b₀.property, hb₀⟩] with b hj hbV hbU
  let b' : V := ⟨b, hbV⟩
  let q : Path b₀.val b := hj.somePath
  let segment : Path b₀ b' :=
    { toFun := fun t ↦ ⟨q t, (hj.somePath_mem t).1⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  let atlas : ChartAtlas π V :=
    { dom := fun _ ↦ V, model := fun _ ↦ M
      isOpen_dom := fun _ ↦ hV, mem_dom := fun a ↦ a.property, chart := fun _ ↦ Ψ }
  let w : AtlasWalk atlas b₀.val b := .step b₀ segment (.nil b)
  have hw : pathClass w.toWalk = Path.Homotopic.Quotient.mk q := by
    change (Path.Homotopic.Quotient.mk (segment.map continuous_subtype_val)).trans
      (Path.Homotopic.Quotient.refl b) = _
    rw [Path.Homotopic.Quotient.trans_refl]
    rfl
  have ht : L.transport (Path.Homotopic.Quotient.mk q) x₀ = atlasTransport D e P w x₀ :=
    curvePeriodContinuation_transport_eq_atlas D e P (@move) hid (@hcomp)
      hmove products atlas (Path.Homotopic.Quotient.mk q) w hw x₀
  have hwalk : walkMove D e w.toWalk = chartMove e Ψ b₀ b' := by
    ext t
    rfl
  have hstep : atlasTransport D e P w x₀ = P b (b6m_H1Equiv (chartMove e Ψ b₀ b') y) := by
    change P b (b6m_H1Equiv (walkMove D e w.toWalk) y) = _
    rw [hwalk]
  have hmove' := ht.trans hstep
  unfold LocalPeriodKernelMatrices.flatSection
  rw [dif_pos hbU]
  apply (L.flatTransport U hU ⟨b, hbU⟩ c').injective
  rw [LinearEquiv.apply_symm_apply]
  have hx₀ : L.flatTransport U hU a c' ((1 : ℂ) ⊗ₜ[ℤ] x₀) = (1 : ℂ) ⊗ₜ[ℤ] x := by
    let T := L.transport (b2_LatticeLocalSystem.classIn U hU a c')
    change (1 : ℂ) ⊗ₜ[ℤ] (T (T.symm x)) = (1 : ℂ) ⊗ₜ[ℤ] x
    exact congrArg (TensorProduct.tmul ℤ (1 : ℂ)) (T.apply_symm_apply x)
  have hfactor := L.b2f_flatTransport_path U hU c' hb₀ hbU q
    (fun t ↦ (hj.somePath_mem t).2) ((1 : ℂ) ⊗ₜ[ℤ] x₀)
  change _ = L.flatTransport U hU ⟨b, hbU⟩ c'
    ((1 : ℂ) ⊗ₜ[ℤ] L.transport (Path.Homotopic.Quotient.mk q) x₀) at hfactor
  rw [hmove', hx₀] at hfactor
  exact hfactor

theorem isHolomorphicOn_of_locally_analytic_aux {S : TopologicalSpace.Opens E} (f : S → ℂ)
    (U : Set S)
    (h : ∀ b₀ ∈ U, ∃ g : E → ℂ, AnalyticAt ℂ g (b₀ : E) ∧ ∀ᶠ b in 𝓝 b₀, f b = g b) :
    b2_IsHolomorphicOn E f U := by
  intro b hb
  obtain ⟨g, hg, hfg⟩ := h b hb
  let T := (b2_coord ℂ).toLinearMap.toContinuousLinearMap
  have han : AnalyticAt ℂ (T ∘ g) (b : E) := (T.analyticAt (g b)).comp hg
  have hsub : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ ℂ) → ℂ)
      ω (fun x : S ↦ T (g x)) b :=
    contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr (han.contDiffAt (n := ω)))
  exact (hsub.congr_of_eventuallyEq (hfg.mono fun x hx ↦ congrArg T hx)).contMDiffWithinAt

end HodgeLean.Foundations.Program.HolomorphicFamilyPeriodsProofs
