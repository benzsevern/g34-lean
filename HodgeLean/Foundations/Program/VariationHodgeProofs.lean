module

public import HodgeLean.Foundations.Program.VariationHodgeFibre
public import HodgeLean.Foundations.Program.VariationHodgeConn
public import HodgeLean.Foundations.Program.VariationHodgePeriod

@[expose] public section

/-! # Abstract polarized variations of Hodge structure: proof obligations -/

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Filtration

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

theorem d1_hodgePiece_conj_aux (n : ℤ) (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (p q : ℤ) :
    (d1_hodgePiece n G (p, q)).map (sigmaQ V) = d1_hodgePiece n G (q, p) := by
  by_cases h : p + q = n
  · rw [d1hs_hodgePiece_of_eq h, d1hs_hodgePiece_of_eq (by omega)]
    ext x
    simp only [d1hs_mem_map_sigmaQ, Submodule.mem_inf, sigmaQ_involutive]
    exact and_comm
  · rw [d1_hodgePiece_supported n G (p, q) h, d1_hodgePiece_supported n G (q, p) (by simp; omega),
      Submodule.map_bot]

theorem d1_hodgePiece_isInternal_aux {n : ℤ} {G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)}
    (hG : d1_IsHodgeFiltration n G) : DirectSum.IsInternal (d1_hodgePiece n G) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨p, q⟩ := i
    by_cases h : p + q = n
    · obtain rfl : q = n - p := by omega
      rw [d1hs_hodgePiece_of_eq h]
      refine (d1hs_disjoint_sup hG p).mono_right (iSup₂_le fun j hj ↦ ?_)
      obtain ⟨p', q'⟩ := j
      by_cases h' : p' + q' = n
      · rw [d1hs_hodgePiece_of_eq h']
        rcases lt_trichotomy p' p with hlt | heq | hgt
        · exact (inf_le_right.trans
            (d1hs_map_sigmaQ_mono (hG.antitone (by omega)))).trans le_sup_right
        · exact absurd (Prod.ext heq (by simp only; omega)) hj
        · exact (inf_le_left.trans (hG.antitone (by omega))).trans le_sup_left
      · rw [d1_hodgePiece_supported n G _ h']
        exact bot_le
    · rw [d1_hodgePiece_supported n G _ h]
      exact disjoint_bot_left
  · obtain ⟨a, ha⟩ := hG.exhaustive
    exact eq_top_iff.mpr (ha ▸ d1hs_le_iSup hG a)

theorem d1_fiber_orthogonal_aux {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)} (hP : d1_IsPolarizedFiltration n Q G)
    (p q p' q' : ℤ) (hne : (p', q') ≠ (q, p))
    (x : ℂ ⊗[ℚ] V) (hx : x ∈ d1_hodgePiece n G (p, q))
    (y : ℂ ⊗[ℚ] V) (hy : y ∈ d1_hodgePiece n G (p', q')) :
    Q.baseChange ℂ x y = 0 := by
  have hG := hP.hodge
  by_cases h : p + q = n
  swap
  · rw [d1_hodgePiece_supported n G (p, q) h] at hx
    rw [(Submodule.mem_bot ℂ).mp hx, map_zero, LinearMap.zero_apply]
  by_cases h' : p' + q' = n
  swap
  · rw [d1_hodgePiece_supported n G (p', q') h'] at hy
    rw [(Submodule.mem_bot ℂ).mp hy, map_zero]
  rw [d1hs_hodgePiece_of_eq h, Submodule.mem_inf, d1hs_mem_map_sigmaQ] at hx
  rw [d1hs_hodgePiece_of_eq h', Submodule.mem_inf, d1hs_mem_map_sigmaQ] at hy
  have hp' : p' ≠ n - p := fun hp ↦ hne (Prod.ext (by simp only; omega) (by simp only; omega))
  rcases lt_or_gt_of_ne hp' with hlt | hgt
  · have hσ := hP.riemann_first q (sigmaQ V x) hx.2 (sigmaQ V y)
      (hG.antitone (by omega) hy.2)
    rw [d1hs_baseChange_sigmaQ, map_eq_zero] at hσ
    exact hσ
  · exact hP.riemann_first p x hx.1 y (hG.antitone (by omega) hy.1)

theorem d1_fiber_hermitian_real_aux {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    (hQ : ∀ x y, Q x y = ((-1 : ℚ) ^ n) * Q y x) (p q : ℤ) (hpq : p + q = n)
    (x : ℂ ⊗[ℚ] V) :
    (Iexp (p - q) * Q.baseChange ℂ x (sigmaQ V x)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, map_mul]
  have hz : starRingEnd ℂ (Q.baseChange ℂ x (sigmaQ V x)) =
      ((-1 : ℂ) ^ n) * Q.baseChange ℂ x (sigmaQ V x) := by
    rw [← d1hs_baseChange_sigmaQ, sigmaQ_involutive, ← d1hs_baseChange_symm hQ]
  have hI : starRingEnd ℂ (Iexp (p - q)) = ((-1 : ℂ) ^ (p - q)) * Iexp (p - q) := by
    rw [Iexp, map_zpow₀, Complex.conj_I, neg_eq_neg_one_mul, mul_zpow]
  have hsign : ((-1 : ℂ) ^ (p - q)) * ((-1 : ℂ) ^ n) = 1 := by
    rw [← zpow_add₀ (by norm_num), show p - q + n = 2 * p by omega]
    exact Even.neg_one_zpow ⟨p, two_mul p⟩
  rw [hz, hI]
  calc (-1 : ℂ) ^ (p - q) * Iexp (p - q) * ((-1 : ℂ) ^ n * Q.baseChange ℂ x (sigmaQ V x))
      = ((-1 : ℂ) ^ (p - q) * (-1 : ℂ) ^ n) * (Iexp (p - q) * Q.baseChange ℂ x (sigmaQ V x)) := by
        ring
    _ = _ := by rw [hsign, one_mul]

end Filtration

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

theorem d1_isHolomorphicOn_iff_dual_aux [IsManifold 𝓘(ℂ, E) ω B]
    {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H] (f : B → H) (U : Set B) :
    d1_IsHolomorphicOn E f U ↔
      ∀ ψ : Module.Dual ℂ H, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (ψ ∘ f) U :=
  d1conn_isHolomorphicOn_iff_dual f U

theorem d1_connection_flatSection_aux [IsManifold 𝓘(ℂ, E) ω B] (L : d1_LocalSystem B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) (x : L.cFiber b₀)
    (b : U) (v : E) :
    L.connection E U hU b₀ (L.flatSection U hU b₀ x) b v = 0 :=
  L.d1conn_connection_flatSection U hU hUo b₀ x b v

theorem d1_connection_congr_aux [IsManifold 𝓘(ℂ, E) ω B] (L : d1_LocalSystem B)
    (U U' : Set B) (hU : IsSimplyConnected U) (hU' : IsSimplyConnected U')
    (hUo : IsOpen U) (hUo' : IsOpen U') (b₀ : U) (b₀' : U') (s : ∀ b, L.cFiber b)
    (hs : L.IsHolomorphicSectionOn E U' hU' b₀' s) (b : B) (hb : b ∈ U) (hb' : b ∈ U')
    (v : E) :
    L.connection E U hU b₀ s ⟨b, hb⟩ v = L.connection E U' hU' b₀' s ⟨b, hb'⟩ v :=
  L.d1conn_connection_congr U U' hU hU' hUo hUo' b₀ b₀' s hs b hb hb' v

theorem d1_connection_leibniz_aux [IsManifold 𝓘(ℂ, E) ω B] (L : d1_LocalSystem B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U)
    (g : B → ℂ) (s : ∀ b, L.cFiber b)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω g U) (hs : L.IsHolomorphicSectionOn E U hU b₀ s)
    (b : U) (v : E) :
    L.connection E U hU b₀ (fun b' ↦ g b' • s b') b v =
      (show ℂ from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) g b v) • s b + g b • L.connection E U hU b₀ s b v :=
  L.d1conn_connection_leibniz U hU hUo b₀ g s hg hs b v

end Connection

section PeriodMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

theorem d1_periodMap_mem_aux [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B) (U : Set B)
    (hU : IsSimplyConnected U) (b₀ : U) (b : B) (hb : b ∈ U) :
    d1_periodMap V U hU b₀ b ∈
      d1_PeriodDomain V.weight (V.Q b₀) (d1_hodgeNumbers V b₀) := by
  have hP₀ := V.polarized b₀
  rw [show d1_periodMap V U hU b₀ b = _ from funext (d1per_periodMap_of_mem V U hU b₀ hb)]
  refine ⟨d1per_isPolarized_map _ (V.polarized b) (fun x y ↦ V.flat _ _ _ x y)
    hP₀.nondegenerate hP₀.symm, fun p ↦ ?_⟩
  rw [LinearEquiv.finrank_map_eq]
  exact d1per_finrank_eq_of_mem E V.L (V.F p) (V.holomorphic p) U hU hb b₀.2

theorem d1_periodMap_holomorphic_aux [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) (p : ℤ) :
    d1_IsHolomorphicFamilyOn E (fun b ↦ d1_periodMap V U hU b₀ b p) U := by
  intro b₁ hb₁
  obtain ⟨U', hU', h₁, hU'o, r, s, hs, hspan⟩ := V.holomorphic p b₁
  obtain ⟨W, hWo, hbW, hWsub, hj⟩ := d1per_exists_joined_nhds E (hUo.inter hU'o) ⟨hb₁, h₁⟩
  have hWU : W ⊆ U := hWsub.trans Set.inter_subset_left
  have hWU' : W ⊆ U' := hWsub.trans Set.inter_subset_right
  let A := (V.L.flatTransport U hU ⟨b₁, hb₁⟩ b₀).toLinearMap
  have hcoord : ∀ i, ∀ b ∈ W,
      V.L.flatCoord U hU b₀ (s i) b = A (V.L.flatCoord U' hU' ⟨b₁, h₁⟩ (s i) b) := by
    intro i b hb
    rw [d1per_flatCoord_of_mem V.L U hU b₀ _ (hWU hb),
      d1per_flatCoord_of_mem V.L U' hU' _ _ (hWU' hb),
      ← d1per_flatTransport_eq_of_joinedIn V.L U U' hU hU' hWU hWU' (hWU hb) hb₁ (hWU' hb) h₁
        (hj b hb)]
    exact (d1_LocalSystem.d1per_flatTransport_trans V.L U hU _ _ _ _).symm
  refine ⟨W, hWo, hbW, hWU, r, fun i ↦ V.L.flatCoord U hU b₀ (s i), fun i ↦ ?_, fun b hb ↦ ?_⟩
  · exact d1per_isHolomorphicOn_congr E
      ((d1per_isHolomorphicOn_linear E A (hs i)).mono hWU') (hcoord i)
  · obtain ⟨hli, hsp⟩ := hspan b (hWU' hb)
    set T := V.L.flatTransport U hU ⟨b, hWU hb⟩ b₀
    have hfun : (fun i ↦ V.L.flatCoord U hU b₀ (s i) b) = T.toLinearMap ∘ fun i ↦ s i b := by
      funext i
      exact d1per_flatCoord_of_mem V.L U hU b₀ _ (hWU hb)
    show _ ∧ _ = d1_periodMap V U hU b₀ b p
    rw [hfun, d1per_periodMap_of_mem V U hU b₀ (hWU hb), ← hsp, Submodule.map_span,
      ← Set.range_comp]
    exact ⟨hli.map' T.toLinearMap (LinearEquiv.ker _), rfl⟩

theorem d1_periodMap_horizontal_aux [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) :
    d1_IsHorizontalOn E (d1_periodMap V U hU b₀) U := by
  classical
  intro W hWo hWU p σ hσ hσF b hb v
  obtain ⟨W', hW'o, hW', hbW', hW'W⟩ := d1per_exists_simplyConnected_nhds E hWo hb
  have hW'U : W' ⊆ U := hW'W.trans hWU
  let bU : U := ⟨b, hWU hb⟩
  let A := (V.L.flatTransport U hU b₀ bU).toLinearMap
  let s : ∀ b', V.L.cFiber b' := fun b' ↦
    if h : b' ∈ U then V.L.flatTransport U hU b₀ ⟨b', h⟩ (σ b') else 0
  have hs : ∀ b' (h : b' ∈ U), s b' = V.L.flatTransport U hU b₀ ⟨b', h⟩ (σ b') := fun b' h ↦ by
    simp only [s, h, dite_true]
  have hsF : ∀ b' : W', s b' ∈ V.F p b' := by
    rintro ⟨b', hb'⟩
    have hmem := hσF b' (hW'W hb')
    rw [d1per_periodMap_of_mem V U hU b₀ (hW'U hb')] at hmem
    obtain ⟨y, hy, hyσ⟩ := hmem
    rw [hs b' (hW'U hb'), ← hyσ, LinearEquiv.coe_coe, d1_LocalSystem.d1per_flatTransport_trans,
      d1_LocalSystem.d1per_flatTransport_self]
    exact hy
  have hcoord : ∀ b' ∈ W', V.L.flatCoord W' hW' ⟨b, hbW'⟩ s b' = A (σ b') := by
    intro b' hb'
    rw [d1per_flatCoord_of_mem V.L W' hW' _ s hb',
      d1_LocalSystem.d1per_flatTransport_mono V.L U W' hU hW' hW'U, hs b' (hW'U hb'),
      d1_LocalSystem.d1per_flatTransport_trans]
    rfl
  have hhol : V.L.IsHolomorphicSectionOn E W' hW' ⟨b, hbW'⟩ s :=
    d1per_isHolomorphicOn_congr E ((d1per_isHolomorphicOn_linear E A hσ).mono hW'W) hcoord
  have htr := V.transversal W' hW' hW'o ⟨b, hbW'⟩ p s hhol hsF ⟨b, hbW'⟩ v
  have hconn : V.L.connection E W' hW' ⟨b, hbW'⟩ s ⟨b, hbW'⟩ v = A (d1_flatDeriv E σ b v) := by
    unfold d1_LocalSystem.connection
    rw [d1_LocalSystem.d1per_flatTransport_symm, d1_LocalSystem.d1per_flatTransport_self,
      d1per_flatDeriv_congr E hW'o hbW' hcoord v]
    exact d1per_flatDeriv_linear E A hWo hσ hb v
  rw [hconn] at htr
  rw [d1per_periodMap_of_mem V U hU b₀ (hWU hb)]
  exact ⟨_, htr, (d1_LocalSystem.d1per_flatTransport_trans V.L U hU b₀ bU b₀ _).trans
    (d1_LocalSystem.d1per_flatTransport_self V.L U hU b₀ _)⟩

theorem d1_mem_chartDomain_aux [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) (lo : ℤ) (m : ℕ) :
    (b₀ : B) ∈ d1_chartDomain V U hU b₀ lo m := by
  classical
  have key : ∀ p : ℤ, ∃ O : Set B, IsOpen O ∧ (b₀ : B) ∈ O ∧ ∀ b ∈ O,
      IsCompl (d1_periodMap V U hU b₀ b p)
        ((d1_refFiltration V b₀ (V.weight - p + 1)).map (sigmaQ _)) := by
    intro p
    set K := (d1_refFiltration V b₀ (V.weight - p + 1)).map (sigmaQ (V.L.fiber b₀))
    obtain ⟨W, hWo, hbW, -, r, σ, hσ, hfr⟩ :=
      d1_periodMap_holomorphic_aux V U hU hUo b₀ p b₀ b₀.2
    beta_reduce at hfr
    obtain ⟨hc, hcK⟩ := d1per_finBasis_span K
    set c := fun l ↦ (Module.finBasis ℂ K l : V.L.cFiber b₀)
    have h₀ : IsCompl (Submodule.span ℂ (Set.range fun l ↦ σ l b₀))
        (Submodule.span ℂ (Set.range c)) := by
      rw [(hfr b₀ hbW).2, hcK, d1per_periodMap_self]
      exact (V.polarized b₀).hodge.isCompl p
    obtain ⟨hli₀, hrk⟩ := d1per_linearIndependent_of_isCompl (hfr b₀ hbW).1 hc h₀
    set w : B → Fin (Module.finrank ℂ (V.L.cFiber b₀)) → V.L.cFiber b₀ :=
      fun b j ↦ Sum.elim (fun l ↦ σ l b) c (d1per_sumEquiv hrk j)
    have hdet : ContinuousOn
        (fun b ↦ ((Module.finBasis ℂ (V.L.cFiber b₀)).toMatrix (w b)).det) W :=
      (d1per_contMDiffOn_det (d1per_frame_entries hrk hσ c)).continuousOn
    refine ⟨W ∩ (fun b ↦ ((Module.finBasis ℂ (V.L.cFiber b₀)).toMatrix (w b)).det) ⁻¹' {0}ᶜ,
      hdet.isOpen_inter_preimage hWo isOpen_compl_singleton, ⟨hbW, ?_⟩, ?_⟩
    · exact d1per_linearIndependent_iff_det.mp
        ((linearIndependent_equiv (d1per_sumEquiv hrk)).mpr hli₀)
    · rintro b ⟨hbW', hdb⟩
      have hw := (linearIndependent_equiv (d1per_sumEquiv hrk)).mp
        (d1per_linearIndependent_iff_det.mpr hdb)
      have := d1per_isCompl_of_linearIndependent hw hrk
      rwa [(hfr b hbW').2, hcK] at this
  choose O hO hbO hOc using key
  refine mem_interior.mpr ⟨U ∩ ⋂ i : Fin m, O (lo + i), ?_,
    hUo.inter (isOpen_iInter_of_finite fun i ↦ hO _), ⟨b₀.2, Set.mem_iInter.mpr fun i ↦ hbO _⟩⟩
  rintro b ⟨hbU, hb⟩
  exact ⟨hbU, fun i ↦ hOc _ b (Set.mem_iInter.mp hb i)⟩

theorem d1_chartPeriod_holomorphic_aux [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) (lo : ℤ) (m : ℕ) :
    ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, Fin m → Fin (Module.finrank ℂ (V.L.cFiber b₀)) →
        Fin (Module.finrank ℂ (V.L.cFiber b₀)) → ℂ) ω
      (d1_chartPeriod V U hU b₀ lo m) (d1_chartDomain V U hU b₀ lo m) := by
  classical
  intro b₁ hb₁
  have hD : IsOpen (d1_chartDomain V U hU b₀ lo m) := isOpen_interior
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_pi_space]
  intro i
  rw [contMDiffAt_pi_space]
  intro j
  rw [contMDiffAt_pi_space]
  intro k
  have hmemD : ∀ b ∈ d1_chartDomain V U hU b₀ lo m, b ∈ U ∧
      IsCompl (d1_periodMap V U hU b₀ b (lo + i))
        ((d1_refFiltration V b₀ (V.weight - (lo + i) + 1)).map (sigmaQ _)) :=
    fun b hb ↦ ⟨(interior_subset hb).1, (interior_subset hb).2 i⟩
  set K := (d1_refFiltration V b₀ (V.weight - (lo + i) + 1)).map (sigmaQ (V.L.fiber b₀))
  obtain ⟨W, hWo, hbW, -, r, σ, hσ, hfr⟩ :=
    d1_periodMap_holomorphic_aux V U hU hUo b₀ (lo + i) b₁ (hmemD b₁ hb₁).1
  beta_reduce at hfr
  obtain ⟨hc, hcK⟩ := d1per_finBasis_span K
  set c := fun l ↦ (Module.finBasis ℂ K l : V.L.cFiber b₀)
  have hcompl : ∀ b ∈ W ∩ d1_chartDomain V U hU b₀ lo m,
      IsCompl (Submodule.span ℂ (Set.range fun l ↦ σ l b)) (Submodule.span ℂ (Set.range c)) := by
    rintro b ⟨hbW', hbD⟩
    rw [(hfr b hbW').2, hcK]
    exact (hmemD b hbD).2
  obtain ⟨-, hrk⟩ := d1per_linearIndependent_of_isCompl (hfr b₁ hbW).1 hc (hcompl b₁ ⟨hbW, hb₁⟩)
  set w : B → Fin (Module.finrank ℂ (V.L.cFiber b₀)) → V.L.cFiber b₀ :=
    fun b j ↦ Sum.elim (fun l ↦ σ l b) c (d1per_sumEquiv hrk j)
  set β := Module.finBasis ℂ (V.L.cFiber b₀)
  set D : Matrix (Fin (Module.finrank ℂ (V.L.cFiber b₀)))
      (Fin (Module.finrank ℂ (V.L.cFiber b₀))) ℂ :=
    Matrix.diagonal (fun j ↦ if (d1per_sumEquiv hrk j).isLeft then 1 else 0)
  have hw : ∀ b ∈ W ∩ d1_chartDomain V U hU b₀ lo m, LinearIndependent ℂ (w b) := fun b hb ↦
    (linearIndependent_equiv (d1per_sumEquiv hrk)).mpr
      (d1per_linearIndependent_of_isCompl (hfr b hb.1).1 hc (hcompl b hb)).1
  have heq : ∀ b ∈ W ∩ d1_chartDomain V U hU b₀ lo m,
      d1_chartPeriod V U hU b₀ lo m b i j k = (β.toMatrix (w b) * D * (β.toMatrix (w b))⁻¹) j k := by
    intro b hb
    have hG : ∀ j', (d1per_sumEquiv hrk j').isLeft →
        w b j' ∈ d1_periodMap V U hU b₀ b (lo + i) := by
      intro j' hj'
      obtain ⟨l, hl⟩ := Sum.isLeft_iff.mp hj'
      rw [← (hfr b hb.1).2]
      simp only [w, hl, Sum.elim_inl]
      exact Submodule.subset_span ⟨l, rfl⟩
    have hK : ∀ j', ¬ (d1per_sumEquiv hrk j').isLeft → w b j' ∈ K := by
      intro j' hj'
      obtain ⟨l, hl⟩ := Sum.isRight_iff.mp (Sum.not_isLeft.mp hj')
      rw [← hcK]
      simp only [w, hl, Sum.elim_inr]
      exact Submodule.subset_span ⟨l, rfl⟩
    have h := d1per_toMatrix_projection (hmemD b hb.2).2 (hw b hb) _ hG hK
    simp only [d1_chartPeriod, d1_chartCoord, d1_graphProjection]
    rw [dite_eq_left_of_eq_true (eq_true (hmemD b hb.2).2), h]
  have hent := d1per_frame_entries hrk hσ c
  have hdet : ∀ b ∈ W ∩ d1_chartDomain V U hU b₀ lo m, (β.toMatrix (w b)).det ≠ 0 :=
    fun b hb ↦ d1per_linearIndependent_iff_det.mp (hw b hb)
  have hsmooth : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω
      (fun b ↦ (β.toMatrix (w b) * D * (β.toMatrix (w b))⁻¹) j k)
      (W ∩ d1_chartDomain V U hU b₀ lo m) := by
    have hM : ∀ a l, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun b ↦ β.toMatrix (w b) a l)
        (W ∩ d1_chartDomain V U hU b₀ lo m) := fun a l ↦ (hent a l).mono Set.inter_subset_left
    have hMD := d1per_contMDiffOn_mul (M := fun b ↦ β.toMatrix (w b)) (M' := fun _ ↦ D) hM
      (fun _ _ ↦ contMDiffOn_const)
    have hMi := d1per_contMDiffOn_inv (M := fun b ↦ β.toMatrix (w b)) hM hdet
    exact d1per_contMDiffOn_mul (M := fun b ↦ β.toMatrix (w b) * D)
      (M' := fun b ↦ (β.toMatrix (w b))⁻¹) hMD hMi j k
  have hO : W ∩ d1_chartDomain V U hU b₀ lo m ∈ nhds b₁ := (hWo.inter hD).mem_nhds ⟨hbW, hb₁⟩
  refine (hsmooth.contMDiffAt hO).congr_of_eventuallyEq ?_
  filter_upwards [hO] with b hb
  exact heq b hb

end PeriodMap

section Adapter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def d1_familyPeriodMap_aux (V : d1_PolarizedVHS E E) (U : Set E) (hU : IsSimplyConnected U)
    (hUo : IsOpen U) (b₀ : U) (lo : ℤ) (m : ℕ) :
    FamilyPeriodMap E (Fin m → Fin (Module.finrank ℂ (V.L.cFiber b₀)) →
      Fin (Module.finrank ℂ (V.L.cFiber b₀)) → ℂ) where
  domain := d1_chartDomain V U hU b₀ lo m
  isOpen_domain := isOpen_interior
  domain_nonempty := ⟨b₀, d1_mem_chartDomain_aux V U hU hUo b₀ lo m⟩
  period := d1_chartPeriod V U hU b₀ lo m
  analytic := by
    have h := d1_chartPeriod_holomorphic_aux V U hU hUo b₀ lo m
    rw [contMDiffOn_iff_contDiffOn] at h
    exact isOpen_interior.analyticOn_iff_analyticOnNhd.mp
      ((contDiffOn_omega_iff_analyticOn isOpen_interior.uniqueDiffOn).mp h)
  target := d1_chartCoord V.weight (d1_refFiltration V b₀) lo m ''
    d1_PeriodDomain V.weight (V.Q b₀) (d1_hodgeNumbers V b₀)
  mapsTo b hb := ⟨_, d1_periodMap_mem_aux V U hU b₀ b (interior_subset hb).1, rfl⟩

end Adapter

end HodgeLean.Foundations.Program
