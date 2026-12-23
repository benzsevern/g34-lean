module

public import HodgeLean.Foundations.Program.CurveJacobianUnimodMain

@[expose] public section

/-! # Retained periodic components and flat charts of a regular level -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]

/-- Periodic vertical components of one level of the real primitive modulo one,
retaining a uniform radius of flat charts along that level.
Source: Forster, Lectures on Riemann Surfaces, §§19–21; Farkas–Kra,
Riemann Surfaces, 2nd ed., GTM 71, Ch. III. -/
structure RegularLevelComponents (θ : b3_HolForm ℂ T) (p₀ : T) where
  value : ℝ
  count : ℕ
  curve : Fin count → ℝ → T
  period : Fin count → ℝ
  period_pos : ∀ i, 0 < period i
  vertical : ∀ i, b3Unimod_Vertical (by simp) θ (curve i)
  periodic : ∀ i, Function.Periodic (curve i) (period i)
  injective_period : ∀ i, Set.InjOn (curve i) (Set.Ico 0 (period i))
  disjoint : Pairwise fun i j ↦ Disjoint (Set.range (curve i)) (Set.range (curve j))
  cover : ⋃ i, Set.range (curve i) = b3Unimod_L θ p₀ value
  no_zeros : ∀ y ∈ b3Unimod_L θ p₀ value, y ∉ b3Unimod_Z θ
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ 1 / 4
  flat_charts : ∀ y ∈ b3Unimod_L θ p₀ value,
    ∃ Fl : b3Unimod_Flat (by simp) θ, y ∈ Fl.F.source ∧
      Metric.ball (Fl.F y) radius ⊆ Fl.F.target

/-- A level avoiding the zeros of the form supplies the retained periodic
components and flat charts, with the original level value.
Source: the compact regular-level construction in `b3Unimod_level`. -/
theorem regularLevelComponents_of_no_zeros [T2Space T] [CompactSpace T]
    (θ : b3_HolForm ℂ T)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (p₀ : T) (c : ℝ)
    (hLZ : ∀ y ∈ b3Unimod_L θ p₀ c, y ∉ b3Unimod_Z θ) :
    ∃ R : RegularLevelComponents θ p₀, R.value = c := by
  classical
  let L := b3Unimod_L θ p₀ c
  have hLc : IsCompact L := (b3Unimod_isClosed_level hint (by simp) p₀ c).isCompact
  obtain ⟨ρ₀, hρ₀, hch₀⟩ := b3Unimod_uniform_charts (by simp) θ hLc hLZ
  let ρ := min ρ₀ (1 / 4)
  have hρ : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have hch : ∀ y ∈ L, ∃ Fl : b3Unimod_Flat (by simp) θ, y ∈ Fl.F.source ∧
      Metric.ball (Fl.F y) ρ ⊆ Fl.F.target := by
    intro y hy
    obtain ⟨Fl, h1, h2⟩ := hch₀ y hy
    exact ⟨Fl, h1, (Metric.ball_subset_ball (min_le_left _ _)).trans h2⟩
  have hcl := fun y : L ↦ b3Unimod_exists_closed hint p₀ c (by simp) hρ hρ4 hch y.2
  choose τ hτ hτ0 hτL P hP hper hinj using hcl
  have hnhds : ∀ y : L, ∃ N ∈ 𝓝 (y : T), N ∩ L ⊆ range (τ y) := by
    intro y
    have h := b3Unimod_orbit_nhds hint p₀ c hρ hρ4 hch (hτ y) (hτL y) 0
    rwa [hτ0] at h
  choose N hN hNsub using hnhds
  obtain ⟨t, ht⟩ := hLc.elim_nhds_subcover' (fun y hy ↦ N ⟨y, hy⟩) fun y hy ↦ hN ⟨y, hy⟩
  have horb : ∀ y y' : L, (range (τ y) ∩ range (τ y')).Nonempty →
      range (τ y) = range (τ y') := by
    rintro y y' ⟨z, ⟨s, hs⟩, ⟨s', hs'⟩⟩
    have h := (hτ y).shift_eq (hτ y') (hs.trans hs'.symm)
    ext w
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨s' + (r - s), ?_⟩
      rw [← h]
      congr 1
      ring
    · rintro ⟨r, rfl⟩
      refine ⟨s + (r - s'), ?_⟩
      rw [h]
      congr 1
      ring
  let S : Finset (Set T) := t.image fun y ↦ range (τ y)
  have hrep : ∀ Ω : S, ∃ y : L, range (τ y) = Ω := by
    intro Ω
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 Ω.2
    exact ⟨y, hy⟩
  choose rep hrep using hrep
  let τ' : S → ℝ → T := fun Ω ↦ τ (rep Ω)
  have hdisj : Pairwise fun Ω Ω' : S ↦ Disjoint (range (τ' Ω)) (range (τ' Ω')) := by
    intro Ω Ω' hne
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hn
    have h := horb _ _ (nonempty_iff_ne_empty.2 hn)
    exact hne (Subtype.ext ((hrep Ω).symm.trans (h.trans (hrep Ω'))))
  have hcover : ⋃ Ω, range (τ' Ω) = L := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨Ω, s, rfl⟩
      exact hτL _ s
    · intro hz
      obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (ht hz)
      have hzr := hNsub y ⟨hzy, hz⟩
      refine ⟨⟨range (τ y), Finset.mem_image_of_mem _ hyt⟩, ?_⟩
      change z ∈ range (τ (rep _))
      rw [hrep]
      exact hzr
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨⟨c, Fintype.card S, fun i ↦ τ' (e i), fun i ↦ P (rep (e i)),
    fun i ↦ hP _, fun i ↦ hτ _, fun i ↦ hper _, fun i ↦ hinj _,
    fun i j hij ↦ hdisj (e.injective.ne hij), ?_, hLZ, ρ, hρ, hρ4, hch⟩, rfl⟩
  change (⋃ i, range (τ' (e i))) = L
  rw [← hcover]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩
  · rintro ⟨Ω, hΩ⟩
    obtain ⟨i, rfl⟩ := e.surjective Ω
    exact ⟨i, hΩ⟩

end HodgeLean.Foundations.Program.G34Native
