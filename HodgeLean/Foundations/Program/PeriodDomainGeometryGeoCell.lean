module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoLinear
public import HodgeLean.Foundations.Program.LimitMixedHodgeTop2
public import HodgeLean.Foundations.Program.MonodromyLinear
public import HodgeLean.Foundations.Program.VariationHodge

@[expose] public section

/-!
# The big cell

For flags `G₀`, `C` of the compact dual in opposite position, every flag `G` of the compact dual
opposite to `C` is `exp(Y) G₀` for some `Y` in the nilradical `𝔫_C`. The pair `(G₀, C)` splits
`ℂ ⊗ V` into the pieces `U_r = G₀^r ∩ C^{n-r}`; on `U_r` the unipotent map `g` is the projection
onto `G^r` along `C^{n-r+1}`. It lowers `C`, carries `G₀` to `G`, and is a `Q_ℂ`-isometry, and
`Y = log g`.
-/

noncomputable section

open Module Set
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

section Cell

variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

/-- The projection onto `G^r` along `C^{n-r+1}` for opposite flags.
Source: Borel--Tits, Publ. Math. IHES 27 (1965), §4 (opposite parabolics); Kato, *Perturbation Theory for Linear Operators*, §I.3.4 (projections along complements). -/
def PeriodDomainGeometryGeo_oppProj {G C : d1b_Flag V} (ho : d1b_IsOpposite n G C) (r : ℤ) :
    Module.End ℂ (ℂ ⊗[ℚ] V) :=
  (G r).projection (C (n - r + 1)) (ho r)

example {G C : d1b_Flag V} (ho : d1b_IsOpposite n G C) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  PeriodDomainGeometryGeo_oppProj ho 0

variable {G₀ C : d1b_Flag V}

theorem PeriodDomainGeometryGeo_oppProj_mem (ho : d1b_IsOpposite n G₀ C) (r : ℤ)
    (x : ℂ ⊗[ℚ] V) : PeriodDomainGeometryGeo_oppProj ho r x ∈ G₀ r :=
  Submodule.projection_apply_mem _ _

theorem PeriodDomainGeometryGeo_oppProj_of_mem (ho : d1b_IsOpposite n G₀ C) {r : ℤ}
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ G₀ r) : PeriodDomainGeometryGeo_oppProj ho r x = x :=
  Submodule.projection_apply_of_mem_left _ hx

theorem PeriodDomainGeometryGeo_oppProj_of_mem_right (ho : d1b_IsOpposite n G₀ C) {r : ℤ}
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ C (n - r + 1)) : PeriodDomainGeometryGeo_oppProj ho r x = 0 :=
  Submodule.projection_apply_of_mem_right _ hx

theorem PeriodDomainGeometryGeo_sub_oppProj_mem (ho : d1b_IsOpposite n G₀ C) (r : ℤ)
    (x : ℂ ⊗[ℚ] V) : x - PeriodDomainGeometryGeo_oppProj ho r x ∈ C (n - r + 1) := by
  have h := Submodule.projection_add_projection_eq_self (ho r) x
  have : x - PeriodDomainGeometryGeo_oppProj ho r x =
      (C (n - r + 1)).projection (G₀ r) (ho r).symm x := by
    rw [PeriodDomainGeometryGeo_oppProj]
    nth_rewrite 1 [← h]
    abel
  rw [this]
  exact Submodule.projection_apply_mem _ _

/-- The component of `x` in the piece `U_r = G₀^r ∩ C^{n-r}`.
Source: Borel--Tits, Publ. Math. IHES 27 (1965), §4; Deligne, Publ. Math. IHES 40 (1971), §1.2 (splittings of opposite filtrations). -/
def PeriodDomainGeometryGeo_piece (ho : d1b_IsOpposite n G₀ C) (r : ℤ) :
    Module.End ℂ (ℂ ⊗[ℚ] V) :=
  PeriodDomainGeometryGeo_oppProj ho r - PeriodDomainGeometryGeo_oppProj ho (r + 1)

example (ho : d1b_IsOpposite n G₀ C) : Module.End ℂ (ℂ ⊗[ℚ] V) := PeriodDomainGeometryGeo_piece ho 0

theorem PeriodDomainGeometryGeo_piece_mem (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) (r : ℤ)
    (x : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_piece ho r x ∈ G₀ r ∧ PeriodDomainGeometryGeo_piece ho r x ∈ C (n - r) := by
  rw [PeriodDomainGeometryGeo_piece, LinearMap.sub_apply]
  constructor
  · exact (G₀ r).sub_mem (PeriodDomainGeometryGeo_oppProj_mem ho r x)
      (h₀.1.antitone (by omega) (PeriodDomainGeometryGeo_oppProj_mem ho (r + 1) x))
  · have h1 := hC.1.antitone (show n - r ≤ n - r + 1 by omega)
      (PeriodDomainGeometryGeo_sub_oppProj_mem ho r x)
    have h2 := PeriodDomainGeometryGeo_sub_oppProj_mem ho (r + 1) x
    rw [show n - (r + 1) + 1 = n - r by ring] at h2
    have := (C (n - r)).sub_mem h2 h1
    convert this using 1
    abel

theorem PeriodDomainGeometryGeo_piece_of_mem (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) (r : ℤ) {s : ℤ}
    {u : ℂ ⊗[ℚ] V} (hu : u ∈ G₀ s) (hu' : u ∈ C (n - s)) :
    PeriodDomainGeometryGeo_piece ho r u = if r = s then u else 0 := by
  rw [PeriodDomainGeometryGeo_piece, LinearMap.sub_apply]
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · rw [if_neg hrs.ne, PeriodDomainGeometryGeo_oppProj_of_mem ho (h₀.1.antitone hrs.le hu),
      PeriodDomainGeometryGeo_oppProj_of_mem ho (h₀.1.antitone (by omega) hu), sub_self]
  · rw [if_pos rfl, PeriodDomainGeometryGeo_oppProj_of_mem ho hu,
      PeriodDomainGeometryGeo_oppProj_of_mem_right ho (by rwa [show n - (r + 1) + 1 = n - r by ring]),
      sub_zero]
  · rw [if_neg hrs.ne', PeriodDomainGeometryGeo_oppProj_of_mem_right ho
      (hC.1.antitone (by omega) hu'),
      PeriodDomainGeometryGeo_oppProj_of_mem_right ho (hC.1.antitone (by omega) hu'), sub_zero]

theorem PeriodDomainGeometryGeo_piece_eq_zero_of_mem_C (ho : d1b_IsOpposite n G₀ C)
    (hC : C ∈ d1b_CompactDual n Q f) {q r : ℤ} (hr : n - q + 1 ≤ r) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ C q) : PeriodDomainGeometryGeo_piece ho r x = 0 := by
  rw [PeriodDomainGeometryGeo_piece, LinearMap.sub_apply,
    PeriodDomainGeometryGeo_oppProj_of_mem_right ho (hC.1.antitone (by omega) hx),
    PeriodDomainGeometryGeo_oppProj_of_mem_right ho (hC.1.antitone (by omega) hx), sub_zero]

theorem PeriodDomainGeometryGeo_piece_eq_zero_of_mem_G (ho : d1b_IsOpposite n G₀ C)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) {p r : ℤ} (hr : r < p) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ G₀ p) : PeriodDomainGeometryGeo_piece ho r x = 0 := by
  rw [PeriodDomainGeometryGeo_piece, LinearMap.sub_apply,
    PeriodDomainGeometryGeo_oppProj_of_mem ho (h₀.1.antitone hr.le hx),
    PeriodDomainGeometryGeo_oppProj_of_mem ho (h₀.1.antitone (by omega) hx), sub_self]

/-- The pieces sum to the identity over the window `[a, a + L)`. -/
theorem PeriodDomainGeometryGeo_sum_piece (ho : d1b_IsOpposite n G₀ C) {a : ℤ} {L : ℕ}
    (ha : G₀ a = ⊤) (hc : G₀ (a + L) = ⊥) (x : ℂ ⊗[ℚ] V) :
    ∑ k ∈ Finset.range L, PeriodDomainGeometryGeo_piece ho (a + k) x = x := by
  have h := Finset.sum_range_sub' (fun k : ℕ ↦ PeriodDomainGeometryGeo_oppProj ho (a + k) x) L
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at h
  simp only [PeriodDomainGeometryGeo_piece, LinearMap.sub_apply]
  rw [h, Nat.cast_zero, add_zero, PeriodDomainGeometryGeo_oppProj_of_mem ho (ha ▸ Submodule.mem_top)]
  have : PeriodDomainGeometryGeo_oppProj ho (a + L) x = 0 := by
    have := PeriodDomainGeometryGeo_oppProj_mem ho (a + L) x
    rwa [hc, Submodule.mem_bot] at this
  rw [this, sub_zero]

/-- The unipotent map carrying `G₀` to `G`, piece by piece.
Source: Borel--Tits, Publ. Math. IHES 27 (1965), §4 (the big cell); Carlson--Müller-Stach--Peters, §4.3. -/
def PeriodDomainGeometryGeo_cellMap {G : d1b_Flag V} (ho : d1b_IsOpposite n G₀ C)
    (hoG : d1b_IsOpposite n G C) (a : ℤ) (L : ℕ) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  ∑ k ∈ Finset.range L, PeriodDomainGeometryGeo_oppProj hoG (a + k) ∘ₗ
    PeriodDomainGeometryGeo_piece ho (a + k)

example (ho : d1b_IsOpposite n G₀ C) : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  PeriodDomainGeometryGeo_cellMap ho ho 0 0

theorem PeriodDomainGeometryGeo_cellMap_piece (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) {G : d1b_Flag V} (ho : d1b_IsOpposite n G₀ C)
    (hoG : d1b_IsOpposite n G C) {a : ℤ} {L : ℕ} (ha : G₀ a = ⊤) (hc : G₀ (a + L) = ⊥)
    {s : ℤ} {u : ℂ ⊗[ℚ] V} (hu : u ∈ G₀ s) (hu' : u ∈ C (n - s)) :
    PeriodDomainGeometryGeo_cellMap ho hoG a L u = PeriodDomainGeometryGeo_oppProj hoG s u := by
  classical
  simp only [PeriodDomainGeometryGeo_cellMap, LinearMap.sum_apply,
    LinearMap.comp_apply, PeriodDomainGeometryGeo_piece_of_mem hC h₀ ho _ hu hu']
  by_cases hs : ∃ k < L, a + k = s
  · obtain ⟨k, hk, rfl⟩ := hs
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [if_neg (by intro h; exact hjk (by exact_mod_cast (add_left_cancel h))), map_zero])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h), if_pos rfl]
  · push_neg at hs
    have hu0 : u = 0 := by
      by_cases hsa : s < a
      · have hCa : C (n - a + 1) = ⊥ := eq_bot_iff.mpr fun x hx ↦
          (Submodule.disjoint_def.mp (ho a).disjoint) x (ha ▸ Submodule.mem_top) hx
        have := hC.1.antitone (show n - a + 1 ≤ n - s by omega) hu'
        rwa [hCa, Submodule.mem_bot] at this
      · have hLs : a + L ≤ s := by
          by_contra h
          push_neg at h
          exact hs (s - a).toNat (by omega) (by omega)
        have := h₀.1.antitone hLs hu
        rwa [hc, Submodule.mem_bot] at this
    subst hu0
    simp

/-- Decomposition of a vector into its pieces, and the value of the cell map on it. -/
theorem PeriodDomainGeometryGeo_cellMap_apply (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) {G : d1b_Flag V} (ho : d1b_IsOpposite n G₀ C)
    (hoG : d1b_IsOpposite n G C) {a : ℤ} {L : ℕ} (ha : G₀ a = ⊤) (hc : G₀ (a + L) = ⊥)
    (x : ℂ ⊗[ℚ] V) :
    PeriodDomainGeometryGeo_cellMap ho hoG a L x = ∑ k ∈ Finset.range L,
      PeriodDomainGeometryGeo_oppProj hoG (a + k) (PeriodDomainGeometryGeo_piece ho (a + k) x) := by
  simp [PeriodDomainGeometryGeo_cellMap]

theorem PeriodDomainGeometryGeo_orth_mem {G : d1b_Flag V} (hG : d1b_IsIsotropicFlag n Q G)
    (p : ℤ) {w y : ℂ ⊗[ℚ] V} (hw : w ∈ G p) {q : ℤ} (hq : q = n - p + 1) (hy : y ∈ G q) :
    Q.baseChange ℂ w y = 0 := by
  subst hq
  rw [hG.orthogonal p] at hy
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hy) w hw

/-- The cell map preserves `Q_ℂ` on pairs of pieces. -/
theorem PeriodDomainGeometryGeo_pair (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) {G : d1b_Flag V} (hG : G ∈ d1b_CompactDual n Q f)
    (hoG : d1b_IsOpposite n G C) {r s : ℤ} {u v : ℂ ⊗[ℚ] V} (hu : u ∈ G₀ r)
    (hu' : u ∈ C (n - r)) (hv : v ∈ G₀ s) (hv' : v ∈ C (n - s)) :
    Q.baseChange ℂ (PeriodDomainGeometryGeo_oppProj hoG r u)
      (PeriodDomainGeometryGeo_oppProj hoG s v) = Q.baseChange ℂ u v := by
  set Pu := PeriodDomainGeometryGeo_oppProj hoG r u
  set Pv := PeriodDomainGeometryGeo_oppProj hoG s v
  have hPu : Pu ∈ G r := Submodule.projection_apply_mem _ _
  have hPv : Pv ∈ G s := Submodule.projection_apply_mem _ _
  have hu'' : u - Pu ∈ C (n - r + 1) := PeriodDomainGeometryGeo_sub_oppProj_mem hoG r u
  have hv'' : v - Pv ∈ C (n - s + 1) := PeriodDomainGeometryGeo_sub_oppProj_mem hoG s v
  rcases lt_trichotomy (r + s) n with hrs | hrs | hrs
  · have hPuC : Pu ∈ C (n - r) := by
      have := (C (n - r)).sub_mem hu' (hC.1.antitone (by omega) hu'')
      rwa [sub_sub_cancel] at this
    have hPvC : Pv ∈ C (r + 1) := by
      have := (C (n - s)).sub_mem hv' (hC.1.antitone (by omega) hv'')
      rw [sub_sub_cancel] at this
      exact hC.1.antitone (by omega) this
    rw [PeriodDomainGeometryGeo_orth_mem hC.1 (n - r) hPuC (q := r + 1) (by ring) hPvC,
      PeriodDomainGeometryGeo_orth_mem hC.1 (n - r) hu' (q := r + 1) (by ring)
        (hC.1.antitone (show r + 1 ≤ n - s by omega) hv')]
  · have h1 : Q.baseChange ℂ u (v - Pv) = 0 :=
      PeriodDomainGeometryGeo_orth_mem hC.1 (n - r) hu' (q := n - s + 1) (by omega) hv''
    have h2 : Q.baseChange ℂ (u - Pu) v = 0 :=
      PeriodDomainGeometryGeo_orth_mem hC.1 (s + 1)
        (by rw [show s + 1 = n - r + 1 by omega]; exact hu'') (q := n - s) (by ring) hv'
    have h3 : Q.baseChange ℂ (u - Pu) (v - Pv) = 0 :=
      PeriodDomainGeometryGeo_orth_mem hC.1 (s + 1)
        (by rw [show s + 1 = n - r + 1 by omega]; exact hu'') (q := n - s) (by ring)
        (hC.1.antitone (show n - s ≤ n - s + 1 by omega) hv'')
    generalize hu₁ : u - Pu = u₁ at h1 h2 h3
    generalize hv₁ : v - Pv = v₁ at h1 h2 h3
    have hPu' : Pu = u - u₁ := by rw [← hu₁]; abel
    have hPv' : Pv = v - v₁ := by rw [← hv₁]; abel
    rw [hPu', hPv']
    simp only [map_sub, LinearMap.sub_apply, h1, h2, h3]
    ring
  · rw [PeriodDomainGeometryGeo_orth_mem hG.1 r hPu rfl
        (hG.1.antitone (show n - r + 1 ≤ s by omega) hPv),
      PeriodDomainGeometryGeo_orth_mem h₀.1 r hu rfl
        (h₀.1.antitone (show n - r + 1 ≤ s by omega) hv)]

/-- The cell map: its logarithm lies in `𝔫_C`, it is the exponential of its logarithm, it lowers
`C` and carries `G₀` onto `G`. -/
theorem PeriodDomainGeometryGeo_cellMap_spec (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) {G : d1b_Flag V}
    (hG : G ∈ d1b_CompactDual n Q f) (hoG : d1b_IsOpposite n G C) {a : ℤ} {L : ℕ}
    (ha : G₀ a = ⊤) (hcL : G₀ (a + L) = ⊥) :
    e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho hoG a L) ∈ d1b_nil Q C ∧
      e1_expNil (e1_logUnipotent (PeriodDomainGeometryGeo_cellMap ho hoG a L)) =
        PeriodDomainGeometryGeo_cellMap ho hoG a L ∧
      (∀ q, ∀ x ∈ C q, (PeriodDomainGeometryGeo_cellMap ho hoG a L - 1) x ∈ C (q + 1)) ∧
      ∀ p, (G₀ p).map (PeriodDomainGeometryGeo_cellMap ho hoG a L) = G p := by
  classical
  set g := PeriodDomainGeometryGeo_cellMap ho hoG a L
  have hdec : ∀ x, x = ∑ k ∈ Finset.range L, PeriodDomainGeometryGeo_piece ho (a + k) x :=
    fun x ↦ (PeriodDomainGeometryGeo_sum_piece ho ha hcL x).symm
  have hg : ∀ x, g x = ∑ k ∈ Finset.range L,
      PeriodDomainGeometryGeo_oppProj hoG (a + k) (PeriodDomainGeometryGeo_piece ho (a + k) x) :=
    PeriodDomainGeometryGeo_cellMap_apply hC h₀ ho hoG ha hcL
  have hpm := PeriodDomainGeometryGeo_piece_mem hC h₀ ho
  have hlow : ∀ q, ∀ x ∈ C q, (g - 1) x ∈ C (q + 1) := by
    intro q x hx
    rw [LinearMap.sub_apply, Module.End.one_apply, hg x]
    have hs : ∑ k ∈ Finset.range L, PeriodDomainGeometryGeo_oppProj hoG (a + k)
        (PeriodDomainGeometryGeo_piece ho (a + k) x) - x =
        ∑ k ∈ Finset.range L, (PeriodDomainGeometryGeo_oppProj hoG (a + k)
          (PeriodDomainGeometryGeo_piece ho (a + k) x) - PeriodDomainGeometryGeo_piece ho (a + k) x) := by
      rw [Finset.sum_sub_distrib, ← hdec x]
    rw [hs]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : n - q + 1 ≤ a + k
    · rw [PeriodDomainGeometryGeo_piece_eq_zero_of_mem_C ho hC hk hx, map_zero, sub_zero]
      exact Submodule.zero_mem _
    · have := PeriodDomainGeometryGeo_sub_oppProj_mem hoG (a + k)
        (PeriodDomainGeometryGeo_piece ho (a + k) x)
      rw [← neg_sub]
      exact (C (q + 1)).neg_mem (hC.1.antitone (by omega) this)
  have hnil : IsNilpotent (g - 1) :=
    PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 (g - 1) hlow
  have hiso : ∀ x y, Q.baseChange ℂ (g x) (g y) = Q.baseChange ℂ x y := by
    intro x y
    rw [hg x, hg y]
    conv_rhs => rw [hdec x, hdec y]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    exact PeriodDomainGeometryGeo_pair hC h₀ hG hoG (hpm _ x).1 (hpm _ x).2 (hpm _ y).1
      (hpm _ y).2
  have hmap : ∀ p, ∀ x ∈ G₀ p, g x ∈ G p := by
    intro p x hx
    rw [hg x]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : a + k < p
    · rw [PeriodDomainGeometryGeo_piece_eq_zero_of_mem_G ho h₀ hk hx, map_zero]
      exact Submodule.zero_mem _
    · exact hG.1.antitone (not_lt.mp hk) (Submodule.projection_apply_mem _ _)
  have hunit : IsUnit g := by
    have := hnil.isUnit_one_add
    rwa [add_sub_cancel] at this
  have hinj : Function.Injective g := ((Module.End.isUnit_iff g).mp hunit).1
  set X := e1_logUnipotent g
  have hexp : e1_expNil X = g := e1_expNil_logUnipotent hnil
  have hlog : e1_monodromyLog g = X := by
    rw [e1_monodromyLog_eq (m := 1) one_pos (by rwa [pow_one]), pow_one, Nat.cast_one, inv_one,
      one_smul]
  refine ⟨⟨fun x y ↦ ?_, fun q x hx ↦ ?_⟩, hexp, hlow, fun p ↦ ?_⟩
  · rw [← hlog]
    exact e1_monodromyLog_skew (Q.baseChange ℂ) hiso x y
  · show X x ∈ C (q + 1)
    simp only [X, e1_logUnipotent, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have := PeriodDomainGeometryGeo_pow_maps C (g - 1) hlow (j + 1) q x hx
    exact hC.1.antitone (by push_cast; omega) this
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, hx, rfl⟩
      exact hmap p x hx
    · have := LinearEquiv.finrank_map_eq (LinearEquiv.ofInjectiveEndo g hinj) (G₀ p)
      change finrank ℂ ((G₀ p).map g) = _ at this
      rw [this, h₀.2 p, hG.2 p]

/-- **The big cell.** Every flag of the compact dual opposite to `C` is `exp(X) G₀` for some `X`
in the nilradical `𝔫_C`. -/
theorem PeriodDomainGeometryGeo_exists_cell (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) {G : d1b_Flag V}
    (hG : G ∈ d1b_CompactDual n Q f) (hoG : d1b_IsOpposite n G C) :
    ∃ X ∈ d1b_nil Q C, (fun p ↦ (G₀ p).map (e1_expNil X)) = G := by
  obtain ⟨a, ha⟩ := h₀.1.exhaustive
  obtain ⟨c, hc⟩ := h₀.1.separated
  have hcL : G₀ (a + (c - a).toNat) = ⊥ := eq_bot_iff.mpr (hc ▸ h₀.1.antitone (by omega))
  obtain ⟨hX, hexp, -, hmap⟩ := PeriodDomainGeometryGeo_cellMap_spec hC h₀ ho hG hoG ha hcL
  exact ⟨_, hX, by rw [hexp]; exact funext hmap⟩

/-- **Uniqueness of the cell map**: a map lowering `C` and carrying `G₀` into `G` is the cell
map. -/
theorem PeriodDomainGeometryGeo_cellMap_unique (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) (ho : d1b_IsOpposite n G₀ C) {G : d1b_Flag V}
    (hoG : d1b_IsOpposite n G C) {a : ℤ} {L : ℕ} (ha : G₀ a = ⊤) (hcL : G₀ (a + L) = ⊥)
    (u : Module.End ℂ (ℂ ⊗[ℚ] V)) (hu1 : ∀ q, ∀ x ∈ C q, (u - 1) x ∈ C (q + 1))
    (hu2 : ∀ p, ∀ x ∈ G₀ p, u x ∈ G p) : u = PeriodDomainGeometryGeo_cellMap ho hoG a L := by
  refine LinearMap.ext fun x ↦ ?_
  rw [PeriodDomainGeometryGeo_cellMap_apply hC h₀ ho hoG ha hcL]
  conv_lhs => rw [← PeriodDomainGeometryGeo_sum_piece ho ha hcL x, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set v := PeriodDomainGeometryGeo_piece ho (a + k) x
  obtain ⟨hv, hv'⟩ := PeriodDomainGeometryGeo_piece_mem hC h₀ ho (a + k) x
  have h1 : u v ∈ G (a + k) := hu2 _ v hv
  have h2 : v - u v ∈ C (n - (a + k) + 1) := by
    have := Submodule.neg_mem _ (hu1 _ v hv')
    rwa [LinearMap.sub_apply, Module.End.one_apply, neg_sub] at this
  have hdec : v = u v + (v - u v) := by abel
  symm
  rw [PeriodDomainGeometryGeo_oppProj]
  conv_lhs => rw [hdec]
  rw [map_add, Submodule.projection_apply_of_mem_left _ h1,
    Submodule.projection_apply_of_mem_right _ h2, add_zero]

/-- Cells lie in the compact dual. -/
theorem PeriodDomainGeometryGeo_cell_mem (hC : C ∈ d1b_CompactDual n Q f)
    (h₀ : G₀ ∈ d1b_CompactDual n Q f) {X : Module.End ℂ (ℂ ⊗[ℚ] V)} (hX : X ∈ d1b_nil Q C) :
    (fun p ↦ (G₀ p).map (e1_expNil X)) ∈ d1b_CompactDual n Q f := by
  have hnil : IsNilpotent X := PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 X hX.2
  have hexp : IsUnit (e1_expNil X) := LimitMixedHodgeTop2.expNil_isUnit hnil
  let e : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) :=
    { e1_expNil X, Equiv.ofBijective _ ((Module.End.isUnit_iff _).mp hexp) with }
  have he : ∀ u v, Q.baseChange ℂ (e u) (e v) = Q.baseChange ℂ u v :=
    LimitMixedHodgeTop2.expNil_isometry_complex (Q.baseChange ℂ) hnil hX.1
  have hcell (p : ℤ) : (G₀ p).map (e1_expNil X) = (G₀ p).map e.toLinearMap := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p q hpq
    exact Submodule.map_mono (h₀.1.antitone hpq)
  · obtain ⟨a, ha⟩ := h₀.1.exhaustive
    refine ⟨a, ?_⟩
    show (G₀ a).map (e1_expNil X) = ⊤
    rw [hcell, ha, Submodule.map_top, LinearEquiv.range]
  · obtain ⟨c, hc⟩ := h₀.1.separated
    exact ⟨c, by show (G₀ c).map (e1_expNil X) = ⊥; rw [hc, Submodule.map_bot]⟩
  · intro p
    show (G₀ (n - p + 1)).map (e1_expNil X) = (Q.baseChange ℂ).orthogonal ((G₀ p).map (e1_expNil X))
    rw [hcell, hcell, h₀.1.orthogonal p]
    exact PeriodDomainGeometryGeo_map_orthogonal (Q.baseChange ℂ) e he (G₀ p)
  · intro p
    show finrank ℂ ((G₀ p).map (e1_expNil X)) = f p
    rw [hcell, LinearEquiv.finrank_map_eq]
    exact h₀.2 p

/-- The exponential of an element of `𝔫_C` fixes `C`, so cells consist of flags opposite to `C`. -/
theorem PeriodDomainGeometryGeo_cell_isOpposite (hC : C ∈ d1b_CompactDual n Q f)
    (ho : d1b_IsOpposite n G₀ C) {X : Module.End ℂ (ℂ ⊗[ℚ] V)} (hX : X ∈ d1b_nil Q C) :
    d1b_IsOpposite n (fun p ↦ (G₀ p).map (e1_expNil X)) C := by
  have hnil : IsNilpotent X := PeriodDomainGeometryGeo_isNilpotent_of_raises C hC.1 X hX.2
  have hunit : IsUnit (e1_expNil X) := LimitMixedHodgeTop2.expNil_isUnit hnil
  let e : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) :=
    { e1_expNil X, Equiv.ofBijective _ ((Module.End.isUnit_iff _).mp hunit) with }
  have hCe : ∀ q, (C q).map e.toLinearMap = C q := by
    intro q
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, hx, rfl⟩
      change e1_expNil X x ∈ C q
      simp only [e1_expNil, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      exact hC.1.antitone (by omega) (PeriodDomainGeometryGeo_pow_maps C X hX.2 j q x hx)
    · exact LinearEquiv.finrank_map_eq e (C q)
  intro p
  have := Submodule.isCompl_map e (ho p)
  rwa [hCe] at this

end Cell

end HodgeLean.Foundations.Program
