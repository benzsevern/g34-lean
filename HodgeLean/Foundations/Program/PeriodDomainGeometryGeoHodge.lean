module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryDefs
public import HodgeLean.Foundations.Program.VariationHodge

@[expose] public section

/-!
# The Hodge norm

The Weil operator on Hodge summands, positivity of the Hodge norm on the period domain and its
invariance under real isometries.
-/

noncomputable section

open Module Set
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)

theorem PeriodDomainGeometryGeo_act_mem {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)} (hg : e1bor_IsRealIsometry Q g)
    {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f) :
    d1b_act g G ∈ d1_PeriodDomain n Q f := by
  have hmap_sigma (P : Submodule ℂ (ℂ ⊗[ℚ] V)) :
      (P.map g.toLinearMap).map (sigmaQ V) = (P.map (sigmaQ V)).map g.toLinearMap := by
    ext x
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨sigmaQ V y, ⟨y, hy, rfl⟩, hg.sigma y⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (hg.sigma y).symm⟩
  have hpiece (pq : ℤ × ℤ) :
      d1_hodgePiece n (d1b_act g G) pq = (d1_hodgePiece n G pq).map g.toLinearMap := by
    unfold d1_hodgePiece d1b_act
    split_ifs
    · rw [hmap_sigma, Submodule.map_inf _ g.injective]
    · rw [Submodule.map_bot]
  refine ⟨?_, fun p ↦ ?_⟩
  · obtain ⟨⟨hanti, ⟨a, ha⟩, ⟨c, hc⟩, hcompl⟩, hnd, hsymm, hR1, hR2⟩ := hG.1
    refine ⟨⟨fun _ _ hpq ↦ Submodule.map_mono (hanti hpq), ⟨a, ?_⟩, ⟨c, ?_⟩, fun p ↦ ?_⟩,
      hnd, hsymm, ?_, ?_⟩
    · simp only [d1b_act, ha, Submodule.map_top, LinearEquiv.range]
    · simp only [d1b_act, hc, Submodule.map_bot]
    · change IsCompl ((G p).map g.toLinearMap)
        (((G (n - p + 1)).map g.toLinearMap).map (sigmaQ V))
      rw [hmap_sigma]
      exact Submodule.isCompl_map g (hcompl p)
    · rintro p _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hg.isometry x y).trans (hR1 p x hx y hy)
    · intro p q hpq x hx hx0
      rw [hpiece] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      have hx0' : x ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
      have hi := hg.isometry x (sigmaQ V x)
      rw [hg.sigma x] at hi
      change 0 < (Iexp (p - q) * Q.baseChange ℂ (g x) (sigmaQ V (g x))).re
      rw [hi]
      exact hR2 p q hpq x hx hx0'
  · rw [d1b_act, LinearEquiv.finrank_map_eq]
    exact hG.2 p

theorem PeriodDomainGeometryGeo_proj_eq_zero_of_piece_eq_bot (m : ℤ) (G : d1b_Flag V)
    (p : ℤ) (hp : d1_hodgePiece m (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (p, m - p) = ⊥) :
    d1b_hodgeProj m G p = 0 := by
  rw [d1b_hodgeProj, hp]
  split
  · apply LinearMap.ext
    intro x
    change (((⊥ : Submodule ℂ (ℂ ⊗[ℚ] V)).projectionOnto _ _ x : ℂ ⊗[ℚ] V)) = 0
    simpa only [Submodule.mem_bot] using
      (Submodule.coe_mem ((⊥ : Submodule ℂ (ℂ ⊗[ℚ] V)).projectionOnto _ _ x))
  · rfl

theorem PeriodDomainGeometryGeo_hodgePiece_isCompl {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) (p : ℤ) :
    IsCompl (d1_hodgePiece n G (p, n - p))
      (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)) := by
  change IsCompl (d1_hodgePiece n (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (p, n - p))
    (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V))
  unfold d1_hodgePiece
  rw [if_pos (by omega)]
  simp only [Prod.fst, Prod.snd]
  refine ⟨d1hs_disjoint_sup hG.1.hodge p, ?_⟩
  rw [codisjoint_iff]
  calc
    (G p ⊓ (G (n - p)).map (sigmaQ V)) ⊔
        (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)) =
      (G (p + 1) ⊔ (G p ⊓ (G (n - p)).map (sigmaQ V))) ⊔
        (G (n - p + 1)).map (sigmaQ V) := by ac_rfl
    _ = G p ⊔ (G (n - p + 1)).map (sigmaQ V) := by
      rw [d1hs_split hG.1.hodge p]
    _ = ⊤ := (hG.1.hodge.isCompl p).sup_eq_top

theorem PeriodDomainGeometryGeo_hodgeProj_apply_of_mem {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) (p : ℤ) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ d1_hodgePiece n G (p, n - p)) : d1b_hodgeProj n G p x = x := by
  rw [d1b_hodgeProj, dif_pos (PeriodDomainGeometryGeo_hodgePiece_isCompl n Q f hG p)]
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left
      (PeriodDomainGeometryGeo_hodgePiece_isCompl n Q f hG p) hx)

theorem PeriodDomainGeometryGeo_hodgeProj_apply_of_mem_ne {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) {p r : ℤ} (hpr : r ≠ p) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ d1_hodgePiece n G (p, n - p)) : d1b_hodgeProj n G r x = 0 := by
  have hx' : x ∈ G p ⊓ (G (n - p)).map (sigmaQ V) := by
    change x ∈ if p + (n - p) = n then G p ⊓ (G (n - p)).map (sigmaQ V) else ⊥ at hx
    rwa [if_pos (by omega)] at hx
  have hxR : x ∈ G (r + 1) ⊔ (G (n - r + 1)).map (sigmaQ V) := by
    rcases lt_or_gt_of_ne hpr with hrp | hpr'
    · exact Submodule.mem_sup_left ((hG.1.hodge.antitone (by omega)) hx'.1)
    · exact Submodule.mem_sup_right
        (d1hs_map_sigmaQ_mono (hG.1.hodge.antitone (by omega)) hx'.2)
  rw [d1b_hodgeProj, dif_pos (PeriodDomainGeometryGeo_hodgePiece_isCompl n Q f hG r)]
  exact Submodule.coe_eq_zero.mpr
    (Submodule.projectionOnto_apply_of_mem_right
      (PeriodDomainGeometryGeo_hodgePiece_isCompl n Q f hG r) hxR)

theorem PeriodDomainGeometryGeo_weil_apply_of_mem {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) (p : ℤ) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ d1_hodgePiece n G (p, n - p)) :
    d1b_weil n G x = Iexp (2 * p - n) • x := by
  unfold d1b_weil
  have hfin : Function.HasFiniteSupport
      (fun r : ℤ ↦ Iexp (2 * r - n) • d1b_hodgeProj n G r) := by
    obtain ⟨c, hc⟩ := hG.1.hodge.separated
    refine ((Finset.Icc (n - c + 1) (c - 1)).finite_toSet.subset ?_)
    intro r hr
    simp only [Function.mem_support, ne_eq] at hr ⊢
    by_contra hrs
    have hmem : ¬ (n - c + 1 ≤ r ∧ r ≤ c - 1) := by simpa using hrs
    have hrange : r < n - c + 1 ∨ c - 1 < r := by omega
    have hpiece : d1_hodgePiece n G (r, n - r) = ⊥ := by
      simp only [d1_hodgePiece, if_pos (by omega)]
      rcases hrange with hrange | hrange
      · have hle : G (n - r) ≤ G c := hG.1.hodge.antitone (by omega)
        rw [hc] at hle
        rw [show G (n - r) = ⊥ from bot_unique hle, Submodule.map_bot, inf_bot_eq]
        simp
      · have hle : G r ≤ G c := hG.1.hodge.antitone (by omega)
        rw [hc] at hle
        rw [show G r = ⊥ from bot_unique hle, bot_inf_eq]
        simp
    rw [PeriodDomainGeometryGeo_proj_eq_zero_of_piece_eq_bot n G r hpiece, smul_zero] at hr
    exact hr rfl
  let ev : Module.End ℂ (ℂ ⊗[ℚ] V) →+ ℂ ⊗[ℚ] V :=
    { toFun := fun A ↦ A x
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  calc
    (∑ᶠ r : ℤ, Iexp (2 * r - n) • d1b_hodgeProj n G r) x =
        ∑ᶠ r : ℤ, (Iexp (2 * r - n) • d1b_hodgeProj n G r) x :=
      map_finsum ev hfin
    _ = (Iexp (2 * p - n) • d1b_hodgeProj n G p) x := finsum_eq_single _ p (by
      intro r hr
      simp only [LinearMap.smul_apply,
        PeriodDomainGeometryGeo_hodgeProj_apply_of_mem_ne n Q f hG hr hx, smul_zero])
    _ = _ := by simp only [LinearMap.smul_apply,
        PeriodDomainGeometryGeo_hodgeProj_apply_of_mem n Q f hG p hx]

theorem PeriodDomainGeometryGeo_hodgeNormSq_pos_of_mem {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) (p : ℤ) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ d1_hodgePiece n G (p, n - p)) (hx0 : x ≠ 0) :
    0 < d1b_hodgeNormSq n Q G x := by
  unfold d1b_hodgeNormSq d1b_hodgeForm
  rw [PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hG p hx]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  convert hG.1.riemann_second p (n - p) (by omega) x hx hx0 using 1 <;> ring

theorem PeriodDomainGeometryGeo_hodgeForm_eq_zero_of_mem_ne {G : d1b_Flag V}
    (hG : G ∈ d1_PeriodDomain n Q f) {p r : ℤ} (hpr : p ≠ r)
    {x y : ℂ ⊗[ℚ] V} (hx : x ∈ d1_hodgePiece n G (p, n - p))
    (hy : y ∈ d1_hodgePiece n G (r, n - r)) : d1b_hodgeForm n Q G x y = 0 := by
  have hsig : sigmaQ V y ∈ d1_hodgePiece n G (n - r, r) := by
    rw [← d1_hodgePiece_conj n G r (n - r)]
    exact ⟨y, hy, rfl⟩
  have hne : (n - r, r) ≠ (n - p, p) := by
    intro h
    exact hpr (congrArg Prod.snd h).symm
  unfold d1b_hodgeForm
  rw [PeriodDomainGeometryGeo_weil_apply_of_mem n Q f hG p hx]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [d1_fiber_orthogonal hG.1 p (n - p) (n - r) r hne x hx (sigmaQ V y) hsig,
    mul_zero]

theorem PeriodDomainGeometryGeo_hodgeNormSq_pos {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    {x : ℂ ⊗[ℚ] V} (hx : x ≠ 0) : 0 < d1b_hodgeNormSq n Q G x := by
  classical
  let H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V) := d1_hodgePiece n G
  let hInt : DirectSum.IsInternal H := d1_hodgePiece_isInternal hG.1.hodge
  letI : DirectSum.Decomposition H := hInt.chooseDecomposition
  let d := DirectSum.decompose H x
  let s : Finset (ℤ × ℤ) := d.support
  let z : ℤ × ℤ → ℂ ⊗[ℚ] V := fun i ↦ (d i : ℂ ⊗[ℚ] V)
  have hzmem (i) : z i ∈ d1_hodgePiece n G i := (d i).2
  have hsum : ∑ i ∈ s, z i = x := by
    simpa [H, d, s, z] using DirectSum.sum_support_decompose H x
  have hsne : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hsum
    simp only [Finset.sum_empty] at hsum
    exact hx hsum.symm
  have hz0 {i} (hi : i ∈ s) : z i ≠ 0 := by
    have hdi : d i ≠ 0 := by simpa [s] using hi
    exact fun h ↦ hdi (Subtype.ext h)
  have hweight {i} (hi : i ∈ s) : i.1 + i.2 = n := by
    by_contra hiw
    have hbot : d1_hodgePiece n G i = ⊥ := d1_hodgePiece_supported n G i hiw
    have : z i = 0 := by
      exact (Submodule.mem_bot ℂ).mp (hbot ▸ hzmem i)
    exact hz0 hi this
  have hdiag {i} (hi : i ∈ s) : 0 < (d1b_hodgeForm n Q G (z i) (z i)).re := by
    obtain ⟨p, q⟩ := i
    have hpq : p + q = n := hweight hi
    have hq : q = n - p := by omega
    subst q
    exact PeriodDomainGeometryGeo_hodgeNormSq_pos_of_mem n Q f hG p (hzmem (p, n - p)) (hz0 hi)
  have hoff {i j} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
      d1b_hodgeForm n Q G (z i) (z j) = 0 := by
    obtain ⟨p, q⟩ := i
    obtain ⟨r, u⟩ := j
    have hpq : p + q = n := hweight hi
    have hru : r + u = n := hweight hj
    have hpr : p ≠ r := by
      intro h
      apply hij
      apply Prod.ext h
      omega
    have hq : q = n - p := by omega
    have hu : u = n - r := by omega
    subst q
    subst u
    exact PeriodDomainGeometryGeo_hodgeForm_eq_zero_of_mem_ne n Q f hG hpr
      (hzmem (p, n - p)) (hzmem (r, n - r))
  have hform : d1b_hodgeForm n Q G (∑ i ∈ s, z i) (∑ i ∈ s, z i) =
      ∑ i ∈ s, d1b_hodgeForm n Q G (z i) (z i) := by
    unfold d1b_hodgeForm
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i (fun j hj hji ↦ by
      have hz := hoff hi hj hji.symm
      unfold d1b_hodgeForm at hz
      simpa using hz) (fun h ↦ (h hi).elim)]
  rw [← hsum]
  unfold d1b_hodgeNormSq
  rw [hform]
  have hre : (∑ i ∈ s, d1b_hodgeForm n Q G (z i) (z i)).re =
      ∑ i ∈ s, (d1b_hodgeForm n Q G (z i) (z i)).re := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  rw [hre]
  exact Finset.sum_pos (fun i hi ↦ hdiag hi) hsne

theorem PeriodDomainGeometryGeo_hodgeNormSq_act {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) {G : d1b_Flag V} (hG : G ∈ d1_PeriodDomain n Q f)
    (x : ℂ ⊗[ℚ] V) : d1b_hodgeNormSq n Q (d1b_act g G) (g x) = d1b_hodgeNormSq n Q G x := by
  have hmap_sigma (P : Submodule ℂ (ℂ ⊗[ℚ] V)) :
      (P.map g.toLinearMap).map (sigmaQ V) = (P.map (sigmaQ V)).map g.toLinearMap := by
    ext y
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨sigmaQ V z, ⟨z, hz, rfl⟩, hg.sigma z⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (hg.sigma z).symm⟩
  have hpiece (p : ℤ) :
      d1_hodgePiece n (d1b_act g G) (p, n - p) =
        (d1_hodgePiece n G (p, n - p)).map g.toLinearMap := by
    simp only [d1_hodgePiece, add_sub_cancel, if_true, d1b_act]
    rw [hmap_sigma, Submodule.map_inf _ g.injective]
  have hcomp (p : ℤ) :
      d1b_act g G (p + 1) ⊔ (d1b_act g G (n - p + 1)).map (sigmaQ V) =
        (G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)).map g.toLinearMap := by
    simp only [d1b_act, hmap_sigma, Submodule.map_sup]
  have hprojection (P R : Submodule ℂ (ℂ ⊗[ℚ] V)) (h : IsCompl P R) (y : ℂ ⊗[ℚ] V) :
      (P.map g.toLinearMap).projection (R.map g.toLinearMap) (Submodule.isCompl_map g h) (g y) =
        g (P.projection R h y) := by
    let a := P.projection R h y
    have ha : a ∈ P := Submodule.projection_apply_mem h y
    have hyr : y - a ∈ R := by
      have heq := Submodule.projection_add_projection_eq_self h y
      rw [show y - a = R.projection P h.symm y by
        calc
          y - a = (a + R.projection P h.symm y) - a := by rw [heq]
          _ = R.projection P h.symm y := by abel]
      exact Submodule.projection_apply_mem h.symm y
    have hga : g a ∈ P.map g.toLinearMap := ⟨a, ha, rfl⟩
    have hzero : (P.map g.toLinearMap).projection (R.map g.toLinearMap)
        (Submodule.isCompl_map g h) (g (y - a)) = 0 :=
      Submodule.projection_apply_of_mem_right (Submodule.isCompl_map g h) ⟨y - a, hyr, rfl⟩
    rw [map_sub] at hzero
    have := congrArg (fun z ↦ z + g a) hzero
    simpa [map_sub, Submodule.projection_apply_of_mem_left (Submodule.isCompl_map g h) hga]
      using this
  have hproj (p : ℤ) (y : ℂ ⊗[ℚ] V) :
      d1b_hodgeProj n (d1b_act g G) p (g y) = g (d1b_hodgeProj n G p y) := by
    let P := d1_hodgePiece n G (p, n - p)
    let R := G (p + 1) ⊔ (G (n - p + 1)).map (sigmaQ V)
    have hiff : IsCompl (P.map g.toLinearMap) (R.map g.toLinearMap) ↔ IsCompl P R := by
      constructor
      · intro h
        have hm := Submodule.isCompl_map g.symm h
        have hp : (P.map g.toLinearMap).map g.symm.toLinearMap = P := by
          ext z
          simp
        have hr : (R.map g.toLinearMap).map g.symm.toLinearMap = R := by
          ext z
          simp
        rwa [hp, hr] at hm
      · exact Submodule.isCompl_map g
    rw [d1b_hodgeProj, d1b_hodgeProj, hpiece, hcomp]
    by_cases h : IsCompl P R
    · rw [dif_pos h, dif_pos (hiff.mpr h)]
      change (P.map g.toLinearMap).projection (R.map g.toLinearMap) _ (g y) =
        g (P.projection R h y)
      exact hprojection P R h y
    · rw [dif_neg h, dif_neg (hiff.not.mpr h)]
      simp
  have hweil : d1b_weil n (d1b_act g G) (g x) = g (d1b_weil n G x) := by
    obtain ⟨c, hc⟩ := hG.1.hodge.separated
    let s : Finset ℤ := Finset.Icc (n - c + 1) (c - 1)
    have hsupp (H : d1b_Flag V) (hH : d1_IsHodgeFiltration n H) (hcH : H c = ⊥) :
        Function.support (fun p : ℤ ↦ Iexp (2 * p - n) • d1b_hodgeProj n H p) ⊆ s := by
      intro p hp
      by_contra hmem
      have hmem2 : ¬ (n - c + 1 ≤ p ∧ p ≤ c - 1) := by simpa [s] using hmem
      have hmem' : p < n - c + 1 ∨ c - 1 < p := by
        omega
      have hbot : d1_hodgePiece n H (p, n - p) = ⊥ := by
        simp only [d1_hodgePiece, add_sub_cancel, if_true]
        rcases hmem' with hp | hp
        · have hle : H (n - p) ≤ H c := hH.antitone (by omega)
          rw [hcH] at hle
          rw [show H (n - p) = ⊥ from bot_unique hle, Submodule.map_bot, inf_bot_eq]
        · have hle : H p ≤ H c := hH.antitone (by omega)
          rw [hcH] at hle
          rw [show H p = ⊥ from bot_unique hle, bot_inf_eq]
      change Iexp (2 * p - n) • d1b_hodgeProj n H p ≠ 0 at hp
      rw [PeriodDomainGeometryGeo_proj_eq_zero_of_piece_eq_bot n H p hbot, smul_zero] at hp
      exact hp rfl
    have hact := PeriodDomainGeometryGeo_act_mem n Q f hg hG
    have hsumG : (∑ᶠ p : ℤ, Iexp (2 * p - n) • d1b_hodgeProj n G p) =
        ∑ p ∈ s, Iexp (2 * p - n) • d1b_hodgeProj n G p := by
      apply finsum_eq_sum_of_support_subset
      exact hsupp G hG.1.hodge hc
    have hsumAct : (∑ᶠ p : ℤ, Iexp (2 * p - n) • d1b_hodgeProj n (d1b_act g G) p) =
        ∑ p ∈ s, Iexp (2 * p - n) • d1b_hodgeProj n (d1b_act g G) p := by
      apply finsum_eq_sum_of_support_subset
      exact hsupp (d1b_act g G) hact.1.hodge (by simp [d1b_act, hc])
    unfold d1b_weil
    rw [hsumG, hsumAct]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hproj]
  unfold d1b_hodgeNormSq d1b_hodgeForm
  rw [hweil, ← hg.sigma x]
  exact congrArg Complex.re (hg.isometry (d1b_weil n G x) (sigmaQ V x))


end HodgeLean.Foundations.Program
