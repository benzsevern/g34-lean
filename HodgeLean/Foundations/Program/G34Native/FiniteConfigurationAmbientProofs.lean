module
-- shake: keep-all

public import HodgeLean.Foundations.Program.BraidBridgesThreeIsotopy
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

-- Distance to the closed set of disallowed scales gives a positive continuous cutoff.
private theorem continuous_cutoff {B : Type*} [MetricSpace B]
    (S : Set (B × ℝ)) (hS : IsClosed S) (hne : S.Nonempty)
    (hzero : ∀ b, (b, 0) ∉ S) :
    ∃ f : B → ℝ, Continuous f ∧ (∀ b, 0 < f b) ∧
      ∀ b t, |t| ≤ f b → (b, t) ∉ S := by
  let f : B → ℝ := fun b ↦ Metric.infDist (b, 0) S / 2
  have hp (b : B) : 0 < Metric.infDist (b, 0) S :=
    (hS.notMem_iff_infDist_pos hne).mp (hzero b)
  refine ⟨f, ((Metric.continuous_infDist_pt S).comp
    (continuous_id.prodMk continuous_const)).div_const 2, fun b ↦ half_pos (hp b), ?_⟩
  intro b t ht hbt
  have hd := Metric.infDist_le_dist_of_mem (x := (b, (0 : ℝ))) hbt
  rw [dist_prod_same_left, dist_comm, Real.dist_eq, sub_zero] at hd
  change |t| ≤ Metric.infDist (b, 0) S / 2 at ht
  linarith [hp b]

private theorem displacement_scales {B : Type*} [MetricSpace B] {r : ℕ}
    (b₀ : B) (P : C(B × unitInterval, Fin r → ℂ))
    (hinj : ∀ b u, Function.Injective (P (b, u))) :
    ∃ R δ : B → ℝ, Continuous R ∧ Continuous δ ∧ (∀ b, 0 < R b) ∧ (∀ b, 0 < δ b) ∧
      (∀ b u i j, i ≠ j → 3 * R b ≤ dist (P (b, u) i) (P (b, u) j)) ∧
      ∀ b u v, dist u v ≤ δ b → ∀ j, ‖P (b, v) j - P (b, u) j‖ < R b := by
  let F : (B × ℝ) × unitInterval → Fin r → ℂ := fun p ↦ P (p.1.1, p.2)
  have hF : Continuous F := P.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
    continuous_snd)
  let S : Set (B × ℝ) := {p | 1 ≤ p.2} ∪
    Prod.fst '' (⋃ i : Fin r, ⋃ j : Fin r,
      {p : (B × ℝ) × unitInterval | i ≠ j ∧ dist (F p i) (F p j) ≤ 3 * p.1.2})
  have hS : IsClosed S := by
    refine (isClosed_le continuous_const continuous_snd).union
      (isClosedMap_fst_of_compactSpace _ (isClosed_iUnion_of_finite fun i ↦
        isClosed_iUnion_of_finite fun j ↦ ?_))
    exact isClosed_const.inter (isClosed_le
      (((continuous_apply i).comp hF).dist ((continuous_apply j).comp hF))
      (continuous_const.mul (continuous_snd.comp continuous_fst)))
  obtain ⟨R, hRc, hRp, hR⟩ := continuous_cutoff S hS ⟨(b₀, 1), Or.inl (show (1 : ℝ) ≤ 1 from le_rfl)⟩ (by
    intro b hb
    rcases hb with hb | ⟨⟨p, u⟩, h, hp⟩
    · exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hb
    · change p = (b, 0) at hp
      subst p
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      obtain ⟨j, hij, hd⟩ := Set.mem_iUnion.mp hi
      exact hij (hinj b u (dist_le_zero.mp (by simpa only [mul_zero] using hd))))
  have hsep b u i j (hij : i ≠ j) : 3 * R b ≤ dist (P (b, u) i) (P (b, u) j) := by
    apply le_of_lt
    apply lt_of_not_ge
    intro hd
    exact hR b (R b) (by rw [abs_of_pos (hRp b)]) (Or.inr
      ⟨((b, R b), u), Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hij, hd⟩⟩, rfl⟩)
  let U : (B × ℝ) × (unitInterval × unitInterval) → Fin r → ℂ :=
    fun p ↦ P (p.1.1, p.2.1)
  let V : (B × ℝ) × (unitInterval × unitInterval) → Fin r → ℂ :=
    fun p ↦ P (p.1.1, p.2.2)
  have hU : Continuous U := P.continuous.comp (by fun_prop)
  have hV : Continuous V := P.continuous.comp (by fun_prop)
  let T : Set (B × ℝ) := {p | 1 ≤ p.2} ∪
    Prod.fst '' (⋃ j : Fin r, {p : (B × ℝ) × (unitInterval × unitInterval) |
      dist p.2.1 p.2.2 ≤ p.1.2 ∧ R p.1.1 ≤ ‖V p j - U p j‖})
  have hT : IsClosed T := by
    refine (isClosed_le continuous_const continuous_snd).union
      (isClosedMap_fst_of_compactSpace _ (isClosed_iUnion_of_finite fun j ↦ ?_))
    exact (isClosed_le (continuous_fst.comp continuous_snd |>.dist
      (continuous_snd.comp continuous_snd)) (continuous_snd.comp continuous_fst)).inter
      (isClosed_le (hRc.comp (continuous_fst.comp continuous_fst))
        ((((continuous_apply j).comp hV).sub ((continuous_apply j).comp hU)).norm))
  obtain ⟨δ, hδc, hδp, hδ⟩ := continuous_cutoff T hT ⟨(b₀, 1), Or.inl (show (1 : ℝ) ≤ 1 from le_rfl)⟩ (by
    intro b hb
    rcases hb with hb | ⟨⟨p, u, v⟩, h, hp⟩
    · exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hb
    · change p = (b, 0) at hp
      subst p
      obtain ⟨j, huv, hd⟩ := Set.mem_iUnion.mp h
      have huv' : u = v := dist_le_zero.mp huv
      subst v
      change R b ≤ ‖P (b, u) j - P (b, u) j‖ at hd
      rw [sub_self, norm_zero] at hd
      exact (not_le_of_gt (hRp b)) hd)
  refine ⟨R, δ, hRc, hδc, hRp, hδp, hsep, ?_⟩
  intro b u v huv j
  apply lt_of_not_ge
  intro hd
  exact hδ b (δ b) (by rw [abs_of_pos (hδp b)])
    (Or.inr ⟨((b, δ b), u, v), Set.mem_iUnion.mpr ⟨j, huv, hd⟩, rfl⟩)

private theorem sphere_tent_continuous {B : Type*} [TopologicalSpace B]
    (c v : B → ℂ) (R : B → ℝ) (hc : Continuous c) (hv : Continuous v)
    (hR : Continuous R) (hp : ∀ b, 0 < R b) :
    Continuous fun p : B × OnePoint ℂ ↦ OnePoint.map (b65x_tent (c p.1) (v p.1) (R p.1)) p.2 := by
  have hplane : Continuous fun p : B × ℂ ↦ b65x_tent (c p.1) (v p.1) (R p.1) p.2 := by
    unfold b65x_tent
    have hd : Continuous fun p : B × ℂ ↦ dist p.2 (c p.1) / R p.1 :=
      (continuous_snd.dist (hc.comp continuous_fst)).div (hR.comp continuous_fst)
        (fun p ↦ (hp p.1).ne')
    have hs : Continuous fun p : B × ℂ ↦ max 0 (1 - dist p.2 (c p.1) / R p.1) :=
      continuous_const.max (continuous_const.sub hd)
    exact continuous_snd.add (hs.smul (hv.comp continuous_fst))
  rw [continuous_iff_continuousAt]
  rintro ⟨b, w⟩
  induction w using OnePoint.rec with
  | coe z =>
    let em : B × ℂ → B × OnePoint ℂ := Prod.map id ((↑) : ℂ → OnePoint ℂ)
    have he : IsOpenEmbedding em := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    change ContinuousAt _ (em (b, z))
    rw [← he.continuousAt_iff]
    exact (OnePoint.continuous_coe.comp hplane).continuousAt
  | infty =>
    let ρ := ‖c b‖ + R b + 1
    have hρ : ∀ᶠ p : B × OnePoint ℂ in 𝓝 (b, OnePoint.infty),
        ‖c p.1‖ + R p.1 < ρ :=
      ((hc.norm.add hR).comp continuous_fst).continuousAt.eventually_lt
        continuousAt_const (by dsimp [ρ]; linarith)
    let W := (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 ρ)ᶜ
    have hWo : IsOpen W := OnePoint.isOpen_compl_image_coe.mpr
      ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 ρ⟩
    have hWi : OnePoint.infty ∈ W := fun ⟨z, _, hz⟩ ↦ OnePoint.coe_ne_infty z hz
    apply continuousAt_snd.congr
    filter_upwards [hρ, continuousAt_snd (hWo.mem_nhds hWi)] with p hpρ hpW
    rcases p with ⟨b', w⟩
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change (z : OnePoint ℂ) ∈ W at hpW
      change (z : OnePoint ℂ) = (b65x_tent (c b') (v b') (R b') z : OnePoint ℂ)
      rw [b65x_tent_of_le (hp b')]
      have hz : ρ < ‖z‖ := by
        apply lt_of_not_ge
        intro hz
        exact hpW ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩
      rw [dist_eq_norm]
      change ‖c b'‖ + R b' < ρ at hpρ
      linarith [norm_sub_norm_le z (c b')]

private theorem sphere_round_continuous {B : Type*} [TopologicalSpace B] {r : ℕ}
    (c v : B → Fin r → ℂ) (R : B → ℝ) (hc : Continuous c) (hv : Continuous v)
    (hR : Continuous R) (hp : ∀ b, 0 < R b) (l : List (Fin r)) :
    Continuous fun p : B × OnePoint ℂ ↦ OnePoint.map (b65x_pushList (c p.1) (v p.1) (R p.1) l) p.2 := by
  induction l with
  | nil =>
    have h (z : OnePoint ℂ) : OnePoint.map id z = z := by cases z using OnePoint.rec <;> rfl
    simpa only [b65x_pushList, h] using (continuous_snd : Continuous (Prod.snd : B × OnePoint ℂ → _))
  | cons j l ih =>
    have hcomp (b : B) (z : OnePoint ℂ) :
        OnePoint.map (b65x_pushList (c b) (v b) (R b) (j :: l)) z =
        OnePoint.map (b65x_pushList (c b) (v b) (R b) l)
          (OnePoint.map (b65x_tent (c b j) (v b j) (R b)) z) := by
      cases z using OnePoint.rec <;> rfl
    simp only [hcomp]
    exact ih.comp (continuous_fst.prodMk (sphere_tent_continuous _ _ _
      ((continuous_apply j).comp hc) ((continuous_apply j).comp hv) hR hp))

private theorem fibre_homeomorph {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (f : B → X → X)
    (hc : Continuous fun p : B × X ↦ f p.1 p.2)
    (hb : ∀ b, Function.Bijective (f b)) :
    ∃ E : (B × X) ≃ₜ (B × X), ∀ b x, E (b, x) = (b, f b x) := by
  let F : B × X → B × X := fun p ↦ (p.1, f p.1 p.2)
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨b, x⟩ ⟨b', x'⟩ h
      have h₁ : b = b' := congrArg Prod.fst h
      subst b'
      exact Prod.ext rfl ((hb b).1 (congrArg Prod.snd h))
    · rintro ⟨b, y⟩
      obtain ⟨x, hx⟩ := (hb b).2 y
      exact ⟨(b, x), Prod.ext rfl hx⟩
  have hcl : IsClosedMap F := by
    intro S hS
    let A : Set ((B × X) × X) := {p | (p.1.1, p.2) ∈ S ∧ f p.1.1 p.2 = p.1.2}
    have hA : IsClosed A := (hS.preimage
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
        (isClosed_eq (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
          (continuous_snd.comp continuous_fst))
    have himg : F '' S = Prod.fst '' A := by
      ext p
      constructor
      · rintro ⟨⟨b, x⟩, hx, rfl⟩
        exact ⟨((b, f b x), x), ⟨hx, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨b, y⟩, x⟩, ⟨hx, he⟩, rfl⟩
        exact ⟨(b, x), hx, Prod.ext rfl he⟩
    rw [himg]
    exact isClosedMap_fst_of_compactSpace _ hA
  exact ⟨(Equiv.ofBijective F hF).toHomeomorphOfContinuousClosed
    (continuous_fst.prodMk hc) hcl, fun _ _ ↦ rfl⟩

set_option maxHeartbeats 400000 in
private theorem parameter_uniform_displacement {B : Type*} [MetricSpace B] {r : ℕ}
    (b₀ : B) (P : C(B × unitInterval, Fin r → ℂ))
    (hstart : ∀ b j, P (b, 0) j = P (b₀, 0) j)
    (hfixed : ∀ u j, P (b₀, u) j = P (b₀, 0) j)
    (hinj : ∀ b u, Function.Injective (P (b, u))) :
    ∃ f : B → OnePoint ℂ → OnePoint ℂ,
      (Continuous fun p : B × OnePoint ℂ ↦ f p.1 p.2) ∧
      (∀ b, Function.Bijective (f b)) ∧ (∀ z, f b₀ z = z) ∧
      (∀ b, f b OnePoint.infty = OnePoint.infty) ∧
      ∀ b j, f b (P (b₀, 0) j : OnePoint ℂ) = (P (b, 1) j : OnePoint ℂ) := by
  obtain ⟨R, δ, hR, hδ, hRp, hδp, hsep, hsmall⟩ := displacement_scales b₀ P hinj
  let t (k : ℕ) (b : B) : unitInterval :=
    ⟨min ((k : ℝ) * δ b) 1, ⟨le_min (mul_nonneg (Nat.cast_nonneg _) (hδp b).le) zero_le_one,
      min_le_right _ _⟩⟩
  have htc (k : ℕ) : Continuous (t k) :=
    ((continuous_const.mul hδ).min continuous_const).subtype_mk _
  have ht₀ (b : B) : t 0 b = 0 := by
    apply Subtype.ext
    change min (((0 : ℕ) : ℝ) * δ b) 1 = ((0 : unitInterval) : ℝ)
    rw [Nat.cast_zero, zero_mul, min_eq_left zero_le_one]
    rfl
  have ht₁ (k : ℕ) (b : B) (hk : 1 ≤ (k : ℝ) * δ b) : t k b = 1 :=
    Subtype.ext (min_eq_right hk)
  have htime (k : ℕ) (b : B) : dist (t k b) (t (k + 1) b) ≤ δ b := by
    have hm : (k : ℝ) * δ b ≤ ((k + 1 : ℕ) : ℝ) * δ b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (hδp b).le
    change dist (min ((k : ℝ) * δ b) 1) (min (((k + 1 : ℕ) : ℝ) * δ b) 1) ≤ δ b
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (min_le_min hm le_rfl))]
    rcases le_total ((k : ℝ) * δ b) 1 with h | h
    · rw [min_eq_left h]
      have hle := min_le_left (((k + 1 : ℕ) : ℝ) * δ b) (1 : ℝ)
      push_cast at hle ⊢
      linarith
    · rw [min_eq_right h, min_eq_right (h.trans hm), sub_self]
      exact (hδp b).le
  let c (k : ℕ) (b : B) := P (b, t k b)
  let v (k : ℕ) (b : B) := c (k + 1) b - c k b
  have chc k : Continuous (c k) := P.continuous.comp (continuous_id.prodMk (htc k))
  have hv k b j : ‖v k b j‖ < R b := hsmall b _ _ (htime k b) j
  let step (k : ℕ) (b : B) : OnePoint ℂ → OnePoint ℂ :=
    OnePoint.map (b65x_round (c k b) (v k b) (R b))
  have hstep k : Continuous fun p : B × OnePoint ℂ ↦ step k p.1 p.2 :=
    sphere_round_continuous (c k) (v k) R (chc k) ((chc (k + 1)).sub (chc k))
      hR hRp (List.finRange r)
  have hidentity k b (hz : v k b = 0) (z : OnePoint ℂ) : step k b z = z := by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change ((b65x_round (c k b) (v k b) (R b) z : ℂ) : OnePoint ℂ) = _
      rw [hz, b65x_round, b65x_pushList_zero]
  let flow : ℕ → B → OnePoint ℂ → OnePoint ℂ :=
    Nat.rec (fun _ ↦ id) (fun k F b z ↦ step k b (F b z))
  have hinfty (k : ℕ) (b : B) : flow k b OnePoint.infty = OnePoint.infty := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change step k b (flow k b OnePoint.infty) = OnePoint.infty
      rw [ih] <;> rfl
  have hflow (k : ℕ) : Continuous fun p : B × OnePoint ℂ ↦ flow k p.1 p.2 := by
    induction k with
    | zero => exact continuous_snd
    | succ k ih => exact (hstep k).comp (continuous_fst.prodMk ih)
  have hbij (k : ℕ) (b : B) : Function.Bijective (flow k b) := by
    induction k with
    | zero => exact Function.bijective_id
    | succ k ih =>
      exact (b65x_map_bijective (b65x_pushList_bijective (c k b) (v k b) (hRp b)
        (hv k b) (List.finRange r))).comp ih
  have htrack (k : ℕ) (b : B) (j : Fin r) :
      flow k b (P (b₀, 0) j : OnePoint ℂ) = (c k b j : OnePoint ℂ) := by
    induction k with
    | zero =>
      change (P (b₀, 0) j : OnePoint ℂ) = (P (b, t 0 b) j : OnePoint ℂ)
      rw [ht₀, hstart b j]
    | succ k ih =>
      change step k b (flow k b (P (b₀, 0) j : OnePoint ℂ)) = _
      rw [ih]
      change ((b65x_round (c k b) (v k b) (R b) (c k b j) : ℂ) : OnePoint ℂ) = _
      rw [b65x_round_centre _ _ (hRp b) (hv k b) (hsep b (t k b))]
      congr 1
      change c k b j + (c (k + 1) b j - c k b j) = c (k + 1) b j
      abel
  have href (k : ℕ) (z : OnePoint ℂ) : flow k b₀ z = z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change step k b₀ (flow k b₀ z) = z
      rw [ih]
      apply hidentity
      funext j
      simp only [v, c, Pi.sub_apply, Pi.zero_apply, hfixed, sub_self]
  have hstab (b : B) (z : OnePoint ℂ) (k l : ℕ) (hk : 1 ≤ (k : ℝ) * δ b) (hkl : k ≤ l) :
      flow l b z = flow k b z := by
    induction l with
    | zero => rw [Nat.eq_zero_of_le_zero hkl]
    | succ l ih =>
      rcases eq_or_lt_of_le hkl with h | h
      · rw [h]
      · have hl : k ≤ l := Nat.le_of_lt_succ h
        have htime₁ (n : ℕ) (hn : k ≤ n) : t n b = 1 :=
          ht₁ n b (hk.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (hδp b).le))
        change step l b (flow l b z) = _
        rw [hidentity l b, ih hl]
        change P (b, t (l + 1) b) - P (b, t l b) = 0
        rw [htime₁ _ (Nat.le_succ_of_le hl), htime₁ _ hl, sub_self]
  have hex (b : B) : ∃ k : ℕ, 1 < (k : ℝ) * δ b := by
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ b)
    exact ⟨k, (div_lt_iff₀ (hδp b)).mp hk⟩
  choose N hN using hex
  let f (b : B) := flow (N b) b
  have hcut (b : B) (z : OnePoint ℂ) (k : ℕ) (hk : 1 ≤ (k : ℝ) * δ b) :
      f b z = flow k b z := by
    rcases le_total k (N b) with h | h
    · exact hstab b z k (N b) hk h
    · exact (hstab b z (N b) k (hN b).le h).symm
  refine ⟨f, ?_, fun b ↦ hbij (N b) b, fun z ↦ href (N b₀) z,
    fun b ↦ hinfty (N b) b, fun b j ↦ ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨b, z⟩
    apply (hflow (N b)).continuousAt.congr
    have hc : Continuous fun p : B × OnePoint ℂ ↦ (N b : ℝ) * δ p.1 :=
      continuous_const.mul (hδ.comp continuous_fst)
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt (hN b)] with p hp
    exact (hcut p.1 p.2 (N b) hp.le).symm
  · change flow (N b) b _ = _
    rw [htrack]
    change (P (b, t (N b) b) j : OnePoint ℂ) = _
    rw [ht₁ _ _ (hN b).le]

set_option maxHeartbeats 400000 in
/-- The finite affine displacement fixes the point at infinity in each fibre.
Source: `parameter_uniform_displacement` and `OnePoint.map`. -/
theorem finite_configuration_ambient_of_homotopy_fixing_infty
    {B : Type*} [MetricSpace B] {r : ℕ} (b₀ : B)
    (P : C(B × unitInterval, Fin r → ℂ))
    (hstart : ∀ b j, P (b, 0) j = P (b₀, 0) j)
    (hfixed : ∀ u j, P (b₀, u) j = P (b₀, 0) j)
    (hinj : ∀ b u, Function.Injective (P (b, u))) :
    ∃ (E : (B × OnePoint ℂ) ≃ₜ (B × OnePoint ℂ)),
      (∀ b z, (E (b, z)).1 = b) ∧
      (∀ z, E (b₀, z) = (b₀, z)) ∧
      (∀ b, E (b, OnePoint.infty) = (b, OnePoint.infty)) ∧
      ∀ b j, E (b, (P (b₀, 0) j : OnePoint ℂ)) =
        (b, (P (b, 1) j : OnePoint ℂ)) := by
  obtain ⟨f, hc, hb, hr, hi, ht⟩ := parameter_uniform_displacement b₀ P hstart hfixed hinj
  obtain ⟨E, hE⟩ := fibre_homeomorph f hc hb
  exact ⟨E, fun b z ↦ congrArg Prod.fst (hE b z),
    fun z ↦ (hE b₀ z).trans (Prod.ext rfl (hr z)),
    fun b ↦ (hE b _).trans (Prod.ext rfl (hi b)),
    fun b j ↦ (hE b _).trans (Prod.ext rfl (ht b j))⟩

set_option maxHeartbeats 400000 in
theorem finite_configuration_ambient_of_homotopy_aux
    {B : Type*} [MetricSpace B] {r : ℕ} (b₀ : B)
    (P : C(B × unitInterval, Fin r → ℂ))
    (hstart : ∀ b j, P (b, 0) j = P (b₀, 0) j)
    (hfixed : ∀ u j, P (b₀, u) j = P (b₀, 0) j)
    (hinj : ∀ b u, Function.Injective (P (b, u))) :
    ∃ (E : (B × OnePoint ℂ) ≃ₜ (B × OnePoint ℂ)),
      (∀ b z, (E (b, z)).1 = b) ∧
      (∀ z, E (b₀, z) = (b₀, z)) ∧
      ∀ b j, E (b, (P (b₀, 0) j : OnePoint ℂ)) =
        (b, (P (b, 1) j : OnePoint ℂ)) := by
  obtain ⟨E, hf, hr, _, ht⟩ :=
    finite_configuration_ambient_of_homotopy_fixing_infty b₀ P hstart hfixed hinj
  exact ⟨E, hf, hr, ht⟩

end HodgeLean.Foundations.Program.G34Native
