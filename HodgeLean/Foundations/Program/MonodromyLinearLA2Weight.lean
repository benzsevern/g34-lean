module

public import HodgeLean.Foundations.Program.MonodromyLinearLA2Lattice

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem e1_la2_weight_mono (N : Module.End K V) (w : ℤ) :
    Monotone (e1_weightFiltration N w) := by
  intro a b hab
  rw [e1_weightFiltration, e1_weightFiltration]
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  refine le_iSup₂_of_le j (by omega) ?_
  apply inf_le_inf_right
  intro x hx
  let p := (a - w + (j : ℤ) + 1).toNat
  let q := (b - w + (j : ℤ) + 1).toNat
  have hpq : p ≤ q := Int.toNat_le_toNat (by omega)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hpq
  change (N ^ q) x = 0
  rw [show q = r + p by omega, pow_add, Module.End.mul_apply, hx, map_zero]

theorem e1_la2_weight_bot {N : Module.End K V} (hN : IsNilpotent N) (w : ℤ) :
    ∃ a, e1_weightFiltration N w a = ⊥ := by
  obtain ⟨d, hd⟩ := hN
  refine ⟨w - d - 1, ?_⟩
  rw [e1_weightFiltration]
  apply iSup_eq_bot.mpr
  intro j
  apply iSup_eq_bot.mpr
  intro hj
  have hdj : d ≤ j := by omega
  rw [show N ^ j = 0 from pow_eq_zero_of_le hdj hd]
  simp

theorem e1_la2_weight_top {N : Module.End K V} (hN : IsNilpotent N) (w : ℤ) :
    ∃ c, e1_weightFiltration N w c = ⊤ := by
  obtain ⟨d, hd⟩ := hN
  refine ⟨w + d, ?_⟩
  apply top_unique
  refine le_iSup₂_of_le 0 (by omega) ?_
  have hidx : (w + d - w + (0 : ℤ) + 1).toNat = d + 1 := by omega
  change ⊤ ≤ LinearMap.ker (N ^ (w + (d : ℤ) - w + (0 : ℤ) + 1).toNat) ⊓ _
  rw [hidx, show N ^ (d + 1) = 0 from pow_eq_zero_of_le (by omega) hd]
  simp [Module.End.one_eq_id]

theorem e1_la2_weight_map (N : Module.End K V) (w k : ℤ) :
    (e1_weightFiltration N w k).map N ≤ e1_weightFiltration N w (k - 2) := by
  rw [e1_weightFiltration, Submodule.map_iSup]
  apply iSup_le
  intro j
  rw [Submodule.map_iSup]
  apply iSup_le
  intro hj
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ⟨hxker, y, rfl⟩
  by_cases ht : w - (k - 2) ≤ ((j + 1 : ℕ) : ℤ)
  · rw [e1_weightFiltration]
    apply Submodule.mem_iSup_of_mem (j + 1)
    apply Submodule.mem_iSup_of_mem ht
    constructor
    · have hidx : (k - 2 - w + ((j + 1 : ℕ) : ℤ) + 1).toNat + 1 + j =
          (k - w + (j : ℤ) + 1).toNat + j := by omega
      change (N ^ _ * N * N ^ j) y = 0
      rw [← pow_succ, ← pow_add, hidx, pow_add, Module.End.mul_apply, hxker]
    · refine ⟨y, ?_⟩
      rw [pow_succ']
      rfl
  · have hidx : (k - w + (j : ℤ) + 1).toNat = 1 := by omega
    rw [hidx] at hxker
    change N ((N ^ j) y) ∈ e1_weightFiltration N w (k - 2)
    rw [show N ((N ^ j) y) = 0 by simpa using hxker]
    exact Submodule.zero_mem _

theorem e1_la2_weight_surj (N : Module.End K V) (w : ℤ) (k : ℕ) :
    ((e1_weightFiltration N w (w + k)).map (N ^ k)) ⊔
      e1_weightFiltration N w (w - k - 1) = e1_weightFiltration N w (w - k) := by
  apply le_antisymm
  · apply sup_le
    · rw [e1_weightFiltration, Submodule.map_iSup]
      apply iSup_le
      intro j
      rw [Submodule.map_iSup]
      apply iSup_le
      intro hj
      refine le_iSup₂_of_le (j + k) (by omega) ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with ⟨hxker, y, rfl⟩
      constructor
      · have hs : (w + (k : ℤ) - w + (j : ℤ) + 1).toNat = k + j + 1 := by omega
        have ht : (w - (k : ℤ) - w + ((j + k : ℕ) : ℤ) + 1).toNat = j + 1 := by omega
        change (N ^ (w - (k : ℤ) - w + ((j + k : ℕ) : ℤ) + 1).toNat * N ^ k)
          ((N ^ j) y) = 0
        rw [ht, ← pow_add]
        change (N ^ (j + 1 + k)) ((N ^ j) y) = 0
        rw [show j + 1 + k = k + j + 1 by omega, ← hs]
        exact hxker
      · refine ⟨y, ?_⟩
        simpa [pow_add, Module.End.mul_apply, add_comm]
    · exact e1_la2_weight_mono N w (by omega)
  · rw [e1_weightFiltration]
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    have hkj : k ≤ j := by omega
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hkj
    rintro x hx
    rcases hx.2 with ⟨y, rfl⟩
    apply (le_sup_left : (e1_weightFiltration N w (w + k)).map (N ^ k) ≤ _)
    refine ⟨(N ^ q) y, ?_, ?_⟩
    · rw [e1_weightFiltration]
      apply Submodule.mem_iSup_of_mem q
      apply Submodule.mem_iSup_of_mem (show w - (w + (k : ℤ)) ≤ (q : ℤ) by omega)
      constructor
      · have ht : (w + (k : ℤ) - w + (q : ℤ) + 1).toNat = k + q + 1 := by omega
        have hs : (w - (k : ℤ) - w + ((q + k : ℕ) : ℤ) + 1).toNat = q + 1 := by omega
        change (N ^ (w + (k : ℤ) - w + (q : ℤ) + 1).toNat * N ^ q) y = 0
        rw [← pow_add, ht]
        change (N ^ (k + q + 1 + q)) y = 0
        rw [show k + q + 1 + q = q + 1 + (q + k) by omega, pow_add,
          Module.End.mul_apply, ← hs]
        simpa [add_comm] using hx.1
      · exact ⟨y, rfl⟩
    · simpa [pow_add, Module.End.mul_apply, add_comm]

theorem e1_la2_weight_explicit_pow_mem {N : Module.End K V} {w k : ℤ} {x : V} (n : ℕ)
    (hx : x ∈ e1_weightFiltration N w k) :
    (N ^ n) x ∈ e1_weightFiltration N w (k - 2 * n) := by
  induction n generalizing k x with
  | zero => simpa
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      have hNx : N x ∈ e1_weightFiltration N w (k - 2) :=
        e1_la2_weight_map N w k ⟨x, hx, rfl⟩
      convert ih hNx using 1
      · apply congrArg (e1_weightFiltration N w)
        push_cast
        ring
      · exact LinearMap.congr_fun ((Commute.refl N).pow_right n).eq x

theorem e1_la2_weight_ker_le (N : Module.End K V) (w : ℤ) (k : ℕ) (hk : 0 < k) :
    LinearMap.ker (N ^ k) ≤ e1_weightFiltration N w (w + k - 1) := by
  rw [e1_weightFiltration]
  refine le_iSup₂_of_le 0 (by push_cast; omega) ?_
  have hi : (w + (k : ℤ) - 1 - w + ((0 : ℕ) : ℤ) + 1).toNat = k := by omega
  rw [hi]
  simpa [Module.End.one_eq_id]

theorem e1_la2_weight_inj {N : Module.End K V} (hN : IsNilpotent N) (w : ℤ) (k : ℕ)
    (x : V) (hx : x ∈ e1_weightFiltration N w (w + k))
    (hNx : (N ^ k) x ∈ e1_weightFiltration N w (w - k - 1)) :
    x ∈ e1_weightFiltration N w (w + k - 1) := by
  rcases k with _ | k
  · simpa using hNx
  let k' := k + 1
  change x ∈ e1_weightFiltration N w (w + k' - 1)
  change x ∈ e1_weightFiltration N w (w + k') at hx
  change (N ^ k') x ∈ e1_weightFiltration N w (w - k' - 1) at hNx
  obtain ⟨a, ha⟩ := e1_la2_weight_bot hN w
  let M : ℕ := (w - (k' : ℤ) - 1 - a).natAbs + 1
  have hdeep : e1_weightFiltration N w (w - (k' : ℤ) - 1 - M) = ⊥ := by
    apply bot_unique
    rw [← ha]
    apply e1_la2_weight_mono N w
    dsimp [M]
    have := @Int.le_natAbs (w - (k' : ℤ) - 1 - a)
    omega
  have inward : ∀ t : ℕ, t ≤ M → ∀ y : V,
      y ∈ e1_weightFiltration N w (w + k') →
      (N ^ k') y ∈ e1_weightFiltration N w (w - k' - 1 - (M - t : ℕ)) →
      y ∈ e1_weightFiltration N w (w + k' - 1) := by
    intro t ht
    induction t with
    | zero =>
        intro y hy hNy
        have hz : (N ^ k') y = 0 := by
          rw [show (M - 0 : ℕ) = M by omega, hdeep] at hNy
          exact hNy
        exact e1_la2_weight_ker_le N w k' (by dsimp [k']; omega) hz
    | succ t ih =>
        intro y hy hNy
        let n := M - t
        have hn : 0 < n := by dsimp [n]; omega
        have hidx : w - (k' : ℤ) - 1 - ((M - (t + 1) : ℕ) : ℤ) =
            w - ((k' + n : ℕ) : ℤ) := by
          dsimp [n]
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          omega
        have hmem : (N ^ k') y ∈ e1_weightFiltration N w (w - (k' + n : ℕ)) := by
          rw [← hidx]
          exact hNy
        have hsurj := e1_la2_weight_surj N w (k' + n)
        rw [← hsurj, Submodule.mem_sup] at hmem
        obtain ⟨u, hu, z, hz, huz⟩ := hmem
        rcases hu with ⟨v, hv, rfl⟩
        let q := n
        let y' := y - (N ^ q) v
        have hvmap : (N ^ q) v ∈ e1_weightFiltration N w (w + k' - 1) := by
          apply e1_la2_weight_mono N w (b := w + k' - 1) (by
            change (w + ((k' + n : ℕ) : ℤ) - 2 * (n : ℕ)) ≤ w + k' - 1
            omega)
          exact e1_la2_weight_explicit_pow_mem q hv
        have hy' : y' ∈ e1_weightFiltration N w (w + k') := by
          apply Submodule.sub_mem _ hy
          exact e1_la2_weight_mono N w (by omega) hvmap
        have hNy' : (N ^ k') y' ∈
            e1_weightFiltration N w (w - k' - 1 - (M - t : ℕ)) := by
          have heval : (N ^ k') ((N ^ q) v) = (N ^ (k' + n)) v := by
            rw [← Module.End.mul_apply, ← pow_add]
          change (N ^ k') (y - (N ^ q) v) ∈ _
          rw [map_sub, heval]
          have heq : z = (N ^ k') y - (N ^ (k' + n)) v := by
            rw [← huz]
            abel
          rw [← heq]
          convert hz using 1
          apply congrArg (e1_weightFiltration N w)
          dsimp [n]
          rw [Nat.cast_sub (by omega)]
          push_cast
          omega
        have hy'target := ih (by omega) y' hy' hNy'
        convert Submodule.add_mem _ hy'target hvmap using 1 <;> simp [y']
  exact inward M (le_refl M) x hx (by simpa using hNx)

theorem e1_la2_weight_pow_mem {N : Module.End K V} {w : ℤ} {W : ℤ → Submodule K V}
    (h : e1_IsWeightFiltrationOf N w W) (n : ℕ) {k : ℤ} {x : V} (hx : x ∈ W k) :
    (N ^ n) x ∈ W (k - 2 * n) := by
  induction n generalizing k x with
  | zero => simpa
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      have hNx : N x ∈ W (k - 2) := by
        exact h.map_le k ⟨x, hx, rfl⟩
      convert ih hNx using 1
      · apply congrArg W
        push_cast
        ring
      · exact LinearMap.congr_fun ((Commute.refl N).pow_right n).eq x

theorem e1_la2_weight_upper_eq {N : Module.End K V} {w : ℤ} {W : ℤ → Submodule K V}
    (h : e1_IsWeightFiltrationOf N w W) (n : ℕ) :
    W (w + n - 1) = W (w + n) ⊓ (W (w - n - 1)).comap (N ^ n) := by
  apply le_antisymm
  · apply le_inf
    · exact h.mono (by omega)
    · intro x hx
      change (N ^ n) x ∈ W (w - n - 1)
      convert e1_la2_weight_pow_mem h n hx using 1 <;> ring
  · intro x hx
    exact h.inj n x hx.1 hx.2

theorem e1_la2_weight_unique {N : Module.End K V} {w : ℤ} {W W' : ℤ → Submodule K V}
    (h : e1_IsWeightFiltrationOf N w W) (h' : e1_IsWeightFiltrationOf N w W') : W = W' := by
  obtain ⟨a, ha⟩ := h.bot
  obtain ⟨a', ha'⟩ := h'.bot
  obtain ⟨c, hc⟩ := h.top
  obtain ⟨c', hc'⟩ := h'.top
  let M : ℕ := (w - a).natAbs + (w - a').natAbs + (c - w).natAbs + (c' - w).natAbs + 2
  have hwa : w - a ≤ ((w - a).natAbs : ℤ) := Int.le_natAbs
  have hwa' : w - a' ≤ ((w - a').natAbs : ℤ) := Int.le_natAbs
  have hcw : c - w ≤ ((c - w).natAbs : ℤ) := Int.le_natAbs
  have hcw' : c' - w ≤ ((c' - w).natAbs : ℤ) := Int.le_natAbs
  have hMa : w - (M : ℤ) - 1 ≤ a := by dsimp [M]; omega
  have hMa' : w - (M : ℤ) - 1 ≤ a' := by dsimp [M]; omega
  have hMc : c ≤ w + (M : ℤ) := by dsimp [M]; omega
  have hMc' : c' ≤ w + (M : ℤ) := by dsimp [M]; omega
  have hbot (k : ℤ) (hk : k ≤ a) : W k = ⊥ := by
    apply bot_unique
    rw [← ha]
    exact h.mono hk
  have hbot' (k : ℤ) (hk : k ≤ a') : W' k = ⊥ := by
    apply bot_unique
    rw [← ha']
    exact h'.mono hk
  have htop (k : ℤ) (hk : c ≤ k) : W k = ⊤ := by
    apply top_unique
    rw [← hc]
    exact h.mono hk
  have htop' (k : ℤ) (hk : c' ≤ k) : W' k = ⊤ := by
    apply top_unique
    rw [← hc']
    exact h'.mono hk
  have hMlow : W (w - M - 1) = W' (w - M - 1) := by
    rw [hbot _ (by dsimp [M]; omega), hbot' _ (by dsimp [M]; omega)]
  have hMhigh : W (w + M) = W' (w + M) := by
    rw [htop _ (by dsimp [M]; omega), htop' _ (by dsimp [M]; omega)]
  have inwardT : ∀ t : ℕ, t ≤ M →
      W (w - ((M : ℤ) - t) - 1) = W' (w - ((M : ℤ) - t) - 1) ∧
        W (w + ((M : ℤ) - t)) = W' (w + ((M : ℤ) - t)) := by
    intro t ht
    induction t with
    | zero => simpa using And.intro hMlow hMhigh
    | succ t ih =>
        have iht := ih (by omega)
        let n := M - t
        have hn : 0 < n := by dsimp [n]; omega
        have hilow : W (w - n - 1) = W' (w - n - 1) := by
          have hcast : (n : ℤ) = (M : ℤ) - t := by
            dsimp [n]
            rw [Nat.cast_sub (by omega)]
          simpa [hcast] using iht.1
        have hihigh : W (w + n) = W' (w + n) := by
          have hcast : (n : ℤ) = (M : ℤ) - t := by
            dsimp [n]
            rw [Nat.cast_sub (by omega)]
          simpa [hcast] using iht.2
        have hlo : W (w - n) = W' (w - n) := by
          rw [← h.surj n, ← h'.surj n, hilow, hihigh]
        have hhi : W (w + n - 1) = W' (w + n - 1) := by
          rw [e1_la2_weight_upper_eq h n, e1_la2_weight_upper_eq h' n, hilow, hihigh]
        constructor
        · have hcast : (n : ℤ) = (M : ℤ) - t := by
            dsimp [n]
            rw [Nat.cast_sub (by omega)]
          have hidx : w - ((M : ℤ) - (t + 1 : ℕ)) - 1 = w - n := by
            rw [hcast]
            push_cast
            ring
          rw [hidx]
          exact hlo
        · have hcast : (n : ℤ) = (M : ℤ) - t := by
            dsimp [n]
            rw [Nat.cast_sub (by omega)]
          have hidx : w + ((M : ℤ) - (t + 1 : ℕ)) = w + n - 1 := by
            rw [hcast]
            push_cast
            ring
          rw [hidx]
          exact hhi
  have inward : ∀ n : ℕ, n ≤ M →
      W (w - n - 1) = W' (w - n - 1) ∧ W (w + n) = W' (w + n) := by
    intro n hn
    have hi := inwardT (M - n) (by omega)
    have hcast : ((M - n : ℕ) : ℤ) = (M : ℤ) - n := by
      rw [Nat.cast_sub hn]
    have hremain : (M : ℤ) - ((M - n : ℕ) : ℤ) = n := by rw [hcast]; omega
    simpa [hremain] using hi
  apply funext
  intro k
  by_cases hk : k < w
  · by_cases hfar : k ≤ w - M - 1
    · rw [hbot _ (by omega), hbot' _ (by omega)]
    · let n := (w - k - 1).toNat
      have hnval : (n : ℤ) = w - k - 1 := by
        dsimp [n]
        rw [Int.toNat_of_nonneg (by omega)]
      have hn : n ≤ M := by omega
      have heq := (inward n hn).1
      have hidx : w - (n : ℤ) - 1 = k := by rw [hnval]; ring
      rw [← hidx]
      exact heq
  · by_cases hfar : w + M ≤ k
    · rw [htop _ (by omega), htop' _ (by omega)]
    · let n := (k - w).toNat
      have hnval : (n : ℤ) = k - w := by
        dsimp [n]
        rw [Int.toNat_of_nonneg (by omega)]
      have hn : n ≤ M := by omega
      have heq := (inward n hn).2
      have hidx : w + (n : ℤ) = k := by rw [hnval]; ring
      rw [← hidx]
      exact heq

end HodgeLean.Foundations.Program
