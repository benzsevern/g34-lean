module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

/-! # Minimal conjugators for the Artin reduction -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Peripheral conjugators can be chosen with minimum natural size separately
at every retained index. -/
theorem peripheral_minimal_conjugators {A : Type} [Group A] {n : ℕ}
    (δ ε : Fin n → A) (h : ∀ j, IsConj (δ j) (ε j)) (size : A → ℕ) :
    ∃ c : Fin n → A,
      (∀ j, c j * δ j * (c j)⁻¹ = ε j) ∧
      (∀ j d, d * δ j * d⁻¹ = ε j → size (c j) ≤ size d) := by
  classical
  have hm : ∀ j, ∃ c : A, c * δ j * c⁻¹ = ε j ∧
      ∀ d, d * δ j * d⁻¹ = ε j → size c ≤ size d := by
    intro j
    have hex : ∃ m : ℕ, ∃ c : A, c * δ j * c⁻¹ = ε j ∧ size c = m := by
      obtain ⟨c, hc⟩ := isConj_iff.mp (h j)
      exact ⟨size c, c, hc, rfl⟩
    obtain ⟨c, hc, hs⟩ := Nat.find_spec hex
    refine ⟨c, hc, ?_⟩
    intro d hd
    rw [hs]
    exact Nat.find_min' hex ⟨d, hd, rfl⟩
  let c : Fin n → A := fun j => Classical.choose (hm j)
  exact ⟨c, fun j => (Classical.choose_spec (hm j)).1,
    fun j => (Classical.choose_spec (hm j)).2⟩

/-- A shortest conjugator cannot end in either sign of the generator it conjugates. -/
theorem peripheral_minimal_conjugator_last {α : Type*} [DecidableEq α]
    (a : α) (c : FreeGroup α)
    (hmin : ∀ d : FreeGroup α,
      d * FreeGroup.of a * d⁻¹ = c * FreeGroup.of a * c⁻¹ →
      FreeGroup.norm c ≤ FreeGroup.norm d) (b : Bool) :
    c.toWord.getLast? ≠ some (a, b) := by
  intro hlast
  have hne : c.toWord ≠ [] := by
    intro he
    simpa only [he, List.getLast?_nil, reduceCtorEq] using hlast
  have hget : c.toWord.getLast hne = (a, b) :=
    (List.getLast_eq_iff_getLast?_eq_some hne).mpr hlast
  have hsplit : c.toWord.dropLast ++ [(a, b)] = c.toWord := by
    rw [← hget]
    exact List.dropLast_concat_getLast hne
  let d : FreeGroup α := FreeGroup.mk c.toWord.dropLast
  have hc : c = d * FreeGroup.mk [(a, b)] := by
    dsimp only [d]
    rw [FreeGroup.mul_mk, hsplit, FreeGroup.mk_toWord]
  have hletter : FreeGroup.mk [(a, b)] =
      if b then FreeGroup.of a else (FreeGroup.of a)⁻¹ := by
    cases b <;> rfl
  have hd : d * FreeGroup.of a * d⁻¹ = c * FreeGroup.of a * c⁻¹ := by
    rw [hc, hletter]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> group
  have hsmall := FreeGroup.norm_mk_le (L₁ := c.toWord.dropLast)
  have hlarge := hmin d hd
  change c.toWord.length ≤ FreeGroup.norm (FreeGroup.mk c.toWord.dropLast) at hlarge
  have hpos : 0 < c.toWord.length := List.length_pos_iff.mpr hne
  rw [List.length_dropLast] at hsmall
  omega

/-- Excluding the generator at the conjugator endpoint prevents all cancellation
in its conjugate of that generator. -/
theorem peripheral_conjugate_reduced_word {α : Type*} [DecidableEq α]
    (a : α) (c : FreeGroup α)
    (hlast : ∀ b : Bool, c.toWord.getLast? ≠ some (a, b)) :
    (c * FreeGroup.of a * c⁻¹).toWord =
      c.toWord ++ [(a, true)] ++ FreeGroup.invRev c.toWord := by
  have hlabel (z : α × Bool) (hz : z ∈ c.toWord.getLast?) : z.1 ≠ a := by
    intro he
    have hz' : c.toWord.getLast? = some z := hz
    have he' : z = (a, z.2) := Prod.ext he rfl
    rw [he'] at hz'
    exact hlast z.2 hz'
  have hleft : FreeGroup.IsReduced (c.toWord ++ [(a, true)]) := by
    apply List.IsChain.append FreeGroup.isReduced_toWord FreeGroup.IsReduced.singleton
    intro z hz y hy he
    have hy' : y = (a, true) := by simpa using hy.symm
    subst y
    exact (hlabel z hz he).elim
  have hright : FreeGroup.IsReduced ([(a, true)] ++ FreeGroup.invRev c.toWord) := by
    have hinv : FreeGroup.IsReduced (FreeGroup.invRev c.toWord) := by
      simpa only [FreeGroup.toWord_inv] using (FreeGroup.isReduced_toWord (x := c⁻¹))
    apply List.IsChain.append FreeGroup.IsReduced.singleton hinv
    intro z hz y hy he
    have hz' : z = (a, true) := by simpa using hz.symm
    subst z
    have hy' : c.toWord.getLast?.map (fun p : α × Bool => (p.1, !p.2)) = some y := by
      simpa only [FreeGroup.invRev, List.head?_reverse, List.getLast?_map, Option.mem_def] using hy
    obtain ⟨w, hw, hwy⟩ := Option.map_eq_some_iff.mp hy'
    have hylabel : y.1 ≠ a := by
      rw [← hwy]
      exact hlabel w hw
    exact (hylabel he.symm).elim
  have hred := FreeGroup.IsReduced.append_overlap hleft hright (by simp)
  have hmk : FreeGroup.mk (c.toWord ++ [(a, true)] ++ FreeGroup.invRev c.toWord) =
      c * FreeGroup.of a * c⁻¹ := by
    calc
      _ = FreeGroup.mk c.toWord * FreeGroup.mk [(a, true)] *
          FreeGroup.mk (FreeGroup.invRev c.toWord) := by rw [FreeGroup.mul_mk, FreeGroup.mul_mk]
      _ = _ := by rw [← FreeGroup.inv_mk, FreeGroup.mk_toWord]; rfl
  rw [← hmk, FreeGroup.toWord_mk, hred.reduce_eq]

/-- The reduced conjugate length is twice the shortest conjugator length plus one. -/
theorem peripheral_minimal_conjugate_norm {α : Type*} [DecidableEq α]
    (a : α) (c : FreeGroup α)
    (hmin : ∀ d : FreeGroup α,
      d * FreeGroup.of a * d⁻¹ = c * FreeGroup.of a * c⁻¹ →
      FreeGroup.norm c ≤ FreeGroup.norm d) :
    FreeGroup.norm (c * FreeGroup.of a * c⁻¹) = 2 * FreeGroup.norm c + 1 := by
  unfold FreeGroup.norm
  rw [peripheral_conjugate_reduced_word a c (peripheral_minimal_conjugator_last a c hmin)]
  simp only [List.length_append, List.length_singleton, FreeGroup.invRev_length]
  omega

/-- A peripheral factorization has shortest conjugators with reduced middle letters
and an exact length formula at every index.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), pp. 114–115,
proof of Theorem 16. -/
theorem peripheral_free_conjugator_normal_form {n : ℕ}
    (v : Fin n → FreeGroup (Fin n)) (σ : Equiv.Perm (Fin n))
    (h : ∀ j, IsConj (FreeGroup.of (σ j)) (v j)) :
    ∃ c : Fin n → FreeGroup (Fin n),
      (∀ j, c j * FreeGroup.of (σ j) * (c j)⁻¹ = v j) ∧
      (∀ j b, (c j).toWord.getLast? ≠ some (σ j, b)) ∧
      (∀ j, FreeGroup.norm (v j) = 2 * FreeGroup.norm (c j) + 1) := by
  obtain ⟨c, hc, hmin⟩ := peripheral_minimal_conjugators
    (fun j => FreeGroup.of (σ j)) v h FreeGroup.norm
  have hm (j) (d) (hd : d * FreeGroup.of (σ j) * d⁻¹ =
      c j * FreeGroup.of (σ j) * (c j)⁻¹) : FreeGroup.norm (c j) ≤ FreeGroup.norm d := by
    apply hmin j d
    exact hd.trans (hc j)
  refine ⟨c, hc, ?_, ?_⟩
  · intro j b
    exact peripheral_minimal_conjugator_last (σ j) (c j) (hm j) b
  · intro j
    rw [← hc j]
    exact peripheral_minimal_conjugate_norm (σ j) (c j) (hm j)

end HodgeLean.Foundations.Program.G34Native
