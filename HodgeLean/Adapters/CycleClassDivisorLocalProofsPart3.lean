module

public import HodgeLean.Adapters.CycleClassDivisorLocalDefs
public import HodgeLean.Adapters.CycleClassDivisorLocalProofsPart2

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace AlgebraicTopology.Singular HodgeLean.RealDefs
namespace HodgeLean.Adapters

open CategoryTheory.Limits AlgebraicTopology.Simplicial HodgeLean.Foundations.Singular

attribute [local implicit_reducible] ShortComplex.moduleCatMk

open Convexity in
/-- A boundary point of the standard triangle, translated by at most a
diagonal vector of size less than one, avoids the origin. -/
private theorem ccm17_triangle_translate_ne_zero (w : StdSimplex ℝ (Fin 3)) (j : Fin 3)
    (hj : w.weights j = 0) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1) :
    standardAffineSimplex 2 w + (fun _ => c) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.zero_apply, standardAffineSimplex] at h0 h1
  have htot := w.total_of_fintype
  rw [Fin.sum_univ_three] at htot
  have n0 : 0 ≤ w.weights 0 := w.nonneg 0
  have n1 : 0 ≤ w.weights 1 := w.nonneg 1
  have n2 : 0 ≤ w.weights 2 := w.nonneg 2
  change w.weights 0 - w.weights 2 + c = 0 at h0
  change w.weights 1 - w.weights 2 + c = 0 at h1
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj <;> linarith

open Convexity in
private theorem ccm17_realProductSimplex_apply (n : ℕ) {m : ℕ}
    (a : Fin (m + 1) → Fin 3) (b : Fin (m + 1) → Fin (n + 1)) (v : Fin (2 + n) → ℝ)
    (t : StdSimplex ℝ (Fin (m + 1))) :
    (TopCat.of (Fin (2 + n) → ℝ)).toSSetObjEquiv _ (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n a b v) t =
      Fin.append (standardAffineSimplex 2 (StdSimplex.map a t))
        (standardAffineSimplex n (StdSimplex.map b t)) + v := by
  unfold CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex
  rw [Equiv.apply_symm_apply]
  rfl

/-- Product faces omitting a vertex of either factor lie in the shift support. -/
private theorem ccm17_realShuffle_shiftCycle (n : ℕ) :
    (((relativeChainFunctor ℚ).obj
      (TopPair.ofSubset (X := TopCat.of (Fin (2 + n) → ℝ)) (CycleClassDivisorLocalProofsPart2.ccm17_shiftSupport n))).d (2 + n)
      ((ComplexShape.down ℕ).next (2 + n))).hom
      (((relativeChainProjection ℚ
        (TopPair.ofSubset (X := TopCat.of (Fin (2 + n) → ℝ)) (CycleClassDivisorLocalProofsPart2.ccm17_shiftSupport n))).f
          (2 + n)).hom (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n 0)) = 0 := by
  apply CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain_cycle
  · intro a b j hj t s hs
    rw [ccm17_realProductSimplex_apply, add_zero] at hs
    have hw : (Convexity.StdSimplex.map a t).weights j = 0 := by
      rw [Convexity.StdSimplex.weights_map_apply]
      exact Finset.sum_eq_zero fun i hi => False.elim (hj i (Finset.mem_filter.mp hi).2)
    apply ccm17_triangle_translate_ne_zero _ j hw ((s : ℝ) * CycleClassDivisorLocalProofsPart2.ccm17_kappa n)
      (mul_nonneg s.2.1 (CycleClassDivisorLocalProofsPart2.ccm17_kappa_nonneg n))
      (lt_of_le_of_lt (mul_le_of_le_one_left (CycleClassDivisorLocalProofsPart2.ccm17_kappa_nonneg n) s.2.2)
        (CycleClassDivisorLocalProofsPart2.ccm17_kappa_lt_one n))
    funext i
    have := congrFun hs (Fin.castAdd n i)
    simp only [Pi.add_apply, Pi.smul_apply, Fin.append_left, CycleClassDivisorLocalProofsPart2.ccm17_headShift,
      smul_eq_mul, Pi.zero_apply] at this
    simpa only [Pi.add_apply, Pi.zero_apply] using this
  · intro a b j hj t s hs
    rw [ccm17_realProductSimplex_apply, add_zero] at hs
    apply CycleClassDivisorLocalProofsPart1.ccm17_affine_reparam_ne_zero b j hj t
    funext i
    have := congrFun hs (Fin.natAdd 2 i)
    simp only [Pi.add_apply, Pi.smul_apply, Fin.append_right, CycleClassDivisorLocalProofsPart2.ccm17_headShift,
      smul_eq_mul, Pi.zero_apply, mul_zero, add_zero] at this
    simpa only [Pi.zero_apply] using this

/-- Pushing the real shuffle chain along a translation translates every simplex. -/
private theorem ccm17_realShuffleChain_translate (n : ℕ) (v w : Fin (2 + n) → ℝ)
    (g : TopCat.of (Fin (2 + n) → ℝ) ⟶ TopCat.of (Fin (2 + n) → ℝ))
    (hg : ∀ x, g x = x + w) :
    ((SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of ℚ ℚ)).f (2 + n)).hom
      (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n v) = CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n (v + w) := by
  unfold CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain
  simp only [map_sum, map_smul, chainOfSimplex_map]
  apply Finset.sum_congr rfl
  intro s _
  congr 2
  apply ((TopCat.of (Fin (2 + n) → ℝ)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  rw [ccm17_realProductSimplex_apply]
  change g ((TopCat.of (Fin (2 + n) → ℝ)).toSSetObjEquiv _
    (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s) (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s) v) t) = _
  rw [hg, ccm17_realProductSimplex_apply, add_assoc]

/-- The head translation homotopy identifies the classes of the original and the
translated shuffle chains. -/
private theorem ccm17_realShuffle_shift_class (n : ℕ)
    (h0 : (((relativeChainFunctor ℚ).obj (puncturedPair ℝ (2 + n))).d (2 + n)
      ((ComplexShape.down ℕ).next (2 + n))).hom
      (((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
        (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n 0)) = 0)
    (h1 : (((relativeChainFunctor ℚ).obj (puncturedPair ℝ (2 + n))).d (2 + n)
      ((ComplexShape.down ℕ).next (2 + n))).hom
      (((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
        (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n (CycleClassDivisorLocalProofsPart2.ccm17_headShift n))) = 0) :
    CycleClassDivisorLocalProofsPart2.ccm17_chainClass (puncturedPair ℝ (2 + n)) (2 + n) (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n 0) h0 =
      CycleClassDivisorLocalProofsPart2.ccm17_chainClass (puncturedPair ℝ (2 + n)) (2 + n)
        (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n (CycleClassDivisorLocalProofsPart2.ccm17_headShift n)) h1 := by
  let X := TopCat.of (Fin (2 + n) → ℝ)
  let F : C(unitInterval × X, X) :=
    ⟨fun p => p.2 + (p.1 : ℝ) • CycleClassDivisorLocalProofsPart2.ccm17_headShift n, by fun_prop⟩
  have hF : ∀ s, ∀ a ∈ CycleClassDivisorLocalProofsPart2.ccm17_shiftSupport n, F (s, a) ∈ ({0}ᶜ : Set X) :=
    fun s a ha => ha s
  let H := CycleClassDivisorLocalProofsPart2.ccm17_ofSubsetHomotopy (A := CycleClassDivisorLocalProofsPart2.ccm17_shiftSupport n) F hF
  have e := H.relativeHomologyMap_apply_eq (R := ℚ) (2 + n)
    (CycleClassDivisorLocalProofsPart2.ccm17_chainClass _ (2 + n) (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n 0) (ccm17_realShuffle_shiftCycle n))
  have p0 := ccm17_realShuffleChain_translate n 0 (((0 : unitInterval) : ℝ) • CycleClassDivisorLocalProofsPart2.ccm17_headShift n)
    (TopCat.ofHom ⟨fun x => F (0, x), by fun_prop⟩) (fun _ => rfl)
  have p1 := ccm17_realShuffleChain_translate n 0 (((1 : unitInterval) : ℝ) • CycleClassDivisorLocalProofsPart2.ccm17_headShift n)
    (TopCat.ofHom ⟨fun x => F (1, x), by fun_prop⟩) (fun _ => rfl)
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_smul, one_smul, zero_add,
    add_zero] at p0 p1
  rw [CycleClassDivisorLocalProofsPart2.ccm17_chainClass_map _ _ _ _ (by
      change (((relativeChainFunctor ℚ).obj (puncturedPair ℝ (2 + n))).d (2 + n)
        ((ComplexShape.down ℕ).next (2 + n))).hom
        (((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
          (((SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom ⟨fun x => F (0, x), by fun_prop⟩)) (ModuleCat.of ℚ ℚ)).f
              (2 + n)).hom (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n 0))) = 0
      rw [p0]
      exact h0),
    CycleClassDivisorLocalProofsPart2.ccm17_chainClass_map _ _ _ _ (by
      change (((relativeChainFunctor ℚ).obj (puncturedPair ℝ (2 + n))).d (2 + n)
        ((ComplexShape.down ℕ).next (2 + n))).hom
        (((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
          (((SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom ⟨fun x => F (1, x), by fun_prop⟩)) (ModuleCat.of ℚ ℚ)).f
              (2 + n)).hom (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n 0))) = 0
      rw [p1]
      exact h1)] at e
  refine (CycleClassDivisorLocalProofsPart2.ccm17_chainClass_congr _ _ _ _ _ _ ?_).trans (e.trans
    (CycleClassDivisorLocalProofsPart2.ccm17_chainClass_congr _ _ _ _ _ _ ?_))
  · exact congrArg _ p0.symm
  · exact congrArg _ p1

/-- Outside the ordered shuffle, a vertex in the first right column precedes
the last left vertex. -/
private theorem ccm17_shuffle_right_zero_left_le {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (hs : s ≠ CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n) (i : Fin (2 + n + 1))
    (hi : CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s i = 0) : (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s i).val ≤ 1 := by
  have hab : s.1.1.val < s.1.2.val := s.2
  have hv := congrArg Fin.val hi
  simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight, CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, Fin.val_zero] at hv ⊢
  by_contra hc
  have hb : s.1.2.val < 2 := by split_ifs at hv hc <;> omega
  apply hs
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    change s.1.1.val = 0
    omega
  · apply Fin.ext
    change s.1.2.val = 1
    omega

open Convexity in
/-- After the head shift, every shuffle simplex other than the ordered one
misses the origin. -/
private theorem ccm17_shiftedShuffle_ne_zero {n : ℕ} (s : CycleClassDivisorLocalProofsPart1.ccm17_Shuffle n)
    (hs : s ≠ CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n) (t : StdSimplex ℝ (Fin (2 + n + 1))) :
    Fin.append (standardAffineSimplex 2 (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s) t))
      (standardAffineSimplex n (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s) t)) +
        CycleClassDivisorLocalProofsPart2.ccm17_headShift n ≠ 0 := by
  classical
  intro h
  set w := StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s) t with hw
  set u := StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s) t with hu
  have h0 := congrFun h (Fin.castAdd n 0)
  have h1 := congrFun h (Fin.castAdd n 1)
  simp only [Pi.add_apply, Fin.append_left, CycleClassDivisorLocalProofsPart2.ccm17_headShift, Pi.zero_apply,
    standardAffineSimplex] at h0 h1
  change w.weights 0 - w.weights 2 + CycleClassDivisorLocalProofsPart2.ccm17_kappa n = 0 at h0
  change w.weights 1 - w.weights 2 + CycleClassDivisorLocalProofsPart2.ccm17_kappa n = 0 at h1
  have hall : ∀ j, u.weights j = u.weights (Fin.last n) := by
    intro j
    refine Fin.lastCases rfl (fun k => ?_) j
    have hk := congrFun h (Fin.natAdd 2 k)
    simp only [Pi.add_apply, Fin.append_right, CycleClassDivisorLocalProofsPart2.ccm17_headShift, Pi.zero_apply,
      add_zero, standardAffineSimplex] at hk
    linarith
  have htu : ((n : ℝ) + 1) * u.weights (Fin.last n) = 1 := by
    have := u.total_of_fintype
    rw [Finset.sum_congr rfl (fun j _ => hall j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have htw := w.total_of_fintype
  rw [Fin.sum_univ_three] at htw
  have hle : u.weights 0 ≤ w.weights 0 + w.weights 1 := by
    rw [hu, hw, StdSimplex.weights_map_apply, StdSimplex.weights_map_apply,
      StdSimplex.weights_map_apply, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hn : 0 ≤ t.weights i := t.nonneg i
    by_cases h₁ : CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s i = 0
    · rw [if_pos h₁]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        (ccm17_shuffle_right_zero_left_le s hs i h₁) with h | h
      · rw [if_pos (Fin.ext h)]
        split_ifs <;> linarith
      · have h0 : CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s i ≠ 0 := fun e => by
          rw [e] at h
          exact absurd h (by decide)
        rw [if_neg h0, if_pos (Fin.ext h)]
        linarith
    · rw [if_neg h₁]
      split_ifs <;> linarith
  have hk : (1 - CycleClassDivisorLocalProofsPart2.ccm17_kappa n) * (2 * ((n : ℝ) + 1)) = 1 := by
    unfold CycleClassDivisorLocalProofsPart2.ccm17_kappa
    field_simp
    ring
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hall 0] at hle
  nlinarith

/-- In relative chains modulo the punctured space, the shifted shuffle chain
reduces to its ordered simplex. -/
private theorem ccm17_realShuffleChain_shift_projection (n : ℕ) :
    ((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
      (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n (CycleClassDivisorLocalProofsPart2.ccm17_headShift n)) =
    ((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
      (chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n
        (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n))
        (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) (CycleClassDivisorLocalProofsPart2.ccm17_headShift n))) := by
  classical
  unfold CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain
  rw [map_sum, Finset.sum_eq_single (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)]
  · rw [map_smul]
    simp only [CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle, Nat.reduceAdd, Nat.sub_self, pow_zero, one_smul]
  · intro s _ hs
    rw [map_smul, CycleClassDivisorLocalProofsPart2.ccm17_relativeProjection_simplex_zero _ _ _ (fun t => by
      rw [ccm17_realProductSimplex_apply]
      exact ccm17_shiftedShuffle_ne_zero s hs t), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

open Convexity in
private theorem ccm17_identityLeft_weights (n : ℕ) (t : StdSimplex ℝ (Fin (2 + n + 1))) :
    (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t).weights 0 =
      t.weights ⟨0, by omega⟩ ∧
    (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t).weights 1 =
      t.weights ⟨1, by omega⟩ := by
  classical
  constructor
  · rw [StdSimplex.weights_map_apply, Finset.sum_filter, Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [if_pos]
      apply Fin.ext
      simp [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle]
    · intro i _ hi
      rw [if_neg]
      intro he
      apply hi
      have hv := congrArg Fin.val he
      simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle, Fin.val_zero] at hv
      apply Fin.ext
      change i.val = 0
      split_ifs at hv <;> omega
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [StdSimplex.weights_map_apply, Finset.sum_filter, Finset.sum_eq_single ⟨1, by omega⟩]
    · rw [if_pos]
      apply Fin.ext
      simp [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle]
    · intro i _ hi
      rw [if_neg]
      intro he
      apply hi
      have hv := congrArg Fin.val he
      simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle, Fin.val_one] at hv
      apply Fin.ext
      change i.val = 1
      split_ifs at hv <;> omega
    · intro h
      exact absurd (Finset.mem_univ _) h

open Convexity in
private theorem ccm17_identityRight_weights_zero (n : ℕ)
    (t : StdSimplex ℝ (Fin (2 + n + 1))) :
    (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t).weights 0 =
      t.weights ⟨0, by omega⟩ + t.weights ⟨1, by omega⟩ + t.weights ⟨2, by omega⟩ := by
  classical
  rw [StdSimplex.weights_map_apply, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ
    ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (2 + n + 1))))]
  · rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_singleton]
    simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight, CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle]
    simp
    ring
  · intro i _ hi
    rw [if_neg]
    intro he
    apply hi
    have hv := congrArg Fin.val he
    simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight, CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle,
      Fin.val_zero] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    split_ifs at hv <;> omega

open Convexity in
private theorem ccm17_identityRight_weights_succ (n : ℕ)
    (t : StdSimplex ℝ (Fin (2 + n + 1))) (j : Fin n) :
    (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t).weights j.succ =
      t.weights ⟨j.val + 3, by omega⟩ := by
  classical
  rw [StdSimplex.weights_map_apply, Finset.sum_filter, Finset.sum_eq_single ⟨j.val + 3, by omega⟩]
  · rw [if_pos]
    apply Fin.ext
    simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight, CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle, Fin.val_succ]
    split_ifs <;> omega
  · intro i _ hi
    rw [if_neg]
    intro he
    apply hi
    have hv := congrArg Fin.val he
    simp only [CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight, CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft, CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle,
      Fin.val_succ] at hv
    apply Fin.ext
    change i.val = j.val + 3
    split_ifs at hv <;> omega
  · intro h
    exact absurd (Finset.mem_univ _) h


/-- The real inequalities behind the straight line from the shifted ordered
shuffle simplex to the fixed simplex. -/
private theorem ccm17_orderedLine_algebra (n : ℕ) (s κ a b c T : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (na : 0 ≤ a) (nb : 0 ≤ b) (nc : 0 ≤ c) (nT : 0 ≤ T)
    (hκ1 : κ < 1) (hκh : 1 / 2 ≤ κ) (hκ : (1 - κ) * (2 * ((n : ℝ) + 1)) = 1)
    (E0 : (1 - s) * (a - (1 - a - b) + κ) + s * (a - T) = 0)
    (E1 : (1 - s) * (b - (1 - a - b) + κ) + s * (b - T) = 0)
    (hsum : a + b + c + n * T = 1)
    (hc0 : 0 < n → c - T + (1 - s) * (a + b) = 0) (hc0' : n = 0 → c = T)
    (hk : a = 0 ∨ b = 0 ∨ c = 0 ∨ T = 0) : False := by
  have hab : a = b := by nlinarith
  subst hab
  have hk' : a = 0 ∨ c = 0 ∨ T = 0 := by
    rcases hk with h | h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hr0 : 0 ≤ 1 - s := by linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hcT := hc0' hn
    have hn' : (n : ℝ) = 0 := by exact_mod_cast hn
    rw [hn', zero_mul, add_zero] at hsum
    subst hcT
    rcases hk' with h0 | h0 | h0
    · subst h0
      nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 1 - κ)]
    · subst h0
      nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 3 * a - 1 + κ)]
    · subst h0
      nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 3 * a - 1 + κ)]
  · have hcT := hc0 hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases hk' with h0 | h0 | h0
    · subst h0
      have e1 : (1 - s) * (1 - κ) = 0 := by
        nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 1 - κ), mul_nonneg hs0 nT]
      have hs : 1 - s = 0 := by
        rcases mul_eq_zero.mp e1 with e | e
        · exact e
        · linarith
      have hs' : s = 1 := by linarith
      subst hs'
      have hT0 : T = 0 := by linarith
      subst hT0
      nlinarith
    · subst h0
      have hTa : T = 2 * (1 - s) * a := by linarith
      subst hTa
      have e1 : a * (1 + 2 * (1 - s) ^ 2) = (1 - s) * (1 - κ) := by
        linear_combination E0
      have e2 : a * (2 + 2 * n * (1 - s)) = 1 := by linear_combination hsum
      have e3 : ((n : ℝ) + 1) * (1 + 2 * (1 - s) ^ 2) = (1 - s) * (1 + n * (1 - s)) := by
        linear_combination (-((n : ℝ) + 1) * (1 + 2 * (1 - s) ^ 2)) * e2 +
          (((n : ℝ) + 1) * (2 + 2 * n * (1 - s))) * e1 + ((1 - s) * (1 + n * (1 - s))) * hκ
      nlinarith [mul_nonneg hn0 (sq_nonneg (1 - s)), sq_nonneg (1 - s),
        mul_nonneg hn0 hr0, mul_nonneg hn0 hs0]
    · subst h0
      have h1 : c = 0 := by nlinarith [mul_nonneg hr0 na]
      have h2 : (1 - s) * a = 0 := by nlinarith [mul_nonneg hr0 na]
      subst h1
      have ha2 : a = 1 / 2 := by linarith
      subst ha2
      have hs : 1 - s = 0 := by linarith
      nlinarith

open Convexity in
/-- The straight line from the head-shifted ordered shuffle simplex to the fixed
real simplex avoids the origin on every face. -/
private theorem ccm17_orderedLine_ne_zero (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (t : StdSimplex ℝ (Fin (2 + n + 1))) (k : Fin (2 + n + 1)) (hk : t.weights k = 0) :
    (1 - s) • (Fin.append
      (standardAffineSimplex 2 (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t))
      (standardAffineSimplex n (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t)) +
        CycleClassDivisorLocalProofsPart2.ccm17_headShift n) + s • standardAffineSimplex (2 + n) t ≠ 0 := by
  intro h
  set u := StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t with hu
  obtain ⟨W0, W1⟩ := ccm17_identityLeft_weights n t
  have htw := (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t).total_of_fintype
  rw [Fin.sum_univ_three, W0, W1] at htw
  have E0 := congrFun h (Fin.castAdd n 0)
  have E1 := congrFun h (Fin.castAdd n 1)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.append_left, CycleClassDivisorLocalProofsPart2.ccm17_headShift,
    standardAffineSimplex] at E0 E1
  change (1 - s) * ((StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t).weights 0 -
    (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t).weights 2 +
    CycleClassDivisorLocalProofsPart2.ccm17_kappa n) + s * (t.weights ⟨0, by omega⟩ - t.weights (Fin.last (2 + n))) = 0 at E0
  change (1 - s) * ((StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t).weights 1 -
    (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t).weights 2 +
    CycleClassDivisorLocalProofsPart2.ccm17_kappa n) + s * (t.weights ⟨1, by omega⟩ - t.weights (Fin.last (2 + n))) = 0 at E1
  have hw2 : (StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) t).weights 2 =
      1 - t.weights ⟨0, by omega⟩ - t.weights ⟨1, by omega⟩ := by linarith
  rw [W0, hw2] at E0
  rw [W1, hw2] at E1
  have tail : ∀ j : Fin n, (1 - s) * (u.weights j.castSucc - u.weights (Fin.last n)) +
      s * (t.weights ⟨j.val + 2, by omega⟩ - t.weights (Fin.last (2 + n))) = 0 := by
    intro j
    have := congrFun h (Fin.natAdd 2 j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.append_right, CycleClassDivisorLocalProofsPart2.ccm17_headShift,
      standardAffineSimplex, Pi.zero_apply, add_zero] at this
    rwa [show (Fin.natAdd 2 j).castSucc = ⟨j.val + 2, by omega⟩ from
      Fin.ext (by simp only [Fin.val_castSucc, Fin.val_natAdd]; omega)] at this
  have ulast : ∀ j : Fin n, u.weights (Fin.last n) = t.weights (Fin.last (2 + n)) := by
    intro j
    have hj := j.isLt
    have e : Fin.last n = Fin.succ ⟨n - 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)
    rw [e, hu, ccm17_identityRight_weights_succ]
    exact congrArg t.weights (Fin.ext (by simp only [Fin.val_last]; omega))
  have hT3 : ∀ j : Fin n, t.weights ⟨j.val + 3, by omega⟩ = t.weights (Fin.last (2 + n)) := by
    intro j
    by_cases hj : j.val + 1 < n
    · have e := tail ⟨j.val + 1, hj⟩
      have e' : (⟨j.val + 1, hj⟩ : Fin n).castSucc = Fin.succ ⟨j.val, by omega⟩ := Fin.ext rfl
      rw [e', hu, ccm17_identityRight_weights_succ, ← hu, ulast j] at e
      have e'' : t.weights ⟨j.val + 1 + 2, by omega⟩ = t.weights ⟨j.val + 3, by omega⟩ := rfl
      rw [e''] at e
      linarith
    · have hj' := j.isLt
      exact congrArg t.weights (Fin.ext (by simp only [Fin.val_last]; omega))
  have hsum : t.weights ⟨0, by omega⟩ + t.weights ⟨1, by omega⟩ + t.weights ⟨2, by omega⟩ +
      n * t.weights (Fin.last (2 + n)) = 1 := by
    have := u.total_of_fintype
    rw [Fin.sum_univ_succ, hu, ccm17_identityRight_weights_zero] at this
    simp only [ccm17_identityRight_weights_succ, hT3, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hc0 : 0 < n → t.weights ⟨2, by omega⟩ - t.weights (Fin.last (2 + n)) +
      (1 - s) * (t.weights ⟨0, by omega⟩ + t.weights ⟨1, by omega⟩) = 0 := by
    intro hn
    have e := tail ⟨0, hn⟩
    have e' : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
    rw [e', hu, ccm17_identityRight_weights_zero, ← hu, ulast ⟨0, hn⟩] at e
    linarith
  have hc0' : n = 0 → t.weights ⟨2, by omega⟩ = t.weights (Fin.last (2 + n)) := by
    intro hn
    subst hn
    rfl
  have hk' : t.weights ⟨0, by omega⟩ = 0 ∨ t.weights ⟨1, by omega⟩ = 0 ∨
      t.weights ⟨2, by omega⟩ = 0 ∨ t.weights (Fin.last (2 + n)) = 0 := by
    have hkv := k.isLt
    by_cases k0 : k.val = 0
    · left; rw [← hk]; exact congrArg t.weights (Fin.ext k0.symm)
    by_cases k1 : k.val = 1
    · right; left; rw [← hk]; exact congrArg t.weights (Fin.ext k1.symm)
    by_cases k2 : k.val = 2
    · right; right; left; rw [← hk]; exact congrArg t.weights (Fin.ext k2.symm)
    right; right; right
    rw [← hT3 ⟨k.val - 3, by omega⟩, ← hk]
    exact congrArg t.weights (Fin.ext (by simp only; omega))
  have hκ : (1 - CycleClassDivisorLocalProofsPart2.ccm17_kappa n) * (2 * ((n : ℝ) + 1)) = 1 := by
    unfold CycleClassDivisorLocalProofsPart2.ccm17_kappa
    field_simp
    ring
  have hκh : (1 : ℝ) / 2 ≤ CycleClassDivisorLocalProofsPart2.ccm17_kappa n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    unfold CycleClassDivisorLocalProofsPart2.ccm17_kappa
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2)] at *
    have h2 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith
  exact ccm17_orderedLine_algebra n s (CycleClassDivisorLocalProofsPart2.ccm17_kappa n) _ _ _ _ hs0 hs1 (t.nonneg _) (t.nonneg _)
    (t.nonneg _) (t.nonneg _) (CycleClassDivisorLocalProofsPart2.ccm17_kappa_lt_one n) hκh hκ E0 E1 hsum hc0 hc0' hk'

/-- Pair maps preserve explicit relative cycles. -/
private theorem ccm17_chainCycle_map {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (c : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of ℚ ℚ)).X n)
    (hc : (((relativeChainFunctor ℚ).obj P).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ P).f n).hom c) = 0) :
    (((relativeChainFunctor ℚ).obj Q).d n ((ComplexShape.down ℕ).next n)).hom
      (((relativeChainProjection ℚ Q).f n).hom
        (((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f))
          (ModuleCat.of ℚ ℚ)).f n).hom c)) = 0 := by
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n)
      (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) f)) c
  change (((relativeChainFunctor ℚ).map f).f n).hom
      (((relativeChainProjection ℚ P).f n).hom c) =
    ((relativeChainProjection ℚ Q).f n).hom
      (((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f))
        (ModuleCat.of ℚ ℚ)).f n).hom c) at hp
  rw [← hp]
  have hcomm := ConcreteCategory.congr_hom
    (((relativeChainFunctor ℚ).map f).comm n ((ComplexShape.down ℕ).next n))
    (((relativeChainProjection ℚ P).f n).hom c)
  change (((relativeChainFunctor ℚ).obj Q).d n _).hom
      ((((relativeChainFunctor ℚ).map f).f n).hom _) =
    (((relativeChainFunctor ℚ).map f).f _).hom
      ((((relativeChainFunctor ℚ).obj P).d n _).hom _) at hcomm
  rw [hcomm, hc, map_zero]

/-- The boundary of the standard topological simplex. -/
private def ccm17_simplexBoundary (d : ℕ) : Set (Convexity.StdSimplex ℝ (Fin (d + 1))) :=
  {t | ∃ k, t.weights k = 0}

open scoped Simplicial in
/-- The identity singular simplex of the standard topological simplex. -/
private def ccm17_identitySimplex (d : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1))))) _⦋d⦌ :=
  ((TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))).toSSetObjEquiv _).symm
    (ContinuousMap.id _)

/-- The identity simplex is a relative cycle modulo the boundary of the simplex. -/
private theorem ccm17_identitySimplex_cycle (d : ℕ) :
    (((relativeChainFunctor ℚ).obj (TopPair.ofSubset
      (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) (ccm17_simplexBoundary d))).d d
      ((ComplexShape.down ℕ).next d)).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset
        (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1)))) (ccm17_simplexBoundary d))).f
          d).hom (chainOfSimplex ℚ (ccm17_identitySimplex d))) = 0 := by
  cases d with
  | zero =>
    rw [HomologicalComplex.shape _ 0 _ (by simp), ModuleCat.hom_zero, LinearMap.zero_apply]
  | succ m =>
    rw [ChainComplex.next_nat_succ]
    let X := TopCat.of (Convexity.StdSimplex ℝ (Fin (m + 1 + 1)))
    let π := relativeChainProjection ℚ (TopPair.ofSubset (X := X) (ccm17_simplexBoundary (m + 1)))
    have hcomm := ConcreteCategory.congr_hom (π.comm (m + 1) m)
      (chainOfSimplex ℚ (ccm17_identitySimplex (m + 1)))
    change (((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X)
      (ccm17_simplexBoundary (m + 1)))).d (m + 1) m).hom
      ((π.f (m + 1)).hom (chainOfSimplex ℚ (ccm17_identitySimplex (m + 1)))) =
      (π.f m).hom (boundary ℚ m (chainOfSimplex ℚ (ccm17_identitySimplex (m + 1))))
      at hcomm
    rw [hcomm, boundary_chainOfSimplex, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, CycleClassDivisorLocalProofsPart2.ccm17_relativeProjection_simplex_zero _ _ _ (fun t => by
      change ∃ k, (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i
        (ccm17_identitySimplex (m + 1))) t).weights k = 0
      exact ⟨i, stdSimplex_map_succAbove_self_zero m i t⟩), smul_zero]

open scoped Simplicial in
/-- Pushing the identity simplex along a continuous map gives that map as a simplex. -/
private theorem ccm17_identitySimplex_push (d : ℕ) (X : TopCat.{0})
    (f : C(Convexity.StdSimplex ℝ (Fin (d + 1)), X)) :
    (TopCat.toSSet.map (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (d + 1))))
      (TopCat.ofHom f)).app _ (ccm17_identitySimplex d) = (X.toSSetObjEquiv _).symm f := by
  apply (X.toSSetObjEquiv _).injective
  rw [Equiv.apply_symm_apply]
  rfl

open scoped Simplicial in
/-- A simplex whose boundary lies in the subspace is a relative cycle. -/
private theorem ccm17_simplex_cycle (d : ℕ) (X : TopCat.{0}) (B : Set X)
    (σ : (TopCat.toSSet.obj X) _⦋d⦌)
    (hσ : ∀ t ∈ ccm17_simplexBoundary d, X.toSSetObjEquiv _ σ t ∈ B) :
    (((relativeChainFunctor ℚ).obj (TopPair.ofSubset B)).d d
      ((ComplexShape.down ℕ).next d)).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset B)).f d).hom (chainOfSimplex ℚ σ)) = 0 := by
  have h := ccm17_chainCycle_map
    (TopPair.ofSubsetHom (B := B) (TopCat.ofHom (X.toSSetObjEquiv _ σ)) hσ) d _
    (ccm17_identitySimplex_cycle d)
  rw [chainOfSimplex_map] at h
  change (((relativeChainFunctor ℚ).obj (TopPair.ofSubset B)).d d
      ((ComplexShape.down ℕ).next d)).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset B)).f d).hom (chainOfSimplex ℚ
        ((TopCat.toSSet.map (TopCat.ofHom (X.toSSetObjEquiv _ σ))).app _
          (ccm17_identitySimplex d)))) = 0 at h
  rwa [ccm17_identitySimplex_push, Equiv.symm_apply_apply] at h

/-- The straight-line homotopy identifies the class of the shifted ordered
simplex with the fixed real local class. -/
private theorem ccm17_orderedSimplex_class (n : ℕ)
    (h1 : (((relativeChainFunctor ℚ).obj (puncturedPair ℝ (2 + n))).d (2 + n)
      ((ComplexShape.down ℕ).next (2 + n))).hom
      (((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
        (chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n
          (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n))
          (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) (CycleClassDivisorLocalProofsPart2.ccm17_headShift n)))) = 0)
    (h2 : (((relativeChainFunctor ℚ).obj (puncturedPair ℝ (2 + n))).d (2 + n)
      ((ComplexShape.down ℕ).next (2 + n))).hom
      (((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
        (chainOfSimplex ℚ (standardSingularSimplex (2 + n)))) = 0) :
    CycleClassDivisorLocalProofsPart2.ccm17_chainClass (puncturedPair ℝ (2 + n)) (2 + n)
      (chainOfSimplex ℚ (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n
        (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n))
        (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) (CycleClassDivisorLocalProofsPart2.ccm17_headShift n))) h1 =
    CycleClassDivisorLocalProofsPart2.ccm17_chainClass (puncturedPair ℝ (2 + n)) (2 + n)
      (chainOfSimplex ℚ (standardSingularSimplex (2 + n))) h2 := by
  let D := TopCat.of (Convexity.StdSimplex ℝ (Fin (2 + n + 1)))
  let X := TopCat.of (Fin (2 + n) → ℝ)
  let Ψ : C(Convexity.StdSimplex ℝ (Fin (2 + n + 1)), X) :=
    X.toSSetObjEquiv _ (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n
      (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n))
      (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) (CycleClassDivisorLocalProofsPart2.ccm17_headShift n))
  let G : C(unitInterval × D, X) :=
    ⟨fun p => (1 - (p.1 : ℝ)) • Ψ p.2 + (p.1 : ℝ) • standardAffineSimplex (2 + n) p.2, by
      fun_prop⟩
  have hG : ∀ s, ∀ t ∈ ccm17_simplexBoundary (2 + n), G (s, t) ∈ ({0}ᶜ : Set X) := by
    rintro s t ⟨k, hk⟩
    change (1 - (s : ℝ)) • Ψ t + (s : ℝ) • standardAffineSimplex (2 + n) t ≠ 0
    have hΨ : Ψ t = _ := ccm17_realProductSimplex_apply n _ _ _ t
    rw [hΨ]
    exact ccm17_orderedLine_ne_zero n s s.2.1 s.2.2 t k hk
  let H := CycleClassDivisorLocalProofsPart2.ccm17_ofSubsetHomotopy (A := ccm17_simplexBoundary (2 + n)) G hG
  have e := H.relativeHomologyMap_apply_eq (R := ℚ) (2 + n)
    (CycleClassDivisorLocalProofsPart2.ccm17_chainClass _ (2 + n) (chainOfSimplex ℚ (ccm17_identitySimplex (2 + n)))
      (ccm17_identitySimplex_cycle (2 + n)))
  rw [CycleClassDivisorLocalProofsPart2.ccm17_chainClass_map _ _ _ _ (ccm17_chainCycle_map _ _ _
      (ccm17_identitySimplex_cycle (2 + n))),
    CycleClassDivisorLocalProofsPart2.ccm17_chainClass_map _ _ _ _ (ccm17_chainCycle_map _ _ _
      (ccm17_identitySimplex_cycle (2 + n)))] at e
  refine (CycleClassDivisorLocalProofsPart2.ccm17_chainClass_congr _ _ _ _ _ _ ?_).trans (e.trans
    (CycleClassDivisorLocalProofsPart2.ccm17_chainClass_congr _ _ _ _ _ _ ?_))
  · apply congrArg
    rw [chainOfSimplex_map]
    congr 1
    symm
    erw [ccm17_identitySimplex_push]
    apply (X.toSSetObjEquiv _).injective
    rw [Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro t
    change (1 - ((0 : unitInterval) : ℝ)) • Ψ t +
      ((0 : unitInterval) : ℝ) • standardAffineSimplex (2 + n) t = Ψ t
    simp
  · apply congrArg
    rw [chainOfSimplex_map]
    congr 1
    erw [ccm17_identitySimplex_push]
    apply (X.toSSetObjEquiv _).injective
    rw [Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro t
    change (1 - ((1 : unitInterval) : ℝ)) • Ψ t +
      ((1 : unitInterval) : ℝ) • standardAffineSimplex (2 + n) t = standardAffineSimplex (2 + n) t
    simp

private theorem ccm17_standardSingularSimplex_apply (d : ℕ)
    (t : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    (TopCat.of (Fin d → ℝ)).toSSetObjEquiv _ (standardSingularSimplex d) t =
      standardAffineSimplex d t := by
  change ((puncturedPair ℝ d).fst.toSSetObjEquiv _ (standardSingularSimplex d)) t = _
  unfold standardSingularSimplex
  rw [Equiv.apply_symm_apply]
  rfl

/-- The signed real shuffle chain represents the fixed real local class in
dimension two plus `n`, with coefficient one. -/
private theorem ccm17_realShuffle_class (n : ℕ)
    (h0 : (((relativeChainFunctor ℚ).obj (puncturedPair ℝ (2 + n))).d (2 + n)
      ((ComplexShape.down ℕ).next (2 + n))).hom
      (((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
        (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n 0)) = 0) :
    CycleClassDivisorLocalProofsPart2.ccm17_chainClass (puncturedPair ℝ (2 + n)) (2 + n) (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n 0) h0 =
      standardLocalClass ℚ (2 + n) := by
  let X := TopCat.of (Fin (2 + n) → ℝ)
  have hσ := ccm17_simplex_cycle (2 + n) X ({0}ᶜ : Set X)
    (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex n (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n))
      (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight (CycleClassDivisorLocalProofsPart1.ccm17_identityShuffle n)) (CycleClassDivisorLocalProofsPart2.ccm17_headShift n))
    (fun t ⟨k, hk⟩ => by
      rw [ccm17_realProductSimplex_apply]
      have := ccm17_orderedLine_ne_zero n 0 le_rfl zero_le_one t k hk
      exact Set.mem_compl_singleton_iff.mpr
        (by simpa only [sub_zero, one_smul, zero_smul, add_zero] using this))
  have hstd := ccm17_simplex_cycle (2 + n) X ({0}ᶜ : Set X)
    (standardSingularSimplex (2 + n))
    (fun t ⟨k, hk⟩ => by
      rw [ccm17_standardSingularSimplex_apply]
      exact standardAffineSimplex_ne_zero_of_coord_zero _ t k hk)
  have hproj := ccm17_realShuffleChain_shift_projection n
  have h1 : (((relativeChainFunctor ℚ).obj (puncturedPair ℝ (2 + n))).d (2 + n)
      ((ComplexShape.down ℕ).next (2 + n))).hom
      (((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
        (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n (CycleClassDivisorLocalProofsPart2.ccm17_headShift n))) = 0 := by
    rw [hproj]
    exact hσ
  rw [ccm17_realShuffle_shift_class n h0 h1,
    CycleClassDivisorLocalProofsPart2.ccm17_chainClass_congr _ _ _ _ h1 hσ hproj, ccm17_orderedSimplex_class n hσ hstd,
    ← CycleClassDivisorLocalProofsPart2.ccm17_standardLocalClass_eq_chainClass]

private theorem ccm17_complexRealHomeomorph_apply (n : ℕ) (z : Fin n → ℂ) (a : Fin n)
    (b : Fin 2) :
    complexRealHomeomorph n z (finProdFinEquiv (a, b)) = ![(z a).re, (z a).im] b := by
  simp [complexRealHomeomorph, Complex.piCoordCLE, Complex.piBasisOneI,
    Module.Basis.smulTower'_repr_mk, Complex.coe_basisOneI_repr]

/-- Consecutive real coordinates of the block map are the concatenated real coordinates. -/
private theorem ccm17_complexBlock_coordinates (q : ℕ)
    (x : Fin 2 → ℝ) (y : Fin (q * 2) → ℝ) (i : Fin ((q + 1) * 2)) :
    complexRealHomeomorph (q + 1) (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q (x, y)) i =
      Fin.append x y (Fin.cast (by ring) i) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [ccm17_complexRealHomeomorph_apply]
  refine Fin.cases ?_ (fun a => ?_) a
  · have hx := ccm17_complexRealHomeomorph_apply 1
      ((complexRealHomeomorph 1).symm x) 0 b
    rw [Homeomorph.apply_symm_apply] at hx
    have hi : (Fin.cast (by ring) (finProdFinEquiv ((0 : Fin (q + 1)), b)) : Fin (2 + q * 2)) =
        Fin.castAdd (q * 2) (finProdFinEquiv ((0 : Fin 1), b)) := Fin.ext (by
      simp [finProdFinEquiv])
    rw [hi, Fin.append_left, hx]
    rfl
  · have hy := ccm17_complexRealHomeomorph_apply q ((complexRealHomeomorph q).symm y) a b
    rw [Homeomorph.apply_symm_apply] at hy
    have hi : (Fin.cast (by ring) (finProdFinEquiv (a.succ, b)) : Fin (2 + q * 2)) =
        Fin.natAdd 2 (finProdFinEquiv (a, b)) := Fin.ext (by
      simp [finProdFinEquiv]
      ring)
    rw [hi, Fin.append_right, hy]
    rfl

/-- Reindexing real coordinates along an equality of dimensions. -/
private def ccm17_reindexPair (d d' : ℕ) (j : d' = d) :
    puncturedPair ℝ d ⟶ puncturedPair ℝ d' :=
  TopPair.ofSubsetHom (TopCat.ofHom ⟨fun x => x ∘ Fin.cast j, by fun_prop⟩) (fun x hx h => hx (by
    funext i
    have := congrFun h (Fin.cast j.symm i)
    simpa using this))

private theorem ccm17_reindexPair_standardLocalClass (d d' : ℕ) (j : d' = d) :
    relativeHomologyMap ℚ d (ccm17_reindexPair d d' j) (standardLocalClass ℚ d) =
      j ▸ standardLocalClass ℚ d' := by
  subst j
  have h : ccm17_reindexPair d' d' rfl = 𝟙 _ := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext a
      rfl
    · ext x
      rfl
  rw [h, relativeHomologyMap_id]
  rfl

private theorem ccm17_relativeHomologyMap_cast {P Q : TopPair.{0}} (f : P ⟶ Q) {m n : ℕ}
    (h : m = n) (x : RelativeHomology ℚ P m) :
    relativeHomologyMap ℚ n f (h ▸ x) = h ▸ relativeHomologyMap ℚ m f x := by
  subst h
  rfl

private theorem ccm17_homology_cast_trans {P : TopPair.{0}} {m n p : ℕ}
    (h₁ : m = n) (h₂ : n = p) (h : m = p) (x : RelativeHomology ℚ P m) :
    h₂ ▸ h₁ ▸ x = h ▸ x := by
  subst h₁
  subst h₂
  rfl

private theorem ccm17_iso_homology_cast {P Q : TopPair.{0}} (e : P ≅ Q) {m n : ℕ}
    (k : m = n) (z : RelativeHomology ℚ Q m) (w : RelativeHomology ℚ P n)
    (h : relativeHomologyMap ℚ n e.hom w = k ▸ z) :
    k ▸ relativeHomologyMap ℚ m e.inv z = w := by
  subst k
  change relativeHomologyMap ℚ m e.hom w = z at h
  change relativeHomologyMap ℚ m e.inv z = w
  rw [← h]
  change ((relativeHomologyMap ℚ m e.inv).comp (relativeHomologyMap ℚ m e.hom)) w = w
  rw [← relativeHomologyMap_comp, e.hom_inv_id, relativeHomologyMap_id]
  rfl

/-- The real shuffle chain is a relative cycle modulo the punctured space. -/
private theorem ccm17_realShuffle_punctCycle (n : ℕ) :
    (((relativeChainFunctor ℚ).obj (puncturedPair ℝ (2 + n))).d (2 + n)
      ((ComplexShape.down ℕ).next (2 + n))).hom
      (((relativeChainProjection ℚ (puncturedPair ℝ (2 + n))).f (2 + n)).hom
        (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain n 0)) = 0 := by
  apply CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain_cycle
  · intro a b j hj t hs
    rw [ccm17_realProductSimplex_apply, add_zero] at hs
    apply CycleClassDivisorLocalProofsPart1.ccm17_affine_reparam_ne_zero a j hj t
    funext i
    have := congrFun hs (Fin.castAdd n i)
    simpa only [Fin.append_left, Pi.zero_apply] using this
  · intro a b j hj t hs
    rw [ccm17_realProductSimplex_apply, add_zero] at hs
    apply CycleClassDivisorLocalProofsPart1.ccm17_affine_reparam_ne_zero b j hj t
    funext i
    have := congrFun hs (Fin.natAdd 2 i)
    simpa only [Fin.append_right, Pi.zero_apply] using this

/-- The transported complex shuffle chain is a relative cycle modulo the
complement of the intersection support. -/
private theorem ccm17_complexShuffleChain_relativeCycle (q : ℕ) :
    let Y := TopCat.of (Fin (q + 1) → ℂ)
    let S := ccm17_zeroSupport Y 1 (ccm17_head q)
    let T := ccm17_zeroSupport Y q (ccm17_tail q)
    (((relativeChainFunctor ℚ).obj (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ)).d
      (2 + q * 2) ((ComplexShape.down ℕ).next (2 + q * 2))).hom
      (((relativeChainProjection ℚ (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ)).f
        (2 + q * 2)).hom (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q)) = 0 := by
  intro Y S T
  have hfac := congrArg (fun g => g.f (2 + q * 2))
    (cokernel.π_desc _ (relativeChainProjection ℚ (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ))
      _ : ccm14_smallProjection Y S T ≫ ccm14_relativeComparison Y S T = _)
  let w := ShortComplex.moduleCatCycleMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) (2 + q * 2)).map
      (ccm14_relativeComparison Y S T)) (CycleClassDivisorLocalProofsPart2.ccm17_smallShuffleCycle q)
  have hval : w.1 = ((relativeChainProjection ℚ
      (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ)).f (2 + q * 2)).hom
        (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q) :=
    ConcreteCategory.congr_hom hfac (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q)
  rw [← hval]
  exact w.2

/-- The shuffle homology class is the class of its explicit chain modulo the
complement of the intersection support. -/
private theorem ccm17_shuffleHomologyClass_eq_chainClass (q : ℕ) :
    CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q = CycleClassDivisorLocalProofsPart2.ccm17_chainClass _ (2 + q * 2)
      (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q) (ccm17_complexShuffleChain_relativeCycle q) := by
  let Y := TopCat.of (Fin (q + 1) → ℂ)
  let S := ccm17_zeroSupport Y 1 (ccm17_head q)
  let T := ccm17_zeroSupport Y q (ccm17_tail q)
  unfold CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass CycleClassDivisorLocalProofsPart2.ccm17_chainClass
  refine (ShortComplex.moduleCatHomologyClass_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.down ℕ) (2 + q * 2)).map
      (ccm14_relativeComparison Y S T)) _).trans ?_
  congr 1
  apply Subtype.ext
  have hfac := congrArg (fun g => g.f (2 + q * 2))
    (cokernel.π_desc _ (relativeChainProjection ℚ (TopPair.ofSubset ((S ⊓ T : Closeds Y) : Set Y)ᶜ))
      _ : ccm14_smallProjection Y S T ≫ ccm14_relativeComparison Y S T = _)
  exact ConcreteCategory.congr_hom hfac (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q)

/-- After the identity of supports and the consecutive real coordinates, the
complex shuffle chain is the reindexed real shuffle chain. -/
private theorem ccm17_complexShuffleChain_real (q : ℕ) :
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst
      (ccm17_intersectionPair q ≫ (standardComplexRealPairIso (q + 1)).hom)))
      (ModuleCat.of ℚ ℚ)).f (2 + q * 2)).hom (CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain q) =
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst
      (ccm17_reindexPair (2 + q * 2) ((q + 1) * 2) (by ring))))
      (ModuleCat.of ℚ ℚ)).f (2 + q * 2)).hom (CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain (q * 2) 0) := by
  rw [CycleClassDivisorLocalProofsPart2.ccm17_complexShuffleChain_eq_sum]
  unfold CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain
  simp only [map_sum, map_smul, chainOfSimplex_map]
  apply Finset.sum_congr rfl
  intro s _
  congr 2
  apply ((TopCat.of (Fin ((q + 1) * 2) → ℝ)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  funext i
  change complexRealHomeomorph (q + 1) (CycleClassDivisorLocalProofsPart1.ccm17_complexBlock q
    (standardAffineSimplex 2 (Convexity.StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s) t),
      standardAffineSimplex (q * 2) (Convexity.StdSimplex.map (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s) t))) i =
    ((TopCat.of (Fin (2 + q * 2) → ℝ)).toSSetObjEquiv _ (CycleClassDivisorLocalProofsPart2.ccm17_realProductSimplex (q * 2)
      (CycleClassDivisorLocalProofsPart1.ccm17_shuffleLeft s) (CycleClassDivisorLocalProofsPart1.ccm17_shuffleRight s) 0) t) (Fin.cast (by ring) i)
  rw [ccm17_realProductSimplex_apply, add_zero, ccm17_complexBlock_coordinates]

/-- The shuffle class, pushed to the punctured coordinate space, is the fixed
complex local class with coefficient one. -/
private theorem ccm17_shuffleHomologyClass_standard (q : ℕ) :
    relativeHomologyMap ℚ (2 + q * 2) (ccm17_intersectionPair q) (CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q) =
      (show 2 * (q + 1) = 2 + q * 2 by ring) ▸ standardComplexLocalClass ℚ (q + 1) := by
  have hj : (q + 1) * 2 = 2 + q * 2 := by ring
  have hreal : relativeHomologyMap ℚ (2 + q * 2) (standardComplexRealPairIso (q + 1)).hom
      (relativeHomologyMap ℚ (2 + q * 2) (ccm17_intersectionPair q)
        (CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q)) = hj ▸ standardLocalClass ℚ ((q + 1) * 2) := by
    change ((relativeHomologyMap ℚ (2 + q * 2) (standardComplexRealPairIso (q + 1)).hom).comp
      (relativeHomologyMap ℚ (2 + q * 2) (ccm17_intersectionPair q)))
        (CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q) = _
    rw [← relativeHomologyMap_comp, ccm17_shuffleHomologyClass_eq_chainClass,
      CycleClassDivisorLocalProofsPart2.ccm17_chainClass_map _ _ _ _ (ccm17_chainCycle_map _ _ _
        (ccm17_complexShuffleChain_relativeCycle q)),
      ← ccm17_reindexPair_standardLocalClass (2 + q * 2) ((q + 1) * 2) hj,
      ← ccm17_realShuffle_class (q * 2) (ccm17_realShuffle_punctCycle (q * 2)),
      CycleClassDivisorLocalProofsPart2.ccm17_chainClass_map _ _ _ _ (ccm17_chainCycle_map _ _ _
        (ccm17_realShuffle_punctCycle (q * 2)))]
    apply CycleClassDivisorLocalProofsPart2.ccm17_chainClass_congr
    rw [ccm17_complexShuffleChain_real]
  have h := ccm17_iso_homology_cast (standardComplexRealPairIso (q + 1)) hj
    (standardLocalClass ℚ ((q + 1) * 2)) _ hreal
  rw [← h]
  unfold standardComplexLocalClass
  rw [ccm17_homology_cast_trans]
  rfl

private theorem ccm17_cohomology_cast_cancel {P : TopPair.{0}} {m n : ℕ} (h h' : m = n)
    (x : RelativeCohomology ℚ P n) : h' ▸ h.symm ▸ x = x := by
  subst h
  rfl

/- Chain calculations behind the coordinate product law:
* `CycleClassDivisorLocalProofsPart1.ccm17_normalized_complexShuffle_evaluation` evaluates the actual relative
  cup lift on `CycleClassDivisorLocalProofsPart1.ccm17_complexShuffleChain` as 1, using representatives of the
  independently normalized factor coclasses.
* The face lemmas and `ccm17_smallShuffleFace_boundary_sum` show that the
  signed shuffle chain is a cycle of the small relative complex;
  `CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass` is its comparison class and
  `CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass_evaluation_cast` pairs the cup product
  with it to 1.

Orientation comparison, independent of the cup product:
* `CycleClassDivisorLocalProofsPart2.ccm17_chainClass` is the class of an explicit relative cycle, with
  naturality `CycleClassDivisorLocalProofsPart2.ccm17_chainClass_map`; `CycleClassDivisorLocalProofsPart2.ccm17_ofSubsetHomotopy` turns one
  continuous family into a homotopy of subset pairs.
* `ccm17_signedFace_boundary_sum` is the face cancellation for any face
  function killing faces that omit a vertex of either factor, and
  `CycleClassDivisorLocalProofsPart2.ccm17_realShuffleChain_cycle` applies it to the real shuffle chain in
  `Fin (2 + n) → ℝ`.
* `ccm17_realShuffle_shift_class`: translating the head coordinates by the
  diagonal vector `CycleClassDivisorLocalProofsPart2.ccm17_headShift n` is a homotopy of pairs from the shift
  support, so the class is unchanged.
* `ccm17_realShuffleChain_shift_projection`: after the shift, only the
  ordered shuffle simplex meets the origin (`ccm17_shiftedShuffle_ne_zero`).
* `ccm17_orderedSimplex_class`: the straight line from the shifted ordered
  simplex to `standardSingularSimplex` avoids the origin on every face
  (`ccm17_orderedLine_ne_zero`, `ccm17_orderedLine_algebra`), so the two
  classes agree through the identity simplex of the standard simplex.
* `ccm17_realShuffle_class` combines these: the signed real shuffle chain
  represents `standardLocalClass ℚ (2 + n)` with coefficient 1.
* `ccm17_complexBlock_coordinates` identifies consecutive real coordinates of
  the block map with concatenation, and `ccm17_shuffleHomologyClass_standard`
  transports the real statement to
    relativeHomologyMap ℚ (2 + q * 2) (ccm17_intersectionPair q)
      (CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q) = _ ▸ standardComplexLocalClass ℚ (q + 1).

The target follows from this comparison, the unit pairing
`CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass_evaluation_cast`, the degree transport
`CycleClassDivisorLocalProofsPart1.ccm17_pairing_degree_cast` and `CycleClassDivisorLocalProofsPart1.ccm17_eq_normalized_pullback`.
-/
theorem ccm17_coordinate_product_aux (q : ℕ) :
    ccm15_relativeCup (TopCat.of (Fin (q + 1) → ℂ))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_zeroSupport (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q)) 2 (2 * q)
      (ccm17_normalClass (TopCat.of (Fin (q + 1) → ℂ)) 1 (ccm17_head q))
      (ccm17_normalClass (TopCat.of (Fin (q + 1) → ℂ)) q (ccm17_tail q)) = ccm17_intersectionClass q := by
  have h : 2 * (q + 1) = 2 + 2 * q := by ring
  have hz : h ▸ relativeHomologyMap ℚ (2 * (q + 1)) (CycleClassDivisorLocalProofsPart1.ccm17_intersectionPairIso q).inv
      (standardComplexLocalClass ℚ (q + 1)) =
      (congrArg (2 + ·) (Nat.mul_comm q 2)) ▸ CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q := by
    have h1 := ccm17_iso_homology_cast (CycleClassDivisorLocalProofsPart1.ccm17_intersectionPairIso q)
      (show 2 * (q + 1) = 2 + q * 2 by ring) (standardComplexLocalClass ℚ (q + 1))
      (CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass q) (by
        rw [CycleClassDivisorLocalProofsPart1.ccm17_intersectionPairIso_hom]
        exact ccm17_shuffleHomologyClass_standard q)
    rw [← h1, ccm17_homology_cast_trans]
  have hev := CycleClassDivisorLocalProofsPart2.ccm17_shuffleHomologyClass_evaluation_cast q
  dsimp only at hev
  rw [← hz, ← CycleClassDivisorLocalProofsPart1.ccm17_pairing_degree_cast h] at hev
  have hu := CycleClassDivisorLocalProofsPart1.ccm17_eq_normalized_pullback (q + 1) (CycleClassDivisorLocalProofsPart1.ccm17_intersectionPairIso q) _ hev
  rw [CycleClassDivisorLocalProofsPart1.ccm17_intersectionPairIso_hom] at hu
  unfold ccm17_intersectionClass
  rw [← hu]
  exact (ccm17_cohomology_cast_cancel h _ _).symm

theorem ccm17_relativeCup_pullback_aux (Y Z : TopCat.{0}) (f : C(Y, Z))
    (S T : Closeds Z) (p q : ℕ)
    (u : RelativeCohomology ℚ (TopPair.ofSubset (S : Set Z)ᶜ) p)
    (v : RelativeCohomology ℚ (TopPair.ofSubset (T : Set Z)ᶜ) q) :
    relativeCohomologyMap ℚ (p + q) (ccm17_preimagePair Y Z f (S ⊓ T))
      (ccm15_relativeCup Z S T p q u v) =
    ccm15_relativeCup Y (S.preimage f.continuous) (T.preimage f.continuous) p q
      (relativeCohomologyMap ℚ p (ccm17_preimagePair Y Z f S) u)
      (relativeCohomologyMap ℚ q (ccm17_preimagePair Y Z f T) v) := by
  obtain ⟨a, rfl⟩ := ((CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv
    ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (S : Set Z)ᶜ)) p).surjective.comp
      (ccm15_relativeDual Z S p).moduleCatHomologyClass_surjective) u
  obtain ⟨b, rfl⟩ := ((CycleClassDivisorLocalProofsPart1.ccm17_dualEquiv
    ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (T : Set Z)ᶜ)) q).surjective.comp
      (ccm15_relativeDual Z T q).moduleCatHomologyClass_surjective) v
  change relativeCohomologyMap ℚ (p + q) _
    (ccm15_relativeCup Z S T p q (CycleClassDivisorLocalProofsPart1.ccm17_dualClass _ p a) (CycleClassDivisorLocalProofsPart1.ccm17_dualClass _ q b)) =
    ccm15_relativeCup Y (S.preimage f.continuous) (T.preimage f.continuous) p q
      (HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap
        ((relativeChainFunctor ℚ).map (ccm17_preimagePair Y Z f S))) p
        (CycleClassDivisorLocalProofsPart1.ccm17_dualClass _ p a))
      (HomologicalComplex.homologyMap (HomologicalComplex.linearDualMap
        ((relativeChainFunctor ℚ).map (ccm17_preimagePair Y Z f T))) q
        (CycleClassDivisorLocalProofsPart1.ccm17_dualClass _ q b))
  rw [CycleClassDivisorLocalProofsPart1.ccm17_relativeCup_class, CycleClassDivisorLocalProofsPart1.ccm17_dualClass_naturality, CycleClassDivisorLocalProofsPart1.ccm17_dualClass_naturality,
    CycleClassDivisorLocalProofsPart1.ccm17_relativeCup_class]
  refine (CycleClassDivisorLocalProofsPart1.ccm17_transport_cycle_naturality Y Z f S T (p + q)
    (ccm15_cycleCup Z S T p q a b)).trans ?_
  congr 2
  apply Subtype.ext
  exact CycleClassDivisorLocalProofsPart1.ccm17_smallCup_pullback Y Z f S T p q a.1 b.1

#print axioms ccm17_relativeCup_pullback_aux

end HodgeLean.Adapters
