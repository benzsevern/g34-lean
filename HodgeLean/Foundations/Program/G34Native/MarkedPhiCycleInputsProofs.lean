module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingUnipotence
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlas
import Mathlib.Topology.UnitInterval
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.BigOperators.Fin
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLoopIdentification
import HodgeLean.Foundations.Program.LimitMixedHodgeTateVHS

@[expose] public section

noncomputable section
open CategoryTheory Set
open scoped Matrix UpperHalfPlane
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

/-- An open cover of the image of a path contains all the successive subpaths of
some monotone subdivision of its parameter interval.
Source: Mathlib, `exists_monotone_Icc_subset_open_cover_unitInterval` and
`Path.range_subpath`. -/
theorem exists_chart_subpaths
    {B I : Type*} [TopologicalSpace B] {b d : B} (p : Path b d)
    (U : I → TopologicalSpace.Opens B) (hcover : ∀ u, ∃ i, p u ∈ U i) :
    ∃ t : ℕ → unitInterval, t 0 = 0 ∧ Monotone t ∧
      (∃ N : ℕ, ∀ k ≥ N, t k = 1) ∧
      ∀ k : ℕ, ∃ i, ∀ u, p.subpath (t k) (t (k + 1)) u ∈ U i := by
  obtain ⟨t, ht, hmono, hlast, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i ↦ p ⁻¹' (U i : Set B)) (fun i ↦ (U i).isOpen.preimage p.continuous)
      (fun u _ ↦ Set.mem_iUnion.mpr (hcover u))
  refine ⟨t, ht, hmono, hlast, fun k ↦ ?_⟩
  obtain ⟨i, hi⟩ := hsub k
  refine ⟨i, fun u ↦ ?_⟩
  have hu : p.subpath (t k) (t (k + 1)) u ∈ p '' Set.Icc (t k) (t (k + 1)) := by
    rw [← Set.uIcc_of_le (hmono (Nat.le_succ _)), ← Path.range_subpath]
    exact Set.mem_range_self u
  obtain ⟨v, hv, he⟩ := hu
  rw [← he]
  exact hi hv

#print axioms exists_chart_subpaths

set_option maxHeartbeats 400000 in
theorem path_mem_multiplicativeClosure_of_open_cover_aux
    {B I : Type*} [TopologicalSpace B] (U : I → TopologicalSpace.Opens B)
    (hcover : ∀ b : B, ∃ i, b ∈ U i)
    (piece : MorphismProperty (FundamentalGroupoid B))
    (hchart : ∀ {b d : B} (p : Path b d),
      (∃ i, ∀ t, p t ∈ U i) →
        piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from
          Path.Homotopic.Quotient.mk p)) :
    ∀ {b d : B} (p : Path.Homotopic.Quotient b d),
      piece.multiplicativeClosure
        (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) := by
  intro b d q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨t, ht, _, ⟨N, hN⟩, hsub⟩ :=
      exists_chart_subpaths p U (fun u ↦ hcover (p u))
    have segment (k : ℕ) : piece
        (show FundamentalGroupoid.mk (p (t k)) ⟶ FundamentalGroupoid.mk (p (t (k + 1)))
          from Path.Homotopic.Quotient.mk (p.subpath (t k) (t (k + 1)))) :=
      hchart _ (hsub k)
    have chain (k : ℕ) : piece.multiplicativeClosure
        (show FundamentalGroupoid.mk (p 0) ⟶ FundamentalGroupoid.mk (p (t k))
          from Path.Homotopic.Quotient.mk (p.subpath 0 (t k))) := by
      induction k with
      | zero =>
        rw [ht, Path.subpath_self]
        exact MorphismProperty.multiplicativeClosure.id _
      | succ k ih =>
        have h := MorphismProperty.multiplicativeClosure.comp_of _ _ ih (segment k)
        have he := Path.Homotopic.mk_subpath_trans_mk_subpath p 0 (t k) (t (k + 1))
        exact he ▸ h
    have hf := chain N
    rw [hN N le_rfl, Path.subpath_zero_one] at hf
    have cast_mem {a a' z z' : B} (r : Path a z) (ha : a' = a) (hz : z' = z)
        (hr : piece.multiplicativeClosure
          (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk z from
            Path.Homotopic.Quotient.mk r)) :
        piece.multiplicativeClosure
          (show FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk z' from
            Path.Homotopic.Quotient.mk (r.cast ha hz)) := by
      subst a'
      subst z'
      exact hr
    have hcast := cast_mem _ p.source.symm p.target.symm hf
    exact hcast

set_option maxHeartbeats 400000 in
/-- Explicit signed phase normalization, retaining the based and torus evaluation laws.
Source: G34 v1.5, Lemma 8.2 and Appendix A; `marked_plumbing_neighborhood`. -/
def markedPhiReferenceTorusPowerMap
    (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ) (rev : Bool) :
    {f : C(boundary_punctured 17,
        {q : marked_plumbing_neighborhood // ∀ k, q.val k ≠ 0}) //
      f (boundary_cover 17 z₀) = marked_plumbing_basepoint ∧
      ∀ (b : boundary_punctured 17),
        (∀ k : Fin 17, ‖b.val k‖ = ‖(boundary_cover 17 z₀).val k‖) →
        ∀ k : Fin 17,
          (f b).val.val k =
            (let u := b.val k / (boundary_cover 17 z₀).val k
             if rev then starRingEnd ℂ u else u) ^ c k} := by
  let b₀ := boundary_cover 17 z₀
  have hne (b : boundary_punctured 17) (k : Fin 17) : b.val k ≠ 0 :=
    norm_pos_iff.mp ((show b.val k ∈ e1_punctured from b.property k).1)
  let ratio (b : boundary_punctured 17) (k : Fin 17) := b.val k / b₀.val k
  have hn (b : boundary_punctured 17) (k : Fin 17) : ratio b k ≠ 0 :=
    div_ne_zero (hne b k) (hne b₀ k)
  let phase (b : boundary_punctured 17) (k : Fin 17) :=
    ratio b k / (‖ratio b k‖ : ℂ)
  have hphase (b : boundary_punctured 17) (k : Fin 17) : ‖phase b k‖ = 1 := by
    change ‖ratio b k / (‖ratio b k‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hn b k))]
  let q (b : boundary_punctured 17) (k : Fin 17) :=
    (if rev then starRingEnd ℂ (phase b k) else phase b k) ^ c k
  have hq (b : boundary_punctured 17) (k : Fin 17) : ‖q b k‖ = 1 := by
    cases rev <;> simp only [q, Bool.false_eq_true, ↓reduceIte, norm_pow,
      Complex.norm_conj, hphase, one_pow]
  have hcont (k : Fin 17) : Continuous (phase · k) := by
    have hr : Continuous (ratio · k) :=
      ((continuous_apply k).comp continuous_subtype_val).div_const _
    exact hr.div (Complex.continuous_ofReal.comp hr.norm) (fun b ↦
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn b k)))
  have hqc : Continuous q := continuous_pi fun k ↦ by
    cases rev
    · exact (hcont k).pow _
    · exact (Complex.continuous_conj.comp (hcont k)).pow _
  have hm (b : boundary_punctured 17) : q b ∈ marked_plumbing_neighborhood := by
    apply Set.mem_iInter.mpr
    intro k
    change ‖q b k‖ < (1001 / 1000 : ℝ)
    rw [hq]
    norm_num
  have hqne (b : boundary_punctured 17) (k : Fin 17) : q b k ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hq]; exact one_ne_zero)
  refine ⟨⟨fun b ↦ ⟨⟨q b, hm b⟩, hqne b⟩, (hqc.subtype_mk hm).subtype_mk _⟩, ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    funext k
    change q b₀ k = 1
    have he : phase b₀ k = 1 := by
      change ratio b₀ k / (‖ratio b₀ k‖ : ℂ) = 1
      have hr : ratio b₀ k = 1 := div_self (hne b₀ k)
      rw [hr, norm_one, Complex.ofReal_one, div_one]
    cases rev <;> simp only [q, Bool.false_eq_true, ↓reduceIte, he, map_one, one_pow]
  · intro b hb k
    change q b k = (if rev then starRingEnd ℂ (ratio b k) else ratio b k) ^ c k
    have he : phase b k = ratio b k := by
      have hr : ‖ratio b k‖ = 1 := by
        change ‖b.val k / b₀.val k‖ = 1
        rw [norm_div, hb k, div_self (norm_ne_zero_iff.mpr (hne b₀ k))]
      change ratio b k / (‖ratio b k‖ : ℂ) = ratio b k
      rw [hr, Complex.ofReal_one, div_one]
    simp only [q, he]

set_option maxHeartbeats 400000 in
theorem marked_plumbing_reference_torus_power_map_aux
    (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ) (rev : Bool) :
    ∃ (f : C(boundary_punctured 17,
        {q : marked_plumbing_neighborhood // ∀ k, q.val k ≠ 0})),
      f (boundary_cover 17 z₀) = marked_plumbing_basepoint ∧
      ∀ (b : boundary_punctured 17),
        (∀ k : Fin 17, ‖b.val k‖ = ‖(boundary_cover 17 z₀).val k‖) →
        ∀ k : Fin 17,
          (f b).val.val k =
            (let u := b.val k / (boundary_cover 17 z₀).val k
             if rev then starRingEnd ℂ u else u) ^ c k :=
  ⟨(markedPhiReferenceTorusPowerMap z₀ c rev).val,
    (markedPhiReferenceTorusPowerMap z₀ c rev).property⟩

#print axioms markedPhiReferenceTorusPowerMap

open LimitMixedHodgeTate in
private theorem discWindingInjective (b : e1_punctured) :
    Function.Injective (LimitMixedHodgeTate.winding (b := b) (b' := b)) := by
  intro γ δ h
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk q => ?_
  let start : expP ⁻¹' {incl b} := ⟨Complex.log b, log_mem b⟩
  let half : Set ℂ := {z | z.re < 0}
  have hlog : Complex.log b ∈ half := by
    change (Complex.log b).re < 0
    rw [← Real.exp_lt_one_iff, ← Complex.norm_exp, Complex.exp_log (coe_ne_zero b)]
    exact (mem_punctured b).2
  letI : ContractibleSpace half :=
    (convex_halfSpace_lt Complex.reLm.isLinear 0).contractibleSpace ⟨_, hlog⟩
  let expDisc : C(half, e1_punctured) :=
    ⟨fun z ↦ ⟨Complex.exp z, norm_pos_iff.mpr (Complex.exp_ne_zero _),
      by rw [Complex.norm_exp, Real.exp_lt_one_iff]; exact z.property⟩,
      (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _⟩
  let endpoint (r : Path b b) : half :=
    ⟨liftEnd (.mk r), by
      change (liftEnd (.mk r)).re < 0
      rw [← Real.exp_lt_one_iff, ← Complex.norm_exp, exp_liftEnd]
      exact (mem_punctured b).2⟩
  have hstart : b = expDisc ⟨Complex.log b, hlog⟩ :=
    Subtype.ext (Complex.exp_log (coe_ne_zero b)).symm
  have hend (r : Path b b) : b = expDisc (endpoint r) :=
    Subtype.ext (exp_liftEnd (.mk r)).symm
  have lift (r : Path b b) : ∃ R : Path (⟨Complex.log b, hlog⟩ : half) (endpoint r),
      (R.map expDisc.continuous).cast hstart (hend r) = r := by
    let r' := r.map incl.continuous
    have h0 : r' 0 = expP start := r'.source.trans start.property.symm
    let R := cov.liftPath r' start h0
    have hR (t : unitInterval) : Complex.exp (R t) = (r t : ℂ) :=
      congrArg Subtype.val (congrFun (cov.liftPath_lifts r' start h0) t)
    have hhalf (t : unitInterval) : R t ∈ half := by
      change (R t).re < 0
      rw [← Real.exp_lt_one_iff, ← Complex.norm_exp, hR]
      exact (mem_punctured (r t)).2
    refine ⟨⟨⟨fun t ↦ ⟨R t, hhalf t⟩, R.continuous.subtype_mk _⟩, ?_, ?_⟩, ?_⟩
    · exact Subtype.ext (cov.liftPath_zero r' start h0)
    · exact Subtype.ext (cov.coe_monodromy_mk r' start).symm
    · apply Path.ext
      funext t
      exact Subtype.ext (hR t)
  obtain ⟨P, hP⟩ := lift p
  obtain ⟨Q, hQ⟩ := lift q
  have he : endpoint p = endpoint q := by
    apply Subtype.ext
    change liftEnd (.mk p) = liftEnd (.mk q)
    rw [liftEnd_eq, liftEnd_eq, h]
  have hh := SimplyConnectedSpace.paths_homotopic P (Q.cast rfl he)
  have hm := (hh.map expDisc).pathCast hstart (hend p)
  have hQ' : ((Q.cast rfl he).map expDisc.continuous).cast hstart (hend p) = q := by
    apply Path.ext
    funext t
    exact congrArg (fun r : Path b b ↦ r t) hQ
  rw [hP, hQ'] at hm
  exact Quotient.sound hm

private def discWinding (b : e1_punctured) :
    FundamentalGroup e1_punctured b →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (LimitMixedHodgeTate.winding (FundamentalGroup.toPath g))
  map_one' := LimitMixedHodgeTate.winding_refl b
  map_mul' g h := by
    change LimitMixedHodgeTate.winding ((FundamentalGroup.toPath h).trans
      (FundamentalGroup.toPath g)) =
        LimitMixedHodgeTate.winding (FundamentalGroup.toPath g) +
          LimitMixedHodgeTate.winding (FundamentalGroup.toPath h)
    rw [LimitMixedHodgeTate.winding_trans]
    exact add_comm _ _

private theorem boundaryMeridiansGenerate (n : ℕ) (z₀ : Fin n → ℍ) :
    Subgroup.closure (Set.range (fun j : Fin n ↦ FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)))) = ⊤ ∧
    ∀ g h : FundamentalGroup (boundary_punctured n) (boundary_cover n z₀), g * h = h * g := by
  classical
  let b := boundary_cover n z₀
  let X := FundamentalGroup (boundary_punctured n) b
  let m (j : Fin n) : X := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))
  let F := FundamentalGroup.map (boundary_punctured_product n) b
  let coord (j : Fin n) : X →* FundamentalGroup e1_punctured (e1_cover (z₀ j)) :=
    (FundamentalGroup.map ⟨_, continuous_apply j⟩ _).comp F
  let wind (j : Fin n) := (discWinding (e1_cover (z₀ j))).comp (coord j)
  have hm (k j : Fin n) : wind k (m j) =
      if k = j then Multiplicative.ofAdd 1 else 1 := by
    change Multiplicative.ofAdd (LimitMixedHodgeTate.winding
      (Path.Homotopic.proj k ((Path.Homotopic.Quotient.mk (boundary_loop z₀ j)).map
        (boundary_punctured_product n)))) = _
    have hproj := congrArg (Path.Homotopic.proj k) (boundary_loop_product n z₀ j)
    rw [hproj]
    have hcoord : Path.Homotopic.proj k (boundary_coordinateLoop
        (fun i ↦ e1_cover (z₀ i))
        (fun i ↦ Path.Homotopic.Quotient.mk (e1_loop (z₀ i))) j) =
        if k = j then Path.Homotopic.Quotient.mk (e1_loop (z₀ k)) else
          𝟙 (FundamentalGroupoid.mk (e1_cover (z₀ k))) := by
      unfold boundary_coordinateLoop
      rw [Path.Homotopic.proj_pi]
      split_ifs <;> rfl
    refine (congrArg (fun p : Path.Homotopic.Quotient (e1_cover (z₀ k))
      (e1_cover (z₀ k)) ↦ Multiplicative.ofAdd (LimitMixedHodgeTate.winding p)) hcoord).trans ?_
    split_ifs
    · exact congrArg Multiplicative.ofAdd (LimitMixedHodgeTate.winding_loop _)
    · exact congrArg Multiplicative.ofAdd (LimitMixedHodgeTate.winding_refl _)
  have hinj (g h : X) (he : ∀ k, wind k g = wind k h) : g = h := by
    have hp : FundamentalGroup.toPath (F g) = FundamentalGroup.toPath (F h) := by
      rw [← Path.Homotopic.pi_proj (FundamentalGroup.toPath (F g)),
        ← Path.Homotopic.pi_proj (FundamentalGroup.toPath (F h))]
      apply congrArg Path.Homotopic.pi
      funext k
      exact discWindingInjective _ (he k)
    let inv : C((Fin n → e1_punctured), boundary_punctured n) :=
      ⟨(boundary_punctured_homeomorph n).symm,
        (boundary_punctured_homeomorph n).symm.continuous⟩
    have hinv : ∀ q : Path.Homotopic.Quotient b b, (q.map (boundary_punctured_product n)).map
        inv = q := by
      intro q
      induction q using Path.Homotopic.Quotient.ind with
      | mk p =>
        apply congrArg Path.Homotopic.Quotient.mk
        apply Path.ext
        funext t
        rfl
    apply CategoryTheory.End.ext
    exact (hinv (FundamentalGroup.toPath g)).symm.trans
      ((congrArg (fun q ↦ q.map inv) hp).trans (hinv (FundamentalGroup.toPath h)))
  refine ⟨?_, ?_⟩
  swap
  · intro g h
    apply hinj
    intro k
    rw [map_mul, map_mul, mul_comm]
  apply top_unique
  intro g _
  let powers := List.ofFn fun j ↦ m j ^ (wind j g).toAdd
  have hp (k : Fin n) : wind k powers.prod = wind k g := by
    rw [map_list_prod, show powers = List.ofFn (fun j ↦ m j ^ (wind j g).toAdd) from rfl,
      List.map_ofFn]
    have hh : (wind k ∘ fun j ↦ m j ^ (wind j g).toAdd) =
        fun j ↦ if k = j then wind k g else 1 := by
      funext j
      rw [Function.comp_apply, map_zpow, hm]
      by_cases e : k = j
      · subst j
        simp only [ite_true]
        change Multiplicative.ofAdd ((wind k g).toAdd • (1 : ℤ)) = wind k g
        rw [zsmul_eq_mul, mul_one]
        rfl
      · simp only [e, if_false, one_zpow]
    rw [hh, List.prod_ofFn]
    simp only [Finset.prod_ite_eq, Finset.mem_univ, if_true]
  have he : powers.prod = g := hinj _ _ hp
  rw [← he]
  change powers.prod ∈ Subgroup.closure (Set.range m)
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact (Subgroup.closure (Set.range m)).zpow_mem
    (Subgroup.subset_closure (Set.mem_range_self j)) _

set_option maxHeartbeats 400000 in
theorem boundary_based_matrix_action_of_meridians_aux
    {G I K : Type} [Group G] [Fintype I] [DecidableEq I] [Field K] [Algebra ℚ K]
    (n : ℕ) (z₀ : Fin n → ℍ) (L : d1_LocalSystem (boundary_punctured n))
    (β : FundamentalGroup (boundary_punctured n) (boundary_cover n z₀) →* G)
    (R : G →* Matrix I I K)
    (e : L.fiber (boundary_cover n z₀) ≃ₗ[ℚ] (I → K))
    (hmeridian : ∀ j x,
      e (L.transport (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)) x) =
        Matrix.toLin' (R (β (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))))⁻¹) (e x)) :
    ∀ (g : FundamentalGroup (boundary_punctured n) (boundary_cover n z₀)) x,
      e (L.transport (FundamentalGroup.toPath g) x) =
        Matrix.toLin' (R (β g)⁻¹) (e x) := by
  let b := boundary_cover n z₀
  let X := FundamentalGroup (boundary_punctured n) b
  let matrixAction : X → Matrix I I K := fun g ↦ R (β g)⁻¹
  have hA (g h : X) : matrixAction (g * h) = matrixAction g * matrixAction h := by
    have hc : Commute (β g) (β h) := by
      have hgh := (boundaryMeridiansGenerate n z₀).2 g h
      exact (map_mul β g h).symm.trans ((congrArg β hgh).trans (map_mul β h g))
    change R (β (g * h))⁻¹ = _
    rw [map_mul, mul_inv_rev, (hc.inv_inv).eq.symm, map_mul]
  let actual : X →* Module.End ℚ (I → K) :=
    e.conjRingEquiv.toMonoidHom.comp
      ((ModuleCat.endRingEquiv (L.functor.obj (FundamentalGroupoid.mk b))).toMonoidHom.comp
        (L.functor.mapEnd (FundamentalGroupoid.mk b)))
  let model : X →* Module.End ℚ (I → K) := {
    toFun := fun g ↦ (Matrix.toLin' (matrixAction g)).restrictScalars ℚ
    map_one' := by
      apply LinearMap.ext
      intro v
      change Matrix.toLin' (R (β 1)⁻¹) v = v
      rw [map_one, inv_one, map_one, Matrix.toLin'_one, LinearMap.id_apply]
    map_mul' := fun g h ↦ LinearMap.ext fun v ↦
      (congrArg (fun M ↦ Matrix.toLin' M v) (hA g h)).trans
        (Matrix.toLin'_mul_apply (matrixAction g) (matrixAction h) v) }
  have compare (g : X) (x : L.fiber b) :
      actual g (e x) = e (L.transport (FundamentalGroup.toPath g) x) := by
    change e (L.transport (FundamentalGroup.toPath g) (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have hEq : actual = model := by
    apply MonoidHom.eq_of_eqOn_dense (boundaryMeridiansGenerate n z₀).1
    rintro g ⟨j, rfl⟩
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [compare]
    exact hmeridian j x
  intro g x
  rw [← compare, hEq]
  rfl

end HodgeLean.Foundations.Program.G34Native
