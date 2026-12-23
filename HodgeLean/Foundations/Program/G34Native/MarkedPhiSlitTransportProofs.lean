module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportDefs
public import Mathlib.CategoryTheory.MorphismProperty.Composition
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProductCover
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle

@[expose] public section

noncomputable section
open CategoryTheory
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

theorem path_comparison_of_chart_pieces_aux
    {B C : Type*} [TopologicalSpace B] [Category C]
    (L M : FundamentalGroupoid B ⥤ C)
    (piece : MorphismProperty (FundamentalGroupoid B))
    (F : ∀ b : B, M.obj (FundamentalGroupoid.mk b) ⟶ L.obj (FundamentalGroupoid.mk b))
    (Cycle : B → C)
    (cycles : ∀ b, Cycle b ⟶ M.obj (FundamentalGroupoid.mk b))
    (hspan : ∀ b, Epi (cycles b))
    (hpiece : ∀ (b d : B) (p : Path.Homotopic.Quotient b d),
      piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) →
      let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
      cycles b ≫ (F b ≫ L.map a) = cycles b ≫ (M.map a ≫ F d))
    {b d : B} (p : Path.Homotopic.Quotient b d) (hp : piece.multiplicativeClosure
      (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p)) :
    let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
    F b ≫ L.map a = M.map a ≫ F d := by
  have generator {x y : FundamentalGroupoid B} (a : x ⟶ y) (ha : piece a) :
      F x.as ≫ L.map a = M.map a ≫ F y.as := by
    letI := hspan x.as
    exact (cancel_epi (cycles x.as)).mp (hpiece x.as y.as a ha)
  have closure {x y : FundamentalGroupoid B} (a : x ⟶ y)
      (ha : piece.multiplicativeClosure a) :
      F x.as ≫ L.map a = M.map a ≫ F y.as := by
    induction ha with
    | of a ha => exact generator a ha
    | id x =>
      change F x.as ≫ L.map (𝟙 x) = M.map (𝟙 x) ≫ F x.as
      rw [L.map_id, M.map_id, Category.comp_id, Category.id_comp]
    | comp_of a b _ hb ih =>
      rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ih, Category.assoc,
        generator b hb, Category.assoc]
  exact closure p hp

theorem marked_plumbing_positive_matrix_of_cycles_aux
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ι : ParabolicK →+* K)
    (mark : (Fin 4 ⊕ Fin 4 → K) ≃ₗ[K] V)
    (A : Fin 17 → V →ₗ[K] V)
    (hfixed : ∀ j i, A j (mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inl i))) =
      mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inl i)))
    (hslide : ∀ j i, A j (mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inr i))) -
      mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inr i)) =
      ∑ k : Fin 4, ι (g34b_X j k i) • mark (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inl k))) :
    ∀ j (x : Fin 4 ⊕ Fin 4 → K),
      mark.symm (A j (mark x)) =
        x + Sum.elim (Matrix.toLin' ((g34b_X j).map ι) (x ∘ Sum.inr)) 0 := by
  intro j x
  let N : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) K :=
    Matrix.fromBlocks 0 ((g34b_X j).map ι) 0 0
  have hN (v : Fin 4 ⊕ Fin 4 → K) :
      Matrix.toLin' N v =
        Sum.elim (Matrix.toLin' ((g34b_X j).map ι) (v ∘ Sum.inr)) 0 := by
    simp only [N, Matrix.toLin'_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
      zero_add, add_zero]
  have hleft (i : Fin 4) :
      (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inl i)) ∘ Sum.inr = 0 := by
    funext k
    simp [Pi.basisFun_apply, Pi.single_apply]
  have hright (i : Fin 4) :
      (Pi.basisFun K (Fin 4 ⊕ Fin 4) (Sum.inr i)) ∘ Sum.inr = Pi.single i 1 := by
    funext k
    by_cases h : k = i <;> simp [Pi.basisFun_apply, Pi.single_apply, h]
  have hmap :
      (A j).comp mark.toLinearMap =
        mark.toLinearMap.comp (LinearMap.id + Matrix.toLin' N) := by
    apply (Pi.basisFun K (Fin 4 ⊕ Fin 4)).ext
    intro i
    change A j (mark (Pi.basisFun K _ i)) =
      mark (Pi.basisFun K _ i + Matrix.toLin' N (Pi.basisFun K _ i))
    cases i with
    | inl i =>
      rw [hN, hleft, map_zero]
      have hz : (Sum.elim (0 : Fin 4 → K) (0 : Fin 4 → K)) = 0 := by
        funext k
        cases k <;> rfl
      rw [hz, add_zero]
      exact hfixed j i
    | inr i =>
      rw [hN, hright, Matrix.toLin'_apply, Matrix.mulVec_single_one, map_add]
      rw [add_comm]
      apply sub_eq_iff_eq_add.mp
      rw [hslide]
      simp only [← map_smul, ← map_sum]
      apply congrArg mark
      funext k
      cases k with
      | inl k =>
        simp [Matrix.col_apply, Pi.basisFun_apply, Pi.single_apply, Finset.sum_ite_eq', eq_comm]
      | inr k => simp [Pi.basisFun_apply, Pi.single_apply]
  have hx := LinearMap.congr_fun hmap x
  change A j (mark x) = mark (x + Matrix.toLin' N x) at hx
  rw [hx, mark.symm_apply_apply, hN]

namespace MarkedPhiSlitTransportProofs

private abbrev Plumbing := {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}
private abbrev Angle := AddCircle (2 * Real.pi)

private def circleInclusion (j : Fin 17) : C(Angle, Plumbing) := by
  let q (θ : Angle) (k : Fin 17) : ℂ :=
    if k = j then (AddCircle.homeomorphCircle' θ : ℂ) else 1
  have hn (θ : Angle) (k : Fin 17) : ‖q θ k‖ = 1 := by
    by_cases h : k = j <;> simp only [q, h, if_true, if_false, Circle.norm_coe, norm_one]
  refine ⟨fun θ ↦ ⟨⟨q θ, ?_⟩, fun k ↦ norm_pos_iff.mp ((hn θ k).symm ▸ zero_lt_one)⟩, ?_⟩
  · apply Set.mem_iInter.mpr
    intro k
    change ‖q θ k‖ < (1001 / 1000 : ℝ)
    rw [hn]
    norm_num
  · refine (continuous_pi fun k ↦ ?_).subtype_mk _ |>.subtype_mk _
    change Continuous (fun θ : Angle ↦ q θ k)
    by_cases h : k = j
    · simp only [q, h, if_true]
      exact (continuous_subtype_val : Continuous (fun z : Circle ↦ (z : ℂ))).comp
        AddCircle.homeomorphCircle'.continuous
    · simp only [q, h, if_false]
      exact continuous_const

private theorem circleInclusion_base (j : Fin 17) :
    circleInclusion j (0 : Angle) = marked_plumbing_basepoint := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change (if k = j then (AddCircle.homeomorphCircle' ((0 : ℝ) : Angle) : ℂ) else 1) = 1
  rw [AddCircle.homeomorphCircle'_apply_mk, Circle.exp_zero, Circle.coe_one, ite_self]

private def circleTurn (n : ℤ) : Path (0 : Angle) 0 :=
  AddCircle.zsmulLoop (2 * Real.pi) 0 n

private def turnClass (n : ℤ) : FundamentalGroup Angle 0 :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleTurn n))

private theorem winding_turn (n : ℤ) :
    letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    AddCircle.windingNumberIso (0 : Angle) (turnClass n) = Multiplicative.ofAdd n := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  exact congrArg Multiplicative.ofAdd (AddCircle.windingNumber_zsmulLoop (p := 2 * Real.pi) 0 n)

private theorem turnClass_signed (rev : Bool) (n : ℕ) :
    turnClass (if rev then -(n : ℤ) else n) =
      (if rev then (turnClass 1)⁻¹ else turnClass 1) ^ n := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  apply (AddCircle.windingNumberIso (0 : Angle)).injective
  rw [map_pow, winding_turn]
  apply Multiplicative.toAdd.injective
  cases rev <;> simp only [Bool.false_eq_true, if_false, if_true, map_inv, winding_turn,
    toAdd_pow, toAdd_inv, toAdd_ofAdd,
    nsmul_eq_mul, mul_one, mul_neg]

private theorem circleInclusion_turn (j k : Fin 17) (n : ℤ) (t : unitInterval) :
    (circleInclusion j (circleTurn n t)).val.val k =
      if k = j then Complex.exp (((n • ((t : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I)
      else 1 := by
  let a : ℝ := n • ((t : ℝ) * (2 * Real.pi))
  change (if k = j then (AddCircle.homeomorphCircle' ((a + 0 : ℝ) : Angle) : ℂ) else 1) =
    (if k = j then Complex.exp ((a : ℂ) * Complex.I) else 1)
  rw [add_zero, AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp]

private theorem mapOfEq_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (h : f x = y) (p : Path x x) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((p.map f.continuous).cast h.symm h.symm)) := by
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.mk_cast]

private theorem positiveClass (j : Fin 17) :
    FundamentalGroup.mapOfEq (circleInclusion j) (circleInclusion_base j) (turnClass 1) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (marked_plumbing_positiveLoop j)) := by
  unfold turnClass
  rw [mapOfEq_path]
  apply congrArg FundamentalGroup.fromPath
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change (circleInclusion j (circleTurn 1 t)).val.val k = _
  rw [circleInclusion_turn, one_zsmul] <;> rfl

private def straightLift (z₀ : Fin 17 → ℍ) (j : Fin 17) :
    Path z₀ (boundary_polydiscDeck j z₀) where
  toFun t := Function.update z₀ j ((t : ℝ) +ᵥ z₀ j)
  continuous_toFun := by
    apply continuous_pi
    intro k
    by_cases h : k = j
    · subst k
      simp only [Function.update_self]
      apply UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
      simp only [Function.comp_def, UpperHalfPlane.coe_vadd]
      fun_prop
    · simp only [Function.update_of_ne h]
      exact continuous_const
  source' := by
    change Function.update z₀ j ((0 : ℝ) +ᵥ z₀ j) = z₀
    rw [zero_vadd, Function.update_eq_self]
  target' := rfl

private theorem straightCoverValue (z₀ : Fin 17 → ℍ) (j k : Fin 17) (t : unitInterval) :
    (boundary_cover 17 (straightLift z₀ j t)).val k =
      (if k = j then Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) else 1) *
        (boundary_cover 17 z₀).val k := by
  change (e1_cover (Function.update z₀ j ((t : ℝ) +ᵥ z₀ j) k) : ℂ) =
    _ * (e1_cover (z₀ k) : ℂ)
  by_cases h : k = j
  · subst k
    simp only [Function.update_self, if_true]
    change Complex.exp (2 * Real.pi * Complex.I * ↑((t : ℝ) +ᵥ z₀ j) / (1 : ℂ)) =
      _ * Complex.exp (2 * Real.pi * Complex.I * (z₀ j : ℂ) / (1 : ℂ))
    rw [UpperHalfPlane.coe_vadd, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp only [Function.update_of_ne h, h, if_false, one_mul]

private theorem signedClass
    (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ) (rev : Bool)
    (f : C(boundary_punctured 17, Plumbing))
    (hbase : f (boundary_cover 17 z₀) = marked_plumbing_basepoint)
    (hpower : ∀ (b : boundary_punctured 17),
      (∀ k : Fin 17, ‖b.val k‖ = ‖(boundary_cover 17 z₀).val k‖) →
      ∀ k : Fin 17, (f b).val.val k =
        (let u := b.val k / (boundary_cover 17 z₀).val k
         if rev then starRingEnd ℂ u else u) ^ c k)
    (j : Fin 17) :
    FundamentalGroup.mapOfEq f hbase
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))) =
    FundamentalGroup.mapOfEq (circleInclusion j) (circleInclusion_base j)
      (turnClass (if rev then -(c j : ℤ) else c j)) := by
  let p := ((straightLift z₀ j).map (boundary_cover 17).continuous).cast
    rfl (boundary_cover_deck j z₀).symm
  letI := boundary_productCover_simplyConnected (Fin 17)
  have hh : Path.Homotopic (boundary_loop z₀ j) p :=
    ((SimplyConnectedSpace.paths_homotopic _ (straightLift z₀ j)).map (boundary_cover 17)).pathCast
      rfl (boundary_cover_deck j z₀).symm
  rw [show Path.Homotopic.Quotient.mk (boundary_loop z₀ j) =
    Path.Homotopic.Quotient.mk p from Quotient.sound hh]
  unfold turnClass
  rw [mapOfEq_path, mapOfEq_path]
  apply congrArg FundamentalGroup.fromPath
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change (f (boundary_cover 17 (straightLift z₀ j t))).val.val k =
    (circleInclusion j (circleTurn _ t)).val.val k
  have ht (l : Fin 17) : ‖(boundary_cover 17 (straightLift z₀ j t)).val l‖ =
      ‖(boundary_cover 17 z₀).val l‖ := by
    rw [straightCoverValue, norm_mul]
    split
    · rw [Complex.norm_exp_ofReal_mul_I, one_mul]
    · rw [norm_one, one_mul]
  have hn : (boundary_cover 17 z₀).val k ≠ 0 :=
    norm_pos_iff.mp ((boundary_cover 17 z₀).property k).1
  rw [hpower _ ht, circleInclusion_turn]
  dsimp only
  rw [straightCoverValue, mul_div_cancel_right₀ _ hn]
  by_cases hk : k = j
  · subst k
    cases rev <;> simp only [if_true, Bool.false_eq_true, if_false, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_nat_mul, zsmul_eq_mul,
      Int.cast_natCast, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_neg] <;> congr 1 <;> ring
  · cases rev <;> simp only [hk, if_false, if_true, Bool.false_eq_true, map_one, one_pow]

private def circleProjection (j : Fin 17) : C(Plumbing, Angle) := by
  let value (q : Plumbing) : ℂ := q.val.val j
  have hvalue : Continuous value :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hn (q : Plumbing) : (‖value q‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (q.property j))
  let unit (q : Plumbing) : Circle :=
    ⟨value q / (‖value q‖ : ℂ), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (q.property j))]⟩
  exact ⟨fun q ↦ AddCircle.homeomorphCircle'.symm (unit q),
    AddCircle.homeomorphCircle'.symm.continuous.comp
      ((hvalue.div (Complex.continuous_ofReal.comp hvalue.norm) hn).subtype_mk _)⟩

private theorem circleProjection_inclusion (j : Fin 17) (θ : Angle) :
    circleProjection j (circleInclusion j θ) = θ := by
  apply AddCircle.homeomorphCircle'.injective
  change AddCircle.homeomorphCircle' (AddCircle.homeomorphCircle'.symm _) = _
  refine (AddCircle.homeomorphCircle'.apply_symm_apply _).trans ?_
  apply Subtype.ext
  let u : Circle := AddCircle.homeomorphCircle' θ
  change (if j = j then (u : ℂ) else 1) /
    (‖if j = j then (u : ℂ) else 1‖ : ℂ) = (u : ℂ)
  rw [if_pos rfl, Circle.norm_coe, Complex.ofReal_one, div_one]

private theorem circleProjection_base (j : Fin 17) :
    circleProjection j marked_plumbing_basepoint = 0 :=
  (congrArg (circleProjection j) (circleInclusion_base j)).symm.trans
    (circleProjection_inclusion j 0)

private theorem projectTurn (j : Fin 17) (n : ℤ) :
    FundamentalGroup.mapOfEq (circleProjection j) (circleProjection_base j)
      (FundamentalGroup.mapOfEq (circleInclusion j) (circleInclusion_base j) (turnClass n)) =
    turnClass n := by
  unfold turnClass
  rw [mapOfEq_path, mapOfEq_path]
  apply congrArg FundamentalGroup.fromPath
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact circleProjection_inclusion j (circleTurn n t)

/-- Projection to the selected plumbing coordinate distinguishes the two signs of a nonzero turn.
Source: Mathlib `AddCircle.windingNumber_zsmulLoop`. -/
theorem reversedChartDiffers
    (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ)
    (f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
    (hbase : f (boundary_cover 17 z₀) = marked_plumbing_basepoint)
    (hpower : ∀ (b : boundary_punctured 17),
      (∀ k : Fin 17, ‖b.val k‖ = ‖(boundary_cover 17 z₀).val k‖) →
      ∀ k : Fin 17,
        (f b).val.val k = (starRingEnd ℂ (b.val k / (boundary_cover 17 z₀).val k)) ^ c k)
    (j : Fin 17) (hj : 0 < c j) :
    FundamentalGroup.mapOfEq f hbase
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))) ≠
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (marked_plumbing_positiveLoop j)) ^ c j := by
  intro heq
  have hp := congrArg (FundamentalGroup.mapOfEq (circleProjection j) (circleProjection_base j)) heq
  rw [signedClass z₀ c true f hbase hpower j, projectTurn, ← positiveClass,
    ← map_pow, show turnClass 1 ^ c j = turnClass (c j : ℤ) from
      (turnClass_signed false (c j)).symm, projectTurn] at hp
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hw := congrArg (AddCircle.windingNumberIso (0 : Angle)) hp
  rw [winding_turn, winding_turn] at hw
  have hi : -(c j : ℤ) = (c j : ℤ) := congrArg Multiplicative.toAdd hw
  omega

end MarkedPhiSlitTransportProofs

theorem marked_plumbing_signed_meridian_aux
    (z₀ : Fin 17 → ℍ) (c : Fin 17 → ℕ) (rev : Bool)
    (f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
    (hbase : f (boundary_cover 17 z₀) = marked_plumbing_basepoint)
    (hpower : ∀ (b : boundary_punctured 17),
      (∀ k : Fin 17, ‖b.val k‖ = ‖(boundary_cover 17 z₀).val k‖) →
      ∀ k : Fin 17,
        (f b).val.val k =
          (let u := b.val k / (boundary_cover 17 z₀).val k
           if rev then starRingEnd ℂ u else u) ^ c k) :
    ∀ j, markedPhiBoundaryBraid f hbase (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))) =
      (if rev then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) ^ c j := by
  intro j
  unfold markedPhiBoundaryBraid markedPhiPositiveBraid
  rw [MonoidHom.comp_apply, MarkedPhiSlitTransportProofs.signedClass z₀ c rev f hbase hpower j,
    MarkedPhiSlitTransportProofs.turnClass_signed, map_pow, map_pow]
  cases rev <;> simp only [Bool.false_eq_true, if_false, if_true, map_inv,
    MarkedPhiSlitTransportProofs.positiveClass]

end HodgeLean.Foundations.Program.G34Native
