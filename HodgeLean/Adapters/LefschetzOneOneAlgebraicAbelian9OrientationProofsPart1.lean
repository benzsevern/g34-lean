module

public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian9OrientationDefs

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Adapters

open HodgeLean.Foundations.Singular

/-- Every rational functional on the top cohomology of the coordinate torus is
represented by a unique homology class.
Source: the universal coefficient theorem over a field and finite-dimensional duality. -/
theorem bh9_torus_functional_representable
    (f : Cohomology ℚ (TopCat.of (UnitAddTorus (Fin 2))) 2 →ₗ[ℚ] ℚ) :
    ∃! z : Homology ℚ (TopCat.of (UnitAddTorus (Fin 2))) 2,
      ∀ a, cohomologyEquivDualHomology ℚ _ 2 a z = f a := by
  let e := cohomologyEquivDualHomology ℚ (TopCat.of (UnitAddTorus (Fin 2))) 2
  let := finite_cohomology_unitAddTorus 2 2
  let : Module.Finite ℚ (Module.Dual ℚ
      (Homology ℚ (TopCat.of (UnitAddTorus (Fin 2))) 2)) :=
    Module.Finite.equiv e
  let : Module.Finite ℚ (Homology ℚ (TopCat.of (UnitAddTorus (Fin 2))) 2) :=
    (Module.finite_dual_iff ℚ).mp inferInstance
  let z := (Module.evalEquiv ℚ _).symm (f.comp e.symm.toLinearMap)
  refine ⟨z, ?_, ?_⟩
  · intro a
    change e a ((Module.evalEquiv ℚ _).symm _) = f a
    rw [Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, e.symm_apply_apply]
  · intro w hw
    apply (Module.evalEquiv ℚ _).injective
    apply LinearMap.ext
    intro g
    obtain ⟨a, rfl⟩ := e.surjective g
    change e a w = e a z
    rw [hw]
    symm
    change e a ((Module.evalEquiv ℚ _).symm _) = f a
    rw [Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, e.symm_apply_apply]

/-- Restriction of the disk class to its center preserves its prescribed local generator.
Source: the inverse in `bh5_diskClass` and the convex-support restriction isomorphism. -/
theorem bh9_diskClass_restrict :
    relativeHomologyMap ℚ 2
      (supportInclusionPairMap (TopCat.of (Fin 1 → ℂ))
        (Set.singleton_subset_iff.mpr
          (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)))) bh5_diskClass =
      standardComplexLocalClass ℚ 1 := by
  exact (Equiv.ofBijective _ (HodgeLean.RealDefs.j5c_convex_restrict_bijective
    (convex_closedBall (0 : Fin 1 → ℂ) (2 : ℝ)) (isCompact_closedBall 0 2)
    (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)) 2)).apply_symm_apply _

/-- The prescribed disk class is nonzero.
Source: nonvanishing of the standard complex local class and restriction to the center. -/
theorem bh9_diskClass_ne_zero : bh5_diskClass ≠ 0 := by
  let f : RelativeHomology ℚ bh5_diskPair 2 →ₗ[ℚ]
      RelativeHomology ℚ (puncturedPair ℂ 1) 2 :=
    relativeHomologyMap ℚ 2
      (supportInclusionPairMap (TopCat.of (Fin 1 → ℂ))
        (Set.singleton_subset_iff.mpr
          (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2))))
  intro h
  apply standardComplexLocalClass_ne_zero_for_chart 1
  calc
    standardComplexLocalClass ℚ 1 = f bh5_diskClass := bh9_diskClass_restrict.symm
    _ = f 0 := congrArg f h
    _ = 0 := f.map_zero

/-- Every degree-two disk-relative class is a multiple of the prescribed disk class.
Source: convex-support restriction and generation by the standard complex local class. -/
theorem bh9_diskClass_spans (z : RelativeHomology ℚ bh5_diskPair 2) :
    ∃ r : ℚ, r • bh5_diskClass = z := by
  let f : RelativeHomology ℚ bh5_diskPair 2 →ₗ[ℚ]
      RelativeHomology ℚ (puncturedPair ℂ 1) 2 := relativeHomologyMap ℚ 2
    (supportInclusionPairMap (TopCat.of (Fin 1 → ℂ))
      (Set.singleton_subset_iff.mpr
        (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2))))
  have hf := HodgeLean.RealDefs.j5c_convex_restrict_bijective
    (convex_closedBall (0 : Fin 1 → ℂ) (2 : ℝ)) (isCompact_closedBall 0 2)
    (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)) 2
  have hz : f z ∈ Submodule.span ℚ {standardComplexLocalClass ℚ 1} := by
    rw [span_standardComplexLocalClass_eq_top_for_chart]
    exact Submodule.mem_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨r, hf.1 ?_⟩
  change f (r • bh5_diskClass) = f z
  rw [map_smul, show f bh5_diskClass = standardComplexLocalClass ℚ 1 from
    bh9_diskClass_restrict, hr]

def bh9_unitArcHomeomorph : Set.Ioo (0 : ℝ) 1 ≃ₜ circleArc 0 :=
  (Homeomorph.setCongr (by rw [zero_add] : Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (0 + 1))).trans
    (circleArcHomeomorph 0)

/-- The open square is the complement of the coordinate skeleton, in coordinate order.
Source: Hatcher, Algebraic Topology, section 2.2, the open torus two-cell;
`circleArcHomeomorph` identifies each open unit interval with the punctured circle. -/
def bh9_openCellHomeomorph :
    (Set.Ioo (0 : ℝ) 1 × Set.Ioo (0 : ℝ) 1) ≃ₜ
      (bh9_torusSkeletonᶜ : Set (UnitAddTorus (Fin 2))) where
  toFun p := ⟨![(bh9_unitArcHomeomorph p.1).val,
      (bh9_unitArcHomeomorph p.2).val], by
    rintro (h | h)
    · exact (bh9_unitArcHomeomorph p.1).property h
    · exact (bh9_unitArcHomeomorph p.2).property h⟩
  invFun t := (bh9_unitArcHomeomorph.symm ⟨t.val 0, fun h ↦ t.property (Or.inl h)⟩,
    bh9_unitArcHomeomorph.symm ⟨t.val 1, fun h ↦ t.property (Or.inr h)⟩)
  left_inv p := by
    apply Prod.ext
    · exact bh9_unitArcHomeomorph.symm_apply_apply p.1
    · exact bh9_unitArcHomeomorph.symm_apply_apply p.2
  right_inv t := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg Subtype.val (bh9_unitArcHomeomorph.apply_symm_apply
        ⟨t.val 0, fun h ↦ t.property (Or.inl h)⟩)
    · exact congrArg Subtype.val (bh9_unitArcHomeomorph.apply_symm_apply
        ⟨t.val 1, fun h ↦ t.property (Or.inr h)⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_subtype_val.comp
        (bh9_unitArcHomeomorph.continuous.comp continuous_fst)
    · exact continuous_subtype_val.comp
        (bh9_unitArcHomeomorph.continuous.comp continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk
    · exact bh9_unitArcHomeomorph.symm.continuous.comp
        (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _)
    · exact bh9_unitArcHomeomorph.symm.continuous.comp
        (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)

example (p : Set.Ioo (0 : ℝ) 1 × Set.Ioo (0 : ℝ) 1) :
    (bh9_openCellHomeomorph p).val = ![(p.1.val : UnitAddCircle),
      (p.2.val : UnitAddCircle)] := rfl

/-- In the interior, the clamped map agrees with the ordered open-cell chart.
Source: the affine coordinate formula defining `bh9_squareTorus`. -/
theorem bh9_squareTorus_openCell (p : Set.Ioo (0 : ℝ) 1 × Set.Ioo (0 : ℝ) 1) :
    bh9_squareTorus (fun _ ↦ Complex.mk (2 * p.1.val - 1) (2 * p.2.val - 1)) =
      (bh9_openCellHomeomorph p).val := by
  have h1 : (2 * p.1.val - 1 + 1) / 2 = p.1.val := by ring
  have h2 : (2 * p.2.val - 1 + 1) / 2 = p.2.val := by ring
  change ![(bh5_clamp ((2 * p.1.val - 1 + 1) / 2) : UnitAddCircle),
    (bh5_clamp ((2 * p.2.val - 1 + 1) / 2) : UnitAddCircle)] =
      ![(p.1.val : UnitAddCircle), (p.2.val : UnitAddCircle)]
  rw [h1, h2]
  simp only [bh5_clamp, min_eq_right p.1.property.2.le, min_eq_right p.2.property.2.le,
    max_eq_right p.1.property.1.le, max_eq_right p.2.property.1.le]

/-- Duality isolates the remaining relative homology comparison exactly.
Source: naturality of universal coefficients for the projection and the square map. -/
theorem bh9_torus_cell_iff_homology
    (z : Homology ℚ (TopCat.of (UnitAddTorus (Fin 2))) 2)
    (hz : ∀ b, cohomologyEquivDualHomology ℚ _ 2 b z = bh8_torusCoefficient b) :
    (∀ a : RelativeCohomology ℚ bh9_torusPair 2,
      bh8_torusCoefficient (relativeCohomologyToAbsolute ℚ bh9_torusPair 2 a) =
        relativeCohomologyEquivDualHomology ℚ bh5_diskPair 2
          (relativeCohomologyMap ℚ 2 bh9_squareTorusMap a) bh5_diskClass) ↔
      (relativeHomologyProjection ℚ bh9_torusPair 2).hom z =
        relativeHomologyMap ℚ 2 bh9_squareTorusMap bh5_diskClass := by
  constructor
  · intro h
    apply Module.eval_apply_injective ℚ
    apply LinearMap.ext
    intro f
    obtain ⟨a, rfl⟩ := (relativeCohomologyEquivDualHomology ℚ bh9_torusPair 2).surjective f
    change relativeCohomologyEquivDualHomology ℚ bh9_torusPair 2 a
      ((relativeHomologyProjection ℚ bh9_torusPair 2).hom z) =
        relativeCohomologyEquivDualHomology ℚ bh9_torusPair 2 a
          (relativeHomologyMap ℚ 2 bh9_squareTorusMap bh5_diskClass)
    exact (cohomologyEquivDualHomology_relativeCohomologyToAbsolute ℚ
      bh9_torusPair 2 a z).symm.trans ((hz _).trans ((h a).trans
        (relativeCohomologyEquivDualHomology_relativeCohomologyMap ℚ 2
          bh9_squareTorusMap a bh5_diskClass)))
  · intro h a
    exact (hz _).symm.trans
      ((cohomologyEquivDualHomology_relativeCohomologyToAbsolute ℚ
        bh9_torusPair 2 a z).trans
        ((congrArg (relativeCohomologyEquivDualHomology ℚ bh9_torusPair 2 a) h).trans
          (relativeCohomologyEquivDualHomology_relativeCohomologyMap ℚ 2
            bh9_squareTorusMap a bh5_diskClass).symm))

/-- Vanishing of subspace homology makes projection to relative homology injective.
Source: Hatcher, Algebraic Topology, section 2.1, the long exact sequence of a pair. -/
theorem bh9_relativeProjection_injective (P : TopPair)
    [Subsingleton (Homology ℚ P.snd 2)] :
    Function.Injective (relativeHomologyProjection ℚ P 2).hom := by
  have hzero := ModuleCat.isZero_of_subsingleton (Homology ℚ P.snd 2)
  have hex := (relativeChainShortComplex_shortExact ℚ P).homology_exact₂ 2
  exact (ModuleCat.mono_iff_injective _).mp (hex.mono_g (hzero.eq_of_src _ 0))

/-- Injectivity on degree-one subspace homology makes degree-two relative projection surjective.
Source: Hatcher, Algebraic Topology, section 2.1, the long exact sequence of a pair. -/
theorem bh9_relativeProjection_surjective (P : TopPair)
    (hi : Function.Injective (homologyMap ℚ 1 P.map)) :
    Function.Surjective (relativeHomologyProjection ℚ P 2).hom := by
  have hm : Mono (HomologicalComplex.homologyMap
      (relativeChainShortComplex ℚ P).f 1) :=
    (ModuleCat.mono_iff_injective _).mpr hi
  have hz := ((relativeChainShortComplex_shortExact ℚ P).homology_exact₁ 2 1
    (ComplexShape.down_mk 2 1 (by omega))).mono_g_iff.mp hm
  exact (ModuleCat.epi_iff_surjective _).mp
    ((relativeSingular_homology_exact_relative P 1).epi_f hz)

/-- The top monomial uses the real coordinate first and the imaginary coordinate second.
Source: `torusMonomialBasis_apply` and the increasing enumeration of `Fin 2`. -/
theorem bh9_topMonomial_eq_cup :
    torusMonomialBasis 2 2 (Set.powersetCard.ofCard
      (by simp : (Finset.univ : Finset (Fin 2)).card = 2)) =
    cup (R := ℚ) (TopCat.of (UnitAddTorus (Fin 2))) (p := 1) (q := 1) (k := 2) rfl
      (torusCoordinateClass 0) (torusCoordinateClass 1) := by
  let I : Set.powersetCard (Fin 2) 2 := Set.powersetCard.ofCard
    (by simp : (Finset.univ : Finset (Fin 2)).card = 2)
  have hmono := (Set.powersetCard.ofFinEmbEquiv.symm I).strictMono
  have hI0 : Set.powersetCard.ofFinEmbEquiv.symm I 0 = 0 := by
    have h := hmono (by decide : (0 : Fin 2) < 1)
    omega
  have hI1 : Set.powersetCard.ofFinEmbEquiv.symm I 1 = 1 := by
    have h := hmono (by decide : (0 : Fin 2) < 1)
    omega
  change torusMonomialBasis 2 2 I = _
  rw [torusMonomialBasis_apply, cupMulti_succ _ 1 rfl, cupMulti_succ _ 0 rfl,
    cupMulti_zero, cup_one, hI0]
  simp only [Fin.tail]
  rw [show (Fin.succ 0 : Fin 2) = 1 by rfl, hI1]

/-- The increasing ordered product has coefficient one.
Source: the coordinate functional of `torusMonomialBasis`. -/
theorem bh9_coefficient_cup :
    bh8_torusCoefficient (cup (R := ℚ) (TopCat.of (UnitAddTorus (Fin 2))) (p := 1) (q := 1) (k := 2) rfl
      (torusCoordinateClass 0) (torusCoordinateClass 1)) = 1 := by
  rw [← bh9_topMonomial_eq_cup]
  simp only [bh8_torusCoefficient, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same]

theorem bh9_centeredArc_zero :
    (0 : UnitAddCircle) ∈ circleArc (-(1 / 2 : ℝ)) := by
  change (0 : UnitAddCircle) ≠ ((-(1 / 2 : ℝ)) : UnitAddCircle)
  intro h
  have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ))
    (a := -(1 / 2 : ℝ)) (x := 0) (y := -(1 / 2 : ℝ))
    (by constructor <;> norm_num) (by constructor <;> norm_num)).mp h
  norm_num at hh

def bh9_skeletonOpen (i : Fin 2) : Set bh9_torusSkeleton :=
  {t | t.val i ∈ circleArc (-(1 / 2 : ℝ))}

theorem bh9_skeletonOpen_isOpen (i : Fin 2) : IsOpen (bh9_skeletonOpen i) :=
  (isOpen_circleArc _).preimage ((continuous_apply i).comp continuous_subtype_val)

/-- Cutting each coordinate circle away from the vertex gives an open cover of the skeleton.
Source: Hatcher, Algebraic Topology, section 2.2, the two-circle skeleton of the torus. -/
theorem bh9_skeleton_open_cover : bh9_skeletonOpen 0 ∪ bh9_skeletonOpen 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  rcases t.property with h | h
  · exact Or.inl (by change t.val 0 ∈ circleArc (-(1 / 2 : ℝ)); rw [h]; exact bh9_centeredArc_zero)
  · exact Or.inr (by change t.val 1 ∈ circleArc (-(1 / 2 : ℝ)); rw [h]; exact bh9_centeredArc_zero)

def bh9_arcContract (s : unitInterval) (z : circleArc (-(1 / 2 : ℝ))) :
    circleArc (-(1 / 2 : ℝ)) :=
  circleArcHomeomorph _ ⟨(1 - (s : ℝ)) *
    ((circleArcHomeomorph _).symm z).val, by
      have h := ((circleArcHomeomorph (-(1 / 2 : ℝ))).symm z).property
      simpa only [smul_eq_mul, mul_zero, zero_add] using
        (convex_Ioo (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))
          (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo _ _) h
          s.property.1 (sub_nonneg.mpr s.property.2) (by ring)⟩

theorem bh9_arcContract_continuous :
    Continuous (fun p : unitInterval × circleArc (-(1 / 2 : ℝ)) ↦
      bh9_arcContract p.1 p.2) := by
  unfold bh9_arcContract
  fun_prop

theorem bh9_arcContract_start (z : circleArc (-(1 / 2 : ℝ))) :
    bh9_arcContract 0 z = z := by
  unfold bh9_arcContract
  convert (circleArcHomeomorph (-(1 / 2 : ℝ))).apply_symm_apply z using 1
  simp only [show (0 : unitInterval).val = 0 from rfl, sub_zero, one_mul]

theorem bh9_arcContract_end (z : circleArc (-(1 / 2 : ℝ))) :
    (bh9_arcContract 1 z).val = 0 := by
  change (((1 - (1 : unitInterval).val) *
    ((circleArcHomeomorph _).symm z).val : ℝ) : UnitAddCircle) = 0
  simp only [show (1 : unitInterval).val = 1 from rfl, sub_self, zero_mul, AddCircle.coe_zero]

theorem bh9_arcContract_zero (s : unitInterval) :
    (bh9_arcContract s ⟨0, bh9_centeredArc_zero⟩).val = 0 := by
  have h : (circleArcHomeomorph (-(1 / 2 : ℝ))).symm ⟨0, bh9_centeredArc_zero⟩ =
      ⟨0, by constructor <;> norm_num⟩ := by
    apply (circleArcHomeomorph _).injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  change (((1 - (s : ℝ)) *
    ((circleArcHomeomorph _).symm ⟨0, bh9_centeredArc_zero⟩).val : ℝ) : UnitAddCircle) = 0
  rw [h]
  simp only [mul_zero, AddCircle.coe_zero]

theorem bh9_arcContract_eq_zero (s : unitInterval)
    (z : circleArc (-(1 / 2 : ℝ))) (hz : z.val = 0) :
    (bh9_arcContract s z).val = 0 := by
  have h : z = ⟨0, bh9_centeredArc_zero⟩ := Subtype.ext hz
  rw [h]
  exact bh9_arcContract_zero s

def bh9_skeletonContract (i : Fin 2) (s : unitInterval)
    (t : bh9_skeletonOpen i) : bh9_skeletonOpen i :=
  ⟨⟨fun k ↦ if k = i then (bh9_arcContract s ⟨t.val.val i, t.property⟩).val
        else t.val.val k, by
      have ht := t.val.property
      fin_cases i
      · rcases ht with h | h
        · exact Or.inl (by simpa using
            bh9_arcContract_eq_zero s ⟨t.val.val 0, t.property⟩ h)
        · exact Or.inr (by simpa using h)
      · rcases ht with h | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (by simpa using
            bh9_arcContract_eq_zero s ⟨t.val.val 1, t.property⟩ h)⟩, by
    change (if i = i then _ else _) ∈ circleArc (-(1 / 2 : ℝ))
    rw [ite_eq_left rfl]
    exact (bh9_arcContract s ⟨t.val.val i, t.property⟩).property⟩

theorem bh9_skeletonContract_continuous (i : Fin 2) :
    Continuous (fun p : unitInterval × bh9_skeletonOpen i ↦
      bh9_skeletonContract i p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  by_cases h : k = i
  · simp only [ite_eq_left h]
    exact continuous_subtype_val.comp (bh9_arcContract_continuous.comp
      (continuous_fst.prodMk (((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _)))
  · simp only [ite_eq_right h]
    exact (continuous_apply k).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))

def bh9_skeletonAxis (i j : Fin 2) (hij : i ≠ j) :
    C(UnitAddCircle, bh9_skeletonOpen i) :=
  ⟨fun z ↦ ⟨⟨fun k ↦ if k = j then z else 0, by
      fin_cases j
      · exact Or.inr (by simp)
      · exact Or.inl (by simp)⟩, by
      change (if i = j then z else 0) ∈ circleArc (-(1 / 2 : ℝ))
      rw [ite_eq_right hij]
      exact bh9_centeredArc_zero⟩, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    by_cases h : k = j <;> simp only [h, ite_true, ite_false] <;> fun_prop⟩

def bh9_skeletonCircleEquiv (i j : Fin 2) (hij : i ≠ j) :
    ContinuousMap.HomotopyEquiv (bh9_skeletonOpen i) UnitAddCircle where
  toFun := ⟨fun t ↦ t.val.val j,
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  invFun := bh9_skeletonAxis i j hij
  left_inv := by
    apply ContinuousMap.Homotopic.symm
    refine ⟨⟨⟨fun p ↦ bh9_skeletonContract i p.1 p.2,
      bh9_skeletonContract_continuous i⟩, ?_, ?_⟩⟩
    · intro t
      apply Subtype.ext
      apply Subtype.ext
      funext k
      change (if k = i then _ else _) = _
      rw [bh9_arcContract_start]
      split_ifs with h
      · subst k; rfl
      · rfl
    · intro t
      apply Subtype.ext
      apply Subtype.ext
      funext k
      change (if k = i then _ else _) = (if k = j then _ else _)
      rw [bh9_arcContract_end]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  right_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id UnitAddCircle) using 1
    ext z
    simp [bh9_skeletonAxis]

def bh9_skeletonOverlapContract (s : unitInterval)
    (t : (bh9_skeletonOpen 0 ∩ bh9_skeletonOpen 1 : Set bh9_torusSkeleton)) :
    (bh9_skeletonOpen 0 ∩ bh9_skeletonOpen 1 : Set bh9_torusSkeleton) :=
  ⟨⟨![(bh9_arcContract s ⟨t.val.val 0, t.property.1⟩).val,
      (bh9_arcContract s ⟨t.val.val 1, t.property.2⟩).val], by
    rcases t.val.property with h | h
    · exact Or.inl (bh9_arcContract_eq_zero s ⟨t.val.val 0, t.property.1⟩ h)
    · exact Or.inr (bh9_arcContract_eq_zero s ⟨t.val.val 1, t.property.2⟩ h)⟩,
    (bh9_arcContract s ⟨t.val.val 0, t.property.1⟩).property,
    (bh9_arcContract s ⟨t.val.val 1, t.property.2⟩).property⟩

theorem bh9_skeletonOverlapContract_continuous :
    Continuous (fun p : unitInterval ×
      (bh9_skeletonOpen 0 ∩ bh9_skeletonOpen 1 : Set bh9_torusSkeleton) ↦
      bh9_skeletonOverlapContract p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  fin_cases k
  · exact continuous_subtype_val.comp (bh9_arcContract_continuous.comp
      (continuous_fst.prodMk (((continuous_apply 0).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
          (fun p : unitInterval × (bh9_skeletonOpen 0 ∩ bh9_skeletonOpen 1 : Set bh9_torusSkeleton) ↦ p.2.property.1))))
  · exact continuous_subtype_val.comp (bh9_arcContract_continuous.comp
      (continuous_fst.prodMk (((continuous_apply 1).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
          (fun p : unitInterval × (bh9_skeletonOpen 0 ∩ bh9_skeletonOpen 1 : Set bh9_torusSkeleton) ↦ p.2.property.2))))

/-- The overlap of the two skeleton charts contracts to their common vertex.
Source: Hatcher, Algebraic Topology, section 2.2, the contractible cross in a two-circle wedge. -/
theorem bh9_skeleton_overlap_contractible :
    ContractibleSpace (bh9_skeletonOpen 0 ∩ bh9_skeletonOpen 1 : Set bh9_torusSkeleton) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨⟨⟨0, Or.inl rfl⟩, bh9_centeredArc_zero, bh9_centeredArc_zero⟩,
    ⟨⟨⟨fun p ↦ bh9_skeletonOverlapContract p.1 p.2,
      bh9_skeletonOverlapContract_continuous⟩, ?_, ?_⟩⟩⟩
  · intro t
    apply Subtype.ext
    apply Subtype.ext
    funext k
    fin_cases k <;> exact congrArg Subtype.val (bh9_arcContract_start _)
  · intro t
    apply Subtype.ext
    apply Subtype.ext
    funext k
    fin_cases k <;> exact bh9_arcContract_end _

def bh9_skeletonOpenCohomologyEquiv (i j : Fin 2) (hij : i ≠ j) (n : ℕ) :
    Cohomology ℚ (TopCat.of (bh9_skeletonOpen i)) n ≃ₗ[ℚ]
      Cohomology ℚ (TopCat.of UnitAddCircle) n :=
  ((HomologicalComplex.linearDualHomotopyEquiv
    (AlgebraicTopology.singularChainHomotopyEquivOfHomotopyEquiv ℚ
      (bh9_skeletonCircleEquiv i j hij))).toHomologyIso n).symm.toLinearEquiv

/-- The skeleton has no rational cohomology in degree two.
Source: Hatcher, Algebraic Topology, section 3.1, Mayer–Vietoris for two circle charts
with contractible intersection. -/
theorem bh9_skeleton_cohomology_two_subsingleton :
    Subsingleton (Cohomology ℚ bh9_torusPair.snd 2) := by
  let Y := TopCat.of bh9_torusSkeleton
  let U := bh9_skeletonOpen 0
  let V := bh9_skeletonOpen 1
  let hU := bh9_skeletonOpen_isOpen 0
  let hV := bh9_skeletonOpen_isOpen 1
  let hUV := bh9_skeleton_open_cover
  let : Subsingleton (Cohomology ℚ (TopCat.of UnitAddCircle) 2) :=
    ModuleCat.subsingleton_of_isZero (isZero_cohomology_circle_add_two 0)
  let : Subsingleton (Cohomology ℚ (TopCat.of U) 2) :=
    (bh9_skeletonOpenCohomologyEquiv 0 1 (by decide) 2).injective.subsingleton
  let : Subsingleton (Cohomology ℚ (TopCat.of V) 2) :=
    (bh9_skeletonOpenCohomologyEquiv 1 0 (by decide) 2).injective.subsingleton
  let e := (mvCohomologySumIso Y U V 2 ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv
  let : Subsingleton ((mvCochainShortComplex Y U V).X₂.homology 2) := e.injective.subsingleton
  let : ContractibleSpace (U ∩ V : Set Y) := bh9_skeleton_overlap_contractible
  let : Subsingleton (Cohomology ℚ (TopCat.of (U ∩ V : Set Y)) 1) :=
    ModuleCat.subsingleton_of_isZero (isZero_cohomology_succ_of_contractible _ 0)
  have hz (a : Cohomology ℚ Y 2) : a = 0 := by
    obtain ⟨b, hb⟩ := (mv_exact₁ Y U V hU hV hUV 1 a).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim b 0, map_zero] at hb
    exact hb.symm
  exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

/-- The two-circle skeleton has no rational homology in degree two.
Source: Hatcher, Algebraic Topology, sections 2.2 and 3.1; Mayer–Vietoris and
universal coefficients over the field of rational numbers. -/
theorem bh9_skeleton_homology_two_subsingleton :
    Subsingleton (Homology ℚ bh9_torusPair.snd 2) := by
  let := bh9_skeleton_cohomology_two_subsingleton
  let e := cohomologyEquivDualHomology ℚ bh9_torusPair.snd 2
  let : Subsingleton (Module.Dual ℚ (Homology ℚ bh9_torusPair.snd 2)) :=
    e.symm.injective.subsingleton
  refine ⟨fun x y ↦ Module.eval_apply_injective ℚ ?_⟩
  apply LinearMap.ext
  intro f
  rw [Subsingleton.elim f 0]
  rfl

/-- Passing from the torus to the torus relative to its skeleton loses no top homology.
Source: Hatcher, Algebraic Topology, section 2.1, the exact sequence of the pair
and vanishing of degree-two homology of the skeleton. -/
theorem bh9_torus_relativeProjection_injective :
    Function.Injective (relativeHomologyProjection ℚ bh9_torusPair 2).hom := by
  let := bh9_skeleton_homology_two_subsingleton
  exact bh9_relativeProjection_injective bh9_torusPair

theorem bh9_skeleton_restriction_one_injective :
    Function.Injective (mvRestriction (TopCat.of bh9_torusSkeleton)
      (bh9_skeletonOpen 0) (bh9_skeletonOpen 1)
      (bh9_skeletonOpen_isOpen 0) (bh9_skeletonOpen_isOpen 1)
      bh9_skeleton_open_cover 1) := by
  let Y := TopCat.of bh9_torusSkeleton
  let U := bh9_skeletonOpen 0
  let V := bh9_skeletonOpen 1
  let hU := bh9_skeletonOpen_isOpen 0
  let hV := bh9_skeletonOpen_isOpen 1
  let hUV := bh9_skeleton_open_cover
  let : ContractibleSpace (U ∩ V : Set Y) := bh9_skeleton_overlap_contractible
  have hd (b : Cohomology ℚ (TopCat.of (U ∩ V : Set Y)) 0) :
      mvδ Y U V hU hV hUV 0 b = 0 := by
    obtain ⟨r, hr⟩ := exists_smul_unit (TopCat.of (U ∩ V : Set Y)) b
    apply (mv_exact₃ Y U V hU hV hUV 0 b).mpr
    refine ⟨((mvCohomologySumIso Y U V 0 ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv).symm
      (r • unit (TopCat.of U), 0), ?_⟩
    rw [mvDifference_sum_apply, map_smul, map_zero, sub_zero, cohomologyMap_unit]
    exact hr
  have hz (a : Cohomology ℚ Y 1) (ha : mvRestriction Y U V hU hV hUV 1 a = 0) :
      a = 0 := by
    obtain ⟨b, hb⟩ := (mv_exact₁ Y U V hU hV hUV 0 a).mp ha
    rw [hd] at hb
    exact hb.symm
  intro a b hab
  exact sub_eq_zero.mp (hz (a - b) (by rw [map_sub, hab, sub_self]))

theorem bh9_skeletonOpenCohomologyEquiv_apply (i j : Fin 2) (hij : i ≠ j)
    (n : ℕ) (a : Cohomology ℚ (TopCat.of (bh9_skeletonOpen i)) n) :
    bh9_skeletonOpenCohomologyEquiv i j hij n a =
      cohomologyMap ℚ n (TopCat.ofHom (bh9_skeletonAxis i j hij)) a := by
  rfl

def bh9_skeletonCircleAxis (j : Fin 2) : TopCat.of UnitAddCircle ⟶ bh9_torusPair.snd :=
  TopCat.ofHom ⟨fun z ↦ ⟨fun k ↦ if k = j then z else 0, by
    fin_cases j
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)⟩, by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro k
      by_cases h : k = j <;> simp only [h, ite_true, ite_false] <;> fun_prop⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem bh9_skeleton_eq_of_axes (a b : Cohomology ℚ bh9_torusPair.snd 1)
    (h0 : cohomologyMap ℚ 1 (bh9_skeletonCircleAxis 0) a =
      cohomologyMap ℚ 1 (bh9_skeletonCircleAxis 0) b)
    (h1 : cohomologyMap ℚ 1 (bh9_skeletonCircleAxis 1) a =
      cohomologyMap ℚ 1 (bh9_skeletonCircleAxis 1) b) : a = b := by
  apply bh9_skeleton_restriction_one_injective
  apply ((mvCohomologySumIso (TopCat.of bh9_torusSkeleton)
    (bh9_skeletonOpen 0) (bh9_skeletonOpen 1) 1 ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv).injective
  rw [mvRestriction_sum_apply, mvRestriction_sum_apply]
  apply Prod.ext
  · apply (bh9_skeletonOpenCohomologyEquiv 0 1 (by decide) 1).injective
    rw [bh9_skeletonOpenCohomologyEquiv_apply, bh9_skeletonOpenCohomologyEquiv_apply,
      ← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← LinearMap.comp_apply, ← cohomologyMap_comp]
    exact h1
  · apply (bh9_skeletonOpenCohomologyEquiv 1 0 (by decide) 1).injective
    rw [bh9_skeletonOpenCohomologyEquiv_apply, bh9_skeletonOpenCohomologyEquiv_apply,
      ← LinearMap.comp_apply, ← cohomologyMap_comp,
      ← LinearMap.comp_apply, ← cohomologyMap_comp]
    exact h0

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem bh9_skeleton_axis_coordinate (i j : Fin 2) :
    cohomologyMap ℚ 1 (bh9_skeletonCircleAxis j)
      (cohomologyMap ℚ 1 bh9_torusPair.map (torusCoordinateClass i)) =
        if i = j then circleClass else 0 := by
  let axis : TopCat.of UnitAddCircle ⟶ TopCat.of (UnitAddTorus (Fin 2)) :=
    bh9_skeletonCircleAxis j ≫ bh9_torusPair.map
  unfold torusCoordinateClass
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  change cohomologyMap ℚ 1 axis
    (cohomologyMap ℚ 1 (TopCat.ofHom ⟨fun t : UnitAddTorus (Fin 2) ↦ t i,
      continuous_apply i⟩) circleClass) = _
  rw [← LinearMap.comp_apply, ← cohomologyMap_comp]
  by_cases h : i = j
  · subst i
    have he : axis ≫
        TopCat.ofHom ⟨fun t : UnitAddTorus (Fin 2) ↦ t j, continuous_apply j⟩ = 𝟙 _ := by
      ext z
      change (if j = j then z else 0) = z
      exact ite_eq_left rfl
    rw [he, cohomologyMap_id, ite_eq_left rfl]
    rfl
  · let f : TopCat.of UnitAddCircle ⟶ TopCat.of PUnit :=
      TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
    let g : TopCat.of PUnit ⟶ TopCat.of UnitAddCircle :=
      TopCat.ofHom ⟨fun _ ↦ 0, continuous_const⟩
    have he : axis ≫
        TopCat.ofHom ⟨fun t : UnitAddTorus (Fin 2) ↦ t i, continuous_apply i⟩ = f ≫ g := by
      ext z
      change (if i = j then z else 0) = 0
      exact ite_eq_right h
    let := ModuleCat.subsingleton_of_isZero (isZero_cohomology_succ_of_contractible PUnit 0)
    rw [he, cohomologyMap_comp, LinearMap.comp_apply, Subsingleton.elim
      (cohomologyMap ℚ 1 g circleClass) 0, map_zero, ite_eq_right h]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every degree-one class on the skeleton extends to the torus.
Source: Hatcher, Algebraic Topology, sections 2.2 and 3.1; the two coordinate
circle classes generate the first cohomology of the wedge. -/
theorem bh9_skeleton_cohomology_one_surjective :
    Function.Surjective (cohomologyMap ℚ 1 bh9_torusPair.map) := by
  intro a
  have h0 : cohomologyMap ℚ 1 (bh9_skeletonCircleAxis 0) a ∈
      Submodule.span ℚ {circleClass} := by
    rw [span_circleClass_eq_top]
    exact Submodule.mem_top
  have h1 : cohomologyMap ℚ 1 (bh9_skeletonCircleAxis 1) a ∈
      Submodule.span ℚ {circleClass} := by
    rw [span_circleClass_eq_top]
    exact Submodule.mem_top
  obtain ⟨r0, hr0⟩ := Submodule.mem_span_singleton.mp h0
  obtain ⟨r1, hr1⟩ := Submodule.mem_span_singleton.mp h1
  refine ⟨r0 • torusCoordinateClass 0 + r1 • torusCoordinateClass 1, ?_⟩
  apply bh9_skeleton_eq_of_axes
  · simp only [map_add, map_smul, bh9_skeleton_axis_coordinate, ite_true, ite_false,
      show (1 : Fin 2) ≠ 0 by decide, smul_zero, add_zero]
    exact hr0
  · simp only [map_add, map_smul, bh9_skeleton_axis_coordinate, ite_true, ite_false,
      show (0 : Fin 2) ≠ 1 by decide, smul_zero, zero_add]
    exact hr1

/-- Inclusion of the skeleton is injective on first rational homology.
Source: Hatcher, Algebraic Topology, section 3.1, naturality of universal coefficients
and extension of the two coordinate circle classes. -/
theorem bh9_skeleton_homology_one_injective :
    Function.Injective (homologyMap ℚ 1 bh9_torusPair.map) := by
  intro x y h
  apply Module.eval_apply_injective ℚ
  apply LinearMap.ext
  intro f
  obtain ⟨a, rfl⟩ := (cohomologyEquivDualHomology ℚ bh9_torusPair.snd 1).surjective f
  obtain ⟨b, rfl⟩ := bh9_skeleton_cohomology_one_surjective a
  change cohomologyEquivDualHomology ℚ _ 1 (cohomologyMap ℚ 1 _ b) x =
    cohomologyEquivDualHomology ℚ _ 1 (cohomologyMap ℚ 1 _ b) y
  rw [cohomologyEquivDualHomology_cohomologyMap,
    cohomologyEquivDualHomology_cohomologyMap, h]

/-- Absolute top homology maps bijectively to homology relative to the torus skeleton.
Source: Hatcher, Algebraic Topology, section 2.1, the exact sequence of the pair. -/
theorem bh9_torus_relativeProjection_bijective :
    Function.Bijective (relativeHomologyProjection ℚ bh9_torusPair 2).hom :=
  ⟨bh9_torus_relativeProjection_injective,
    bh9_relativeProjection_surjective bh9_torusPair bh9_skeleton_homology_one_injective⟩

/-- The relative top homology of the torus cell has rational dimension one.
Source: Hatcher, Algebraic Topology, section 2.2; the exact sequence of the torus
and its skeleton, together with the torus Betti-number computation. -/
theorem bh9_torus_relativeHomology_finrank :
    Module.finrank ℚ (RelativeHomology ℚ bh9_torusPair 2) = 1 := by
  let Y := TopCat.of (UnitAddTorus (Fin 2))
  let e := cohomologyEquivDualHomology ℚ Y 2
  let := finite_cohomology_unitAddTorus 2 2
  let : Module.Finite ℚ (Module.Dual ℚ (Homology ℚ Y 2)) := Module.Finite.equiv e
  let : Module.Finite ℚ (Homology ℚ Y 2) := (Module.finite_dual_iff ℚ).mp inferInstance
  let p := LinearEquiv.ofBijective (relativeHomologyProjection ℚ bh9_torusPair 2).hom
    bh9_torus_relativeProjection_bijective
  calc
    Module.finrank ℚ (RelativeHomology ℚ bh9_torusPair 2) =
        Module.finrank ℚ (Homology ℚ Y 2) := p.finrank_eq.symm
    _ = Module.finrank ℚ (Cohomology ℚ Y 2) := by
      rw [e.finrank_eq, Subspace.dual_finrank_eq]
    _ = 1 := by
      exact (finrank_cohomology_unitAddTorus 2 2).trans (by decide)

/-- Forgetting the skeleton gives an isomorphism on rational cohomology in degree two.
Source: Hatcher, Algebraic Topology, section 3.1, naturality of universal coefficients
and the top-homology isomorphism of the torus pair. -/
theorem bh9_torus_relativeCohomologyToAbsolute_bijective :
    Function.Bijective (relativeCohomologyToAbsolute ℚ bh9_torusPair 2) := by
  let p := LinearEquiv.ofBijective (relativeHomologyProjection ℚ bh9_torusPair 2).hom
    bh9_torus_relativeProjection_bijective
  let er := relativeCohomologyEquivDualHomology ℚ bh9_torusPair 2
  let ea := cohomologyEquivDualHomology ℚ bh9_torusPair.fst 2
  let e := er.trans (p.dualMap.trans ea.symm)
  have he : (e : RelativeCohomology ℚ bh9_torusPair 2 → Cohomology ℚ bh9_torusPair.fst 2) =
      relativeCohomologyToAbsolute ℚ bh9_torusPair 2 := by
    funext a
    apply ea.injective
    apply LinearMap.ext
    intro z
    change ea (ea.symm _) z = _
    rw [ea.apply_symm_apply]
    exact (cohomologyEquivDualHomology_relativeCohomologyToAbsolute ℚ bh9_torusPair 2 a z).symm
  rw [← he]
  exact e.bijective

/-- The increasing top cup product has a nonzero relative lift.
Source: Hatcher, Algebraic Topology, sections 2.2 and 3.2, the torus cell and its
increasing ordered cup basis. -/
theorem bh9_torus_topCup_relative_lift :
    ∃ a : RelativeCohomology ℚ bh9_torusPair 2,
      relativeCohomologyToAbsolute ℚ bh9_torusPair 2 a =
        cup (R := ℚ) (TopCat.of (UnitAddTorus (Fin 2))) (p := 1) (q := 1) (k := 2) rfl
          (torusCoordinateClass 0) (torusCoordinateClass 1) ∧ a ≠ 0 := by
  obtain ⟨a, ha⟩ := bh9_torus_relativeCohomologyToAbsolute_bijective.2
    (cup (R := ℚ) (TopCat.of (UnitAddTorus (Fin 2))) (p := 1) (q := 1) (k := 2) rfl
      (torusCoordinateClass 0) (torusCoordinateClass 1))
  refine ⟨a, ha, ?_⟩
  intro hz
  have hc := congrArg bh8_torusCoefficient ha
  rw [hz, map_zero] at hc
  change bh8_torusCoefficient (0 : Cohomology ℚ (TopCat.of (UnitAddTorus (Fin 2))) 2) = _ at hc
  rw [map_zero, bh9_coefficient_cup] at hc
  exact zero_ne_one hc

/-- A map that is a homeomorphism in neighborhoods of its unique point fiber
induces an isomorphism on local rational homology.
Source: Hatcher, Algebraic Topology, section 2.1, excision at a point. -/
theorem bh9_localHomology_bijective_of_chart
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
    (x : X) (y : Y) (f : pointComplementPair x ⟶ pointComplementPair y)
    (hf : ∀ z : X, TopPair.Hom.fst f z = y ↔ z = x)
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (hx : x ∈ U) (hy : y ∈ V)
    (e : U ≃ₜ V) (he : ∀ u : U, TopPair.Hom.fst f u.val = (e u).val) (n : ℕ) :
    Function.Bijective (relativeHomologyMap ℚ n f) := by
  let ep : neighborhoodPointComplementPair U x ≅ neighborhoodPointComplementPair V y :=
    TopPair.isoOfSubset e (fun u ↦ by
      change (e u).val ≠ y ↔ u.val ≠ x
      rw [← he]
      exact not_congr (hf u.val))
  have hcomm : neighborhoodPointComplementPairMap U x ≫ f =
      ep.hom ≫ neighborhoodPointComplementPairMap V y := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext u
      apply Subtype.ext
      have hw := ConcreteCategory.congr_hom (TopPair.Hom.w f) ⟨u.val.val, u.property⟩
      exact hw.trans (he u.val)
    · ext u
      exact he u
  have hleft := neighborhoodPointComplement_relativeHomologyMap_bijective U x hU hx n
  have hright := neighborhoodPointComplement_relativeHomologyMap_bijective V y hV hy n
  have heq : Function.Bijective (relativeHomologyMap ℚ n ep.hom) :=
    ((relativeHomologyFunctor ℚ n).mapIso ep).toLinearEquiv.bijective
  have hcomp : Function.Bijective ((relativeHomologyMap ℚ n f).comp
      (relativeHomologyMap ℚ n (neighborhoodPointComplementPairMap U x))) := by
    rw [← relativeHomologyMap_comp, hcomm, relativeHomologyMap_comp]
    exact hright.comp heq
  constructor
  · intro a b hab
    obtain ⟨a', rfl⟩ := hleft.2 a
    obtain ⟨b', rfl⟩ := hleft.2 b
    exact congrArg (relativeHomologyMap ℚ n (neighborhoodPointComplementPairMap U x))
      (hcomp.1 hab)
  · intro b
    obtain ⟨a, ha⟩ := hcomp.2 b
    exact ⟨relativeHomologyMap ℚ n (neighborhoodPointComplementPairMap U x) a, ha⟩

def bh9_openSquare : Set (Fin 1 → ℂ) :=
  {q | (q 0).re ∈ Set.Ioo (-1 : ℝ) 1 ∧ (q 0).im ∈ Set.Ioo (-1 : ℝ) 1}

theorem bh9_openSquare_isOpen : IsOpen bh9_openSquare :=
  (isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_apply 0))).inter
    (isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply 0)))

theorem bh9_openSquare_zero : (0 : Fin 1 → ℂ) ∈ bh9_openSquare := by
  constructor <;> constructor <;> norm_num

def bh9_openSquareParams : bh9_openSquare ≃ₜ
    (Set.Ioo (0 : ℝ) 1 × Set.Ioo (0 : ℝ) 1) where
  toFun q := (⟨((q.val 0).re + 1) / 2, by
    have h := q.property.1; constructor <;> linarith [h.1, h.2]⟩,
    ⟨((q.val 0).im + 1) / 2, by
    have h := q.property.2; constructor <;> linarith [h.1, h.2]⟩)
  invFun p := ⟨fun _ ↦ Complex.mk (2 * p.1.val - 1) (2 * p.2.val - 1), by
    constructor
    · change -1 < 2 * p.1.val - 1 ∧ 2 * p.1.val - 1 < 1
      constructor <;> linarith [p.1.property.1, p.1.property.2]
    · change -1 < 2 * p.2.val - 1 ∧ 2 * p.2.val - 1 < 1
      constructor <;> linarith [p.2.property.1, p.2.property.2]⟩
  left_inv q := by
    apply Subtype.ext
    funext i
    fin_cases i
    apply Complex.ext <;> dsimp <;> ring
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((Complex.continuous_re.comp ((continuous_apply 0).comp continuous_subtype_val)).add
        continuous_const).div_const 2
    · apply Continuous.subtype_mk
      exact ((Complex.continuous_im.comp ((continuous_apply 0).comp continuous_subtype_val)).add
        continuous_const).div_const 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun p : Set.Ioo (0 : ℝ) 1 × Set.Ioo (0 : ℝ) 1 ↦
      Complex.equivRealProdCLM.symm (2 * p.1.val - 1, 2 * p.2.val - 1))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).prodMk
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))

theorem bh9_squareTorus_chart (q : bh9_openSquare) :
    bh9_squareTorus q.val =
      (bh9_openCellHomeomorph (bh9_openSquareParams q)).val := by
  have hq : (fun _ : Fin 1 ↦ Complex.mk
      (2 * (bh9_openSquareParams q).1.val - 1)
      (2 * (bh9_openSquareParams q).2.val - 1)) = q.val :=
    congrArg Subtype.val (bh9_openSquareParams.symm_apply_apply q)
  conv_lhs => rw [← hq]
  exact bh9_squareTorus_openCell (bh9_openSquareParams q)

theorem bh9_half_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (x := 1 / 2) (y := 0) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).mp h
  norm_num at hh

theorem bh9_clamp_eq_half (r : ℝ)
    (h : (bh5_clamp r : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle)) :
    r = 1 / 2 := by
  have hlo : 0 ≤ bh5_clamp r := le_max_left _ _
  have hhi : bh5_clamp r ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hne : bh5_clamp r ≠ 1 := by
    intro hh
    rw [hh, AddCircle.coe_period] at h
    exact bh9_half_ne_zero h.symm
  have hr := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (x := bh5_clamp r) (y := 1 / 2) ⟨hlo, by simpa only [zero_add] using lt_of_le_of_ne hhi hne⟩
    (by constructor <;> norm_num)).mp h
  unfold bh5_clamp at hr
  rcases le_total r 0 with h0 | h0
  · rw [min_eq_right (by linarith), max_eq_left h0] at hr
    norm_num at hr
  · rcases le_total 1 r with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by norm_num)] at hr
      norm_num at hr
    · rwa [min_eq_right h1, max_eq_right h0] at hr

/-- The center of the open torus cell has exactly one preimage under the clamped square.
Source: the affine coordinate formula and injectivity of the circle quotient on the open unit interval. -/
theorem bh9_squareTorus_center_fiber (q : Fin 1 → ℂ) :
    bh9_squareTorus q = bh9_squareTorus 0 ↔ q = 0 := by
  constructor
  · intro h
    have hr := congrFun h 0
    have hi := congrFun h 1
    change (bh5_clamp (((q 0).re + 1) / 2) : UnitAddCircle) =
      (bh5_clamp ((0 + 1) / 2) : UnitAddCircle) at hr
    change (bh5_clamp (((q 0).im + 1) / 2) : UnitAddCircle) =
      (bh5_clamp ((0 + 1) / 2) : UnitAddCircle) at hi
    have hc : bh5_clamp ((0 + 1) / 2) = 1 / 2 := by norm_num [bh5_clamp]
    rw [hc] at hr hi
    have hr' := bh9_clamp_eq_half (((q 0).re + 1) / 2) hr
    have hi' := bh9_clamp_eq_half (((q 0).im + 1) / 2) hi
    funext i
    fin_cases i
    apply Complex.ext <;> dsimp <;> linarith
  · rintro rfl
    rfl

theorem bh9_torusSkeleton_isClosed : IsClosed bh9_torusSkeleton :=
  (isClosed_eq (continuous_apply 0) continuous_const).union
    (isClosed_eq (continuous_apply 1) continuous_const)

theorem bh9_squareTorus_center_mem :
    bh9_squareTorus 0 ∈ bh9_torusSkeletonᶜ := by
  rw [bh9_squareTorus_chart ⟨0, bh9_openSquare_zero⟩]
  exact (bh9_openCellHomeomorph (bh9_openSquareParams ⟨0, bh9_openSquare_zero⟩)).property

def bh9_squareTorusLocalMap :
    pointComplementPair (0 : Fin 1 → ℂ) ⟶ pointComplementPair (bh9_squareTorus 0) :=
  TopPair.ofSubsetHom (TopCat.ofHom bh9_squareTorus) (fun q hq h ↦
    hq ((bh9_squareTorus_center_fiber q).mp h))

def bh9_torusCellToLocal : bh9_torusPair ⟶ pointComplementPair (bh9_squareTorus 0) :=
  TopPair.ofSubsetHom (𝟙 _) (fun _t ht h ↦ bh9_squareTorus_center_mem (h ▸ ht))

theorem bh9_squareTorusLocalMap_bijective :
    Function.Bijective (relativeHomologyMap ℚ 2 bh9_squareTorusLocalMap) := by
  exact bh9_localHomology_bijective_of_chart (0 : Fin 1 → ℂ) (bh9_squareTorus 0)
    bh9_squareTorusLocalMap bh9_squareTorus_center_fiber
    bh9_openSquare bh9_torusSkeletonᶜ bh9_openSquare_isOpen bh9_torusSkeleton_isClosed.isOpen_compl
    bh9_openSquare_zero bh9_squareTorus_center_mem
    (bh9_openSquareParams.trans bh9_openCellHomeomorph) bh9_squareTorus_chart 2

/-- The clamped square carries the disk class to a nonzero relative torus class.
Source: Hatcher, Algebraic Topology, section 2.1, point excision; near the center,
the clamped square is the ordered affine chart of the open torus cell. -/
theorem bh9_squareTorus_diskClass_ne_zero :
    relativeHomologyMap ℚ 2 bh9_squareTorusMap bh5_diskClass ≠ 0 := by
  let d : bh5_diskPair ⟶ puncturedPair ℂ 1 := supportInclusionPairMap (TopCat.of (Fin 1 → ℂ))
    (Set.singleton_subset_iff.mpr
      (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)))
  have hd : relativeHomologyMap ℚ 2 d bh5_diskClass = standardComplexLocalClass ℚ 1 :=
    bh9_diskClass_restrict
  have hc : d ≫ bh9_squareTorusLocalMap = bh9_squareTorusMap ≫ bh9_torusCellToLocal := by
    apply MorphismProperty.Arrow.Hom.ext <;> ext u <;> rfl
  intro h
  have hh := congrArg (relativeHomologyMap ℚ 2 bh9_torusCellToLocal) h
  rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, ← hc,
    relativeHomologyMap_comp, LinearMap.comp_apply, hd] at hh
  simp only [map_zero] at hh
  exact standardComplexLocalClass_ne_zero_for_chart 1
    (bh9_squareTorusLocalMap_bijective.1 (hh.trans (map_zero _).symm))

/-- The image of the prescribed disk class spans the relative top homology of the torus cell.
Source: Hatcher, Algebraic Topology, section 2.2; the relative group has dimension one,
and point excision detects the clamped square class as nonzero. -/
theorem bh9_squareTorus_diskClass_spans (z : RelativeHomology ℚ bh9_torusPair 2) :
    ∃ r : ℚ, r • relativeHomologyMap ℚ 2 bh9_squareTorusMap bh5_diskClass = z := by
  have hspan := (finrank_eq_one_iff_of_nonzero _ bh9_squareTorus_diskClass_ne_zero).mp
    bh9_torus_relativeHomology_finrank
  apply Submodule.mem_span_singleton.mp
  rw [hspan]
  exact Submodule.mem_top

open scoped Simplicial in
/-- On a cut circle, winding is the difference of the integer parts of the two lifted endpoints.
Source: Hatcher, Algebraic Topology, sections 1.1 and 3.1; lift the simplex through
`circleArcHomeomorph` and use invariance of winding under integer translation. -/
theorem bh9_circleWinding_arc (a : ℝ)
    (σ : (TopCat.toSSet.obj (TopCat.of (circleArc a))) _⦋1⦌) :
    circleWinding ((TopCat.toSSet.map
      (topologicalSubsetInclusion (TopCat.of UnitAddCircle) (circleArc a))).app _ σ) =
      ⌊((circleArcHomeomorph a).symm
        ((TopCat.of (circleArc a)).toSSetObjEquiv _ σ (Convexity.StdSimplex.single 1))).val⌋ -
      ⌊((circleArcHomeomorph a).symm
        ((TopCat.of (circleArc a)).toSSetObjEquiv _ σ (Convexity.StdSimplex.single 0))).val⌋ := by
  let F : C(Convexity.StdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun z ↦ ((circleArcHomeomorph a).symm
      ((TopCat.of (circleArc a)).toSSetObjEquiv _ σ z)).val,
      continuous_subtype_val.comp ((circleArcHomeomorph a).symm.continuous.comp
        ((TopCat.of (circleArc a)).toSSetObjEquiv _ σ).continuous)⟩
  apply circleWinding_eq _ F
  intro z
  exact congrArg Subtype.val ((circleArcHomeomorph a).apply_symm_apply
    ((TopCat.of (circleArc a)).toSSetObjEquiv _ σ z))

open scoped Simplicial in
/-- Winding vanishes on every singular edge that lies in the circle cut at zero.
Source: Hatcher, Algebraic Topology, section 1.1; the canonical lift takes values
strictly between zero and one, so both endpoint integer parts vanish. -/
theorem bh9_circleWinding_arc_zero
    (σ : (TopCat.toSSet.obj (TopCat.of (circleArc 0))) _⦋1⦌) :
    circleWinding ((TopCat.toSSet.map
      (topologicalSubsetInclusion (TopCat.of UnitAddCircle) (circleArc 0))).app _ σ) = 0 := by
  rw [bh9_circleWinding_arc]
  have hf (z : circleArc 0) : ⌊((circleArcHomeomorph 0).symm z).val⌋ = (0 : ℤ) := by
    apply Int.floor_eq_zero_iff.mpr
    exact ⟨((circleArcHomeomorph 0).symm z).property.1.le,
      by simpa only [zero_add] using ((circleArcHomeomorph 0).symm z).property.2⟩
  rw [hf, hf, sub_self]

/-- The clamped square induces an isomorphism in relative degree-two rational homology.
Source: Hatcher, Algebraic Topology, section 2.2; both groups are generated by the
prescribed disk class and its nonzero image. -/
theorem bh9_squareTorus_relativeHomology_bijective :
    Function.Bijective (relativeHomologyMap ℚ 2 bh9_squareTorusMap) := by
  constructor
  · intro x y h
    obtain ⟨r, hr⟩ := bh9_diskClass_spans (x - y)
    have hz : r • relativeHomologyMap ℚ 2 bh9_squareTorusMap bh5_diskClass = 0 := by
      rw [← map_smul, hr, map_sub, h, sub_self]
    have hr0 : r = 0 := (smul_eq_zero.mp hz).resolve_right bh9_squareTorus_diskClass_ne_zero
    rw [hr0, zero_smul] at hr
    exact sub_eq_zero.mp hr.symm
  · intro z
    obtain ⟨r, hr⟩ := bh9_squareTorus_diskClass_spans z
    exact ⟨r • bh5_diskClass, (map_smul _ _ _).trans hr⟩

/-- The cell comparison holds up to a single nonzero rational normalization factor.
Source: Hatcher, Algebraic Topology, sections 2.2 and 3.1; both homology classes
are nonzero generators of the same relative group, and evaluation is natural. -/
theorem bh9_torus_cell_up_to_nonzero_scalar :
    ∃ r : ℚ, r ≠ 0 ∧ ∀ a : RelativeCohomology ℚ bh9_torusPair 2,
      bh8_torusCoefficient (relativeCohomologyToAbsolute ℚ bh9_torusPair 2 a) =
        r * relativeCohomologyEquivDualHomology ℚ bh5_diskPair 2
          (relativeCohomologyMap ℚ 2 bh9_squareTorusMap a) bh5_diskClass := by
  obtain ⟨z, hz, -⟩ := bh9_torus_functional_representable bh8_torusCoefficient
  obtain ⟨r, hr⟩ := bh9_squareTorus_diskClass_spans
    ((relativeHomologyProjection ℚ bh9_torusPair 2).hom z)
  have he (a : RelativeCohomology ℚ bh9_torusPair 2) :
      bh8_torusCoefficient (relativeCohomologyToAbsolute ℚ bh9_torusPair 2 a) =
        r * relativeCohomologyEquivDualHomology ℚ bh5_diskPair 2
          (relativeCohomologyMap ℚ 2 bh9_squareTorusMap a) bh5_diskClass := by
    calc
      _ = cohomologyEquivDualHomology ℚ _ 2
          (relativeCohomologyToAbsolute ℚ bh9_torusPair 2 a) z := (hz _).symm
      _ = relativeCohomologyEquivDualHomology ℚ bh9_torusPair 2 a
          ((relativeHomologyProjection ℚ bh9_torusPair 2).hom z) :=
        cohomologyEquivDualHomology_relativeCohomologyToAbsolute ℚ bh9_torusPair 2 a z
      _ = relativeCohomologyEquivDualHomology ℚ bh9_torusPair 2 a
          (r • relativeHomologyMap ℚ 2 bh9_squareTorusMap bh5_diskClass) :=
        congrArg (relativeCohomologyEquivDualHomology ℚ bh9_torusPair 2 a) hr.symm
      _ = r * relativeCohomologyEquivDualHomology ℚ bh9_torusPair 2 a
          (relativeHomologyMap ℚ 2 bh9_squareTorusMap bh5_diskClass) := map_smul _ _ _
      _ = _ := congrArg (r * ·)
        (relativeCohomologyEquivDualHomology_relativeCohomologyMap ℚ 2
          bh9_squareTorusMap a bh5_diskClass).symm
  refine ⟨r, ?_, he⟩
  intro hr0
  obtain ⟨a, ha, -⟩ := bh9_torus_topCup_relative_lift
  have h := he a
  rw [ha, bh9_coefficient_cup, hr0, zero_mul] at h
  exact one_ne_zero h

end HodgeLean.Adapters
