module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesSteps
public import HodgeLean.Foundations.Library.Families.AbelianDeformGluing

/-! # Assembly C6 of the marked-class map for split square-zero extensions

Private helpers for the body of `split_markedSmoothLift_classes_aux`
(`AbelianDeformMarkedClassesProofs`), which reaches them through `import all` and defines the
class map as `classOf (refData f K I)`. The assembly
follows §"Assembly C6".

* For each finite `I`, `refData` chooses the split reference `x₀` with its projection (C1a), a
  lift atlas on the given cover (C1c), a cocycle realizing `x₀` (C2a) and an ideal tensor
  comparison (C4b).
* For each marked lift `x`, `change` chooses a cocycle realizing `x` (C2a) and the change cycle
  from the reference cocycle (C2b); `classOf` is the class of that cycle under the comparison.
* The four conjuncts: surjectivity from the twist by `H¹` and C3c (`classOf_surjective`),
  marked isomorphism from C3a–C3c (`classOf_eq_iff`), coefficient base change from C1b, C2b,
  C3d and C5a–C5c (`classOf_baseChange`), and the reference class from C3c
  (`classOf_reference`).
-/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing.AbelianDeformMarkedClassesC6Fill

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)

/-- Reference data of the split extension by `I` on the cover `K`: the split lift with its
projection, a lift atlas, a cocycle realizing the split lift and an ideal tensor comparison. -/
private structure RefData {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (K : X.OrderedAffineCover)
    (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] where
  x₀ : MarkedSmoothLift f π[k, I]
  p : x₀.Y ⟶ X
  hp : IsPullback p x₀.g f (SquareZero.toBase k I)
  hpr : x₀.reduction ≫ p = 𝟙 X
  A : LiftAtlas π[k, I] f K
  e : A.Transitions
  he : e.IsCocycle
  hre : e.Realizes x₀
  compare : (derivationCech f k K).homology 1 ⊗[k] I ≃+
    (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I]) K).homology 1
  hcompare : IsIdealTensorComparison f K I compare

section Split

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  {K : X.OrderedAffineCover}

/-- Steps C1a, C1c, C2a and C4b give reference data for every finite `I`. -/
private theorem nonempty_refData (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f]
    (K : X.OrderedAffineCover) (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
    [Module kᵐᵒᵖ I] [IsCentralScalar k I] : Nonempty (RefData f K I) := by
  have hπ : Function.Surjective π[k, I] := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hI : RingHom.ker π[k, I] * RingHom.ker π[k, I] = ⊥ :=
    (pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k I)
  obtain ⟨x₀, p, hp, hpr⟩ := exists_split_markedSmoothLift f I
  obtain ⟨A⟩ := nonempty_liftAtlas_split f I K
  obtain ⟨e, he, hre⟩ := exists_isCocycle_realizes hπ hI A x₀
  obtain ⟨compare, hcompare⟩ := exists_isIdealTensorComparison f K I
  exact ⟨⟨x₀, p, hp, hpr, A, e, he, hre, compare, hcompare⟩⟩

/-- The reference data chosen for `I`; its fields are its specification. -/
-- choice-def: the class map of the assembly is defined by choice of a reference;
-- `classOf_reference` and the fields of `RefData` characterize it.
private noncomputable def refData (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f]
    (K : X.OrderedAffineCover) (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]
    [Module kᵐᵒᵖ I] [IsCentralScalar k I] : RefData f K I :=
  Classical.choice (nonempty_refData f K I)

variable {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]

/-- Steps C2a and C2b: every marked lift has a realizing cocycle on the reference atlas and a
change cycle from the reference cocycle. -/
private theorem exists_change (R : RefData f K I) (x : MarkedSmoothLift f π[k, I]) :
    ∃ q : R.A.Transitions ×
        (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
          K).cycles 1,
      q.1.IsCocycle ∧ q.1.Realizes x ∧ R.e.ChangesBy q.1 q.2 := by
  have hπ : Function.Surjective π[k, I] := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hI : RingHom.ker π[k, I] * RingHom.ker π[k, I] = ⊥ :=
    (pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k I)
  obtain ⟨e', he', hre'⟩ :=
    exists_isCocycle_realizes hπ hI R.A x
  obtain ⟨z, hz⟩ := exists_changesBy_of_isCocycle hπ hI R.he he'
  exact ⟨(e', z), he', hre', hz⟩

/-- The realizing cocycle and change cycle chosen for `x`. -/
-- choice-def: one realizing cocycle and change cycle per lift; `change_spec` characterizes it.
private noncomputable def change (R : RefData f K I) (x : MarkedSmoothLift f π[k, I]) :
    R.A.Transitions ×
      (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
        K).cycles 1 :=
  Classical.choose (exists_change R x)

private theorem change_spec (R : RefData f K I) (x : MarkedSmoothLift f π[k, I]) :
    (change R x).1.IsCocycle ∧ (change R x).1.Realizes x ∧
      R.e.ChangesBy (change R x).1 (change R x).2 :=
  Classical.choose_spec (exists_change R x)

/-- The class of a marked lift: the change class from the reference, through the
comparison. -/
private noncomputable def classOf (R : RefData f K I) (x : MarkedSmoothLift f π[k, I]) :
    (derivationCech f k K).homology 1 ⊗[k] I :=
  R.compare.symm
    (((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
      K).homologyπ 1).hom (change R x).2)

/-- The comparison sends the class of `x` to the class of its chosen change cycle. -/
private theorem compare_classOf (R : RefData f K I) (x : MarkedSmoothLift f π[k, I]) :
    R.compare (classOf R x) =
      ((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π[k, I])) (RingHom.ker π[k, I])
        K).homologyπ 1).hom (change R x).2 :=
  R.compare.apply_symm_apply _

/-- The split reference has class zero (C3c with the zero change of the reference cocycle). -/
private theorem classOf_reference (R : RefData f K I) : classOf R R.x₀ = 0 := by
  have hπ : Function.Surjective π[k, I] := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hI : RingHom.ker π[k, I] * RingHom.ker π[k, I] = ⊥ :=
    (pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k I)
  obtain ⟨-, h0, hz0⟩ := change_spec R R.x₀
  have hself : R.e.ChangesBy R.e 0 := by
    intro s W hs hW hi hj x
    simp only [map_zero, sub_self]
    exact (map_zero _).symm
  have h := (homologyπ_eq_iff_realizes hπ hI R.hre 0 _
    hself hz0).2 h0
  change R.compare.symm _ = 0
  rw [← h, map_zero, map_zero]

/-- Conjunct (a): every class is the class of a lift, by the twist of the reference cocycle
by a representative (`smooth_lift_twist_by_H1`) and C3c. -/
private theorem classOf_surjective [Smooth f] [IsSeparated f] (R : RefData f K I) :
    Function.Surjective (classOf R) := by
  have hπ : Function.Surjective π[k, I] := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hI : RingHom.ker π[k, I] * RingHom.ker π[k, I] = ⊥ :=
    (pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k I)
  intro t
  obtain ⟨z, e', Y, hz, hch, -, hre'⟩ :=
    smooth_lift_twist_by_H1 π[k, I] hπ hI f R.A R.e R.he
      (R.compare t)
  refine ⟨Y, ?_⟩
  obtain ⟨-, hY, hzY⟩ := change_spec R Y
  have h := (homologyπ_eq_iff_realizes hπ hI hre' z _
    hch hzY).2 hY
  change R.compare.symm _ = t
  rw [← h, hz, AddEquiv.symm_apply_apply]

/-- Conjunct (b): equal classes exactly for lifts isomorphic over the base compatibly with
the marks (C3a, C3b, C3c). -/
private theorem classOf_eq_iff (R : RefData f K I) (x y : MarkedSmoothLift f π[k, I]) :
    classOf R x = classOf R y ↔
      ∃ e : x.Y ≅ y.Y, e.hom ≫ y.g = x.g ∧ x.reduction ≫ e.hom = y.reduction := by
  have hπ : Function.Surjective π[k, I] := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hI : RingHom.ker π[k, I] * RingHom.ker π[k, I] = ⊥ :=
    (pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k I)
  obtain ⟨-, hx, hzx⟩ := change_spec R x
  obtain ⟨-, hy, hzy⟩ := change_spec R y
  change R.compare.symm _ = R.compare.symm _ ↔ _
  rw [R.compare.symm.injective.eq_iff]
  constructor
  · intro h
    exact exists_markedIso_of_realizes hπ hI
      ((homologyπ_eq_iff_realizes hπ hI hx _ _ hzx hzy).1 h)
      hy
  · rintro ⟨ψ, hψg, hψr⟩
    exact ((homologyπ_eq_iff_realizes hπ hI hy _ _ hzy hzx).2
      (realizes_of_markedIso hx ψ hψg hψr)).symm

variable {J : Type u} [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J]

/-- Conjunct (c): classes move under `id ⊗ φ` along base change of lifts. The reference atlas
for `I` is base changed (C5a), the reference and `x` are carried to it (C1b, C5b), the change
class there is computed by C5c and compared with the reference atlas for `J` by C3d. -/
private theorem classOf_baseChange (RI : RefData f K I) (RJ : RefData f K J) (φ : I →ₗ[k] J)
    (x : MarkedSmoothLift f π[k, I]) (y : MarkedSmoothLift f π[k, J])
    (hc : ∃ c : y.Y ⟶ x.Y,
      IsPullback c y.g x.g (SquareZero.specMap k φ) ∧ y.reduction ≫ c = x.reduction) :
    classOf RJ y = TensorProduct.map LinearMap.id φ (classOf RI x) := by
  have hπJ : Function.Surjective π[k, J] := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  have hIJ : RingHom.ker π[k, J] * RingHom.ker π[k, J] = ⊥ :=
    (pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq k J)
  obtain ⟨c, hc, hcr⟩ := hc
  obtain ⟨A', ⟨B⟩⟩ := exists_atlasBaseChange φ RI.A
  obtain ⟨c₀, hc₀, hc₀r⟩ := exists_baseChange_of_split_markedSmoothLift φ RI.x₀ RI.p RI.hp
    RI.hpr RJ.x₀ RJ.p RJ.hp RJ.hpr
  obtain ⟨e₀', he₀', hre₀', hrel₀⟩ := exists_realizes_baseChange B RI.hre RJ.x₀ c₀ hc₀ hc₀r
  obtain ⟨-, hx, hzx⟩ := change_spec RI x
  obtain ⟨e', he', hre', hrel⟩ := exists_realizes_baseChange B hx y c hc hcr
  obtain ⟨z', hz'⟩ := exists_changesBy_of_isCocycle hπJ hIJ
    he₀' he'
  have h5 := homologyπ_baseChange B RI.hcompare RJ.hcompare hrel₀ hrel (change RI x).2 z' hzx hz'
  obtain ⟨-, hy, hzy⟩ := change_spec RJ y
  have h3 := homologyπ_eq_of_realizes_two_atlases hπJ hIJ
    RJ.hre hy hre₀' hre' (change RJ y).2 z' hzy hz'
  change RJ.compare.symm _ = _
  rw [h3]
  exact h5

end Split

#print axioms classOf_reference
#print axioms classOf_surjective
#print axioms classOf_eq_iff
#print axioms classOf_baseChange

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing.AbelianDeformMarkedClassesC6Fill
