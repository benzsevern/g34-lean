module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassStepsDefs
public import HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentationDefs
public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorRosatiClassDefs
import HodgeLean.Foundations.Library.Families.FLTMarkedRepProofs
import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldSteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassInputs
import HodgeLean.Adapters.AbelianHomPullback
import HodgeLean.Foundations.Symplectic
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_nonempty_sliceAt_zero_mumfordBundle_iso_unit_and_swap
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # Class-level steps of an analytic generator (bodies)

Bodies of `WeilAnalyticGeneratorClassSteps`. Filled: `rosatiClasses_eq_of_classRosatiSkew_aux`
(the classes of the two signed Rosati lines agree, from the Künneth form of the class of a Mumford
pull-back), `rosatiLines_iso_of_class_eq_aux` (seesaw: the Rosati lines of group endomorphisms are
trivial on both axes by the slice-at-zero triviality of the Mumford bundle, so equal classes give
isomorphic lines, through the seesaw input of `WeilAnalyticGeneratorClassInputs`),
`polarisationClass_eq_homPullback_of_iso_aux` (naturality of the Chern class),
`rosatiLines_iso_of_classRosatiSkew_aux` (from the two split statements; the negative generator
`a ≫ [-1]` is a group endomorphism because the inverse of a commutative group object is a monoid
morphism) and `squareRelation_of_homPullback_sq_aux` (`a ≫ a` and the pointwise power `[-3]` are
pointed with equal degree-one pull-backs, so they agree by
`G34PaperModuliU4cPointed.pointed_hom_ext_of_homPullback`). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps
open HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentation (IsGroupEnd)
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassStepsProofs

/-- Every 2-vector is a finite sum of pure wedges `xₖ ∧ yₖ` (`exteriorPower.ιMulti_span`). -/
private theorem exists_sum_ιMulti_two {V : Type} [AddCommGroup V] [Module ℚ V]
    (ω : ⋀[ℚ]^2 V) : ∃ (r : ℕ) (x y : Fin r → V), ω = ∑ k, exteriorPower.ιMulti ℚ 2 ![x k, y k] := by
  have hω : ω ∈ Submodule.span ℚ (Set.range (exteriorPower.ιMulti ℚ 2 (M := V))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  obtain ⟨r, c, w, hw⟩ := Submodule.mem_span_set'.mp hω
  choose v hv using fun k ↦ (w k).2
  refine ⟨r, fun k ↦ c k • v k 0, fun k ↦ v k 1, hw.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)⟩
  rw [← hv k]
  have hupd : (![c k • v k 0, v k 1] : Fin 2 → V) = Function.update (v k) 0 (c k • v k 0) := by
    funext i
    fin_cases i <;> simp
  rw [hupd, AlternatingMap.map_update_smul, Function.update_eq_self]

/-- For `ω = ∑ xₖ ∧ yₖ` and `J` Rosati-skew for `ω`, every bilinear `B` satisfies
`∑ B(xₖ, J yₖ) - B(yₖ, J xₖ) = -∑ B(J xₖ, yₖ) - B(J yₖ, xₖ)`: contract the skew identity with the
coordinate forms of a basis. -/
private theorem sum_bilin_eq_neg_of_isRosatiSkew {V W : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W] {r : ℕ} (x y : Fin r → V)
    (J : V →ₗ[ℚ] V)
    (hskew : Symplectic.IsRosatiSkew (∑ k, exteriorPower.ιMulti ℚ 2 ![x k, y k]) J)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] W) :
    ∑ k, (B (x k) (J (y k)) - B (y k) (J (x k))) =
      -∑ k, (B (J (x k)) (y k) - B (J (y k)) (x k)) := by
  have hφ : ∀ φ : Module.Dual ℚ V, ∑ k, (φ (x k) • J (y k) - φ (y k) • J (x k) +
      (φ (J (x k)) • y k - φ (J (y k)) • x k)) = 0 := by
    intro φ
    have h := LinearMap.congr_fun hskew φ
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.dualMap_apply, map_sum,
      LinearMap.sum_apply, Symplectic.contract_ιMulti, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, map_sub, map_smul] at h
    rw [Finset.sum_add_distrib, h, add_neg_cancel]
  let b := Module.finBasis ℚ V
  have hB : ∀ α β, B α β = ∑ i, B (b i) (b.coord i α • β) := by
    intro α β
    conv_lhs => rw [← b.sum_repr α]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.Basis.coord_apply]
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  calc ∑ k, (B (x k) (J (y k)) - B (y k) (J (x k)) + (B (J (x k)) (y k) - B (J (y k)) (x k)))
      = ∑ k, ∑ i, (B (b i) (b.coord i (x k) • J (y k)) - B (b i) (b.coord i (y k) • J (x k)) +
          (B (b i) (b.coord i (J (x k)) • y k) - B (b i) (b.coord i (J (y k)) • x k))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hB (x k), hB (y k), hB (J (x k)), hB (J (y k)), ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    _ = ∑ i, B (b i) (∑ k, (b.coord i (x k) • J (y k) - b.coord i (y k) • J (x k) +
          (b.coord i (J (x k)) • y k - b.coord i (J (y k)) • x k))) := by
        rw [Finset.sum_comm]
        simp only [map_sum, map_sub, map_add]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hφ (b.coord i), map_zero]

/-- The negated endomorphism `a ≫ (-1)` pulls back by `-a^*` on `H¹` (`spec_homPullback_zpow` at `-1`). -/
private theorem homPullback_signedGenerator_false {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) :
    haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
    haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
    haveI : Smooth X.f := X.bundle.smooth
    homPullback (signedGenerator X a false) 1 = -homPullback a 1 := by
  haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
  haveI : Smooth X.f := X.bundle.smooth
  letI := X.L.grpObjOverMk
  have hι : (ι[Over.mk X.f]).left = Polarisation.negMor X.f X.L :=
    congrArg Subtype.val X.L.grpObjOverMk_inv_eq
  have he : signedGenerator X a false = a ^ (-1 : ℤ) := by
    rw [zpow_neg_one, CategoryTheory.Hom.inv_def]
    exact (if_neg Bool.false_ne_true).trans (congrArg (a ≫ ·) (Over.OverMorphism.ext hι.symm))
  rw [he, spec_homPullback_zpow, Int.cast_neg, Int.cast_one, neg_one_smul]

/-- Proof (split of `rosatiLines_iso_of_classRosatiSkew_aux`, class step): for a group
endomorphism `a` whose degree-one pull-back is skew for the class of the polarisation, the classes
on `X ×_ℂ X` of the signed Rosati lines `(1 × a_±)^* M` and `(a_∓ × 1)^* M` agree. -/
theorem rosatiClasses_eq_of_classRosatiSkew_aux {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) (ha : IsGroupEnd X a.left) (hskew : ClassRosatiSkew X a)
    (positive : Bool) :
    rosatiSecondClass X (signedGenerator X a positive) =
      rosatiFirstClass X (signedGenerator X a (!positive)) := by
  haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
  haveI : Smooth X.f := X.bundle.smooth
  haveI : IsIntegral (Over.mk (Limits.pullback.fst X.f X.f ≫ X.f)).left :=
    isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
  haveI : Smooth (Over.mk (Limits.pullback.fst X.f X.f ≫ X.f)).hom :=
    (inferInstance : Smooth (Limits.pullback.fst X.f X.f ≫ X.f))
  haveI : IsProjective (Over.mk (Limits.pullback.fst X.f X.f ≫ X.f)).hom :=
    spec_g3c_isProjective_pullback X.f X.f
  letI := X.L.grpObjOverMk
  letI := (torusCohomology_cupProductOf (Over.mk X.f)).finite
  obtain ⟨r, x, y, hxy⟩ := exists_sum_ιMulti_two
    (polarizationVec (torusCohomology_cupProductOf (Over.mk X.f)) (polarisationClass X))
  have hs : Symplectic.IsRosatiSkew (∑ k, exteriorPower.ιMulti ℚ 2 ![x k, y k]) (homPullback a 1) := by
    have h := hskew
    unfold ClassRosatiSkew at h
    rwa [hxy] at h
  have hsec : ∀ b : Over.mk X.f ⟶ Over.mk X.f, rosatiSecondClass X b =
      ∑ k, ((cupProductOf (Over.mk (Limits.pullback.fst X.f X.f ≫ X.f))).cup (rfl : 1 + 1 = 2)
          (homPullback (Over.homMk (Limits.pullback.fst X.f X.f) rfl :
            Over.mk (Limits.pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) 1 (x k))
          (homPullback (Over.homMk (Limits.pullback.snd X.f X.f) Limits.pullback.condition.symm :
            Over.mk (Limits.pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) 1 (homPullback b 1 (y k))) -
        (cupProductOf (Over.mk (Limits.pullback.fst X.f X.f ≫ X.f))).cup (rfl : 1 + 1 = 2)
          (homPullback (Over.homMk (Limits.pullback.fst X.f X.f) rfl :
            Over.mk (Limits.pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) 1 (y k))
          (homPullback (Over.homMk (Limits.pullback.snd X.f X.f) Limits.pullback.condition.symm :
            Over.mk (Limits.pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) 1 (homPullback b 1 (x k)))) := by
    intro b
    have h := productLineClass_mumfordPullbackLine_eq_sum X (𝟙 _) b x y hxy
    simp only [spec_homPullback_id, LinearMap.id_apply] at h
    set_option maxRecDepth 4096 in
    refine Eq.trans ?_ h
    unfold rosatiSecondClass
    congr 2
  have hfst : ∀ c : Over.mk X.f ⟶ Over.mk X.f, rosatiFirstClass X c =
      ∑ k, ((cupProductOf (Over.mk (Limits.pullback.fst X.f X.f ≫ X.f))).cup (rfl : 1 + 1 = 2)
          (homPullback (Over.homMk (Limits.pullback.fst X.f X.f) rfl :
            Over.mk (Limits.pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) 1 (homPullback c 1 (x k)))
          (homPullback (Over.homMk (Limits.pullback.snd X.f X.f) Limits.pullback.condition.symm :
            Over.mk (Limits.pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) 1 (y k)) -
        (cupProductOf (Over.mk (Limits.pullback.fst X.f X.f ≫ X.f))).cup (rfl : 1 + 1 = 2)
          (homPullback (Over.homMk (Limits.pullback.fst X.f X.f) rfl :
            Over.mk (Limits.pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) 1 (homPullback c 1 (y k)))
          (homPullback (Over.homMk (Limits.pullback.snd X.f X.f) Limits.pullback.condition.symm :
            Over.mk (Limits.pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) 1 (x k))) := by
    intro c
    have h := productLineClass_mumfordPullbackLine_eq_sum X c (𝟙 _) x y hxy
    simp only [spec_homPullback_id, LinearMap.id_apply] at h
    set_option maxRecDepth 4096 in
    refine Eq.trans ?_ h
    unfold rosatiFirstClass
    congr 2
  have key := sum_bilin_eq_neg_of_isRosatiSkew x y (homPullback a 1) hs
    (((cupProductOf (Over.mk (Limits.pullback.fst X.f X.f ≫ X.f))).cup (rfl : 1 + 1 = 2)).compl₁₂
      (homPullback (Over.homMk (Limits.pullback.fst X.f X.f) rfl :
        Over.mk (Limits.pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) 1)
      (homPullback (Over.homMk (Limits.pullback.snd X.f X.f) Limits.pullback.condition.symm :
        Over.mk (Limits.pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) 1))
  simp only [LinearMap.compl₁₂_apply] at key
  have hpos : signedGenerator X a true = a := if_pos rfl
  have hneg := homPullback_signedGenerator_false X a
  cases positive
  · rw [Bool.not_false, hpos, hsec, hfst, hneg]
    simp only [LinearMap.neg_apply, map_neg]
    rw [neg_eq_iff_eq_neg.mp key.symm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by abel
  · rw [Bool.not_true, hpos, hsec, hfst, hneg]
    simp only [LinearMap.neg_apply, map_neg]
    rw [key, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by abel

/-- A group endomorphism fixes the origin over `X.f`. -/
private theorem one_comp_eq_of_isGroupEnd {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (e : X.A ⟶ X.A) (he : IsGroupEnd X e) :
    (X.L.one X.f).1 ≫ e = (X.L.one X.f).1 := by
  obtain ⟨he', hhom⟩ := he
  let _inst : Group (SchemeHomOver X.f X.f) := X.L.pointGroup X.f
  have h := hhom X.f (X.L.one X.f) (X.L.one X.f)
  rw [X.L.one_mul] at h
  have h' : CerednikDrinfeld.QM.pushPt e he' (X.L.one X.f) *
        CerednikDrinfeld.QM.pushPt e he' (X.L.one X.f) =
      CerednikDrinfeld.QM.pushPt e he' (X.L.one X.f) * 1 := by
    rw [mul_one]
    exact h.symm
  exact congrArg Subtype.val (mul_left_cancel h')

open MonoidalCategory in
/-- The pull-back of `φ^* M` along `x` is trivial when `x ≫ φ` factors through a map `s` that
trivialises `M`. -/
private theorem nonempty_pullback_pullback_iso_unit {U V W Y : Scheme.{0}} (x : U ⟶ Y)
    (φ : Y ⟶ W) (a : U ⟶ V) (s : V ⟶ W) (h : x ≫ φ = a ≫ s) (M : W.Modules)
    (e : Nonempty ((Scheme.Modules.pullback s).obj M ≅ 𝟙_ V.Modules)) :
    Nonempty ((Scheme.Modules.pullback x).obj ((Scheme.Modules.pullback φ).obj M) ≅
      𝟙_ U.Modules) := by
  obtain ⟨e⟩ := e
  exact ⟨(Scheme.Modules.pullbackComp x φ).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M ≪≫
    ((Scheme.Modules.pullbackComp a s).app M).symm ≪≫ (Scheme.Modules.pullback a).mapIso e ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso a⟩

open MonoidalCategory in
/-- Two objects isomorphic to the unit are isomorphic. -/
private theorem nonempty_iso_of_iso_unit {C : Type*} [Category C] [MonoidalCategory C] {A B : C}
    (h₁ : Nonempty (A ≅ 𝟙_ C)) (h₂ : Nonempty (B ≅ 𝟙_ C)) : Nonempty (A ≅ B) :=
  ⟨h₁.some ≪≫ h₂.some.symm⟩

/-- Proof (split of `rosatiLines_iso_of_classRosatiSkew_aux`, seesaw step): for group
endomorphisms `b` and `c`, the lines `(1 × b)^* M` and `(c × 1)^* M` on `X ×_ℂ X` are trivial on
both axes, so equal classes make them isomorphic. -/
theorem rosatiLines_iso_of_class_eq_aux {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (b c : Over.mk X.f ⟶ Over.mk X.f) (hb : IsGroupEnd X b.left) (hc : IsGroupEnd X c.left)
    (h : rosatiSecondClass X b = rosatiFirstClass X c) :
    Nonempty (rosatiSecondLine X b ≅ rosatiFirstLine X c) := by
  have hb0 := one_comp_eq_of_isGroupEnd X b.left hb
  have hc0 := one_comp_eq_of_isGroupEnd X c.left hc
  have hbw : b.left ≫ (X.L.one X.f).1 = (X.L.one X.f).1 :=
    congrArg Subtype.val (X.L.one_natural X.f X.f b.left (Over.w b))
  have hcw : c.left ≫ (X.L.one X.f).1 = (X.L.one X.f).1 :=
    congrArg Subtype.val (X.L.one_natural X.f X.f c.left (Over.w c))
  obtain ⟨h₁, h₂⟩ := Polarisation.nonempty_sliceAt_zero_mumfordBundle_iso_unit_and_swap
    ℂ X.f X.L X.comm X.pol X.pol_isInvertible
  have ht : Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = 𝟙 _ := Spec.map_id _
  have hz : X.f ≫ (RelativeGroupLaw.AlgPoints.toPoint (0 : X.L.AlgPoints X.comm ℂ)).1 =
      (X.L.one X.f).1 :=
    congrArg Subtype.val (X.L.one_natural (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))) X.f X.f
      (by rw [ht, Category.comp_id]))
  let v : X.A ⟶ Limits.pullback X.f (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))) :=
    Limits.pullback.lift (𝟙 X.A) X.f (by rw [Category.id_comp, ht, Category.comp_id])
  have e₂ := h₂.map fun e ↦ ((Scheme.Modules.pullbackComp
    (Polarisation.sliceAt X.f (RelativeGroupLaw.AlgPoints.toPoint (0 : X.L.AlgPoints X.comm ℂ)))
    (Limits.pullbackSymmetry X.f X.f).hom).app (Polarisation.mumfordBundle X.f X.L X.pol)).symm ≪≫ e
  unfold rosatiSecondClass rosatiFirstClass at h
  refine (nonempty_iso_of_productLineClass_eq X _ _ ?_ ?_ h :)
  · refine nonempty_iso_of_iso_unit
      (nonempty_pullback_pullback_iso_unit _ _ v _ ?_ _ h₁)
      (nonempty_pullback_pullback_iso_unit _ _ (c.left ≫ v) _ ?_ _ h₁)
    · apply Limits.pullback.hom_ext <;>
        simp [v, Polarisation.sliceAt, hb0, hz]
    · apply Limits.pullback.hom_ext <;>
        simp [v, Polarisation.sliceAt, hz, hcw]
  · refine nonempty_iso_of_iso_unit
      (nonempty_pullback_pullback_iso_unit _ _ (b.left ≫ v) _ ?_ _ e₂)
      (nonempty_pullback_pullback_iso_unit _ _ v _ ?_ _ e₂)
    · apply Limits.pullback.hom_ext <;>
        simp [v, Polarisation.sliceAt, hz, hbw]
    · apply Limits.pullback.hom_ext <;>
        simp [v, Polarisation.sliceAt, hc0, hz]

/-- For a group endomorphism `a` whose degree-one pull-back is skew for the class of the
polarisation, the signed Rosati lines of `a` on `X ×_ℂ X` are isomorphic (from the two split
statements above). -/
theorem rosatiLines_iso_of_classRosatiSkew_aux {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) (ha : IsGroupEnd X a.left) (hskew : ClassRosatiSkew X a)
    (positive : Bool) :
    Nonempty (rosatiSecondLine X (signedGenerator X a positive) ≅
      rosatiFirstLine X (signedGenerator X a (!positive))) := by
  have hneg : IsGroupEnd X (Polarisation.negMor X.f X.L) := by
    letI := X.L.grpObjOverMk
    haveI : IsCommMonObj (Over.mk X.f) := X.L.isCommMonObj_grpObjOverMk_iff_mul_comm.2 X.comm
    have hι : (Over.homMk (Polarisation.negMor X.f X.L) (Polarisation.negMor_over X.f X.L) :
        Over.mk X.f ⟶ Over.mk X.f) = ι[Over.mk X.f] :=
      Over.OverMorphism.ext (congrArg Subtype.val X.L.grpObjOverMk_inv_eq).symm
    refine FLTMarkedRepProofs.isGroupEnd_of_isMonHom X _ (Polarisation.negMor_over X.f X.L) ?_
    rw [hι]
    infer_instance
  have hsigned (b : Bool) : IsGroupEnd X (signedGenerator X a b).left := by
    cases b
    · change IsGroupEnd X (a.left ≫ Polarisation.negMor X.f X.L)
      exact FLTMarkedRepProofs.isGroupEnd_comp X a.left _ ha hneg
    · exact ha
  exact rosatiLines_iso_of_class_eq_aux X _ _ (hsigned positive) (hsigned (!positive))
    (rosatiClasses_eq_of_classRosatiSkew_aux X a ha hskew positive)

/-- Proof (naturality step of the split of `G34PaperHmwcFramedClassStepsProofs.polarisationClass_of_framedCubicAt_aux`):
when an isomorphism `e : X ≅ Y` carries the polarisation of `X` to a line `N` on `Y`, the class of the polarisation is
the pull-back by `e` of the class of `N`. -/
theorem polarisationClass_eq_homPullback_of_iso_aux {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) {Y : Over (Spec (CommRingCat.of ℂ))} [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (e : Over.mk X.f ≅ Y)
    (N : Curves.Picard.LineBundles.Line Y.left)
    (hN : Nonempty ((Scheme.Modules.pullback e.inv.left).obj X.pol ≅ N.module)) :
    haveI := FLTComplexAdapters.isIntegral_left X
    haveI := FLTComplexAdapters.isProjective_hom X
    polarisationClass X = homPullback e.hom 2
      (LefschetzOneOne.rationalChernClass Y
        (LefschetzOneOne.StageTwo.analytifiedPicardClass Y N)) := by
  haveI := FLTComplexAdapters.isIntegral_left X
  haveI := FLTComplexAdapters.isProjective_hom X
  obtain ⟨ψ⟩ := hN
  have hid : e.hom.left ≫ e.inv.left = 𝟙 X.A := by
    rw [← Over.comp_left, e.hom_inv_id, Over.id_left]
    rfl
  -- `X.pol ≅ e.hom^* N`: pull `hN` back along `e.hom` and cancel `e.hom ≫ e.inv = 𝟙`.
  let φ : (polarisationLine X).module ≅ (N.pullback e.hom.left).module :=
    ((Scheme.Modules.pullbackId X.A).app X.pol).symm ≪≫
      eqToIso (congrArg (fun g ↦ (Scheme.Modules.pullback g).obj X.pol) hid.symm) ≪≫
      ((Scheme.Modules.pullbackComp e.hom.left e.inv.left).app X.pol).symm ≪≫
      (Scheme.Modules.pullback e.hom.left).mapIso ψ
  have hcls : LefschetzOneOne.StageTwo.analytifiedPicardClass (Over.mk X.f) (polarisationLine X) =
      LefschetzOneOne.StageTwo.analytifiedPicardClass (Over.mk X.f) (N.pullback e.hom.left) :=
    (LefschetzOneOne.StageTwo.framePicardMap_analytification _ _
      (LefschetzOneOne.StageTwo.AnalyticPullback.analytifiedLine _ (N.pullback e.hom.left))
      ⟨(LefschetzOneOne.analytifyModules _).mapIso φ⟩).symm.trans
      (LefschetzOneOne.StageTwo.framePicardMap_analytification _ _ _ ⟨Iso.refl _⟩)
  rw [← WeilAnalyticGeneratorClassSteps.rationalChernClass_analytifiedPicardClass_pullback e.hom N,
    ← hcls]
  rfl

/-- A group endomorphism whose degree-one pull-back squares to `-3` satisfies the quadratic
relation `a² + [3] = 0` on complex points. -/
theorem squareRelation_of_homPullback_sq_aux {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) (ha : IsGroupEnd X a.left)
    (hsq : haveI := FLTComplexAdapters.isIntegral_left X
      haveI := FLTComplexAdapters.isProjective_hom X
      homPullback a 1 ∘ₗ homPullback a 1 = (-3 : ℚ) • LinearMap.id) :
    SquareRelation X (Point.map a) := by
  haveI := FLTComplexAdapters.isIntegral_left X
  haveI := FLTComplexAdapters.isProjective_hom X
  letI := X.L.grpObjOverMk
  haveI : IsMonHom a := by
    have h := WeilAnalyticGeneratorFieldSteps.isMonHom_of_isGroupEnd X a.left (Over.w a) ha
    rwa [Over.homMk_eta] at h
  -- `a ≫ a` and the pointwise power `[-3]` are pointed and have the same degree-one pull-back.
  have hsq' : a ≫ a = (𝟙 (Over.mk X.f)) ^ (-3 : ℤ) := by
    apply HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cPointed.pointed_hom_ext_of_homPullback
    · change (1 : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Over.mk X.f) ≫ (a ≫ a) = 1
      exact MonObj.one_comp (a ≫ a)
    · change (1 : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Over.mk X.f) ≫
          (𝟙 (Over.mk X.f)) ^ (-3 : ℤ) = 1
      rw [GrpObj.comp_zpow, Category.comp_id, one_zpow]
    · rw [spec_homPullback_comp, hsq, spec_homPullback_zpow, spec_homPullback_id]
      norm_num
  intro p
  let t := 𝟙 (Spec (CommRingCat.of ℂ))
  letI := X.L.pointGroup t
  let φ : (Over.mk t ⟶ Over.mk X.f) →* SchemeHomOver t X.f :=
    { toFun := overHomToSchemeHomOver
      map_one' := X.L.overHomToSchemeHomOver_one t
      map_mul' := X.L.overHomToSchemeHomOver_mul t }
  have hnat (k : ℕ) (u : SchemeHomOver t X.f) : X.L.nsmul t k u = u ^ k := by
    induction k with
    | zero =>
      rw [RelativeGroupLaw.nsmul_zero, pow_zero]
      rfl
    | succ k ih =>
      rw [RelativeGroupLaw.nsmul_succ, pow_succ, ih]
      rfl
  have hpg : Point.map a (Point.map a p) = p ^ (-3 : ℤ) := by
    rw [← Point.map_comp_apply, hsq']
    change p ≫ (𝟙 (Over.mk X.f)) ^ (-3 : ℤ) = p ^ (-3 : ℤ)
    rw [GrpObj.comp_zpow, Category.comp_id]
  rw [hpg, hnat 3]
  change φ (p ^ (-3 : ℤ)) * φ p ^ 3 = 1
  rw [← map_pow, ← map_mul, show p ^ (-3 : ℤ) * p ^ 3 = 1 by group, map_one]

end HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassStepsProofs
