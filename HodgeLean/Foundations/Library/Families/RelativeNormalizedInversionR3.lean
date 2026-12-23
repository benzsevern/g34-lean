module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationFixedTorsionDefs
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import HodgeLean.Foundations.CupProductOfNatural
import HodgeLean.Adapters.DegreeOneLatticeLoops

/-! # Lifting marked loops through doubling -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set Topology
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.CupProductOfNatural
  (cupComparison_sheafPullback sheafPullbackLinear sheafPullbackLinear_apply)
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.RealDefs
open HodgeLean.Topology.RationalSheafComparison (sheafPullback)
open TopologicalSpace (dim)
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeNormalizedInversionR3

/-- Compactness keeps the inverse images of a nearby path in the two open sets separating
the reference lift from the other lifts. The initial point and connectedness place the
entire nearby lift in the open set containing the reference lift. -/
private theorem continuous_lift_endpoint_of_compact {B K : Type*} [TopologicalSpace B]
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (p : C(B × K, K)) (hp : ∀ b, IsLocallyInjective (fun x ↦ p (b, x)))
    (path : C(unitInterval × B, K)) (lift : B → C(unitInterval, K))
    (hstart : Continuous fun b ↦ lift b 0)
    (hlift : ∀ b t, p (b, lift b t) = path (t, b)) :
    Continuous fun b ↦ lift b 1 := by
  rw [continuous_iff_continuousAt]
  intro b₀
  apply continuousAt_def.mpr
  intro S hS
  obtain ⟨O, hOS, hO, h₁⟩ := mem_nhds_iff.mp hS
  let good : Set (unitInterval × K) := range fun t ↦ (t, lift b₀ t)
  let roots : Set (unitInterval × K) := {z | p (b₀, z.2) = path (z.1, b₀)}
  have hroots : IsClosed roots := isClosed_eq
    (p.continuous.comp (continuous_const.prodMk continuous_snd))
    (path.continuous.comp (continuous_fst.prodMk continuous_const))
  have hgood : IsClosed good :=
    (isCompact_range (continuous_id.prodMk (lift b₀).continuous)).isClosed
  have hopen : IsOpen {z : roots | z.val.2 = lift b₀ z.val.1} := by
    apply (hp b₀).isOpen_eqLocus (continuous_snd.comp continuous_subtype_val)
      ((lift b₀).continuous.comp (continuous_fst.comp continuous_subtype_val))
    funext z
    exact z.property.trans (hlift b₀ z.val.1).symm
  have hbad : IsClosed (roots \ good) := by
    have heq : Subtype.val '' {z : roots | z.val.2 = lift b₀ z.val.1}ᶜ = roots \ good := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x.property, ?_⟩
        rintro ⟨t, ht⟩
        exact hx ((congrArg Prod.snd ht).symm.trans (congrArg (lift b₀) (congrArg Prod.fst ht)))
      · rintro ⟨hz, hn⟩
        exact ⟨⟨z, hz⟩, fun he ↦ hn ⟨z.1, Prod.ext rfl he.symm⟩, rfl⟩
    rw [← heq]
    exact hroots.isClosedMap_subtype_val _ hopen.isClosed_compl
  let forbidden : Set (unitInterval × K) := roots \ good ∪ ({1} : Set unitInterval) ×ˢ Oᶜ
  have hforbidden : IsClosed forbidden := hbad.union (isClosed_singleton.prod hO.isClosed_compl)
  have hdisjoint : Disjoint good forbidden := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t, rfl⟩ (hbadPoint | ⟨ht, hx⟩)
    · exact hbadPoint.2 ⟨t, rfl⟩
    · have ht₁ : t = 1 := ht
      exact hx (ht₁.symm ▸ h₁)
  obtain ⟨U, W, hU, hW, hgoodU, hbadW, hUW⟩ :=
    normal_separation hgood hforbidden hdisjoint
  let allRoots : Set (B × (unitInterval × K)) :=
    {z | p (z.1, z.2.2) = path (z.2.1, z.1)}
  have hallRoots : IsClosed allRoots := isClosed_eq
    (p.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    (path.continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst))
  let outside := Prod.fst '' (allRoots ∩ Prod.snd ⁻¹' (U ∪ W)ᶜ)
  have houtside : IsClosed outside := isClosedMap_fst_of_compactSpace _
    (hallRoots.inter ((hU.union hW).isClosed_compl.preimage continuous_snd))
  have hb₀ : b₀ ∉ outside := by
    rintro ⟨⟨_, z⟩, ⟨hz, hnot⟩, rfl⟩
    by_cases hg : z ∈ good
    · exact hnot (Or.inl (hgoodU hg))
    · exact hnot (Or.inr (hbadW (Or.inl ⟨hz, hg⟩)))
  have hstartU : ∀ᶠ b in 𝓝 b₀, (0, lift b 0) ∈ U :=
    (hU.preimage (continuous_const.prodMk hstart)).mem_nhds (hgoodU ⟨0, rfl⟩)
  have hnear : ∀ᶠ b in 𝓝 b₀, b ∉ outside := houtside.isOpen_compl.mem_nhds hb₀
  filter_upwards [hnear, hstartU] with b hb hzero
  have hstay : (range fun t ↦ (t, lift b t)) ⊆ U ∪ W := by
    rintro _ ⟨t, rfl⟩
    by_contra hn
    exact hb ⟨(b, t, lift b t), ⟨hlift b t, hn⟩, rfl⟩
  have hpconnected := isPreconnected_range (continuous_id.prodMk (lift b).continuous)
  obtain hu | hw := hpconnected.subset_or_subset hU hW hUW hstay
  · apply hOS
    by_contra hn
    exact (Set.disjoint_left.mp hUW) (hu ⟨1, rfl⟩)
      (hbadW (Or.inr ⟨rfl, hn⟩))
  · exact ((Set.disjoint_left.mp hUW) hzero (hw ⟨0, rfl⟩)).elim

/-- The lift of one turn through circle doubling starts at zero and ends at the nonzero
class of one half, whose double is zero. -/
theorem primitive_period_half_lift_check :
    ∃ lift : C(unitInterval, UnitAddCircle),
      lift 0 = 0 ∧ (∀ t, 2 • lift t = ((t : ℝ) : UnitAddCircle)) ∧
      lift 1 = ((1 / 2 : ℝ) : UnitAddCircle) ∧ lift 1 ≠ 0 ∧ 2 • lift 1 = 0 := by
  let lift : C(unitInterval, UnitAddCircle) :=
    ⟨fun t ↦ ((t.val / 2 : ℝ) : UnitAddCircle),
      (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.div_const 2)⟩
  have hdouble (t : unitInterval) : 2 • lift t = ((t : ℝ) : UnitAddCircle) := by
    change 2 • ((t.val / 2 : ℝ) : UnitAddCircle) = (t.val : UnitAddCircle)
    rw [← AddCircle.coe_nsmul, two_nsmul]
    congr 1
    ring
  have hend : lift 1 = ((1 / 2 : ℝ) : UnitAddCircle) := rfl
  refine ⟨lift, ?_, hdouble, hend, ?_, ?_⟩
  · change ((0 / 2 : ℝ) : UnitAddCircle) = 0
    rw [zero_div, AddCircle.coe_zero]
  · rw [hend, ne_eq, AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (by norm_num)]
    norm_num
  · rw [hdouble]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, one_zsmul _⟩

private theorem latticeLoop_real (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (l : abelianPeriodLattice X) (t : ℝ) :
    abelianLatticeLoop X l (t : UnitAddCircle) =
      (complexExponential X (dim X.left) (t • (l : Fin (dim X.left) → ℂ))).toMul := by
  letI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  change (oneParameterSubgroup X (dim X.left) _ t).toMul = _
  rw [complexExponential_smul]

private theorem square_locallyInjective (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    IsLocallyInjective (fun x : ComplexPoint X ↦ x * x) := by
  letI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  let d := dim X.left
  let E := complexExponentialHom X d
  let exp (z : Fin d → ℂ) := (E z).toMul
  have hexp : IsCoveringMap exp := spec_isCoveringMap_complexExponential X d
  have hsquare (z : Fin d → ℂ) : exp (z + z) = exp z * exp z := by
    change (E (z + z)).toMul = (E z + E z).toMul
    rw [map_add]
  intro x
  obtain ⟨v, hvx⟩ := surjective_complexExponential X d (Additive.ofMul x)
  have hx : exp v = x := congrArg Additive.toMul hvx
  subst x
  obtain ⟨U, hU, hv, hinj⟩ := hexp.isLocalHomeomorph.isLocallyInjective (v + v)
  refine ⟨exp '' ((fun z : Fin d → ℂ ↦ z + z) ⁻¹' U),
    hexp.isOpenMap _ (hU.preimage (continuous_id.add continuous_id)), ⟨v, hv, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
  have hsum := hinj hz hw ((hsquare z).trans (hzw.trans (hsquare w).symm))
  have hvec : z = w := by
    ext i
    have hi := congrFun hsum i
    change z i + z i = w i + w i at hi
    linear_combination hi / 2
  exact congrArg exp hvec

set_option maxHeartbeats 400000 in
private theorem exists_based_halfLift (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (p : C(UnitAddCircle, ComplexPoint X)) (hp : p 0 = 1)
    (l : abelianPeriodLattice X)
    (hperiod : loopPeriod p = loopPeriod (abelianLatticeLoop X l)) :
    ∃ g : C(unitInterval, ComplexPoint X), g 0 = 1 ∧
      (∀ t, g t * g t = p ((t : ℝ) : UnitAddCircle)) ∧
      g 1 = abelianLatticeLoop X l ((1 / 2 : ℝ) : UnitAddCircle) := by
  letI : IsCommMonObj X := isCommMonObj_of_complexSelfProductIntegral X
    (complexSelfProductIntegral_of_isIntegral X)
  let d := dim X.left
  let E := complexExponentialHom X d
  let exp (z : Fin d → ℂ) := (E z).toMul
  have hexp : IsCoveringMap exp := spec_isCoveringMap_complexExponential X d
  have hunit : (0 : Additive (ComplexPoint X)).toMul = 1 := rfl
  let sweep : C(unitInterval × ℝ, ComplexPoint X) :=
    ⟨fun v ↦ p (((v.1 : ℝ) * v.2 : ℝ) : UnitAddCircle),
      p.continuous.comp ((AddCircle.continuous_mk' 1).comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))⟩
  let start : C(ℝ, Fin d → ℂ) := ContinuousMap.const _ 0
  have hsweep (r : ℝ) : sweep (0, r) = exp (start r) := by
    change p (((0 : ℝ) * r : ℝ) : UnitAddCircle) = (E 0).toMul
    simp only [zero_mul, AddCircle.coe_zero, hp, map_zero, hunit]
  let lifted := hexp.liftHomotopy sweep start hsweep
  have hlifted (v : unitInterval × ℝ) : exp (lifted v) = sweep v :=
    congrFun (hexp.liftHomotopy_lifts sweep start hsweep) v
  let L : C(ℝ, Fin d → ℂ) := lifted.comp ((ContinuousMap.const ℝ 1).prodMk (ContinuousMap.id ℝ))
  have hL₀ : L 0 = 0 := by
    change lifted (1, 0) = 0
    have hconst (s t : unitInterval) : exp (lifted (s, 0)) = exp (lifted (t, 0)) := by
      rw [hlifted, hlifted]
      change p (((s : ℝ) * 0 : ℝ) : UnitAddCircle) = p (((t : ℝ) * 0 : ℝ) : UnitAddCircle)
      simp only [mul_zero]
    exact (hexp.const_of_comp (lifted.continuous.comp (continuous_id.prodMk continuous_const))
      hconst 1 0).trans (hexp.liftHomotopy_zero sweep start hsweep 0)
  have hlift (t : ℝ) : (E (L t)).toMul = p (t : UnitAddCircle) := by
    change exp (lifted (1, t)) = _
    have h : exp (lifted (1, t)) = p (((1 : ℝ) * t : ℝ) : UnitAddCircle) := hlifted (1, t)
    simpa only [one_mul] using h
  have hL₁ : E (L 1) = 0 := by
    apply Additive.toMul.injective
    simp only [hlift, AddCircle.coe_period, hp, hunit]
  have hshift (t : ℝ) : L (t + 1) = L t + L 1 := by
    have he : exp ∘ (fun r : ℝ ↦ L (r + 1)) = exp ∘ (fun r : ℝ ↦ L r + L 1) := by
      funext r
      change (E (L (r + 1))).toMul = (E (L r + L 1)).toMul
      rw [map_add E, hL₁, add_zero, hlift, hlift, AddCircle.coe_add_period]
    exact congrFun (hexp.eq_of_comp_eq (L.continuous.comp (continuous_id.add continuous_const))
      (L.continuous.add continuous_const) he 0 (by
        change L (0 + 1) = L 0 + L 1
        rw [zero_add, hL₀, zero_add])) t
  let ℓ : abelianPeriodLattice X := ⟨L 1, hL₁⟩
  have hper : Function.Periodic (fun r : ℝ ↦ L r - r • L 1) 1 := by
    intro r
    change L (r + 1) - (r + 1) • L 1 = L r - r • L 1
    rw [hshift, add_smul, one_smul]
    abel
  let D : C(UnitAddCircle, Fin d → ℂ) := ⟨hper.lift, by
    apply QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
    exact L.continuous.sub (continuous_id.smul continuous_const)⟩
  let H : ContinuousMap.Homotopy p (abelianLatticeLoop X ℓ) :=
    { toFun := fun z ↦ abelianLatticeLoop X ℓ z.2 * exp ((1 - (z.1 : ℝ)) • D z.2)
      continuous_toFun := by
        exact ((abelianLatticeLoop X ℓ).continuous.comp continuous_snd).mul
          (hexp.continuous.comp
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (D.continuous.comp continuous_snd)))
      map_zero_left := by
        intro z
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
        change abelianLatticeLoop X ℓ (r : UnitAddCircle) *
          exp ((1 - (0 : ℝ)) • D (r : UnitAddCircle)) = p (r : UnitAddCircle)
        rw [latticeLoop_real]
        change (E (r • L 1) + E ((1 - (0 : ℝ)) • (L r - r • L 1))).toMul = _
        have hr : r • L 1 + (L r - r • L 1) = L r := by abel
        rw [sub_zero, one_smul, ← map_add E, hr, hlift]
      map_one_left := by
        intro z
        change abelianLatticeLoop X ℓ z * (E ((1 - (1 : ℝ)) • D z)).toMul = _
        simp only [sub_self, zero_smul, map_zero, hunit, mul_one] }
  have heq : ∀ x : HodgeLean.RealDefs.HQ X 1, abelianPeriod X x ℓ = abelianPeriod X x l := by
    intro x
    exact DFunLike.congr_fun ((loopPeriod_eq_of_homotopy H).symm.trans hperiod) (cupComparison X 1 x)
  have hℓ : ℓ = l := by
    obtain ⟨e, he⟩ := spec_abelianPeriod_equiv X
    apply (abelianLatticeBasis X).repr.injective
    ext i
    let f : abelianPeriodLattice X →+ ℚ := (Int.castAddHom ℚ).comp
      ((Finsupp.lapply i).comp (abelianLatticeBasis X).repr.toLinearMap).toAddMonoidHom
    obtain ⟨x, hx⟩ := e.surjective f
    have hh := heq x
    rw [← he x ℓ, ← he x l, hx] at hh
    exact Int.cast_injective hh
  have hhalf : Continuous (fun t : unitInterval ↦ (2 : ℝ)⁻¹ • L t.val) :=
    (continuous_const : Continuous (fun _ : unitInterval ↦ (2 : ℝ)⁻¹)).smul
      (L.continuous.comp continuous_subtype_val)
  let g : C(unitInterval, ComplexPoint X) :=
    ⟨fun t ↦ exp ((2 : ℝ)⁻¹ • L t.val), hexp.continuous.comp hhalf⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · change (E ((2 : ℝ)⁻¹ • L 0)).toMul = 1
    simp only [hL₀, smul_zero, map_zero, hunit]
  · intro t
    change (E ((2 : ℝ)⁻¹ • L t.val) + E ((2 : ℝ)⁻¹ • L t.val)).toMul = _
    rw [← map_add E, ← add_smul, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul, hlift]
  · rw [← hℓ, latticeLoop_real]
    change exp ((2 : ℝ)⁻¹ • L 1) = exp ((1 / 2 : ℝ) • L 1)
    rw [one_div]

/-- A continuous family of fibre points whose squares are the identities gives a continuous
map into the inversion equalizer.
Source: the equalizer universal property and `ComplexPoint.isEmbedding_map_of_closedImmersion`. -/
theorem exists_equalizerLift_of_continuous {B : Type} [TopologicalSpace B]
    (M : Over (Spec ↧ℂ)) (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (s : ∀ b, ComplexPoint (b1_complexFiber A (q b)).total)
    (hs : ∀ b, s b * s b = 1)
    (hcont : Continuous fun b ↦ relTorus_fibreIncl M A (q b) (s b)) :
    letI : GrpObj A.total := A.group
    let T := equalizer ι[A.total] (𝟙 A.total)
    let j := equalizer.ι ι[A.total] (𝟙 A.total)
    let torsion := Over.mk (T.hom ≫ M.hom)
    let incl : torsion ⟶ Over.mk (A.total.hom ≫ M.hom) :=
      Over.homMk j.left (by
        change j.left ≫ (A.total.hom ≫ M.hom) = T.hom ≫ M.hom
        rw [← Category.assoc, Over.w j])
    ∃ τ : C(B, ComplexPoint torsion),
      ∀ b, Point.map incl (τ b) = relTorus_fibreIncl M A (q b) (s b) := by
  letI : IsProper A.total.hom := A.proper
  letI : GrpObj A.total := A.group
  let T := equalizer ι[A.total] (𝟙 A.total)
  let j := equalizer.ι ι[A.total] (𝟙 A.total)
  let torsion := Over.mk (T.hom ≫ M.hom)
  let incl : torsion ⟶ Over.mk (A.total.hom ≫ M.hom) :=
    Over.homMk j.left (by
      change j.left ≫ (A.total.hom ≫ M.hom) = T.hom ≫ M.hom
      rw [← Category.assoc, Over.w j])
  change ∃ τ : C(B, ComplexPoint torsion),
    ∀ b, Point.map incl (τ b) = relTorus_fibreIncl M A (q b) (s b)
  let x (b : B) := b1_fiber_complexPoints_group A (q b) (s b)
  have hfix (b : B) : x b ≫ ι[A.total] = x b ≫ 𝟙 A.total := by
    have hx : (x b)⁻¹ = x b := by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, hs, map_one]
    exact (Hom.inv_def _).symm.trans (hx.trans (Category.comp_id _).symm)
  let lift (b : B) : Over.mk (q b).left ⟶ T := equalizer.lift (x b) (hfix b)
  let τ (b : B) : ComplexPoint torsion := Over.homMk (lift b).left (by
    change (lift b).left ≫ (T.hom ≫ M.hom) = 𝟙 _
    rw [← Category.assoc, Over.w (lift b)]
    exact Over.w (q b))
  have hmap (b : B) : Point.map incl (τ b) = relTorus_fibreIncl M A (q b) (s b) := by
    apply Over.OverMorphism.ext
    change (lift b).left ≫ j.left = (x b).left
    exact congrArg (fun f : Over.mk (q b).left ⟶ A.total ↦ f.left)
      (equalizer.lift_ι (x b) (hfix b))
  haveI : IsClosedImmersion incl.left :=
    inferInstanceAs (IsClosedImmersion (equalizer.ι ι[A.total] (𝟙 A.total)).left)
  refine ⟨⟨τ, (ComplexPoint.isEmbedding_map_of_closedImmersion incl).continuous_iff.mpr ?_⟩,
    hmap⟩
  exact hcont.congr fun b ↦ (hmap b).symm

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
/-- In a product marking, normalize the transported loops at the identities, lift them
through fibrewise doubling, and use the marked periods to identify their endpoints.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and Prop. 1.2.5. -/
theorem markedHalfPeriod_lifts : relativeMarkedHalfPeriod_lifts_target := by
  unfold relativeMarkedHalfPeriod_lifts_target
  intro B _ M A q hP
  dsimp only
  intro X _ _ _ _ mark
  intro u ν hloop
  letI : GrpObj A.total := A.group
  let Y (b : B) := (b1_complexFiber A (q b)).total
  letI (b : B) : IsProjective (Y b).hom := hP b
  letI (b : B) : IsIntegral (Y b).left := b1_baseChange_isIntegral_of_field A (q b).left
  letI : CompactSpace (ComplexPoint X) := compactSpace_complexPoint_of_projective X
  letI : PathConnectedSpace (ComplexPoint X) := pathConnectedSpace_complexPoint X
  let K := ComplexPoint X
  let Z := Over.mk (A.total.hom ≫ M.hom)
  let proj := relTorus_totalProj M A
  let P := {x : B × ComplexPoint Z // Point.map proj x.2 = q x.1}
  let product : B × K ≃ₜ P := mark.product
  let zero : M ⟶ Z := Over.homMk η[A.total].left (by
    change η[A.total].left ≫ (A.total.hom ≫ M.hom) = M.hom
    rw [← Category.assoc, Over.w η[A.total]]
    change 𝟙 M.left ≫ M.hom = M.hom
    exact Category.id_comp _)
  have hzero (b : B) : Point.map zero (q b) = relTorus_fibreIncl M A (q b) 1 := by
    apply Over.OverMorphism.ext
    let f := b1_fiber_complexPoints_group A (q b)
    change (q b).left ≫ η[A.total].left = (f 1).left
    calc
      _ = ((1 : Over.mk (q b).left ⟶ A.total)).left := rfl
      _ = _ := congrArg (fun a : Over.mk (q b).left ⟶ A.total ↦ a.left) f.map_one.symm
  have hproj (b : B) (x : ComplexPoint (Y b)) :
      Point.map proj (relTorus_fibreIncl M A (q b) x) = q b := by
    apply Over.OverMorphism.ext
    change (b1_complexFiberPointMap A (q b) x).left ≫ A.total.hom = (q b).left
    exact Over.w (b1_complexFiberPointMap A (q b) x)
  have hq : Continuous q := by
    have hc := (Point.continuous_map proj).comp
      (continuous_snd.comp (continuous_subtype_val.comp
        (product.continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : B ↦ (1 : K))))))
    exact hc.congr fun b ↦ (product (b, 1)).property.trans
      (congrArg q (congrArg Prod.fst (mark.on_fibre b 1)))
  let zeroPoint (b : B) : P := ⟨(b, Point.map zero (q b)), by rw [hzero, hproj]⟩
  let z (b : B) : K := (product.symm (zeroPoint b)).2
  have hz : Continuous z := continuous_snd.comp (product.symm.continuous.comp
    ((continuous_id.prodMk ((Point.continuous_map zero).comp hq)).subtype_mk _))
  have hz₁ (b : B) : mark.fibre b (z b) = 1 := by
    have he : product (b, (mark.fibre b).symm 1) = zeroPoint b := by
      apply Subtype.ext
      change (product (b, (mark.fibre b).symm 1)).val = (b, Point.map zero (q b))
      rw [mark.on_fibre, Homeomorph.apply_symm_apply, hzero]
    have hcoord : z b = (mark.fibre b).symm 1 := by
      change (product.symm (zeroPoint b)).2 = _
      rw [← he, product.symm_apply_apply]
    rw [hcoord, Homeomorph.apply_symm_apply]
  let sq : A.total ⟶ A.total := (𝟙 A.total) * (𝟙 A.total)
  let sqZ : Z ⟶ Z := Over.homMk sq.left (by
    change sq.left ≫ (A.total.hom ≫ M.hom) = A.total.hom ≫ M.hom
    rw [← Category.assoc, Over.w sq])
  have hsq (b : B) (x : ComplexPoint (Y b)) :
      Point.map sqZ (relTorus_fibreIncl M A (q b) x) =
        relTorus_fibreIncl M A (q b) (x * x) := by
    apply Over.OverMorphism.ext
    let f := b1_fiber_complexPoints_group A (q b)
    change (f x).left ≫ sq.left = (f (x * x)).left
    have he : f x ≫ sq = f (x * x) := by
      change f x ≫ ((𝟙 A.total) * (𝟙 A.total)) = f (x * x)
      rw [MonObj.comp_mul, Category.comp_id, map_mul]
    exact congrArg (fun a : Over.mk (q b).left ⟶ A.total ↦ a.left) he
  let liftSquare (v : B × K) : P := ⟨((product v).val.1, Point.map sqZ (product v).val.2), by
    have he : Point.map proj (Point.map sqZ (product v).val.2) =
        Point.map proj (product v).val.2 := by
      apply Over.OverMorphism.ext
      change (((product v).val.2).left ≫ sq.left) ≫ A.total.hom =
        ((product v).val.2).left ≫ A.total.hom
      rw [Category.assoc, Over.w sq]
    exact he.trans (product v).property⟩
  let p : C(B × K, K) := ⟨fun v ↦ (product.symm (liftSquare v)).2,
    continuous_snd.comp (product.symm.continuous.comp
      ((((continuous_fst.comp continuous_subtype_val).prodMk
        ((Point.continuous_map sqZ).comp (continuous_snd.comp continuous_subtype_val))).comp
          product.continuous).subtype_mk _))⟩
  have hp (b : B) (x : K) : p (b, x) = (mark.fibre b).symm (mark.fibre b x * mark.fibre b x) := by
    let y := (mark.fibre b).symm (mark.fibre b x * mark.fibre b x)
    have hy : liftSquare (b, x) = product (b, y) := by
      apply Subtype.ext
      change ((product (b, x)).val.1, Point.map sqZ (product (b, x)).val.2) =
        (product (b, y)).val
      rw [mark.on_fibre, mark.on_fibre, hsq]
      simp only [y, Homeomorph.apply_symm_apply]
    change (product.symm (liftSquare (b, x))).2 = y
    rw [hy, Homeomorph.symm_apply_apply]
  have hpLocal (b : B) : IsLocallyInjective fun x ↦ p (b, x) := by
    simp only [hp]
    exact ((square_locallyInjective (Y b)).comp_right (mark.fibre b).continuous
      (mark.fibre b).injective).comp_left (mark.fibre b).symm.injective
  let half (w : abelianPeriodLattice X) (b : B) : ComplexPoint (Y b) :=
    (u b).cover ((2 : ℂ)⁻¹ • b5_lattice _ (u b).filtration (ν b w))
  have hdata (w : abelianPeriodLattice X) :
      (Continuous fun b ↦ relTorus_fibreIncl M A (q b) (half w b)) ∧
      (∀ b, half w b * half w b = 1) := by
    let path : C(unitInterval × B, K) :=
      ⟨fun v ↦ z v.2 * abelianLatticeLoop X w ((v.1 : ℝ) : UnitAddCircle),
        (hz.comp continuous_snd).mul ((abelianLatticeLoop X w).continuous.comp
          ((AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp continuous_fst)))⟩
    let loop (b : B) : C(UnitAddCircle, ComplexPoint (Y b)) :=
      ⟨fun s ↦ mark.fibre b (z b * abelianLatticeLoop X w s),
        (mark.fibre b).continuous.comp (continuous_const.mul (abelianLatticeLoop X w).continuous)⟩
    have hloop₀ (b : B) : loop b 0 = 1 := by
      have h₀ : abelianLatticeLoop X w 0 = 1 := by
        have h : abelianLatticeLoop X w 0 =
            (complexExponential X (dim X.left) ((0 : ℝ) • (w : Fin (dim X.left) → ℂ))).toMul :=
          latticeLoop_real X w 0
        rw [zero_smul, complexExponential_zero] at h
        exact h
      change mark.fibre b (z b * abelianLatticeLoop X w 0) = 1
      rw [h₀, mul_one, hz₁]
    have hperiod (b : B) : loopPeriod (loop b) = loopPeriod (abelianLatticeLoop (Y b) (mark.lattice b w)) := by
      let F : C(K, ComplexPoint (Y b)) := ⟨mark.fibre b, (mark.fibre b).continuous⟩
      let ρ : Path (z b) 1 := PathConnectedSpace.somePath _ _
      let H : ContinuousMap.Homotopy (loop b) (F.comp (abelianLatticeLoop X w)) :=
        { toFun := fun v ↦ F (ρ v.1 * abelianLatticeLoop X w v.2)
          continuous_toFun := F.continuous.comp
            ((ρ.continuous.comp continuous_fst).mul ((abelianLatticeLoop X w).continuous.comp continuous_snd))
          map_zero_left := fun s ↦ by simp only [Path.source, loop, ContinuousMap.coe_mk, F]
          map_one_left := fun s ↦ by simp only [Path.target, one_mul, ContinuousMap.comp_apply] }
      rw [loopPeriod_eq_of_homotopy H]
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := (cupComparison (Y b) 1).surjective y
      have he := mark.preservesPeriods b x w
      rw [loopPeriod_comp, ← cupComparison_sheafPullback, sheafPullbackLinear_apply]
      change abelianPeriod X (sheafPullback (TopCat.ofHom F) 1 x) w =
        abelianPeriod (Y b) x (mark.lattice b w)
      exact he
    choose g hg using fun b ↦ exists_based_halfLift (Y b) (loop b) (hloop₀ b)
      (mark.lattice b w) (hperiod b)
    let gK (b : B) : C(unitInterval, K) :=
      ⟨fun t ↦ (mark.fibre b).symm (g b t), (mark.fibre b).symm.continuous.comp (g b).continuous⟩
    have hgK₀ : Continuous fun b ↦ gK b 0 := hz.congr fun b ↦ by
      change z b = (mark.fibre b).symm (g b 0)
      rw [(hg b).1, ← hz₁ b, Homeomorph.symm_apply_apply]
    have hgK (b : B) (t : unitInterval) : p (b, gK b t) = path (t, b) := by
      rw [hp]
      change (mark.fibre b).symm ((mark.fibre b) ((mark.fibre b).symm (g b t)) *
        (mark.fibre b) ((mark.fibre b).symm (g b t))) = _
      simp only [Homeomorph.apply_symm_apply, (hg b).2.1]
      exact (mark.fibre b).symm_apply_apply _
    have hend := continuous_lift_endpoint_of_compact p hpLocal path gK hgK₀ hgK
    have htotal := (continuous_snd.comp continuous_subtype_val).comp
      (product.continuous.comp (continuous_id.prodMk hend))
    have hout (b : B) : g b 1 = half w b := by
      rw [(hg b).2.2]
      have hu := hloop b w (1 / 2)
      have hscalar : (((1 / 2 : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by norm_num [one_div]
      rw [hscalar] at hu
      exact hu.symm
    refine ⟨htotal.congr ?_, ?_⟩
    · intro b
      change (product (b, gK b 1)).val.2 = _
      rw [mark.on_fibre]
      change relTorus_fibreIncl M A (q b) (mark.fibre b ((mark.fibre b).symm (g b 1))) = _
      rw [Homeomorph.apply_symm_apply, hout]
    · intro b
      have hh := (hg b).2.1 1
      change g b 1 * g b 1 = loop b ((1 : ℝ) : UnitAddCircle) at hh
      rw [hout, AddCircle.coe_period, hloop₀] at hh
      exact hh
  choose τ hτ using fun w ↦ exists_equalizerLift_of_continuous M A q
    (half w) (hdata w).2 (hdata w).1
  exact ⟨τ, fun b w ↦ hτ w b⟩

#print axioms primitive_period_half_lift_check
#print axioms exists_equalizerLift_of_continuous

end HodgeLean.Foundations.Library.Families.RelativeNormalizedInversionR3
