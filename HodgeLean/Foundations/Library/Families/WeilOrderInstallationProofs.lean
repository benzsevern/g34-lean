module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorDefs
public import HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentationDefs
public import HodgeLean.Foundations.Library.Families.FLTComplexAdapters
public import HodgeLean.Foundations.Library.Families.WeilModuliU2LChartSteps
import HodgeLean.Foundations.Library.Families.WeilModuliU2LRosatiSteps
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_nonempty_pullback_pullbackSymmetry_mumfordBundle_iso
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_nonempty_sliceAt_zero_mumfordBundle_iso_unit_and_swap
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.Algebra.Group.Units.Hom
import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputs
import HodgeLean.Foundations.Library.Families.FLTMarkedRepProofs
import HodgeLean.Foundations.Library.Families.WeilModuliQuadraticLocusSteps
import HodgeLean.Foundations.Library.Families.WeilModuliU1Table
import HodgeLean.Foundations.Library.AlgebraicGeometry.ComplexPointExt
import HodgeLean.Adapters.AbelianEndomorphisms2

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open NeronModelInfra (SchemeHomOver overHomToSchemeHomOver schemeHomOverToOverHom)
open GoodReductionJacobian
open HodgeLean.Foundations
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.WeilOrderInstallationProofs

open WeilAnalyticGenerator WeilModuli
open ComplexLatticeRepresentation (IsGroupEnd)
open CerednikDrinfeld.QM
open WeilModuliU2LChartSteps (EndTrace)

local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "CSpec" => Spec (CommRingCat.of ℂ)

theorem geometricTrace_eq_zero_of_exponential_aux {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (a : Over.mk X.f ⟶ Over.mk X.f)
    (hgroup : IsGroupEnd X a.left)
    (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ))
    (hexp : letI := X.L.grpObjOverMk
      ∀ v, Point.map a (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
        (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul)
    (htrace : LinearMap.trace ℂ (Fin (dim (Over.mk X.f).left) → ℂ) A = 0) :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k), EndTrace X.L a.left (Over.w a) k sk 0 := by
  obtain ⟨_, hmul⟩ := hgroup
  obtain ⟨τ, hinj, hrange, hadd, hsmul, hintertwine⟩ :=
    WeilAnalyticGeneratorFieldInputs.exists_tangentComparison X
  have hA := hintertwine a.left (Over.w a) A (by simpa only [Over.homMk_eta] using hexp)
  obtain ⟨N, c, hspan, hloc⟩ :=
    exists_cover_forall_trace_eq_algebraMap_of_smooth_of_isCommutative (a := 0) (b := 0)
      (Λ := ⊥) X.L X.comm X.bundle.smooth (fun _ => a.left) (fun _ => Over.w a)
      (fun _ {T} t P Q => hmul (T := T) t P Q)
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    have hzero : Ideal.span (Set.range c) = ⊥ :=
      Ideal.span_eq_bot.mpr (by rintro _ ⟨j, rfl⟩; exact h j)
    exact bot_ne_top (hzero.symm.trans hspan)
  let : IsLocalization.Away (c i) ℂ :=
    IsLocalization.of_le_isUnit (Submonoid.powers_le.mpr (isUnit_iff_ne_zero.mpr hi))
  obtain ⟨t, ht⟩ := hloc i ℂ
  have hchart := ht ℂ (RingHom.id ℂ) (by simp only [Algebra.algebraMap_self, RingHom.comp_id])
    0 _ τ hinj hrange hadd hsmul A hA
  have htzero : t 0 = 0 := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, htrace] using hchart.symm
  intro k _ _ sk V _ _ _ τk hinjk hrangek haddk hsmulk Φ hΦ
  let : Algebra ℂ k := sk.toAlgebra
  have hsk : (algebraMap ℂ k).comp (algebraMap ℂ ℂ) = sk := by
    rw [Algebra.algebraMap_self, RingHom.comp_id, RingHom.algebraMap_toAlgebra]
  simpa only [htzero, map_zero] using ht k sk hsk 0 V τk hinjk hrangek haddk hsmulk Φ hΦ

section MumfordPullbacks

open CategoryTheory.Limits MonoidalCategory GoodReductionJacobian NeronModelInfra
open AlgebraicGeometry.Polarisation (addMor addMor_over mumfordBundle sliceAt)
open scoped CategoryTheory.MonObj

variable {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) (i : WeilAction O X.f X.L)

local notation "P" => pullback X.f X.f
local notation "M" => mumfordBundle X.f X.L X.pol
local notation "p₁" => pullback.fst X.f X.f
local notation "p₂" => pullback.snd X.f X.f
local notation "σ" => Iso.hom (pullbackSymmetry X.f X.f)

private noncomputable def firstMap (a : Over.mk X.f ⟶ Over.mk X.f) : P ⟶ P :=
  pullback.lift (p₁ ≫ a.left) p₂
    (by
      have ha : a.left ≫ X.f = X.f := Over.w a
      rw [Category.assoc, ha]
      exact pullback.condition)

private noncomputable def secondMap (a : Over.mk X.f ⟶ Over.mk X.f) : P ⟶ P :=
  pullback.lift p₁ (p₂ ≫ a.left)
    (by
      have ha : a.left ≫ X.f = X.f := Over.w a
      rw [Category.assoc, ha]
      exact pullback.condition)

private noncomputable def actionOver (x : O) : Over.mk X.f ⟶ Over.mk X.f :=
  Over.homMk (i.act x) (i.act_over x)

private theorem act_add_eq_comp (x y : O) :
    i.act (x + y) =
      pullback.lift (i.act x) (i.act y) ((i.act_over x).trans (i.act_over y).symm) ≫ addMor X.f X.L := by
  let a := pullback.lift (i.act x) (i.act y) ((i.act_over x).trans (i.act_over y).symm)
  have ha : a ≫ p₁ ≫ X.f = X.f := by
    rw [pullback.lift_fst_assoc, i.act_over]
  have hmul := X.L.mul_natural (p₁ ≫ X.f) X.f a ha ⟨p₁, rfl⟩ ⟨p₂, pullback.condition.symm⟩
  have hx : GoodReductionJacobian.schemeHomOverComp a ha ⟨p₁, rfl⟩ =
      CerednikDrinfeld.QM.pushPt (i.act x) (i.act_over x) (Polarisation.idPt X.f) :=
    Subtype.ext (by
      change a ≫ p₁ = 𝟙 X.A ≫ i.act x
      simp only [a, pullback.lift_fst, Category.id_comp])
  have hy : GoodReductionJacobian.schemeHomOverComp a ha ⟨p₂, pullback.condition.symm⟩ =
      CerednikDrinfeld.QM.pushPt (i.act y) (i.act_over y) (Polarisation.idPt X.f) :=
    Subtype.ext (by
      change a ≫ p₂ = 𝟙 X.A ≫ i.act y
      simp only [a, pullback.lift_snd, Category.id_comp])
  rw [hx, hy] at hmul
  exact congrArg Subtype.val ((i.act_add x y X.f (Polarisation.idPt X.f)).trans hmul.symm)

private theorem act_zero_and_neg :
    i.act 0 = (X.L.one X.f).1 ∧ ∀ x : O, i.act (-x) = i.act x ≫ Polarisation.negMor X.f X.L := by
  let _ := X.L.grpObjOverMk
  let e := overHomEquivSchemeHomOver (Over.mk X.f) X.f
  have hpoint (x : O) : e (actionOver X i x) =
      CerednikDrinfeld.QM.pushPt (i.act x) (i.act_over x) (Polarisation.idPt X.f) :=
    Subtype.ext (Category.id_comp (i.act x)).symm
  have hadd (x y : O) : actionOver X i (x + y) = actionOver X i x * actionOver X i y := by
    apply e.injective
    rw [X.L.overHomEquivSchemeHomOver_mul (Over.mk X.f)]
    rw [hpoint, hpoint, hpoint]
    exact i.act_add x y X.f _
  have hzero : actionOver X i 0 = 1 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  constructor
  · exact congrArg Subtype.val
      ((congrArg e hzero).trans (X.L.overHomEquivSchemeHomOver_one (Over.mk X.f)))
  · intro x
    have hneg : actionOver X i (-x) = (actionOver X i x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← hadd, add_neg_cancel, hzero]
    have hinv : (ι[Over.mk X.f]).left = Polarisation.negMor X.f X.L :=
      congrArg Subtype.val X.L.grpObjOverMk_inv_eq
    have h := congrArg CommaMorphism.left hneg
    rw [CategoryTheory.Hom.inv_def] at h
    exact h.trans (congrArg (i.act x ≫ ·) hinv)

private noncomputable def pullbackSubstitution {U V W : Scheme} (a : U ⟶ V) (b : V ⟶ W)
    (c : U ⟶ W) (h : a ≫ b = c) (N : W.Modules) :
    (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj N) ≅
      (Scheme.Modules.pullback c).obj N :=
  (Scheme.Modules.pullbackComp a b).app N ≪≫ (Scheme.Modules.pullbackCongr h).app N

private theorem firstLine_add (x y : O) :
    Nonempty (rosatiFirstLine X (actionOver X i (x + y)) ≅
      rosatiFirstLine X (actionOver X i x) ⊗ rosatiFirstLine X (actionOver X i y)) := by
  obtain ⟨h₁, h₂⟩ := Polarisation.nonempty_sliceAt_zero_mumfordBundle_iso_unit_and_swap
    ℂ X.f X.L X.comm X.pol X.pol_isInvertible
  have hM := WeilModuliU2LRosatiSteps.isInvertible_mumfordBundle X.f X.L X.pol X.pol_isInvertible
  obtain ⟨e⟩ := Polarisation.nonempty_pullback_addMorProd_iso_tensor_of_birigidified
    ℂ X.f X.L X.comm X.bundle g X.dim_fibre M hM h₁ h₂
  -- Substitute the two images of the first coordinate into the FLT tensor identity.
  let u : P ⟶ P := pullback.lift (p₁ ≫ i.act x) (p₁ ≫ i.act y)
    (by simp only [Category.assoc, i.act_over])
  have hu : u ≫ p₁ ≫ X.f = p₂ ≫ X.f := by
    rw [pullback.lift_fst_assoc, Category.assoc, i.act_over, pullback.condition]
  let v := pullback.lift u p₂ hu
  let q₁ := pullback.fst (p₁ ≫ X.f) X.f
  let q₂ := pullback.snd (p₁ ≫ X.f) X.f
  let m : pullback (p₁ ≫ X.f) X.f ⟶ P := pullback.lift (q₁ ≫ addMor X.f X.L) q₂
    (by simp only [q₁, q₂, Category.assoc, addMor_over]; exact pullback.condition)
  let l : pullback (p₁ ≫ X.f) X.f ⟶ P :=
    pullback.lift (q₁ ≫ p₁) q₂ (by rw [Category.assoc]; exact pullback.condition)
  let r : pullback (p₁ ≫ X.f) X.f ⟶ P := pullback.lift (q₁ ≫ p₂) q₂
    (by rw [Category.assoc, ← pullback.condition (f := X.f) (g := X.f)]; exact pullback.condition)
  have hpair : u =
      p₁ ≫ pullback.lift (i.act x) (i.act y) ((i.act_over x).trans (i.act_over y).symm) := by
    apply pullback.hom_ext <;> simp only [u, Category.assoc, pullback.lift_fst, pullback.lift_snd]
  have hm : v ≫ m = firstMap X (actionOver X i (x + y)) := by
    apply pullback.hom_ext
    · simp only [v, m, q₁, firstMap, actionOver, Over.homMk_left, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc, hpair, act_add_eq_comp X i x y]
    · simp only [v, m, q₂, firstMap, Category.assoc, pullback.lift_snd]
  have hl : v ≫ l = firstMap X (actionOver X i x) := by
    apply pullback.hom_ext <;>
      simp only [v, l, u, q₁, q₂, firstMap, actionOver, Over.homMk_left,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
  have hr : v ≫ r = firstMap X (actionOver X i y) := by
    apply pullback.hom_ext <;>
      simp only [v, r, u, q₁, q₂, firstMap, actionOver, Over.homMk_left,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
  change (Scheme.Modules.pullback m).obj M ≅
    (Scheme.Modules.pullback l).obj M ⊗ (Scheme.Modules.pullback r).obj M at e
  exact ⟨(pullbackSubstitution v m _ hm M).symm ≪≫ (Scheme.Modules.pullback v).mapIso e ≪≫
    Scheme.Modules.pullbackTensorObjIso v _ _ ≪≫
    tensorIso (pullbackSubstitution v l _ hl M) (pullbackSubstitution v r _ hr M)⟩

-- choice-def: any isomorphism from the Nonempty works; every use only feeds a Nonempty isomorphism result, so no property of the chosen one is read
private noncomputable def swapPullback (a b : P ⟶ P) (h : a ≫ σ = σ ≫ b) :
    (Scheme.Modules.pullback a).obj M ≅
      (Scheme.Modules.pullback σ).obj ((Scheme.Modules.pullback b).obj M) :=
  let e := (Polarisation.nonempty_pullback_pullbackSymmetry_mumfordBundle_iso
    ℂ X.f X.L X.comm X.pol).some
  (Scheme.Modules.pullback a).mapIso e.symm ≪≫
    pullbackSubstitution a σ _ h M ≪≫ ((Scheme.Modules.pullbackComp σ b).app M).symm

private noncomputable def secondLine_swap (a : Over.mk X.f ⟶ Over.mk X.f) :
    rosatiSecondLine X a ≅ (Scheme.Modules.pullback σ).obj (rosatiFirstLine X a) :=
  swapPullback X (secondMap X a) (firstMap X a) (by
    apply pullback.hom_ext
    · simp only [firstMap, secondMap, Category.assoc, pullbackSymmetry_hom_comp_fst,
        pullbackSymmetry_hom_comp_fst_assoc, pullback.lift_fst, pullback.lift_snd]
    · simp only [firstMap, secondMap, Category.assoc, pullbackSymmetry_hom_comp_snd,
        pullback.lift_fst, pullback.lift_snd])

private theorem secondLine_add (x y : O) :
    Nonempty (rosatiSecondLine X (actionOver X i (x + y)) ≅
      rosatiSecondLine X (actionOver X i x) ⊗ rosatiSecondLine X (actionOver X i y)) := by
  obtain ⟨e⟩ := firstLine_add X i x y
  exact ⟨secondLine_swap X _ ≪≫ (Scheme.Modules.pullback σ).mapIso e ≪≫
    Scheme.Modules.pullbackTensorObjIso σ _ _ ≪≫
    tensorIso (secondLine_swap X _).symm (secondLine_swap X _).symm⟩

private theorem secondLine_zero :
    Nonempty (rosatiSecondLine X (actionOver X i 0) ≅ 𝟙_ (P).Modules) := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
  let z := RelativeGroupLaw.AlgPoints.toPoint (0 : X.L.AlgPoints X.comm ℂ)
  have ht : t = 𝟙 _ := Spec.map_id _
  let v : P ⟶ pullback X.f t :=
    pullback.lift p₁ (p₂ ≫ X.f) (by rw [ht, Category.comp_id]; exact pullback.condition)
  have hz : p₂ ≫ X.f ≫ z.1 = p₂ ≫ i.act 0 := by
    rw [(act_zero_and_neg X i).1]
    exact congrArg (p₂ ≫ ·) (congrArg Subtype.val
      (X.L.one_natural t X.f X.f (by rw [ht, Category.comp_id])))
  have h : v ≫ sliceAt X.f z = secondMap X (actionOver X i 0) := by
    apply pullback.hom_ext
    · simp only [v, sliceAt, secondMap, Category.assoc, pullback.lift_fst]
    · simp only [v, sliceAt, secondMap, actionOver, Over.homMk_left, Category.assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, hz]
  obtain ⟨e⟩ := (Polarisation.nonempty_sliceAt_zero_mumfordBundle_iso_unit_and_swap
    ℂ X.f X.L X.comm X.pol X.pol_isInvertible).1
  exact ⟨(pullbackSubstitution v (sliceAt X.f z) _ h M).symm ≪≫
    (Scheme.Modules.pullback v).mapIso e ≪≫ Scheme.Modules.pullbackTensorUnitObjIso v⟩

private theorem firstLine_zero :
    Nonempty (rosatiFirstLine X (actionOver X i 0) ≅ 𝟙_ (P).Modules) := by
  let a := actionOver X i 0
  have h : firstMap X a ≫ σ = σ ≫ secondMap X a := by
    apply pullback.hom_ext <;>
      simp only [firstMap, secondMap, Category.assoc, pullbackSymmetry_hom_comp_fst,
        pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_snd_assoc,
        pullback.lift_fst, pullback.lift_snd]
  obtain ⟨e⟩ := secondLine_zero X i
  exact ⟨swapPullback X _ _ h ≪≫ (Scheme.Modules.pullback σ).mapIso e ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso σ⟩

private theorem firstLine_one : Nonempty (rosatiFirstLine X (actionOver X i 1) ≅ M) := by
  have h : firstMap X (actionOver X i 1) = 𝟙 P := by
    apply pullback.hom_ext <;>
      simp only [firstMap, actionOver, Over.homMk_left, i.act_one, Category.comp_id,
        pullback.lift_fst, pullback.lift_snd, Category.id_comp]
  let e := (Scheme.Modules.pullbackId (P)).app M
  exact ⟨(Scheme.Modules.pullbackCongr h).app M ≪≫ e⟩

private theorem secondLine_one : Nonempty (rosatiSecondLine X (actionOver X i 1) ≅ M) := by
  have h : secondMap X (actionOver X i 1) = 𝟙 P := by
    apply pullback.hom_ext <;>
      simp only [secondMap, actionOver, Over.homMk_left, i.act_one, Category.comp_id,
        pullback.lift_fst, pullback.lift_snd, Category.id_comp]
  let e := (Scheme.Modules.pullbackId (P)).app M
  exact ⟨(Scheme.Modules.pullbackCongr h).app M ≪≫ e⟩

private noncomputable def lineClassHom {Y : Scheme} (L : O → Y.Modules)
    (hzero : Nonempty (L 0 ≅ 𝟙_ Y.Modules))
    (hadd : ∀ x y, Nonempty (L (x + y) ≅ L x ⊗ L y)) :
    O →+ Additive (Skeleton Y.Modules) where
  toFun x := Additive.ofMul (toSkeleton (L x))
  map_zero' := by
    change toSkeleton (L 0) = (1 : Skeleton Y.Modules)
    rw [Skeleton.one_eq, toSkeleton_eq_toSkeleton_iff]
    exact hzero
  map_add' x y := by
    change toSkeleton (L (x + y)) = toSkeleton (L x) * toSkeleton (L y)
    rw [← Skeleton.toSkeleton_tensorObj, toSkeleton_eq_toSkeleton_iff]
    exact hadd x y

theorem rosatiCompatible_of_signedGenerator_aux {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (i : WeilAction O X.f X.L)
    (hR : GeneratorRosati X (Over.homMk (i.act QuadraticAlgebra.omega) (i.act_over QuadraticAlgebra.omega))) :
    Polarisation.RosatiCompatible X.f X.L X.pol i.act i.act_over star := by
  let F := lineClassHom (fun x ↦ rosatiSecondLine X (actionOver X i x))
    (secondLine_zero X i) (secondLine_add X i)
  let G := lineClassHom (fun x ↦ rosatiFirstLine X (actionOver X i x))
    (firstLine_zero X i) (firstLine_add X i)
  -- The classes at (x) and (-x) are inverse, so both assignments lift to additive units.
  let F' := F.toHomAddUnits
  let G' := G.toHomAddUnits.comp (starAddEquiv : O ≃+ O).toAddMonoidHom
  have hone : F' 1 = G' 1 := by
    apply AddUnits.ext
    change toSkeleton (rosatiSecondLine X (actionOver X i 1)) =
      toSkeleton (rosatiFirstLine X (actionOver X i (star 1)))
    rw [star_one, toSkeleton_eq_toSkeleton_iff]
    obtain ⟨e₂⟩ := secondLine_one X i
    obtain ⟨e₁⟩ := firstLine_one X i
    exact ⟨e₂ ≪≫ e₁.symm⟩
  have homega : F' QuadraticAlgebra.omega = G' QuadraticAlgebra.omega := by
    apply AddUnits.ext
    change toSkeleton (rosatiSecondLine X (actionOver X i QuadraticAlgebra.omega)) =
      toSkeleton (rosatiFirstLine X (actionOver X i (star QuadraticAlgebra.omega)))
    rw [toSkeleton_eq_toSkeleton_iff]
    have hstar : star (QuadraticAlgebra.omega : O) = -QuadraticAlgebra.omega := by
      ext <;> simp
    have hsign : signedGenerator X (actionOver X i QuadraticAlgebra.omega) false =
        actionOver X i (-QuadraticAlgebra.omega) := by
      apply Over.OverMorphism.ext
      change i.act QuadraticAlgebra.omega ≫ Polarisation.negMor X.f X.L = i.act (-QuadraticAlgebra.omega)
      exact ((act_zero_and_neg X i).2 _).symm
    rw [hstar, ← hsign]
    exact (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).mp (hR true)
  intro x
  have hx : F' x = G' x := by
    calc
      F' x = F' (x.re • 1 + x.im • QuadraticAlgebra.omega) :=
        congrArg F' (QuadraticAlgebra.re_smul_add_im_smul x).symm
      _ = G' (x.re • 1 + x.im • QuadraticAlgebra.omega) := by
        rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, hone, homega]
      _ = G' x := congrArg G' (QuadraticAlgebra.re_smul_add_im_smul x)
  have hclasses := congrArg AddUnits.val hx
  exact (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).mpr
    (toSkeleton_eq_toSkeleton_iff.mp hclasses)

end MumfordPullbacks

private theorem generator_square {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) (hsquare : SquareRelation X (Point.map a)) :
    letI := X.L.pointCommGroup X.comm X.f
    (⟨𝟙 X.A, Category.id_comp _⟩ : SchemeHomOver X.f X.f) ^ (-3 : ℤ) =
      ⟨a.left ≫ a.left, Over.w (a ≫ a)⟩ := by
  letI := X.L.pointCommGroup X.comm X.f
  let idPt : SchemeHomOver X.f X.f := ⟨𝟙 X.A, Category.id_comp _⟩
  let sq : SchemeHomOver X.f X.f := ⟨a.left ≫ a.left, Over.w (a ≫ a)⟩
  have h : schemeHomOverToOverHom (sq * idPt ^ (3 : ℕ)) =
      schemeHomOverToOverHom (1 : SchemeHomOver X.f X.f) := by
    apply Over.hom_ext_of_point_map
    funext p
    let t := 𝟙 CSpec
    let P : SchemeHomOver t X.f := overHomToSchemeHomOver p
    letI := X.L.pointGroup t
    let push : SchemeHomOver X.f X.f →* SchemeHomOver t X.f :=
      { toFun := fun Q => pushPt Q.1 Q.2 P
        map_one' := WeilModuliU1Table.pushPt_one X.L P
        map_mul' := fun Q R => WeilModuliU1Table.pushPt_mul X.L Q R P }
    have hid : push idPt = P := WeilModuliU2LSteps.pushPt_id idPt.2 P
    have hsq : push sq = overHomToSchemeHomOver (Point.map a (Point.map a p)) := by
      apply Subtype.ext
      exact (Category.assoc p.left a.left a.left).symm
    have hp : push (sq * idPt ^ (3 : ℕ)) = push 1 := by
      rw [map_mul, map_pow, map_one, hid, hsq]
      exact hsquare p
    exact Over.OverMorphism.ext (congrArg Subtype.val hp)
  have hprod : sq * idPt ^ (3 : ℕ) = 1 := by
    simpa only [NeronModelInfra.overHomToSchemeHomOver_schemeHomOverToOverHom] using
      congrArg overHomToSchemeHomOver h
  have hneg : idPt ^ (-3 : ℤ) = (idPt ^ (3 : ℕ))⁻¹ :=
    (zpow_neg idPt 3).trans (congrArg Inv.inv (zpow_ofNat idPt 3))
  exact hneg.trans (mul_eq_one_iff_eq_inv.mp hprod).symm

private theorem exists_action_with_generator {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a : Over.mk X.f ⟶ Over.mk X.f) (hgroup : IsGroupEnd X a.left)
    (hsquare : SquareRelation X (Point.map a)) :
    ∃ i : WeilAction O X.f X.L, i.act QuadraticAlgebra.omega = a.left := by
  let β := QuadraticAlgebra.basis (-3 : ℤ) 0
  have hβ (x : O) : ∃! d : Fin 2 → ℤ, x = ∑ j, d j • β j := by
    refine ⟨β.repr x, (β.sum_repr x).symm, fun d hd => ?_⟩
    conv_rhs => rw [hd, β.repr_sum_self]
  let c : Fin 2 → Fin 2 → Fin 2 → ℤ := ![![![1, 0], ![0, 1]], ![![0, 1], ![-3, 0]]]
  let u : Fin 2 → ℤ := ![1, 0]
  have hc : ∀ j k : Fin 2, β j * β k = ∑ l, c j k l • β l := by
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [β, c, Fin.sum_univ_two, QuadraticAlgebra.basis_apply_zero,
        QuadraticAlgebra.basis_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, mul_one, one_smul, zero_smul, add_zero, zero_add,
        QuadraticAlgebra.omega_mul_omega_eq_add]
  have hu : (1 : O) = ∑ l, u l • β l := by
    simp only [β, u, Fin.sum_univ_two, QuadraticAlgebra.basis_apply_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul, add_zero]
  let e : Fin 2 → (X.A ⟶ X.A) := ![𝟙 X.A, a.left]
  have he (j : Fin 2) : e j ≫ X.f = X.f := by
    fin_cases j
    · exact Category.id_comp _
    · exact Over.w a
  have hhom (j : Fin 2) : IsGroupEnd X (e j) := by
    fin_cases j
    · exact FLTMarkedRepProofs.isGroupEnd_id X
    · exact hgroup
  letI := X.L.pointCommGroup X.comm X.f
  obtain ⟨i, hi, _⟩ := (WeilModuliU1Table.weilAction_table_and_existsUnique_of_table
    O β hβ c hc u hu X.f X.L X.comm).2 e he (fun j {_} t P Q => by
      obtain ⟨_, hj⟩ := hhom j
      exact hj t P Q) (by
      constructor
      · simp only [Fin.forall_fin_two]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          simp only [e, c, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            zpow_zero, zpow_one, one_mul, mul_one, Category.id_comp, Category.comp_id]
        exact generator_square X a hsquare
      · simp only [e, u, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          zpow_zero, zpow_one, mul_one])
  exact ⟨i, by simpa only [β, QuadraticAlgebra.basis_apply_one, e, Matrix.cons_val_one,
    Matrix.cons_val_zero] using hi 1⟩

theorem exists_weilStructure_of_generatorRosati_aux {g d n sig : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (a : Over.mk X.f ⟶ Over.mk X.f)
    (hmul : ∀ p q,
      overHomToSchemeHomOver (Point.map a (schemeHomOverToOverHom
        (X.L.mul (𝟙 (Spec (CommRingCat.of ℂ))) (overHomToSchemeHomOver p) (overHomToSchemeHomOver q)))) =
      X.L.mul (𝟙 (Spec (CommRingCat.of ℂ)))
        (overHomToSchemeHomOver (Point.map a p)) (overHomToSchemeHomOver (Point.map a q)))
    (hsquare : SquareRelation X (Point.map a))
    (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ))
    (hexp : letI := X.L.grpObjOverMk
      ∀ v, Point.map a (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
        (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul)
    (htrace : LinearMap.trace ℂ (Fin (dim (Over.mk X.f).left) → ℂ) A = 0)
    (hdim : dim (Over.mk X.f).left = 2 * sig)
    (hsymmetric : Polarisation.IsSymmetric X.f X.L X.pol)
    (hR : GeneratorRosati X a) :
    ∃ w : WeilStructure O star sig X, generator w = a := by
  have hgroup : IsGroupEnd X a.left := by
    letI := X.L.grpObjOverMk
    apply FLTMarkedRepProofs.isGroupEnd_of_isMonHom X a.left (Over.w a)
    rw [Over.homMk_eta]
    apply (HodgeLean.Adapters.spec_isMonHom_iff_pointMap_mul (Over.mk X.f) a).2
    intro p q
    have hmul' (p q : ComplexPoint (Over.mk X.f)) :
        overHomToSchemeHomOver (p * q) =
          X.L.mul (𝟙 CSpec) (overHomToSchemeHomOver p) (overHomToSchemeHomOver q) :=
      X.L.overHomEquivSchemeHomOver_mul (Over.mk (𝟙 CSpec)) p q
    have h := hmul p q
    rw [← hmul', NeronModelInfra.schemeHomOverToOverHom_overHomToSchemeHomOver, ← hmul'] at h
    simpa only [NeronModelInfra.schemeHomOverToOverHom_overHomToSchemeHomOver] using
      congrArg schemeHomOverToOverHom h
  obtain ⟨i, hi⟩ := exists_action_with_generator X a hgroup hsquare
  have hgen : (Over.homMk (i.act QuadraticAlgebra.omega) (i.act_over QuadraticAlgebra.omega) :
      Over.mk X.f ⟶ Over.mk X.f) = a := Over.OverMorphism.ext hi
  letI := WeilModuliU2H0Steps.smoothOfRelativeDimension X
  have hg : g = 2 * sig := by
    obtain ⟨τ, hinj, hrange, hadd, hsmul, _⟩ := WeilAnalyticGeneratorFieldInputs.exists_tangentComparison X
    have h := CerednikDrinfeld.QM.finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension
      X.L g ℂ (RingHom.id ℂ) _ τ hinj hrange hadd hsmul
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h.symm.trans hdim
  refine ⟨{
    act := i.act
    act_over := i.act_over
    act_hom := i.act_hom
    act_one := i.act_one
    act_mul := i.act_mul
    act_add := i.act_add
    act_trace := ?_
    rosati := rosatiCompatible_of_signedGenerator_aux X i (hgen.symm ▸ hR)
    symmetric := hsymmetric }, hgen⟩
  intro k _ _ sk V _ _ _ τ hinj hrange hadd hsmul
  have hV := CerednikDrinfeld.QM.finrank_eq_of_range_iff_isTangentVector_of_smoothOfRelativeDimension
    X.L g k sk V τ hinj hrange hadd hsmul
  have hex (x : O) : ∃ Φ : V →ₗ[k] V, ∀ v, τ (Φ v) = pushPt (i.act x) (i.act_over x) (τ v) :=
    (WeilModuliU2LSteps.existsUnique_linearMap_forall_eq_pushPt X.L k sk V τ hinj hrange hadd hsmul
      (i.act x) (i.act_over x) (i.act_hom x)).exists
  obtain ⟨Φω, hΦω⟩ := hex QuadraticAlgebra.omega
  have hΦa (v : V) : τ (Φω v) = pushPt a.left (Over.w a) (τ v) :=
    (hΦω v).trans (WeilModuliU2LSteps.pushPt_congr _ _ _ _ hi _)
  have hzero := geometricTrace_eq_zero_of_exponential_aux X a hgroup A hexp htrace
    k sk V τ hinj hrange hadd hsmul Φω hΦa
  exact (WeilModuliQuadraticLocusSteps.traceCond_iff_trace_omega_eq
    sig i hinj hadd (hV.trans hg) hex Φω hΦω).2 (by simpa only [Int.cast_zero, mul_zero] using hzero)

end HodgeLean.Foundations.Library.Families.WeilOrderInstallationProofs

#print axioms HodgeLean.Foundations.Library.Families.WeilOrderInstallationProofs.geometricTrace_eq_zero_of_exponential_aux
#print axioms HodgeLean.Foundations.Library.Families.WeilOrderInstallationProofs.rosatiCompatible_of_signedGenerator_aux
#print axioms HodgeLean.Foundations.Library.Families.WeilOrderInstallationProofs.exists_weilStructure_of_generatorRosati_aux
