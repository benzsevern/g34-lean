module

public import HodgeLean.Foundations.Library.Families.RelativeCubeTrivializationDefs
import HodgeLean.Foundations.Library.Families.RelativeCubeAffineModel
import all HodgeLean.Foundations.Library.Families.CoefficientCechProductProofs
import all HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerSquareZeroProofs
import all HodgeLean.Foundations.Library.Families.RelativeCubeReductionCharts
import all HodgeLean.Foundations.Library.Families.RelativeCubeSquareZeroCoefficients
import all HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction
import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_comp_eq
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isReduced_of_smooth_over_field
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_pullbackSection_eq_zero_iff_mem_support_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_tensor_inverse_monoidalV2
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleTwistIso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.FrameFromTrivialization
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.PullbackFrame
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # Proof targets for lifting, descending and gluing relative cube lines -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization

section SquareZero

open Opposite
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_bijective_smul_unit_app_of_bijective_smul
open RelativeCubeReductionCharts
open RelativeCubeSquareZeroCoefficients (kernelModule)
open RelativeAbelianStabilizerSquareZero
  (specMap_ker_sq_eq_bot unitsMap_surjective_appTop_of_square ker_sq_eq_bot_of_isPullback)
open StructureCechProduct
open WeilModuliSmallLiftLineObstruction
open WeilModuliSmallLiftRosatiRigid (restrictSection)
open AlgebraicGeometry.Scheme.Modules.FramePullback (res resTop res_resTop eta)
open scoped TensorProduct

set_option maxHeartbeats 400000 in
private theorem cubeLine_trivial_of_square_zero {R : Type u} [CommRing R]
    (A : RelativeAbelianScheme (Spec (CommRingCat.of R)))
    (D : ((A.total ⨯ A.total) ⨯ A.total).left.Modules)
    (hD : D.IsInvertible) (haxes : CubeAxesTrivial A D)
    (I : Ideal R) (hI : I ^ 2 = ⊥)
    (hred : Nonempty ((Scheme.Modules.pullback
      (pullback.fst ((A.total ⨯ A.total) ⨯ A.total).hom
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))).obj D ≅ 𝟙_ _)) :
    Nonempty (D ≅ 𝟙_ _) := by
  classical
  letI := A.group
  let X := A.total
  let P := X ⨯ X
  let Q := P ⨯ X
  let p : P ⟶ X := prod.fst
  let q : P ⟶ X := prod.snd
  let r : Q ⟶ P := prod.fst
  let s : Q ⟶ X := prod.snd
  let a : X ⟶ P := prod.lift (𝟙 X) 1
  let b : X ⟶ P := prod.lift 1 (𝟙 X)
  let c : P ⟶ Q := prod.lift (𝟙 P) 1
  let e : X ⟶ Q := prod.lift (prod.lift 1 1) (𝟙 X)
  obtain ⟨haD, hbD, heD⟩ := haxes
  have axisA : Nonempty ((Scheme.Modules.pullback (a ≫ c).left).obj D ≅ 𝟙_ _) := by
    have h : a ≫ c = prod.lift a 1 := by
      apply prod.hom_ext
      · simp only [c, Category.assoc, prod.lift_fst, Category.comp_id]
      · simp only [c, Category.assoc, prod.lift_snd, MonObj.comp_one]
    rw [h]
    exact haD
  have axisB : Nonempty ((Scheme.Modules.pullback (b ≫ c).left).obj D ≅ 𝟙_ _) := by
    have h : b ≫ c = prod.lift b 1 := by
      apply prod.hom_ext
      · simp only [c, Category.assoc, prod.lift_fst, Category.comp_id]
      · simp only [c, Category.assoc, prod.lift_snd, MonObj.comp_one]
    rw [h]
    exact hbD
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let G := Over.pullback j
  let X₀ := G.obj X
  let P₀ := G.obj P
  let Q₀ := G.obj Q
  let i := pullback.fst Q.hom j
  let k := pullback.fst X.hom j
  let f₀ := (G.map r).left ≫ (G.map p).left ≫ X₀.hom
  have hf₀ : f₀ = Q₀.hom := by
    change (G.map r).left ≫ (G.map p).left ≫ X₀.hom = Q₀.hom
    rw [Over.w, Over.w]
  have sqX : IsPullback k X₀.hom X.hom j := IsPullback.of_hasPullback _ _
  have sqQ : IsPullback i f₀ Q.hom j := by
    rw [hf₀]
    exact IsPullback.of_hasPullback Q.hom j
  have sqP : IsPullback p.left q.left X.hom X.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk p q) (prodIsProd X X)
  have sqU : IsPullback r.left s.left P.hom X.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk r s) (prodIsProd P X)
  have sqP₀ : IsPullback (G.map p).left (G.map q).left X₀.hom X₀.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (G.map p) (G.map q))
      (isLimitOfHasBinaryProductOfPreservesLimit G X X)
  have sqU₀ : IsPullback (G.map r).left (G.map s).left ((G.map p).left ≫ X₀.hom) X₀.hom := by
    rw [Over.w]
    exact Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (G.map r) (G.map s))
      (isLimitOfHasBinaryProductOfPreservesLimit G P X)
  letI : Smooth X.hom := A.smooth
  letI : IsProper X.hom := A.proper
  letI : GeometricallyIntegral X.hom := A.geometricallyIntegral
  letI : GeometricallyConnected X.hom := GeometricallyIrreducible.geometricallyConnected X.hom
  letI : Flat p.left := MorphismProperty.of_isPullback (P := @Flat) sqP.flip inferInstance
  letI : Flat r.left := MorphismProperty.of_isPullback (P := @Flat) sqU.flip inferInstance
  letI : IsProper p.left := MorphismProperty.of_isPullback (P := @IsProper) sqP.flip inferInstance
  letI : IsProper r.left := MorphismProperty.of_isPullback (P := @IsProper) sqU.flip inferInstance
  letI : IsProper P.hom := by rw [← Over.w p]; infer_instance
  letI : IsProper Q.hom := by rw [← Over.w r]; infer_instance
  letI : Flat Q.hom := by rw [← Over.w r, ← Over.w p]; infer_instance
  letI : IsProper X₀.hom := MorphismProperty.of_isPullback (P := @IsProper) sqX inferInstance
  letI : Smooth X₀.hom := MorphismProperty.of_isPullback (P := @Smooth) sqX inferInstance
  letI : GeometricallyReduced X₀.hom :=
    MorphismProperty.of_isPullback (P := @GeometricallyReduced) sqX inferInstance
  letI : GeometricallyConnected X₀.hom :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sqX inferInstance
  have hsections {Y : Scheme.{u}} (v : Y ⟶ Spec (CommRingCat.of (R ⧸ I))) :
      Function.Bijective (pullback.snd X₀.hom v).appTop := by
    exact bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
      (pullback.snd X₀.hom v) ⊤
  letI : CompactSpace Q.left := QuasiCompact.compactSpace_of_compactSpace Q.hom
  letI : IsClosedImmersion j :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hjsq : j.ker ^ 2 = ⊥ :=
    specMap_ker_sq_eq_bot (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (by
      simpa only [Ideal.mk_ker] using hI)
  letI : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sqQ.flip inferInstance
  letI : IsClosedImmersion k := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sqX.flip inferInstance
  have hksq := ker_sq_eq_bot_of_isPullback hjsq sqX
  have hj : Function.Surjective j.appTop.hom := j.app_surjective ⊤ (isAffineOpen_top _)
  have hJ : RingHom.ker j.appTop.hom * RingHom.ker j.appTop.hom = ⊥ := by
    apply le_antisymm _ bot_le
    exact Ideal.mul_le.mpr fun _ hx _ hy =>
      Ideal.mem_bot.mpr (ker_app_mul_eq_zero j hjsq ⊤ hx hy)
  have hUnits : Function.Surjective (Units.map k.appTop.hom.toMonoidHom) :=
    unitsMap_surjective_appTop_of_square sqX.w
      (bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected X₀.hom ⊤)
      (affine_units_surjective j hjsq ⊤ (isAffineOpen_top _))
  letI := kernelModule j.appTop.hom hj hJ
  obtain ⟨red⟩ := hred
  obtain ⟨σ, hσ⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit (M := (Scheme.Modules.pullback i).obj D)
    ⊤ ((Scheme.Modules.pullback (⊤ : Q₀.left.Opens).ι).mapIso red ≪≫
      Scheme.Modules.pullbackUnitIso _)
  obtain ⟨W, m, hWaff, hW, hm, hmatch⟩ := exists_affineCover_frames_lifting sqQ hj hJ hD σ hσ
  have hWset : ⋃ x, (W x : Set Q.left) = Set.univ := by
    ext x
    have hx : x ∈ ⨆ y, W y := by rw [hW]; trivial
    exact ⟨fun _ => trivial, fun _ => Set.mem_iUnion.mpr (TopologicalSpace.Opens.mem_iSup.mp hx)⟩
  obtain ⟨t, ht⟩ := (isCompact_univ (X := Q.left)).elim_finite_subcover
    (fun x => (W x : Set Q.left)) (fun x => (W x).isOpen) (by rw [hWset])
  let order := Fintype.equivFin ↥t
  let K : Q.left.OrderedAffineCover :=
    { «ι» := ↥t
      instFintype := inferInstance
      instLinearOrder := LinearOrder.lift' order order.injective
      U := fun x => W x.1
      isAffineOpen := fun x => hWaff x.1
      iSup_eq_top := top_unique fun x _ => by
        obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
        obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.mp hy
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hyt⟩, hxy⟩ }
  let mK (x : K.ι) : Γ(D, K.U x) := m x.1
  have hmK (x : K.ι) : Scheme.Modules.IsFrameOn (mK x) (K.U x) := hm x.1
  obtain ⟨t, htFrame, htRed, htMul⟩ := exists_transitions_of_frame_lifts D K.U mK hmK σ hσ
    (fun x => hmatch x.1)
  let tC : Scheme.Modules.UnitCocycle K.U :=
    { u := t
      refl := fun x => by
        apply (hmK x).bijective inf_le_left inf_le_left |>.1
        change t x x • res D inf_le_left (mK x) = 1 • res D inf_le_left (mK x)
        rw [one_smul]
        exact (htFrame x x).symm
      cocycle := htMul }
  let E := 𝟙_ Q.left.Modules
  obtain ⟨τ, hτ⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit (M := E) ⊤
    (Scheme.Modules.pullbackUnitIso _)
  let n (x : K.ι) : Γ(E, K.U x) := resTop E (K.U x) τ
  have hn (x : K.ι) : Scheme.Modules.IsFrameOn (n x) (K.U x) :=
    (hτ.map (homOfLE le_top)).mono le_top
  let tOne : Scheme.Modules.UnitCocycle K.U :=
    { u := fun _ _ => 1
      refl := fun _ => rfl
      cocycle := fun _ _ _ => by simp only [map_one, mul_one] }
  have htOne : FrameTransitions n tOne := fun a b => by
    change res E inf_le_right (n b) = 1 • res E inf_le_left (n a)
    simp only [n, res_resTop, one_smul]
  obtain ⟨tD, htD⟩ := exists_frameUnitCocycle mK hmK
  have htRatio (x y : K.ι) : tC.u x y * tD.u x y = tOne.u x y := by
    apply (hmK x).bijective inf_le_left inf_le_left |>.1
    change (t x y * tD.u x y) • res D inf_le_left (mK x) = 1 • res D inf_le_left (mK x)
    rw [mul_smul, ← htD x y, ← htFrame x y, one_smul]
  have hK₂ (x y : K.ι) := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated
    Q.hom (K.isAffineOpen x) (K.isAffineOpen y)
  have hK₃ (x y z : K.ι) := Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated
    Q.hom (hK₂ x y) (K.isAffineOpen z)
  choose coeff hcoeff hInject hker using fun V : Q.left.affineOpens =>
    (exists_chartReductionCoefficient sqQ hj hJ V.2).2.2
  let K₀ := baseChangeCover i K
  obtain ⟨z, hz, hzval⟩ := exists_coefficientCocycle_of_transitions sqQ hj hJ K.U hK₂ hK₃
    t htRed htMul coeff hcoeff (fun V => ⟨hInject V, hker V⟩)
  choose coeffX hcoeffX hInjectX hkerX using fun V : X.left.affineOpens =>
    (exists_chartReductionCoefficient sqX hj hJ V.2).2.2
  let axisVanishes (v : X₀.left ⟶ Q₀.left) (hv : v ≫ f₀ = X₀.hom) : Prop :=
      ∃ (L : X₀.left.OrderedAffineCover) (index : L.ι → K₀.ι)
        (hle : ∀ x, L.U x ≤ v ⁻¹ᵁ K₀.U (index x)),
        IsCoefficientCoboundary (RingHom.ker j.appTop.hom) X₀.hom L.U (fun a b =>
          pullbackCoefficient (RingHom.ker j.appTop.hom) f₀ X₀.hom v hv
            (inf_le_inf (hle a) (hle b)) (z (index a) (index b)))
  have vanishes (w : X ⟶ Q) [IsAffineHom w.left]
      (hwD : Nonempty ((Scheme.Modules.pullback w.left).obj D ≅ 𝟙_ _))
      (hv : (G.map w).left ≫ f₀ = X₀.hom) : axisVanishes (G.map w).left hv := by
    let L := baseChangeCover w.left K
    let L₀ := baseChangeCover k L
    let v := (G.map w).left
    have hw : w.left ≫ Q.hom = X.hom := Over.w w
    have hcomm : k ≫ w.left = v ≫ i := by
      change _ = pullback.lift _ _ _ ≫ pullback.fst _ _
      rw [pullback.lift_fst]
    have hle (a : L₀.ι) : L₀.U a ≤ v ⁻¹ᵁ K₀.U a :=
      baseChangeRefinement hcomm (fun a : L.ι => (le_rfl : L.U a ≤ w.left ⁻¹ᵁ K.U a)) a
    have htc (a b : K.ι) :
        (k.app ((w.left ⁻¹ᵁ K.U a) ⊓ (w.left ⁻¹ᵁ K.U b))).hom
          ((w.left.app (K.U a ⊓ K.U b)).hom (tC.u a b)) = 1 := by
      change ((k ≫ w.left).app (K.U a ⊓ K.U b)).hom (tC.u a b) = 1
      rw [hcomm]
      change (v.app (i ⁻¹ᵁ (K.U a ⊓ K.U b))).hom ((i.app (K.U a ⊓ K.U b)).hom (t a b)) = 1
      rw [htRed a b, map_one]
    obtain ⟨triv⟩ := hwD
    obtain ⟨d, hd, hdiff⟩ := isIdealCoboundary_of_unitSurj_of_frameTransitions k hksq
      (U := fun a => w.left ⁻¹ᵁ K.U a) (w.left.iSup_preimage_eq_top K.iSup_eq_top)
      (fun a => isFrameOn_pullbackSection w.left (hn a))
      (fun a => isFrameOn_pullbackSection w.left (hmK a))
      (c := tC.comap w.left)
      (pullback_frameTransitions w.left htOne) (pullback_frameTransitions w.left htD)
      (fun a b => by
        have eq := congrArg (w.left.app (K.U a ⊓ K.U b)).hom (htRatio a b)
        rw [map_mul] at eq
        exact eq)
      htc hUnits (Scheme.Modules.pullbackUnitIso w.left ≪≫ triv.symm)
    let chart (a : L.ι) : X.left.affineOpens := ⟨L.U a, L.isAffineOpen a⟩
    have hdMem (a : L.ι) : d a ∈ Set.range (coeffX (chart a)) := by
      rw [hkerX]
      exact hd a
    choose x hx using hdMem
    refine ⟨L₀, id, hle, x, fun a b => ?_⟩
    let V : X.left.affineOpens := ⟨L.U a ⊓ L.U b, (hK₂ a b).preimage w.left⟩
    let U' : Q.left.affineOpens := ⟨K.U a ⊓ K.U b, hK₂ a b⟩
    let hV := inf_le_inf (hle a) (hle b)
    apply hInjectX V
    have hpull := chartReductionCoefficient_natural w.left v hw hv hcomm
      (show V.1 ≤ w.left ⁻¹ᵁ U'.1 from le_rfl) hV hj hJ
      (exists_chartReductionCoefficient sqQ hj hJ U'.2).1
      (coeff U') (coeffX V) (hcoeff U') (hcoeffX V) (z a b)
    change (w.left.appLE U'.1 (w.left ⁻¹ᵁ U'.1) le_rfl).hom (coeff U' (z a b)) =
      coeffX V (pullbackCoefficient (RingHom.ker j.appTop.hom) f₀ X₀.hom v hv hV (z a b)) at hpull
    rw [Scheme.Hom.appLE_eq_app] at hpull
    have hres (c : L.ι) (hle : V.1 ≤ L.U c) :
        coeffX V (restrictCoefficient (RingHom.ker j.appTop.hom) X₀.hom
          (k.preimage_mono hle) (x c)) = restrictSection hle (d c) := by
      have eq := chartReductionCoefficient_restrict (f := X.hom) (g := X₀.hom) (i := k)
        hle hj hJ
        (exists_chartReductionCoefficient sqX hj hJ (L.isAffineOpen c)).1
        (coeffX (chart c)) (coeffX V) (hcoeffX (chart c)) (hcoeffX V) (x c)
      exact eq.symm.trans (congrArg (restrictSection hle) (hx c))
    have hzval' : coeff U' (z a b) = t a b - 1 := hzval a b
    change coeffX V (pullbackCoefficient (RingHom.ker j.appTop.hom) f₀ X₀.hom v hv hV (z a b)) = _
    let ha : V.1 ≤ L.U a := inf_le_left
    let hb : V.1 ≤ L.U b := inf_le_right
    let F : Γ(Q.left, U'.1) →+* Γ(X.left, V.1) := (w.left.app U'.1).hom
    calc
      _ = F (coeff U' (z a b)) := hpull.symm
      _ = F (t a b - 1) := congrArg F hzval'
      _ = F (t a b) - 1 := by simp only [map_sub, map_one]
      _ = restrictSection hb (d b) - restrictSection ha (d a) := hdiff a b
      _ = _ := ((congrArg₂ (fun x y : Γ(X.left, V.1) => x - y) (hres b hb) (hres a ha)).symm).trans
        (map_sub (coeffX V) _ _).symm
  have axisAffine (w : X ⟶ Q) (l : Q ⟶ X) (h : w ≫ l = 𝟙 X) : IsAffineHom w.left := by
    letI : IsSeparated (l.left ≫ X.hom) := by rw [Over.w]; infer_instance
    letI : IsSeparated l.left := IsSeparated.of_comp l.left X.hom
    letI : IsClosedImmersion (w.left ≫ l.left) := by
      rw [← Over.comp_left, h, Over.id_left]
      infer_instance
    letI : IsClosedImmersion w.left := IsClosedImmersion.of_comp w.left l.left
    infer_instance
  have ha : a ≫ p = 𝟙 X := prod.lift_fst _ _
  have hb : b ≫ q = 𝟙 X := prod.lift_snd _ _
  have hc : c ≫ r = 𝟙 P := prod.lift_fst _ _
  have he : e ≫ s = 𝟙 X := prod.lift_snd _ _
  letI := axisAffine (a ≫ c) (r ≫ p)
    (by rw [Category.assoc a, ← Category.assoc c, hc, Category.id_comp, ha])
  letI := axisAffine (b ≫ c) (r ≫ q)
    (by rw [Category.assoc b, ← Category.assoc c, hc, Category.id_comp, hb])
  letI := axisAffine e s he
  have mapComp {U V W : Over (Spec (CommRingCat.of R))} (a : U ⟶ V) (b : V ⟶ W) :
      (G.map (a ≫ b)).left = (G.map a).left ≫ (G.map b).left := by
    rw [G.map_comp, Over.comp_left]
  have vanishesOfMapEq (w : X ⟶ Q) [IsAffineHom w.left]
      (hwD : Nonempty ((Scheme.Modules.pullback w.left).obj D ≅ 𝟙_ _))
      (v : X₀.left ⟶ Q₀.left) (hv : v ≫ f₀ = X₀.hom) (h : (G.map w).left = v) :
      axisVanishes v hv := by
    subst v
    exact vanishes w hwD hv
  have first {U V : Over (Spec (CommRingCat.of R))} (a : U ⟶ V) (b : V ⟶ U)
      (h : a ≫ b = 𝟙 U) : (G.map a).left ≫ (G.map b).left = 𝟙 (G.obj U).left := by
    rw [← mapComp, h, G.map_id, Over.id_left]
  have cross : p ≫ a ≫ q = q ≫ (b ≫ p) ≫ a ≫ q := by
    have ha' : a ≫ q = 1 := prod.lift_snd _ _
    simp only [ha', MonObj.comp_one]
  have cross₃ : r ≫ c ≫ s = s ≫ (e ≫ r) ≫ c ≫ s := by
    have hc' : c ≫ s = 1 := prod.lift_snd _ _
    simp only [hc', MonObj.comp_one]
  have cross₀ := congrArg (fun w : P ⟶ X => (G.map w).left) cross
  have cross₃₀ := congrArg (fun w : Q ⟶ X => (G.map w).left) cross₃
  simp only [mapComp] at cross₀ cross₃₀
  have hzero : IsCoefficientCoboundary (RingHom.ker j.appTop.hom) f₀ K₀.U z := by
    apply coefficientCechCoboundary_of_three_axes X₀.hom _ _ sqP₀ _ _ sqU₀ _ _ _ _
      (first a p ha) (first b q hb) (first c r hc) (first e s he)
      cross₀ cross₃₀ hsections K₀ hz
    · exact vanishesOfMapEq (a ≫ c) axisA _ _ (mapComp a c)
    · exact vanishesOfMapEq (b ≫ c) axisB _ _ (mapComp b c)
    · exact vanishes e heD (by rw [hf₀, Over.w])
  obtain ⟨u, hu, hcorrect⟩ := exists_transitionCorrection_of_coefficientCoboundary sqQ hj hJ
    K.U K.isAffineOpen hK₂ t htRed coeff hcoeff hker hzval hzero
  obtain ⟨triv, _⟩ := exists_lineFrame_of_transitionCorrection D K.U K.iSup_eq_top mK hmK
    t htFrame u (fun a => (hu a).1) hcorrect
  exact ⟨triv.symm⟩

end SquareZero

set_option maxHeartbeats 400000 in
public theorem cubeLine_trivial_of_nilpotent_reduction_aux {R : Type u} [CommRing R] (A : RelativeAbelianScheme (Spec (CommRingCat.of R)))
    (D : ((A.total ⨯ A.total) ⨯ A.total).left.Modules)
    (hD : D.IsInvertible) (haxes : CubeAxesTrivial A D)
    (I : Ideal R) (hI : IsNilpotent I)
    (hred : let U := (A.total ⨯ A.total) ⨯ A.total
      let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
      Nonempty ((Scheme.Modules.pullback (pullback.fst U.hom j)).obj D ≅ 𝟙_ _)) :
    Nonempty (D ≅ 𝟙_ _) := by
  let Step {B : Type u} [CommRing B] (J : Ideal B) :=
    ∀ (A : RelativeAbelianScheme (Spec (CommRingCat.of B)))
      (D : ((A.total ⨯ A.total) ⨯ A.total).left.Modules),
      D.IsInvertible → CubeAxesTrivial A D →
      Nonempty ((Scheme.Modules.pullback (pullback.fst ((A.total ⨯ A.total) ⨯ A.total).hom
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))))).obj D ≅ 𝟙_ _) →
      Nonempty (D ≅ 𝟙_ _)
  suffices h : Step I from h A D hD haxes hred
  refine Ideal.IsNilpotent.induction_on I hI (P := @Step) ?_ ?_
  · intro B _ J hJ A D hD haxes hred
    exact cubeLine_trivial_of_square_zero A D hD haxes J hJ hred
  intro B _ H J hHJ liftH liftJ A D hD haxes hred
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk H))
  let k := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.map (Ideal.Quotient.mk H))))
  let jJ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let v := Spec.map (CommRingCat.ofHom (DoubleQuot.quotQuotEquivQuotOfLE hHJ).symm.toRingHom)
  have hjk : k ≫ j = v ≫ jJ := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (DoubleQuot.quotQuotEquivQuotOfLE_symm_comp_mk hHJ).symm)
  letI := A.group
  let A₀ := b1_baseChange A j
  letI := A₀.group
  let G := Over.pullback j
  let X := A.total
  let U := (X ⨯ X) ⨯ X
  let X₀ := A₀.total
  let U₀ := (X₀ ⨯ X₀) ⨯ X₀
  let pairIso : G.obj (X ⨯ X) ≅ X₀ ⨯ X₀ := PreservesLimitPair.iso G X X
  let cubeIso : G.obj U ≅ U₀ :=
    PreservesLimitPair.iso G (X ⨯ X) X ≪≫ prod.mapIso pairIso (Iso.refl X₀)
  let p := cubeIso.inv.left ≫ pullback.fst U.hom j
  let pX := pullback.fst X.hom j
  let D₀ := (Scheme.Modules.pullback p).obj D
  have hp : p ≫ U.hom = U₀.hom ≫ j := by
    change (cubeIso.inv.left ≫ pullback.fst U.hom j) ≫ U.hom = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ j) (Over.w cubeIso.inv)
  have pairFst : pairIso.hom ≫ (prod.fst : X₀ ⨯ X₀ ⟶ X₀) =
      G.map (prod.fst : X ⨯ X ⟶ X) := prodComparison_fst _ _ _
  have pairSnd : pairIso.hom ≫ (prod.snd : X₀ ⨯ X₀ ⟶ X₀) =
      G.map (prod.snd : X ⨯ X ⟶ X) := prodComparison_snd _ _ _
  have pairMap {T : Over (Spec (CommRingCat.of B))} (a b : T ⟶ X) :
      G.map (prod.lift a b) ≫ pairIso.hom = prod.lift (G.map a) (G.map b) := by
    apply prod.hom_ext
    · let f : X ⨯ X ⟶ X := prod.fst
      rw [Category.assoc, pairFst]
      exact (G.map_comp (prod.lift a b) f).symm.trans
        ((congrArg G.map (prod.lift_fst a b)).trans (prod.lift_fst (G.map a) (G.map b)).symm)
    · let f : X ⨯ X ⟶ X := prod.snd
      rw [Category.assoc, pairSnd]
      exact (G.map_comp (prod.lift a b) f).symm.trans
        ((congrArg G.map (prod.lift_snd a b)).trans (prod.lift_snd (G.map a) (G.map b)).symm)
  have cubeFst : cubeIso.hom ≫ (prod.fst : U₀ ⟶ X₀ ⨯ X₀) =
      G.map (prod.fst : U ⟶ X ⨯ X) ≫ pairIso.hom := by
    change ((PreservesLimitPair.iso G (X ⨯ X) X).hom ≫ prod.map pairIso.hom (𝟙 X₀)) ≫
      prod.fst = _
    let q := (PreservesLimitPair.iso G (X ⨯ X) X).hom
    exact (Category.assoc q _ _).trans
      ((congrArg (q ≫ ·) (prod.map_fst pairIso.hom (𝟙 X₀))).trans
        ((Category.assoc q _ pairIso.hom).symm.trans
          (congrArg (· ≫ pairIso.hom) (prodComparison_fst G (X ⨯ X) X))))
  have cubeSnd : cubeIso.hom ≫ (prod.snd : U₀ ⟶ X₀) =
      G.map (prod.snd : U ⟶ X) := by
    change ((PreservesLimitPair.iso G (X ⨯ X) X).hom ≫ prod.map pairIso.hom (𝟙 X₀)) ≫
      prod.snd = _
    let q := (PreservesLimitPair.iso G (X ⨯ X) X).hom
    exact (Category.assoc q _ _).trans
      ((congrArg (q ≫ ·) ((prod.map_snd pairIso.hom (𝟙 X₀)).trans (Category.comp_id _))).trans
        (prodComparison_snd G (X ⨯ X) X))
  have cubeMap {T : Over (Spec (CommRingCat.of B))} (a b c : T ⟶ X) :
      G.map (prod.lift (prod.lift a b) c) ≫ cubeIso.hom =
        prod.lift (prod.lift (G.map a) (G.map b)) (G.map c) := by
    apply prod.hom_ext
    · let f : U ⟶ X ⨯ X := prod.fst
      rw [Category.assoc, cubeFst, ← Category.assoc]
      have hf : G.map (prod.lift (prod.lift a b) c) ≫ G.map f = G.map (prod.lift a b) :=
        (G.map_comp (prod.lift (prod.lift a b) c) f).symm.trans
          (congrArg G.map (prod.lift_fst (prod.lift a b) c))
      exact (congrArg (· ≫ pairIso.hom) hf).trans
        ((pairMap a b).trans (prod.lift_fst (prod.lift (G.map a) (G.map b)) (G.map c)).symm)
    · let f : U ⟶ X := prod.snd
      rw [Category.assoc, cubeSnd]
      exact (G.map_comp (prod.lift (prod.lift a b) c) f).symm.trans
        ((congrArg G.map (prod.lift_snd (prod.lift a b) c)).trans
          (prod.lift_snd (prod.lift (G.map a) (G.map b)) (G.map c)).symm)
  have axis (a : X ⟶ U) (a₀ : X₀ ⟶ U₀) (ha : G.map a ≫ cubeIso.hom = a₀)
      (ht : Nonempty ((Scheme.Modules.pullback a.left).obj D ≅ 𝟙_ _)) :
      Nonempty ((Scheme.Modules.pullback a₀.left).obj D₀ ≅ 𝟙_ _) := by
    obtain ⟨triv⟩ := ht
    have hm : a₀ ≫ cubeIso.inv = G.map a :=
      (congrArg (· ≫ cubeIso.inv) ha.symm).trans
        ((Category.assoc (G.map a) cubeIso.hom cubeIso.inv).trans
          ((congrArg (G.map a ≫ ·) cubeIso.hom_inv_id).trans (Category.comp_id _)))
    have hw : a₀.left ≫ p = pX ≫ a.left := by
      change a₀.left ≫ cubeIso.inv.left ≫ pullback.fst U.hom j = _
      rw [← Category.assoc, ← Over.comp_left, hm]
      exact pullback.lift_fst _ _ _
    exact ⟨(Scheme.Modules.pullbackComp a₀.left p).app D ≪≫
      (Scheme.Modules.pullbackCongr hw).app D ≪≫
      ((Scheme.Modules.pullbackComp pX a.left).app D).symm ≪≫
      (Scheme.Modules.pullback pX).mapIso triv ≪≫ Scheme.Modules.pullbackUnitIso pX⟩
  obtain ⟨h₁, h₂, h₃⟩ := haxes
  have hid : G.map (𝟙 X) = 𝟙 X₀ := G.map_id X
  have hone : G.map (1 : X ⟶ X) = (1 : X₀ ⟶ X₀) := G.map_one
  have haxes₀ : CubeAxesTrivial A₀ D₀ := by
    have hi₁ := (cubeMap (𝟙 X) 1 1).trans (congrArg₂ prod.lift (congrArg₂ prod.lift hid hone) hone)
    have hi₂ := (cubeMap 1 (𝟙 X) 1).trans (congrArg₂ prod.lift (congrArg₂ prod.lift hone hid) hone)
    have hi₃ := (cubeMap 1 1 (𝟙 X)).trans (congrArg₂ prod.lift (congrArg₂ prod.lift hone hone) hid)
    exact ⟨axis _ _ hi₁ h₁, axis _ _ hi₂ h₂, axis _ _ hi₃ h₃⟩
  let w := pullback.fst U₀.hom k
  let w' : pullback U₀.hom k ⟶ pullback U.hom jJ :=
    pullback.lift (w ≫ p) (pullback.snd U₀.hom k ≫ v) (by
      rw [Category.assoc, hp, ← Category.assoc w, pullback.condition, Category.assoc,
        hjk, Category.assoc])
  have hw' : w' ≫ pullback.fst U.hom jJ = w ≫ p := pullback.lift_fst _ _ _
  obtain ⟨trivJ⟩ := hred
  have hred₀ : Nonempty ((Scheme.Modules.pullback w).obj D₀ ≅ 𝟙_ _) :=
    ⟨(Scheme.Modules.pullbackComp w p).app D ≪≫
      (Scheme.Modules.pullbackCongr hw'.symm).app D ≪≫
      ((Scheme.Modules.pullbackComp w' (pullback.fst U.hom jJ)).app D).symm ≪≫
      (Scheme.Modules.pullback w').mapIso trivJ ≪≫ Scheme.Modules.pullbackUnitIso w'⟩
  obtain ⟨triv₀⟩ := liftJ A₀ D₀ (hD.pullback p) haxes₀ hred₀
  apply liftH A D hD ⟨h₁, h₂, h₃⟩
  have hcomp : cubeIso.hom.left ≫ p = pullback.fst U.hom j := by
    change cubeIso.hom.left ≫ cubeIso.inv.left ≫ _ = _
    rw [Over.hom_left_inv_left_assoc]
  exact ⟨(Scheme.Modules.pullbackCongr hcomp.symm).app D ≪≫
    ((Scheme.Modules.pullbackComp cubeIso.hom.left p).app D).symm ≪≫
    (Scheme.Modules.pullback cubeIso.hom.left).mapIso triv₀ ≪≫
    Scheme.Modules.pullbackUnitIso cubeIso.hom.left⟩

open AlgebraicCurves.Geometry.Sheaves.Proofs in
open Scheme_Modules_bijective_smul_unit_app_of_bijective_smul in
open AlgebraicGeometry.Scheme.Modules.FramePullback
  (eta eta_smul res resTop smulHom smulHom_app_apply unitIso_hom_comp_smulHom) in
set_option maxHeartbeats 400000 in
public theorem cubeLine_trivial_on_noetherian_reduction_aux {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : RelativeAbelianScheme (Spec (CommRingCat.of R)))
    (D : ((A.total ⨯ A.total) ⨯ A.total).left.Modules)
    (hD : D.IsInvertible)
    (haxis : letI := A.group
      let i : A.total ⟶ (A.total ⨯ A.total) ⨯ A.total :=
        prod.lift (prod.lift (𝟙 A.total) 1) 1
      Nonempty ((Scheme.Modules.pullback i.left).obj D ≅ 𝟙_ _))
    (hgeom : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      let U := (A.total ⨯ A.total) ⨯ A.total
      Nonempty ((Scheme.Modules.pullback (pullback.fst U.hom s)).obj D ≅ 𝟙_ _)) :
    let U := (A.total ⨯ A.total) ⨯ A.total
    let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R)))
    Nonempty ((Scheme.Modules.pullback (pullback.fst U.hom j)).obj D ≅ 𝟙_ _) := by
  classical
  let B := R ⧸ nilradical R
  letI : _root_.IsReduced B :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical (⊥ : Ideal R))
  let S := Spec (CommRingCat.of R)
  let T := Spec (CommRingCat.of B)
  let j : T ⟶ S := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R)))
  letI := A.group
  let X := A.total
  let P := X ⨯ X
  let U := P ⨯ X
  let b : P ⟶ X := prod.fst
  let c : U ⟶ P := prod.fst
  have sqP : IsPullback b.left (prod.snd : P ⟶ X).left X.hom X.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk b prod.snd) (prodIsProd X X)
  have sqU : IsPullback c.left (prod.snd : U ⟶ X).left P.hom X.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk c prod.snd) (prodIsProd P X)
  letI : IsProper X.hom := A.proper
  letI : Smooth X.hom := A.smooth
  letI : GeometricallyIntegral X.hom := A.geometricallyIntegral
  letI : GeometricallyConnected X.hom := GeometricallyIrreducible.geometricallyConnected X.hom
  letI : IsProper b.left := MorphismProperty.of_isPullback (P := @IsProper) sqP.flip inferInstance
  letI : IsProper c.left := MorphismProperty.of_isPullback (P := @IsProper) sqU.flip inferInstance
  letI : Smooth b.left := MorphismProperty.of_isPullback (P := @Smooth) sqP.flip inferInstance
  letI : Smooth c.left := MorphismProperty.of_isPullback (P := @Smooth) sqU.flip inferInstance
  letI : GeometricallyConnected b.left :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sqP.flip inferInstance
  letI : GeometricallyConnected c.left :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sqU.flip inferInstance
  letI : IsProper P.hom := by rw [← Over.w b]; infer_instance
  letI : IsProper U.hom := by rw [← Over.w c]; infer_instance
  letI : Smooth P.hom := by rw [← Over.w b]; infer_instance
  letI : Smooth U.hom := by rw [← Over.w c]; infer_instance
  letI : GeometricallyConnected P.hom := by
    rw [← Over.w b]
    exact GeometricallyConnected.comp b.left X.hom
  letI : GeometricallyConnected U.hom := by
    rw [← Over.w c]
    exact GeometricallyConnected.comp c.left P.hom
  let Y := pullback U.hom j
  let p : Y ⟶ U.left := pullback.fst U.hom j
  let f : Y ⟶ T := pullback.snd U.hom j
  let M := (Scheme.Modules.pullback p).obj D
  have hM := hD.pullback p
  letI : IsProper f := inferInstanceAs (IsProper (pullback.snd U.hom j))
  letI : Smooth f := inferInstanceAs (Smooth (pullback.snd U.hom j))
  letI : GeometricallyConnected f := inferInstanceAs (GeometricallyConnected (pullback.snd U.hom j))
  letI : GeometricallyReduced f := ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr
    fun K _ g => isReduced_of_smooth_over_field (g := pullback.snd f g) inferInstance⟩
  let a : X ⟶ U := prod.lift (prod.lift (𝟙 X) 1) 1
  let o : Over.mk (𝟙 S) ⟶ X := 1
  let e : T ⟶ Y := pullback.lift (j ≫ o.left ≫ a.left) (𝟙 T) (by
    rw [Category.assoc, Category.assoc, Over.w a, Over.w o]
    change j ≫ 𝟙 S = 𝟙 T ≫ j
    rw [Category.comp_id, Category.id_comp])
  have he : e ≫ f = 𝟙 T := pullback.lift_snd _ _ _
  have hep : e ≫ p = (j ≫ o.left) ≫ a.left :=
    (pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm
  obtain ⟨axis⟩ := haxis
  let E := (Scheme.Modules.pullback e).obj M
  have rig : E ≅ 𝟙_ T.Modules :=
    (Scheme.Modules.pullbackComp e p).app D ≪≫ (Scheme.Modules.pullbackCongr hep).app D ≪≫
      ((Scheme.Modules.pullbackComp (j ≫ o.left) a.left).app D).symm ≪≫
      (Scheme.Modules.pullback (j ≫ o.left)).mapIso axis ≪≫ Scheme.Modules.pullbackUnitIso _
  obtain ⟨σ, hσ⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit (M := E) ⊤
    ((Scheme.Modules.pullback (⊤ : T.Opens).ι).mapIso rig ≪≫ Scheme.Modules.pullbackUnitIso _)
  have geom {k : Type u} [Field k] [IsAlgClosed k] (g : Spec (CommRingCat.of k) ⟶ T) :
      Nonempty ((Scheme.Modules.pullback (pullback.fst f g)).obj M ≅ 𝟙_ _) := by
    let v : pullback f g ⟶ pullback U.hom (g ≫ j) :=
      pullback.lift (pullback.fst f g ≫ p) (pullback.snd f g) (by
        rw [Category.assoc, show p ≫ U.hom = f ≫ j from pullback.condition,
          ← Category.assoc, pullback.condition, Category.assoc])
    obtain ⟨t⟩ := hgeom k (g ≫ j)
    exact ⟨(Scheme.Modules.pullbackComp (pullback.fst f g) p).app D ≪≫
      (Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _).symm).app D ≪≫
      ((Scheme.Modules.pullbackComp v (pullback.fst U.hom (g ≫ j))).app D).symm ≪≫
      (Scheme.Modules.pullback v).mapIso t ≪≫ Scheme.Modules.pullbackUnitIso _⟩
  have frames {k : Type u} [Field k] [IsAlgClosed k] (g : Spec (CommRingCat.of k) ⟶ T) :
      ∃ s : Γ((Scheme.Modules.pullback (pullback.fst f g)).obj M, ⊤),
        Scheme.Modules.IsFrameOn s ⊤ := by
    obtain ⟨t⟩ := geom g
    exact Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit ⊤
      ((Scheme.Modules.pullback (⊤ : (pullback f g).Opens).ι).mapIso t ≪≫
        Scheme.Modules.pullbackUnitIso _)
  have constants {k : Type u} [Field k] (g : Spec (CommRingCat.of k) ⟶ T) :
      Function.Bijective (fun x : k => (pullback.snd f g).appTop ((Scheme.ΓSpecIso (.of k)).inv x)) :=
    (bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
      (pullback.snd f g) ⊤).comp (ConcreteCategory.bijective_of_isIso _)
  have hconst (𝔭 : PrimeSpectrum B) :
      Scheme.Modules.geomFibreH0Finrank f M 𝔭.asIdeal.ResidueField (algebraMap B _) = 1 := by
    let k := 𝔭.asIdeal.ResidueField
    let K := AlgebraicClosure k
    let g := Spec.map (CommRingCat.ofHom ((algebraMap k K).comp (algebraMap B k)))
    let N := (Scheme.Modules.pullback (pullback.fst f g)).obj M
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom (pullback.snd f g) N ⊤
    obtain ⟨s, hs⟩ := frames g
    have hb : Function.Bijective (fun r : Γ(pullback f g, ⊤) => r • s) := by
      simpa only [Scheme.Modules.GlueT2.map_refl] using hs.bijective le_rfl le_rfl
    let l : K →ₗ[K] Γ(N, ⊤) := (LinearMap.id : K →ₗ[K] K).smulRight s
    have hl : Function.Bijective l := by
      change Function.Bijective (fun x : K => (pullback.snd f g).appLE ⊤ ⊤ le_top
        ((Scheme.ΓSpecIso (.of K)).inv x) • s)
      have happ : (pullback.snd f g).appLE ⊤ ⊤ le_top = (pullback.snd f g).appTop :=
        Scheme.Hom.appLE_eq_app (pullback.snd f g) (U := ⊤)
      rw [happ]
      exact hb.comp (constants g)
    rw [← Scheme.Modules.geomFibreH0Finrank_comp_eq f M hM k K (algebraMap B k) (algebraMap k K)]
    exact ((LinearEquiv.ofBijective l hl).finrank_eq).symm.trans (Module.finrank_self K)
  letI : Module B Γ(M, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (.of B)).inv ≫ f.appTop).hom
  letI : Module B Γ(E, ⊤) := Module.compHom _ (Scheme.ΓSpecIso (.of B)).inv.hom
  let q : B →ₗ[B] Γ(E, ⊤) := (LinearMap.id : B →ₗ[B] B).smulRight σ
  have hq : Function.Bijective q := by
    have h : Function.Bijective (fun r : Γ(T, ⊤) => r • σ) := by
      simpa only [Scheme.Modules.GlueT2.map_refl] using hσ.bijective le_rfl le_rfl
    exact h.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv)
  let atIdentity : Γ(M, ⊤) →ₗ[B] Γ(E, ⊤) :=
    { toFun := eta e M ⊤
      map_add' := map_add (((Scheme.Modules.pullbackPushforwardAdjunction e).unit.app M).app ⊤).hom
      map_smul' := fun b m => by
        let r : Γ(T, ⊤) := (Scheme.ΓSpecIso (.of B)).inv b
        have hTop : f.appTop ≫ e.appTop = 𝟙 Γ(T, (⊤ : T.Opens)) :=
          (Scheme.Hom.comp_appTop e f).symm.trans
            ((congrArg (fun g : T ⟶ T => g.appTop) he).trans Scheme.Hom.id_appTop)
        have h : e.appTop (f.appTop r) = r := ConcreteCategory.congr_hom hTop r
        exact (eta_smul e M ⊤ (f.appTop r) m).trans
          (congrArg (fun a : Γ(T, ⊤) => a • (show Γ(E, ⊤) from eta e M ⊤ m)) h) }
  let eq := LinearEquiv.ofBijective q hq
  let eval := eq.symm.toLinearMap.comp atIdentity
  have hEval (m : Γ(M, ⊤)) : eta e M ⊤ m = q (eval m) :=
    (eq.apply_symm_apply (atIdentity m)).symm
  let e' {Z : Scheme.{u}} (g : Z ⟶ T) : Z ⟶ pullback f g :=
    pullback.lift (g ≫ e) (𝟙 Z) (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])
  have fibreEval {Z : Scheme.{u}} (g : Z ⟶ T) (m : Γ(M, ⊤)) :
      eta (e' g) ((Scheme.Modules.pullback (pullback.fst f g)).obj M) ⊤
        (eta (pullback.fst f g) M ⊤ m) = 0 ↔
      g.appTop ((Scheme.ΓSpecIso (.of B)).inv (eval m)) = 0 := by
    let a := pullback.fst f g
    have h : e' g ≫ a = g ≫ e := pullback.lift_fst _ _ _
    let i := (Scheme.Modules.pullbackComp (e' g) a).app M ≪≫
      (Scheme.Modules.pullbackCongr h).app M ≪≫ ((Scheme.Modules.pullbackComp g e).app M).symm
    have hSquare := WeilModuliSmallLiftLineObstruction.pullbackSection_square h (U := ⊤) m le_rfl
    change i.hom.app ⊤ (eta (e' g) ((Scheme.Modules.pullback a).obj M) ⊤
      (eta a M ⊤ m)) = res ((Scheme.Modules.pullback g).obj E) le_rfl (eta g E ⊤ (eta e M ⊤ m))
      at hSquare
    have hm : eta e M ⊤ m = (Scheme.ΓSpecIso (.of B)).inv (eval m) • σ := hEval m
    have hSquare' := hSquare.trans
      (WeilModuliSmallLiftLineObstruction.restrictModule_refl (eta g E ⊤ (eta e M ⊤ m)))
    let u : Γ((Scheme.Modules.pullback g).obj E, ⊤) := eta g E ⊤ σ
    let r : Γ(Z, ⊤) := g.appTop ((Scheme.ΓSpecIso (.of B)).inv (eval m))
    have hScalar : eta g E ⊤ (eta e M ⊤ m) = r • u :=
      (congrArg (eta g E ⊤) hm).trans (eta_smul g E ⊤ _ σ)
    have hEq := hSquare'.trans hScalar
    have hs := hσ.pullbackLocalSection g
    simp only [Scheme.Modules.pullbackLocalSection_def] at hs
    change Scheme.Modules.IsFrameOn u (⊤ : Z.Opens) at hs
    have hi := (ConcreteCategory.bijective_of_isIso (i.hom.app ⊤)).injective
    have hh : Function.Injective (fun c : Γ(Z, ⊤) => c • u) := by
      simpa only [Scheme.Modules.GlueT2.map_refl] using (hs.bijective le_rfl le_rfl).injective
    constructor
    · intro hz
      apply hh
      exact hEq.symm.trans ((congrArg (i.hom.app ⊤) hz).trans
        ((map_zero _).trans (zero_smul _ _).symm))
    · intro hz
      apply hi
      exact hEq.trans ((congrArg (fun c : Γ(Z, ⊤) => c • u) hz).trans
        ((zero_smul _ _).trans (map_zero _).symm))
  have frameNonzero {k : Type u} [Field k] {N : (Spec (.of k)).Modules}
      {t : Γ(N, ⊤)} (ht : Scheme.Modules.IsFrameOn t ⊤) : t ≠ 0 := by
    intro hz
    have h : Function.Injective (fun r : Γ(Spec (.of k), ⊤) => r • t) := by
      simpa only [Scheme.Modules.GlueT2.map_refl] using (ht.bijective le_rfl le_rfl).injective
    have oneEqZero : (1 : Γ(Spec (.of k), ⊤)) = 0 :=
      h ((one_smul (Γ(Spec (.of k), ⊤)) t).trans (hz.trans (zero_smul _ _).symm))
    have h01 : (1 : k) = 0 := by
      simpa only [map_one, map_zero] using congrArg (Scheme.ΓSpecIso (.of k)).hom.hom oneEqZero
    exact one_ne_zero h01
  let I : Ideal B := LinearMap.range eval
  have hI : I = ⊤ := by
    by_contra hProper
    obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hProper
    let 𝔭 : PrimeSpectrum B := ⟨J, hJ.isPrime⟩
    let k := 𝔭.asIdeal.ResidueField
    let K := AlgebraicClosure k
    letI : Algebra B K := ((algebraMap k K).comp (algebraMap B k)).toAlgebra
    let g := Scheme.TwoAffineOpenCover.specMap B K
    let a := pullback.fst f g
    let N := (Scheme.Modules.pullback a).obj M
    obtain ⟨τ, hτ⟩ := frames g
    obtain ⟨n, m, d, hd⟩ :=
      Scheme.Modules.exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq f M
        hM.exists_trivialization 1 hconst K (k := 1) (fun _ => τ)
    have hzero (m₀ : Γ(M, ⊤)) : eta (e' g) N ⊤ (eta a M ⊤ m₀) = 0 := by
      apply (fibreEval g m₀).2
      have hmem : eval m₀ ∈ J := hIJ ⟨m₀, rfl⟩
      have hz : algebraMap B k (eval m₀) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr hmem
      have hz' : algebraMap B K (eval m₀) = 0 := by
        change algebraMap k K (algebraMap B k (eval m₀)) = 0
        rw [hz, map_zero]
      have hNat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap B K))
      exact (ConcreteCategory.congr_hom hNat (eval m₀)).symm.trans
        (by change (Scheme.ΓSpecIso (.of K)).inv (algebraMap B K (eval m₀)) = 0
            rw [hz', map_zero])
    let τ₀ : Γ((Scheme.Modules.pullback (e' g)).obj N, ⊤) := eta (e' g) N ⊤ τ
    have hframe := hτ.pullbackLocalSection (e' g)
    simp only [Scheme.Modules.pullbackLocalSection_def] at hframe
    change Scheme.Modules.IsFrameOn τ₀ ⊤ at hframe
    apply frameNonzero hframe
    let F := ((Scheme.Modules.pullbackPushforwardAdjunction (e' g)).unit.app N).app (⊤ : (pullback f g).Opens)
    change F τ = 0
    rw [hd (0 : Fin 1), map_sum]
    apply Finset.sum_eq_zero
    intro l _
    let r : Γ(pullback f g, ⊤) := (pullback.snd f g).appTop ((Scheme.ΓSpecIso (.of K)).inv (d 0 l))
    let τ₁ : Γ(N, ⊤) := eta a M ⊤ (m l)
    change eta (e' g) N ⊤ (r • τ₁) = 0
    exact (eta_smul (e' g) N ⊤ r τ₁).trans
      ((congrArg ((e' g).app ⊤ r • ·) (hzero (m l))).trans (smul_zero _))
  obtain ⟨m, hm⟩ := (show (1 : B) ∈ I by rw [hI]; exact Submodule.mem_top)
  have fibreFrame {k : Type u} [Field k] [IsAlgClosed k] (g : Spec (CommRingCat.of k) ⟶ T) :
      Scheme.Modules.IsFrameOn (eta (pullback.fst f g) M ⊤ m) ⊤ := by
    let a := pullback.fst f g
    let N := (Scheme.Modules.pullback a).obj M
    obtain ⟨s, hs⟩ := frames g
    have hb : Function.Bijective (fun r : Γ(pullback f g, ⊤) => r • s) := by
      simpa only [Scheme.Modules.GlueT2.map_refl] using hs.bijective le_rfl le_rfl
    obtain ⟨c₀, hc₀⟩ := (hb.comp (constants g)).surjective (eta a M ⊤ m)
    have hn : c₀ ≠ 0 := by
      intro hc
      have hzero : eta a M ⊤ m = 0 := by
        let r (x : k) : Γ(pullback f g, ⊤) := (pullback.snd f g).appTop ((Scheme.ΓSpecIso (.of k)).inv x)
        have hr : r c₀ = 0 := (congrArg r hc).trans
          ((congrArg (pullback.snd f g).appTop.hom (map_zero (Scheme.ΓSpecIso (.of k)).inv.hom)).trans
            (map_zero (pullback.snd f g).appTop.hom))
        exact hc₀.symm.trans
          ((congrArg (fun c : Γ(pullback f g, ⊤) => c • s) hr).trans (zero_smul _ _))
      have h := (fibreEval g m).1 (by rw [hzero]; exact map_zero _)
      rw [hm, map_one, map_one] at h
      have h01 : (1 : k) = 0 := by
        simpa only [map_one, map_zero] using congrArg (Scheme.ΓSpecIso (.of k)).hom.hom h
      exact one_ne_zero h01
    exact hc₀ ▸ Scheme.Modules.GlueT2.isFrameOn_unit_smul hs _
      (((isUnit_iff_ne_zero.2 hn).map (Scheme.ΓSpecIso (.of k)).inv.hom).map (pullback.snd f g).appTop.hom)
  have isIsoFrame {W : Scheme.{u}} {N : W.Modules} {s : Γ(N, ⊤)}
      (hs : Scheme.Modules.IsFrameOn s ⊤) : IsIso (smulHom N s) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact hs.bijective le_top le_top
  let φ := smulHom M m
  have hSupport : Disjoint ((⊤ : Y.Opens) : Set Y) (Scheme.Modules.zeroSchemeIdeal φ).support := by
    refine Set.disjoint_left.mpr fun x _ hx => ?_
    let k := Y.residueField x
    let K := AlgebraicClosure k
    let Z := Spec (CommRingCat.of K)
    let z : Z ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ Y.fromSpecResidueField x
    let g := z ≫ f
    let a := pullback.fst f g
    let v : Z ⟶ pullback f g := pullback.lift z (𝟙 Z) (Category.id_comp g).symm
    have hv : v ≫ a = z := pullback.lift_fst _ _ _
    letI : IsIso (smulHom _ (eta a M ⊤ m)) := isIsoFrame (fibreFrame g)
    haveI : IsIso ((Scheme.Modules.pullback a).map φ) := by
      change IsIso ((Scheme.Modules.pullback a).map (smulHom M m))
      rw [← unitIso_hom_comp_smulHom a M m]
      infer_instance
    have hmap : IsIso ((Scheme.Modules.pullback v).map ((Scheme.Modules.pullback a).map φ)) :=
      Functor.map_isIso (Scheme.Modules.pullback v) ((Scheme.Modules.pullback a).map φ)
    have hcomp : IsIso ((Scheme.Modules.pullback (v ≫ a)).map φ) :=
      (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp v a) φ).mp hmap
    let ψ := Scheme.Modules.pullbackSection (v ≫ a) φ
    let iψ := (Scheme.Modules.pullbackUnitIso (v ≫ a)).symm ≪≫
      @asIso _ _ _ _ ((Scheme.Modules.pullback (v ≫ a)).map φ) hcomp
    have hψ : ψ = iψ.hom := Scheme.Modules.pullbackSection_def (v ≫ a) φ
    haveI : IsIso ψ := hψ.symm ▸ Iso.isIso_hom iψ
    have hz : ψ = 0 := by
      apply (hM.pullbackSection_eq_zero_iff_mem_support_monoidalV2 φ (v ≫ a)).2
      rw [hv]
      change Y.fromSpecResidueField x _ ∈ _
      rw [Scheme.fromSpecResidueField_apply]
      exact hx
    have hi : Function.Injective (ψ.app ⊤) :=
      (ConcreteCategory.bijective_of_isIso (ψ.app ⊤)).injective
    have h01 : (1 : Γ(Z, ⊤)) = 0 := by
      exact hi (show ψ.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) =
        ψ.app ⊤ (Scheme.Modules.toUnitSection ⊤ 0) by rw [hz]; rfl)
    have hK : (1 : K) = 0 := by
      simpa only [map_one, map_zero] using congrArg (Scheme.ΓSpecIso (.of K)).hom.hom h01
    exact one_ne_zero hK
  have hframe := hM.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2 φ ⊤ hSupport
  have happ : φ.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) = m :=
    (smulHom_app_apply M m ⊤ 1).trans
      ((one_smul _ _).trans (Scheme.Modules.GlueT2.map_refl m))
  have hmFrame : Scheme.Modules.IsFrameOn m ⊤ := happ ▸ hframe
  letI : IsIso φ := isIsoFrame hmFrame
  exact ⟨(asIso φ).symm⟩

public theorem exists_noetherian_cube_model_on_affine_aux {S : Scheme.{u}} (A : RelativeAbelianScheme S) {L : A.total.left.Modules}
    (hL : L.IsInvertible) (V : S.Opens) (hV : IsAffineOpen V) :
    letI := A.group
    let U := (A.total ⨯ A.total) ⨯ A.total
    let x : U ⟶ A.total := prod.fst ≫ prod.fst
    let y : U ⟶ A.total := prod.fst ≫ prod.snd
    let z : U ⟶ A.total := prod.snd
    let F := Scheme.Modules.pullback (U.hom ⁻¹ᵁ V).ι
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : IsNoetherianRing R₀)
      (σ : V.toScheme ⟶ Spec (CommRingCat.of R₀))
      (A₀ : RelativeAbelianScheme (Spec (CommRingCat.of R₀)))
      (L₀ : A₀.total.left.Modules) (_ : L₀.IsInvertible),
      letI := A₀.group
      let U₀ := (A₀.total ⨯ A₀.total) ⨯ A₀.total
      let x₀ : U₀ ⟶ A₀.total := prod.fst ≫ prod.fst
      let y₀ : U₀ ⟶ A₀.total := prod.fst ≫ prod.snd
      let z₀ : U₀ ⟶ A₀.total := prod.snd
      ∃ p : (U.hom ⁻¹ᵁ V).toScheme ⟶ U₀.left,
        IsPullback p (U.hom ∣_ V) U₀.hom σ ∧
        Nonempty (F.obj (cubeTensor L ((x * y) * z) x y z) ≅
          (Scheme.Modules.pullback p).obj (cubeTensor L₀ ((x₀ * y₀) * z₀) x₀ y₀ z₀)) ∧
        Nonempty (F.obj (cubeTensor L (x * y) (x * z) (y * z) 1) ≅
          (Scheme.Modules.pullback p).obj (cubeTensor L₀ (x₀ * y₀) (x₀ * z₀) (y₀ * z₀) 1)) := by
  classical
  letI := A.group
  let R : Type u := Γ(S, V)
  let e : V.toScheme ≅ Spec (CommRingCat.of R) := hV.isoSpec
  let g := e.inv ≫ V.ι
  let B := b1_baseChange A g
  let q : B.total.left ⟶ A.total.left := pullback.fst A.total.hom g
  have hq : IsPullback q B.total.hom A.total.hom g := IsPullback.of_hasPullback A.total.hom g
  let K := ULift.{u} ℤ
  letI : Algebra K R := ULift.algebra' ℤ R
  letI : IsNoetherianRing K := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  obtain ⟨R₀, hR₀, A₀, L₀, hL₀, q₀, hq₀, ⟨eL⟩, push, push_left⟩ :=
    RelativeCubeAffineModel.exists_fg_abelian_line_model (K := K) B (hL.pullback q)
  letI : Algebra.FiniteType K ↥R₀ := (Subalgebra.fg_iff_finiteType R₀).mp hR₀
  letI : IsNoetherianRing ↥R₀ := Algebra.FiniteType.isNoetherianRing K ↥R₀
  letI := A₀.group
  let δ := Spec.map (CommRingCat.ofHom R₀.val.toRingHom)
  let σ := e.hom ≫ δ
  let U := (A.total ⨯ A.total) ⨯ A.total
  let U₀ := (A₀.total ⨯ A₀.total) ⨯ A₀.total
  let x : U ⟶ A.total := prod.fst ≫ prod.fst
  let y : U ⟶ A.total := prod.fst ≫ prod.snd
  let z : U ⟶ A.total := prod.snd
  let x₀ : U₀ ⟶ A₀.total := prod.fst ≫ prod.fst
  let y₀ : U₀ ⟶ A₀.total := prod.fst ≫ prod.snd
  let z₀ : U₀ ⟶ A₀.total := prod.snd
  let inc : (U.hom ⁻¹ᵁ V).toScheme ⟶ U.left := (U.hom ⁻¹ᵁ V).ι
  let r : (U.hom ⁻¹ᵁ V).toScheme ⟶ V.toScheme := U.hom ∣_ V
  let W := Over.mk (r ≫ e.hom)
  have hres : IsPullback inc r U.hom V.ι := (isPullback_morphismRestrict U.hom V).flip
  have hinc : IsPullback inc W.hom U.hom g := by
    refine hres.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · exact (Category.id_comp _).symm
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · simp only [Iso.refl_hom, Category.comp_id, g, Iso.hom_inv_id_assoc]
  obtain ⟨point, point_fst⟩ := RelativeCubeAffineModel.exists_baseChange_pointMonoidHom
    (U := U) (W := W) g A inc hinc.w
  let advance : (U ⟶ A.total) →* ((Over.map δ).obj W ⟶ A₀.total) := (push W).comp point
  let pOver : (Over.map δ).obj W ⟶ U₀ :=
    prod.lift (prod.lift (advance x) (advance y)) (advance z)
  let p := pOver.left
  have px : pOver ≫ x₀ = advance x := by
    simp only [pOver, x₀, prod.lift_fst_assoc, prod.lift_fst]
  have py : pOver ≫ y₀ = advance y := by
    simp only [pOver, y₀, prod.lift_fst_assoc, prod.lift_snd]
  have pz : pOver ≫ z₀ = advance z := prod.lift_snd _ _
  have advance_left (a : U ⟶ A.total) : (advance a).left = (point a).left ≫ q₀ :=
    push_left W (point a)
  have hp' : IsPullback p W.hom U₀.hom δ :=
    RelativeCubeAffineModel.isPullback_triple_of_cartesian_projections
      hq hq₀ hinc pOver (point x) (point y) (point z) (point_fst x) (point_fst y) (point_fst z)
      ((advance_left x).symm.trans (congrArg Over.Hom.left px.symm))
      ((advance_left y).symm.trans (congrArg Over.Hom.left py.symm))
      ((advance_left z).symm.trans (congrArg Over.Hom.left pz.symm))
  have hp : IsPullback p r U₀.hom σ := by
    refine hp'.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · change (r ≫ e.hom) ≫ e.inv = (𝟙 _) ≫ r
      simp only [Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, σ, Iso.inv_hom_id_assoc]
  have pMul (a b : U ⟶ A.total) (a₀ b₀ : U₀ ⟶ A₀.total)
      (ha : pOver ≫ a₀ = advance a) (hb : pOver ≫ b₀ = advance b) :
      pOver ≫ (a₀ * b₀) = advance (a * b) := by
    simp only [MonObj.comp_mul, map_mul, ha, hb]
  have pOne : pOver ≫ (1 : U₀ ⟶ A₀.total) = advance (1 : U ⟶ A.total) := by
    simp only [MonObj.comp_one, map_one]
  let F := Scheme.Modules.pullback inc
  let P := Scheme.Modules.pullback p
  have compare (a : U ⟶ A.total) (b : U₀ ⟶ A₀.total)
      (h : pOver ≫ b = advance a) :
      F.obj ((Scheme.Modules.pullback a.left).obj L) ≅
        P.obj ((Scheme.Modules.pullback b.left).obj L₀) :=
    (Scheme.Modules.pullbackComp inc a.left).app L ≪≫
      (Scheme.Modules.pullbackCongr (point_fst a).symm).app L ≪≫
      ((Scheme.Modules.pullbackComp (point a).left q).app L).symm ≪≫
      (Scheme.Modules.pullback (point a).left).mapIso eL.symm ≪≫
      (Scheme.Modules.pullbackComp (point a).left q₀).app L₀ ≪≫
      (Scheme.Modules.pullbackCongr ((congrArg Over.Hom.left h).trans (advance_left a)).symm).app L₀ ≪≫
      ((Scheme.Modules.pullbackComp p b.left).app L₀).symm
  let pair {M N : U.left.Modules} {M₀ N₀ : U₀.left.Modules}
      (l : F.obj M ≅ P.obj M₀) (r : F.obj N ≅ P.obj N₀) :
      F.obj (M ⊗ N) ≅ P.obj (M₀ ⊗ N₀) :=
    Scheme.Modules.pullbackTensorObjIso inc M N ≪≫ tensorIso l r ≪≫
      (Scheme.Modules.pullbackTensorObjIso p M₀ N₀).symm
  refine ⟨↥R₀, inferInstance, inferInstance, σ, A₀, L₀, hL₀, p, hp, ?_, ?_⟩
  · exact ⟨pair
      (pair (compare ((x * y) * z) ((x₀ * y₀) * z₀)
        (pMul (x * y) z (x₀ * y₀) z₀ (pMul x y x₀ y₀ px py) pz)) (compare x x₀ px))
      (pair (compare y y₀ py) (compare z z₀ pz))⟩
  · exact ⟨pair
      (pair (compare (x * y) (x₀ * y₀) (pMul x y x₀ y₀ px py))
        (compare (x * z) (x₀ * z₀) (pMul x z x₀ z₀ px pz)))
      (pair (compare (y * z) (y₀ * z₀) (pMul y z y₀ z₀ py pz)) (compare 1 1 pOne))⟩

open AlgebraicCurves.Geometry.Sheaves.Proofs in
open Scheme_Modules_bijective_smul_unit_app_of_bijective_smul in
open AlgebraicGeometry.Scheme.Modules.FramePullback (eta eta_smul res_eta res resTop res_resTop smulHom
  smulHom_app_apply) in
set_option maxHeartbeats 400000 in
public theorem cubeLines_iso_of_locallyIsoOver_aux {S : Scheme.{u}} (A : RelativeAbelianScheme S)
    (M N : ((A.total ⨯ A.total) ⨯ A.total).left.Modules)
    (hM : M.IsInvertible) (hN : N.IsInvertible)
    (hrig : letI := A.group
      let T := Over.mk (𝟙 S)
      let e : T ⟶ (A.total ⨯ A.total) ⨯ A.total := prod.lift (prod.lift 1 1) 1
      Nonempty ((Scheme.Modules.pullback e.left).obj M ≅ (Scheme.Modules.pullback e.left).obj N))
    (hloc : Scheme.Modules.LocallyIsoOver ((A.total ⨯ A.total) ⨯ A.total).hom M N) :
    Nonempty (M ≅ N) := by
  classical
  letI := A.group
  let U := (A.total ⨯ A.total) ⨯ A.total
  let T := Over.mk (𝟙 S)
  let e : T ⟶ U := prod.lift (prod.lift 1 1) 1
  have he : e.left ≫ U.hom = 𝟙 S := Over.w e
  obtain ⟨N', _, ⟨ev⟩⟩ := hN.exists_tensor_inverse_monoidalV2
  let D := M ⊗ N'
  have tensorTrivial {Y : Scheme.{u}} (v : Y ⟶ U.left)
      (iso : (Scheme.Modules.pullback v).obj M ≅ (Scheme.Modules.pullback v).obj N) :
      (Scheme.Modules.pullback v).obj D ≅ 𝟙_ Y.Modules :=
    Scheme.Modules.pullbackTensorObjIso v M N' ≪≫
      tensorIso iso (Iso.refl ((Scheme.Modules.pullback v).obj N')) ≪≫
      (Scheme.Modules.pullbackTensorObjIso v N N').symm ≪≫
      (Scheme.Modules.pullback v).mapIso ev ≪≫ Scheme.Modules.pullbackUnitIso v
  obtain ⟨rig⟩ := hrig
  let Dₑ := (Scheme.Modules.pullback e.left).obj D
  let top : S.Opens := ⊤
  obtain ⟨σ, hσ⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit
    (M := Dₑ) top ((Scheme.Modules.pullback top.ι).mapIso (tensorTrivial e.left rig) ≪≫
      Scheme.Modules.pullbackUnitIso top.ι)
  let f := A.total.hom
  let P := A.total ⨯ A.total
  let p : P ⟶ A.total := prod.fst
  let r : U ⟶ P := prod.fst
  have hp : p.left ≫ f = P.hom := Over.w p
  have hr : r.left ≫ P.hom = U.hom := Over.w r
  have sqP : IsPullback p.left (prod.snd : P ⟶ A.total).left f f :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk p prod.snd) (prodIsProd A.total A.total)
  have sqU : IsPullback r.left (prod.snd : U ⟶ A.total).left P.hom f :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk r prod.snd) (prodIsProd P A.total)
  letI : IsProper f := A.proper
  letI : Smooth f := A.smooth
  letI : GeometricallyIntegral f := A.geometricallyIntegral
  letI : GeometricallyConnected f := GeometricallyIrreducible.geometricallyConnected f
  have projectionSections {Y Z : Scheme.{u}} {a : Z ⟶ A.total.left} {b : Z ⟶ Y}
      {g : Y ⟶ S} (sq : IsPullback a b f g) (V : Y.Opens) : Function.Bijective (b.app V) := by
    letI : IsProper b := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
    letI : Smooth b := MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance
    letI : GeometricallyReduced b :=
      MorphismProperty.of_isPullback (P := @GeometricallyReduced) sq inferInstance
    letI : GeometricallyConnected b :=
      MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq inferInstance
    exact bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected b V
  have baseSections (V : S.Opens) : Function.Bijective (U.hom.app V) := by
    rw [← hr, ← hp, Scheme.Hom.comp_app, Scheme.Hom.comp_app]
    exact (projectionSections sqU.flip _).comp ((projectionSections sqP.flip _).comp
      (bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected f V))
  have identitySections (V : S.Opens) : Function.Bijective (e.left.app (U.hom ⁻¹ᵁ V)) := by
    have h : Function.Bijective ((e.left ≫ U.hom).app V) := by
      rw [he]
      exact Function.bijective_id
    rw [Scheme.Hom.comp_app] at h
    exact (Function.Bijective.of_comp_iff _ (baseSections V)).mp h
  choose V hV iso using hloc
  let W (s : S) := U.hom ⁻¹ᵁ V s
  have hcover : ⨆ s, W s = ⊤ := U.hom.iSup_preimage_eq_top
    (top_unique (fun s _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hV s⟩))
  have normalized (s : S) : ∃ m : Γ(D, W s), Scheme.Modules.IsFrameOn m (W s) ∧
      eta e.left D (W s) m = resTop Dₑ (e.left ⁻¹ᵁ W s) σ := by
    obtain ⟨comparison⟩ := iso s
    obtain ⟨m, hm⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit (W s)
      (tensorTrivial (W s).ι comparison)
    have hpull : Scheme.Modules.IsFrameOn (eta e.left D (W s) m) (e.left ⁻¹ᵁ W s) := by
      simpa only [Scheme.Modules.pullbackLocalSection_def, eta] using hm.pullbackLocalSection e.left
    obtain ⟨a, ha, _⟩ := hpull.existsUnique le_rfl le_rfl (resTop Dₑ (e.left ⁻¹ᵁ W s) σ)
    have hid : res Dₑ (le_refl (e.left ⁻¹ᵁ W s)) (eta e.left D (W s) m) =
        eta e.left D (W s) m := Scheme.Modules.GlueT2.map_refl _
    have ha' : a • eta e.left D (W s) m = resTop Dₑ (e.left ⁻¹ᵁ W s) σ := by
      exact (congrArg (a • ·) hid).symm.trans ha
    have haUnit : IsUnit a := hpull.isUnit_of_isFrameOn_smul _ le_rfl le_rfl a
      (ha.symm ▸ (hσ.map (homOfLE le_top)).mono le_top)
    obtain ⟨b, hb⟩ := (identitySections (V s)).surjective a
    have hbUnit : IsUnit b := by
      rw [← hb] at haUnit
      let bIso := RingEquiv.ofBijective (e.left.app (W s)).hom (identitySections (V s))
      exact (MulEquiv.isUnit_map bIso (x := b)).mp haUnit
    refine ⟨b • m, Scheme.Modules.GlueT2.isFrameOn_unit_smul hm b hbUnit, ?_⟩
    rw [eta_smul, hb, ha']
  choose frame hframe hnormalized using normalized
  have compatible : TopCat.Presheaf.IsCompatible D.presheaf W frame := by
    intro s t
    let O := W s ⊓ W t
    have restrictNormalized (v : S) (h : O ≤ W v) :
        eta e.left D O (res D h (frame v)) = resTop Dₑ (e.left ⁻¹ᵁ O) σ := by
      rw [← res_eta, hnormalized, res_resTop]
    obtain ⟨b, hb, _⟩ := (hframe t).existsUnique (W := O) inf_le_right inf_le_right
      (res D inf_le_left (frame s))
    have h := congrArg (eta e.left D O) hb
    rw [eta_smul, restrictNormalized t inf_le_right, restrictNormalized s inf_le_left] at h
    have hbOne : (e.left.app O).hom b = 1 := by
      apply (hσ.bijective (W := e.left ⁻¹ᵁ O) le_top le_top).injective
      simpa only [one_smul] using h
    have hb' : b = 1 := (identitySections (V s ⊓ V t)).injective
      (hbOne.trans (map_one (e.left.app O).hom).symm)
    rw [hb', one_smul] at hb
    rw [show TopologicalSpace.Opens.infLELeft (W s) (W t) =
        homOfLE (show O ≤ W s from inf_le_left) from Subsingleton.elim _ _,
      show TopologicalSpace.Opens.infLERight (W s) (W t) =
        homOfLE (show O ≤ W t from inf_le_right) from Subsingleton.elim _ _]
    exact hb.symm
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨D.presheaf, D.isSheaf⟩ W ⊤
    (fun v => homOfLE (le_top : W v ≤ ⊤)) (le_of_eq hcover.symm) frame compatible
  let φ := smulHom D s
  have hφ : IsIso φ := by
    apply Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top φ W hcover
    intro v O h
    have hres : resTop D O s = res D h (frame v) := by
      rw [← (show resTop D (W v) s = frame v from hs v), res_resTop]
    apply (ConcreteCategory.isIso_iff_bijective _).2
    change Function.Bijective (fun b : Γ(U.left, O) => φ.app O b)
    simpa only [φ, smulHom_app_apply, hres] using (hframe v).bijective h h
  exact ⟨(ρ_ M).symm ≪≫ tensorIso (Iso.refl M) ev.symm ≪≫
    tensorIso (Iso.refl M) (β_ N N') ≪≫ (α_ M N' N).symm ≪≫
    tensorIso (asIso φ).symm (Iso.refl N) ≪≫ λ_ N⟩

#print axioms cubeLine_trivial_of_nilpotent_reduction_aux
#print axioms cubeLine_trivial_on_noetherian_reduction_aux
#print axioms exists_noetherian_cube_model_on_affine_aux
#print axioms cubeLines_iso_of_locallyIsoOver_aux

end HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization
