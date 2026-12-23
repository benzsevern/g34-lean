module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothDefs
import HodgeLean.Foundations.Library.BaseChange.ProjectivePresentationBaseChange
import HodgeLean.Foundations.Library.BundleResolution.ModuleGlobalSectionHelpers
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_stalkMap_surjective_and_ker_stalkMap_eq_map_ker_of_isPullback_of_surjective
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_of_iso
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_toProj_eq_of_forall_sections_eq
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_isFrameOn_app_of_disjoint_support_zeroSchemeIdeal
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_zeroSchemeIdeal_comp_eq_of_isIso
import HodgeLean.Foundations.Library.BaseChange.BoundedFlatCech
import HodgeLean.Foundations.Library.BaseChange.BoundedFlatCycles
import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
import HodgeLean.Foundations.Library.BaseChange.GeometricCechEquiv
import HodgeLean.Foundations.Library.BaseChange.LineAffineFlat
import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleTwistTools
import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafConstructions
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_OrderedAffineCover_nonempty_of_compactSpace
import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.AffineExactSequenceSections
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Flat.Stability

/-! # Proof bodies of the very-ample small-lift steps -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmoothVeryAmple

open ThetaModuliSmooth

section SectionsRestrictBody

open HodgeLean.Foundations.Library.BaseChange Scheme.Modules
open scoped TensorProduct

/-- Tensoring the reduced exact flat tail with the square-zero ideal preserves exactness. -/
private theorem squareZero_tensor_exact
    {R : Type} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥)
    (C : ℕ → ModuleCat.{0} R) (d : ∀ i, C i →ₗ[R] C (i + 1))
    (hflat : ∀ i, Module.Flat R (C i))
    (hbound : ∃ N : ℕ, ∀ i, N ≤ i → Subsingleton (C i))
    (hex : ∀ i, LinearMap.range ((d i).baseChange (R ⧸ I)) =
      LinearMap.ker ((d (i + 1)).baseChange (R ⧸ I))) :
    Function.Exact ((d 0).lTensor I) ((d 1).lTensor I) := by
  let A := R ⧸ I
  have hIann : Module.IsTorsionBySet R I I := by
    intro x y
    apply Subtype.ext
    have hxy := Ideal.mul_mem_mul y.property x.property
    rw [← pow_two, hI] at hxy
    exact Ideal.mem_bot.mp hxy
  letI := hIann.module
  letI := hIann.isScalarTower (S := R)
  let B (i : ℕ) : ModuleCat.{0} A := ModuleCat.of A (A ⊗[R] C i)
  let dA (i : ℕ) : B i →ₗ[A] B (i + 1) := (d i).baseChange A
  have hBflat (i : ℕ) : Module.Flat A (B i) := by
    letI := hflat i
    exact Module.Flat.baseChange R A (C i)
  have hBbound : ∃ N : ℕ, ∀ i, N ≤ i → Subsingleton (B i) := by
    obtain ⟨N, hN⟩ := hbound
    refine ⟨N, fun i hi => ?_⟩
    letI := hN i hi
    change Subsingleton (A ⊗[R] C i)
    infer_instance
  have hcycle := bounded_flat_exact_cycles_flat B dA hBflat hBbound hex
  let q (i : ℕ) := (dA i).codRestrict (LinearMap.ker (dA (i + 1))) (fun x =>
    hex i ▸ LinearMap.mem_range_self (dA i) x)
  have hq (i : ℕ) : Function.Surjective (q i) := by
    intro z
    have hz : z.val ∈ LinearMap.range (dA i) := by
      change z.val ∈ LinearMap.range ((d i).baseChange A)
      rw [hex i]
      exact z.property
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩
  have hker (i : ℕ) : Function.Exact (LinearMap.ker (dA i)).subtype (q i) := by
    apply LinearMap.exact_iff.mpr
    rw [Submodule.range_subtype, LinearMap.ker_codRestrict]
  let u (i : ℕ) := (LinearMap.ker (dA i)).subtype.lTensor I
  have hinj (i : ℕ) : Function.Injective (u i) := by
    letI := hcycle (i + 1)
    exact LinearMap.lTensor_injective_of_exact_of_flat (q i) (hq i)
      (LinearMap.ker (dA i)).subtype Subtype.val_injective (hker i) I
  have hfactor (i : ℕ) (z : I ⊗[A] B i) :
      (dA i).lTensor I z = u (i + 1) ((q i).lTensor I z) := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  have htex : Function.Exact ((dA 0).lTensor I) ((dA 1).lTensor I) := by
    intro z
    rw [hfactor, ← (u 2).map_zero, (hinj 2).eq_iff]
    constructor
    · intro hz
      obtain ⟨w, hw⟩ := (lTensor_exact I (hker 1) (hq 1) z).mp hz
      obtain ⟨v, hv⟩ := LinearMap.lTensor_surjective I (hq 0) w
      exact ⟨v, by rw [hfactor, hv]; exact hw⟩
    · rintro ⟨v, rfl⟩
      rw [hfactor]
      exact (lTensor_exact I (hker 1) (hq 1) _).mpr ⟨_, rfl⟩
  let E (i : ℕ) := TensorProduct.AlgebraTensorModule.cancelBaseChange R A A I (C i)
  have hE (i : ℕ) (z : I ⊗[A] B i) :
      (d i).lTensor I (E i z) = E (i + 1) ((dA i).lTensor I z) :=
    LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      R A A (M := I) (d i)) z
  intro z
  obtain ⟨w, rfl⟩ := (E 1).surjective z
  rw [hE, ← (E 2).map_zero, (E 2).injective.eq_iff]
  constructor
  · intro hw
    obtain ⟨v, hv⟩ := (htex w).mp hw
    exact ⟨E 0 v, by rw [hE, hv]⟩
  · rintro ⟨v, hv⟩
    obtain ⟨t, rfl⟩ := (E 0).surjective v
    rw [hE] at hv
    exact (htex w).mpr ⟨t, (E 1).injective hv⟩

/-- The adjunction unit gives an affine-exact restriction sequence. On each affine chart its
kernel is the image of multiplication by the base ideal on the original section module. -/
private theorem quotient_restriction_affSES
    {R : Type} [CommRing R] (I : Ideal R) {Y X : Scheme.{0}}
    (f : Y ⟶ Spec (.of R)) (g : X ⟶ Spec (.of (R ⧸ I))) (p : X ⟶ Y)
    (hp : IsPullback p g f (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
    (M : Y.Modules) [M.IsQuasicoherent] :
    let φ := toOModulePresheafHom (M := M) f ((pullbackPushforwardAdjunction p).unit.app M)
    ∃ S : OModulePresheaf.AffSES (OModulePresheaf.ker φ) (toOModulePresheaf f M)
        (toOModulePresheaf f ((pushforward p).obj ((pullback p).obj M))),
      S.inc = (OModulePresheaf.kerImSES φ).inc.toAffHom ∧ S.proj = φ.toAffHom ∧
      ∀ U : Y.affineOpens, LinearMap.ker (φ.app U.1) = LinearMap.range
        ((TensorProduct.lid R (sectionModuleOverBase f M U.1)).toLinearMap.comp
          (I.subtype.rTensor (sectionModuleOverBase f M U.1))) := by
  let φ := toOModulePresheafHom (M := M) f ((pullbackPushforwardAdjunction p).unit.app M)
  have compare (U : Y.affineOpens) := affine_geometricSectionComparison_bijective
    f g p hp M U.1 U.2
  have factor (U : Y.affineOpens) (z : R ⊗[R] sectionModuleOverBase f M U.1) :
      φ.app U.1 (TensorProduct.lid R (sectionModuleOverBase f M U.1) z) =
        geometricSectionComparison f g p hp.w M U.1
          (I.mkQ.rTensor (sectionModuleOverBase f M U.1) z) := by
    letI : Module R (sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ U.1)) :=
      Module.compHom _ (algebraMap R (R ⧸ I))
    let restrict := pullbackSectionLinear f g p hp.w M U.1
    change restrict (TensorProduct.lid R (sectionModuleOverBase f M U.1) z) = _
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r s =>
      rw [TensorProduct.lid_tmul, LinearMap.rTensor_tmul, geometricSectionComparison_tmul]
      exact restrict.map_smul r s
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨{ inc := (OModulePresheaf.kerImSES φ).inc.toAffHom
            proj := φ.toAffHom
            injective := fun _ => Subtype.val_injective
            surjective := ?_
            exact := fun U => Submodule.range_subtype (LinearMap.ker (φ.app U.1)) },
    rfl, rfl, ?_⟩
  · intro U y
    obtain ⟨v, hv⟩ := (compare U).surjective y
    obtain ⟨z, hz⟩ := LinearMap.rTensor_surjective _ (Submodule.mkQ_surjective I) v
    refine ⟨TensorProduct.lid R (sectionModuleOverBase f M U.1) z, ?_⟩
    change φ.app U.1 (TensorProduct.lid R (sectionModuleOverBase f M U.1) z) = y
    rw [factor, hz]
    exact hv
  · intro U
    ext y
    let B := sectionModuleOverBase f M U.1
    let l : B →ₗ[R] (toOModulePresheaf f ((pushforward p).obj ((pullback p).obj M))).obj U.1 :=
      φ.app U.1
    obtain ⟨z, rfl⟩ := (TensorProduct.lid R B).surjective (show B from y)
    change TensorProduct.lid R B z ∈ LinearMap.ker l ↔ _
    rw [LinearMap.mem_ker]
    change φ.app U.1 (TensorProduct.lid R B z) = 0 ↔ _
    rw [factor]
    have hzero : geometricSectionComparison f g p hp.w M U.1 (I.mkQ.rTensor B z) = 0 ↔
        z ∈ LinearMap.ker (I.mkQ.rTensor B) := by
      rw [LinearMap.mem_ker]
      exact map_eq_zero_iff _ (compare U).injective
    refine hzero.trans ?_
    rw [rTensor_mkQ B I]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, congrArg (TensorProduct.lid R B) hv⟩,
      fun ⟨v, hv⟩ => ⟨v, (TensorProduct.lid R B).injective hv⟩⟩

theorem sections_restrict_surjective_of_HSucc_subsingleton_aux
    {g d n : ℕ} {T' : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) (X : PolarisedAbelianScheme g d n (T' ⧸ I)) (Z : SmallLift I X.f)
    (hZ : IsProper Z.fY) (polY : Z.Y.Modules) (hpolY : Scheme.Modules.IsInvertible polY)
    (e : (Scheme.Modules.pullback Z.gY).obj polY ≅ X.pol)
    (hH : ∀ (𝒰 : X.A.OrderedAffineCover) (i : ℕ),
      Subsingleton ((OModulePresheaf.ofModules X.f X.pol).HSucc 𝒰 i)) :
    Function.Surjective fun s : Γ(polY, ⊤) ↦
      e.hom.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction Z.gY).unit.app polY).app ⊤ s) := by
  classical
  letI : IsProper Z.fY := hZ
  letI : IsProper X.f := X.bundle.proper
  letI : Smooth Z.fY := Z.smooth
  letI : polY.IsQuasicoherent := RelativeAmpleCocycle.isQuasicoherent_of_isInvertible hpolY
  have hp : IsPullback Z.gY X.f Z.fY (Scheme.TwoAffineOpenCover.specMap T' (T' ⧸ I)) :=
    Z.isPullback
  letI : IsAffineHom Z.gY := MorphismProperty.of_isPullback hp.flip inferInstance
  letI : CompactSpace Z.Y := QuasiCompact.compactSpace_of_compactSpace Z.fY
  obtain ⟨K⟩ := Scheme.OrderedAffineCover.nonempty_of_compactSpace Z.Y
  let M := (pullback Z.gY).obj polY
  let N := (pushforward Z.gY).obj M
  let F := toOModulePresheaf Z.fY polY
  let φ := toOModulePresheafHom (M := polY) Z.fY ((pullbackPushforwardAdjunction Z.gY).unit.app polY)
  let D := OModulePresheaf.ker φ
  obtain ⟨S, hinc, hproj, hlocal⟩ := quotient_restriction_affSES I Z.fY X.f Z.gY hp polY
  let C (i : ℕ) := ModuleCat.of T' (F.cochain K i)
  let L : HodgeLean.Foundations.Curves.Picard.LineBundles.Line Z.Y :=
    ⟨polY, fun x => by
      obtain ⟨U, hx, ⟨a⟩⟩ := hpolY.exists_trivialization x
      exact ⟨U, hx, ⟨(restrictFunctorIsoPullback U.ι).app polY ≪≫ a⟩⟩⟩
  have hflat (i : ℕ) : Module.Flat T' (C i) :=
    orderedCech_flat Z.fY polY (fun U hU => L.flat_affine_sections_over_base Z.fY U hU) K i
  have hbound : ∃ n, ∀ i, n ≤ i → Subsingleton (C i) :=
    ⟨Fintype.card K.ι, fun i hi => F.cochain_subsingleton_of_card_le K i hi⟩
  have hred (i : ℕ) : LinearMap.range ((F.d K i).baseChange (T' ⧸ I)) =
      LinearMap.ker ((F.d K (i + 1)).baseChange (T' ⧸ I)) := by
    let E := geometricCechHSuccEquiv Z.fY X.f Z.gY hp polY K i
    have hN : Subsingleton ((toOModulePresheaf X.f X.pol).HSucc (K.affinePullback Z.gY) i) :=
      hH (K.affinePullback Z.gY) i
    letI := CechSchemeIsoTransport.hSucc_subsingleton_of_iso X.f e
      (K.affinePullback Z.gY) i hN
    have hsub := E.injective.subsingleton
    apply le_antisymm ?_ (Submodule.comap_subtype_eq_top.mp
      (Submodule.Quotient.subsingleton_iff.mp hsub))
    rw [LinearMap.range_le_ker_iff, ← LinearMap.baseChange_comp, F.d_comp_d]
    exact LinearMap.baseChange_zero
  have htex := squareZero_tensor_exact I hI C (F.d K) hflat hbound hred
  let μ (i : ℕ) : I ⊗[T'] C i →ₗ[T'] C i :=
    (TensorProduct.lid T' (C i)).toLinearMap.comp (I.subtype.rTensor (C i))
  have hμinj (i : ℕ) : Function.Injective (μ i) := by
    letI := hflat i
    exact (TensorProduct.lid T' (C i)).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)
  have hμd (i : ℕ) (z : I ⊗[T'] C i) :
      F.d K i (μ i z) = μ (i + 1) ((F.d K i).lTensor I z) := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul a x => exact (F.d K i).map_smul a.val x
    | add x y hx hy => simp only [map_add, hx, hy]
  let j (i : ℕ) := S.inc.cochainMap K i
  have hj (i : ℕ) : Function.Injective (j i) := by
    intro x y h
    funext s
    exact S.injective (K.affineInter Z.fY s) (congrFun h s)
  have hjd (i : ℕ) (z : D.cochain K i) : F.d K i (j i z) = j (i + 1) (D.d K i z) :=
    (LinearMap.congr_fun (S.inc.cochainMap_comp_d K i) z).symm
  have hrange (i : ℕ) : LinearMap.range (μ i) = LinearMap.range (j i) := by
    let E := TensorProduct.piRight T' T' I (fun s : K.Idx i => F.obj (K.inter s))
    let m (s : K.Idx i) := (TensorProduct.lid T' (F.obj (K.inter s))).toLinearMap.comp
      (I.subtype.rTensor (F.obj (K.inter s)))
    have hμ (z : I ⊗[T'] C i) (s : K.Idx i) : μ i z s = m s (E z s) := by
      induction z using TensorProduct.induction_on with
      | zero =>
        rw [map_zero (μ i), map_zero E]
        exact (map_zero (m s)).symm
      | tmul a x => rfl
      | add x y hx hy =>
        rw [map_add (μ i), map_add E]
        change μ i x s + μ i y s = m s (E x s + E y s)
        rw [map_add, hx, hy]
    have hker (s : K.Idx i) : LinearMap.ker (φ.app (K.inter s)) = LinearMap.range (m s) :=
      hlocal (K.affineInter Z.fY s)
    have hjapp (z : D.cochain K i) (s : K.Idx i) : j i z s = (z s).val := by
      dsimp only [j]
      rw [hinc]
      rfl
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine ⟨fun s => ⟨μ i z s, ?_⟩, funext fun s => hjapp _ s⟩
      rw [hker, hμ]
      exact LinearMap.mem_range_self _ _
    · rintro _ ⟨z, rfl⟩
      have hmem (s : K.Idx i) : (z s).val ∈ LinearMap.range (m s) :=
        hker s ▸ (z s).property
      choose w hw using hmem
      refine ⟨E.symm w, funext fun s => ?_⟩
      rw [hμ, E.apply_symm_apply, hw, hjapp]
  letI : Subsingleton (D.HSucc K 0) := by
    apply Submodule.Quotient.subsingleton_iff.mpr
    apply Submodule.comap_subtype_eq_top.mpr
    intro z hz
    have hmem : j 1 z ∈ LinearMap.range (μ 1) := (hrange 1).symm ▸ LinearMap.mem_range_self _ z
    obtain ⟨w, hw⟩ := hmem
    have hw0 : (F.d K 1).lTensor I w = 0 := by
      apply hμinj 2
      rw [← hμd, hw, hjd, LinearMap.mem_ker.mp hz, map_zero, map_zero]
    obtain ⟨v, hv⟩ := (htex w).mp hw0
    have hv' : μ 0 v ∈ LinearMap.range (j 0) := (hrange 0) ▸ LinearMap.mem_range_self _ v
    obtain ⟨t, ht⟩ := hv'
    exact ⟨t, hj 1 (by rw [← hjd, ht, hμd, hv, hw])⟩
  intro x
  let y : Γ(M, ⊤) := e.inv.app ⊤ x
  let y' : sectionModuleOverBase Z.fY N ⊤ := y
  obtain ⟨c, hc⟩ := S.H0Map_proj_surjective_of_subsingleton_H1 K
    (toOrderedH0 Z.fY N K y')
  obtain ⟨s, hs⟩ := (toOrderedH0_bijective Z.fY polY K).surjective c
  have hs' : φ.app ⊤ s = y' := by
    apply (toOrderedH0_bijective Z.fY N K).injective
    rw [← hc, ← hs]
    apply Subtype.ext
    funext t
    change (toOModulePresheaf Z.fY N).res le_top (φ.app ⊤ s) =
      S.proj.app (K.affineInter Z.fY t) (F.res le_top s)
    rw [hproj]
    exact (φ.naturality_apply le_top s).symm
  refine ⟨s, ?_⟩
  change e.hom.app ⊤ (φ.app ⊤ s) = x
  rw [hs']
  exact congrArg (fun k : X.pol ⟶ X.pol => k.app ⊤ x) e.inv_hom_id

end SectionsRestrictBody

attribute [local instance] MvPolynomial.gradedAlgebra

open MonoidalCategory in
private theorem exists_projPresentation_of_lifted_sections
    {R S : Type} [CommRing R] [CommRing S] {Y Y₀ : Scheme.{0}}
    {f : Y ⟶ Spec (.of R)} {f₀ : Y₀ ⟶ Spec (.of S)}
    (p : Y₀ ⟶ Y) (hp : Function.Surjective p)
    {M : Y.Modules} (hM : M.IsInvertible) {M₀ : Y₀.Modules} (hM₀ : M₀.IsInvertible)
    (e : (Scheme.Modules.pullback p).obj M ≅ M₀) {N : ℕ}
    (P₀ : M₀.ProjPresentation f₀ N) (σ : Fin (N + 1) → Γ(M, ⊤))
    (hσ : ∀ i, e.hom.app ⊤ (Scheme.Modules.pullbackLocalSection p (σ i)) = P₀.σ i) :
    ∃ P : M.ProjPresentation f N, P.σ = σ := by
  classical
  let s (i : Fin (N + 1)) : 𝟙_ Y.Modules ⟶ M :=
    (HodgeLean.Foundations.BundleResolution.i1_module_unitHomEquivTop M).symm (σ i)
  have hs (i : Fin (N + 1)) : (s i).app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) = σ i :=
    Equiv.apply_symm_apply (HodgeLean.Foundations.BundleResolution.i1_module_unitHomEquivTop M) _
  let t (i : Fin (N + 1)) : 𝟙_ Y₀.Modules ⟶ M₀ :=
    Scheme.Modules.pullbackSection p (s i) ≫ e.hom
  have ht (i : Fin (N + 1)) : (t i).app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) = P₀.σ i := by
    let V := p ⁻¹ᵁ (⊤ : Y.Opens)
    let u := Scheme.Modules.pullbackUnitIso p
    have hu : u.hom.app V
        (Scheme.Modules.pullbackLocalSection p (Scheme.Modules.toUnitSection ⊤ 1)) =
        Scheme.Modules.toUnitSection V 1 := by
      simpa only [map_one] using
        Scheme.Modules.pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection p ⊤ 1
    have hu' : u.inv.app V (Scheme.Modules.toUnitSection V 1) =
        Scheme.Modules.pullbackLocalSection p (Scheme.Modules.toUnitSection ⊤ 1) := by
      have hi := congrArg (fun k : (Scheme.Modules.pullback p).obj (𝟙_ Y.Modules) ⟶
        (Scheme.Modules.pullback p).obj (𝟙_ Y.Modules) => k.app V) u.hom_inv_id
      change u.hom.app V ≫ u.inv.app V = 𝟙 _ at hi
      exact (congrArg (u.inv.app V) hu).symm.trans
        (CategoryTheory.congr_fun hi (Scheme.Modules.pullbackLocalSection p
          (Scheme.Modules.toUnitSection ⊤ 1)))
    change e.hom.app V (((Scheme.Modules.pullback p).map (s i)).app V
      (u.inv.app V (Scheme.Modules.toUnitSection V 1))) = _
    rw [hu', ← Scheme.Modules.pullbackLocalSection_app, hs]
    exact hσ i
  let U (i : Fin (N + 1)) : Y.Opens := (Scheme.Modules.zeroSchemeIdeal (s i)).support.compl
  have hU : iSup U = ⊤ := by
    apply top_le_iff.mp
    intro y _
    obtain ⟨y₀, rfl⟩ := hp y
    have hy : P₀.toProj y₀ ∈ (⨆ i : Fin (N + 1), Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S) (MvPolynomial.X i)) := by
      rw [Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X S N)]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
    change p y₀ ∉ (Scheme.Modules.zeroSchemeIdeal (s i)).support
    change y₀ ∉ (((Scheme.Modules.zeroSchemeIdeal (s i)).support).preimage p.continuous)
    rw [← Scheme.IdealSheafData.support_comap, hM.comap_zeroSchemeIdeal,
      ← Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso _ e.hom]
    let V := P₀.toProj ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S) (MvPolynomial.X i)
    let Ω : Γ(M₀, V) := M₀.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (P₀.σ i)
    have hΩ : Scheme.Modules.IsFrameOn Ω V :=
      (show Scheme.Modules.IsFrameOn (P₀.σ i) V from fun W _ hW => P₀.frame i W hW).map _
    have hrestrict : (𝟙_ Y₀.Modules).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (Scheme.Modules.toUnitSection ⊤ 1) = Scheme.Modules.toUnitSection V 1 := by
      apply Scheme.Modules.ofUnitSection_injective
      rw [Scheme.Modules.ofUnitSection_map, Scheme.Modules.ofUnitSection_toUnitSection,
        Scheme.Modules.ofUnitSection_toUnitSection, map_one]
    have hvalue : (t i).app V (Scheme.Modules.toUnitSection V 1) = (1 : Γ(Y₀, V)) • Ω := by
      have hn := (t i).mapPresheaf.naturality (homOfLE (le_top : V ≤ ⊤)).op
      have h := CategoryTheory.congr_fun hn (Scheme.Modules.toUnitSection ⊤ 1)
      change (t i).app V ((𝟙_ Y₀.Modules).presheaf.map
        (homOfLE (le_top : V ≤ ⊤)).op (Scheme.Modules.toUnitSection ⊤ 1)) =
        M₀.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
          ((t i).app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)) at h
      rw [hrestrict, ht] at h
      exact h.trans (one_smul _ Ω).symm
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWV⟩ :=
      Y₀.isBasis_affineOpens.exists_subset_of_mem_open (show y₀ ∈ V from hi) V.isOpen
    have hideal := hM₀.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul Ω hΩ (t i) 1 hvalue
      ⟨W, hW⟩ hWV
    rw [map_one] at hideal
    intro hy₀
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨W, hW⟩) hyW, hideal,
      Scheme.mem_zeroLocus_iff] at hy₀
    exact hy₀ 1 (Ideal.subset_span rfl) (by rw [Scheme.basicOpen_one]; exact hyW)
  obtain ⟨P, hP, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top f M N σ U hU
    (fun i V hV => by
      have hframe := hM.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal (s i) (U i)
        (Set.disjoint_left.mpr fun _ hx hx' => hx hx')
      rw [hs] at hframe
      exact hframe.bijective le_top hV)
  exact ⟨P, hP⟩

private theorem isClosedImmersion_toProj_of_squareZero_pullback
    {R : Type} [CommRing R] (I : Ideal R) (hI : I ^ 2 = ⊥) {Y Y₀ : Scheme.{0}}
    {f : Y ⟶ Spec (.of R)} {f₀ : Y₀ ⟶ Spec (.of (R ⧸ I))} {p : Y₀ ⟶ Y}
    {M : Y.Modules} {M₀ : Y₀.Modules} {N : ℕ}
    (P : M.ProjPresentation f N) (P₀ : M₀.ProjPresentation f₀ N)
    (h : IsPullback p P₀.toProj P.toProj (ProjSpace.map R (R ⧸ I) N))
    (h₀ : IsClosedImmersion P₀.toProj) : IsClosedImmersion P.toProj := by
  let q := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hnil : IsNilpotent (RingHom.ker q) :=
    ⟨2, by rw [show RingHom.ker q = I from Ideal.mk_ker, hI]; rfl⟩
  let j := ProjSpace.map R (R ⧸ I) N
  have hj : IsPullback j (ProjSpace.π (R ⧸ I) N) (ProjSpace.π R N)
      (Spec.map (CommRingCat.ofHom q)) := ProjSpace.isPullback_map R (R ⧸ I) N
  have hp : IsPullback p f₀ f (Spec.map (CommRingCat.ofHom q)) := by
    simpa only [P.toProj_π, P₀.toProj_π] using h.paste_vert hj
  obtain ⟨_, hpSurj, hpHomeo⟩ :=
    isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker q hq hnil f f₀ p hp
  obtain ⟨hjClosed, _, hjHomeo⟩ :=
    isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker q hq hnil _ _ j hj
  letI := h₀
  letI := hjClosed
  refine { stalkMap_surjective := ?_, isClosedEmbedding := ?_ }
  · intro y
    obtain ⟨x, rfl⟩ := hpSurj.1 y
    obtain ⟨_, hk⟩ :=
      stalkMap_surjective_and_ker_stalkMap_eq_map_ker_of_isPullback_of_surjective q hq f p f₀ hp x
    have hred : Function.Surjective (P.toProj.stalkMap (p x) ≫ p.stalkMap x) := by
      haveI : IsClosedImmersion (p ≫ P.toProj) := by
        rw [h.w]
        infer_instance
      exact (congrArg (fun k : _ ⟶ _ => Function.Surjective k)
        (Scheme.Hom.stalkMap_comp p P.toProj x)).mp ((p ≫ P.toProj).stalkMap_surjective x)
    let a := P.toProj.stalkMap (p x)
    let A := Y.presheaf.stalk (p x)
    let B := (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)).presheaf.stalk
      (P.toProj (p x))
    let r : R →+* B :=
      (((Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)).presheaf.germ ⊤
        (P.toProj (p x)) trivial).hom.comp
        ((ProjSpace.π R N).appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom))
    have hr : a.hom.comp r = (Y.presheaf.germ ⊤ (p x) trivial).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom) := by
      ext v
      let b := (Scheme.ΓSpecIso (.of R)).inv v
      have hab : (ProjSpace.π R N).appTop ≫ P.toProj.appTop = f.appTop :=
        (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop P.toProj_π)
      exact (CategoryTheory.congr_fun (P.toProj.germ_stalkMap ⊤ (p x) trivial)
        ((ProjSpace.π R N).appTop b)).trans
        (congrArg (Y.presheaf.germ ⊤ (p x) trivial) (CategoryTheory.congr_fun hab b))
    letI : Algebra R B := r.toAlgebra
    letI : Algebra R A := (a.hom.comp r).toAlgebra
    let l : B →ₗ[R] A :=
      { toFun := a.hom
        map_add' := map_add a.hom
        map_smul' := fun v b => by
          simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
          rfl }
    have hspan : (⊤ : Submodule R A) ≤ LinearMap.range l ⊔ I • ⊤ := by
      intro b _
      obtain ⟨c, hc⟩ := hred ((p.stalkMap x) b)
      have hmem : b - l c ∈ RingHom.ker (p.stalkMap x).hom := by
        rw [RingHom.mem_ker, map_sub]
        exact sub_eq_zero.mpr hc.symm
      rw [hk, ← hr, show RingHom.ker q = I from Ideal.mk_ker] at hmem
      have hmem' : b - l c ∈ I • (⊤ : Submodule R A) := by
        rw [Ideal.smul_top_eq_map]
        exact hmem
      simpa only [add_comm (l c) (b - l c), sub_add_cancel] using
        Submodule.add_mem_sup (LinearMap.mem_range_self l c) hmem'
    have hmul : I • (⊤ : Submodule R A) ≤ LinearMap.range l := by
      calc
        I • (⊤ : Submodule R A) ≤ I • (LinearMap.range l ⊔ I • ⊤) :=
          Submodule.smul_mono le_rfl hspan
        _ = I • LinearMap.range l := by
          rw [Submodule.smul_sup, ← Submodule.mul_smul, ← pow_two, hI, Submodule.bot_smul,
            sup_bot_eq]
        _ ≤ LinearMap.range l := Submodule.smul_le_right
    exact LinearMap.range_eq_top.mp (top_le_iff.mp (hspan.trans (sup_le le_rfl hmul)))
  · have hc : (fun x : Y₀ => P.toProj (p x)) = fun x => j (P₀.toProj x) :=
      funext fun x => congrArg (fun k : Y₀ ⟶ _ => k x) h.w
    have he : Topology.IsClosedEmbedding (fun x : Y₀ => P.toProj (p x)) := by
      rw [hc]
      exact hjHomeo.homeomorph.isClosedEmbedding.comp P₀.toProj.isClosedEmbedding
    have he' := he.comp hpHomeo.homeomorph.symm.isClosedEmbedding
    change Topology.IsClosedEmbedding (fun y : Y => P.toProj (p (hpHomeo.homeomorph.symm y))) at he'
    have hcancel (y : Y) : p (hpHomeo.homeomorph.symm y) = y :=
      hpHomeo.homeomorph.apply_symm_apply y
    simpa only [hcancel] using he'

theorem closedImmersionBySections_of_lifted_sections_aux
    {g d n : ℕ} {T' : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) (X : PolarisedAbelianScheme g d n (T' ⧸ I)) (Z : SmallLift I X.f)
    (hZ : IsProper Z.fY) (polY : Z.Y.Modules) (hpolY : Scheme.Modules.IsInvertible polY)
    (e : (Scheme.Modules.pullback Z.gY).obj polY ≅ X.pol)
    {N : ℕ} (𝔓 : X.pol.ProjPresentation X.f N) (h𝔓 : IsClosedImmersion 𝔓.toProj)
    (σ : Fin (N + 1) → Γ(polY, ⊤))
    (hσ : ∀ i, e.hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction Z.gY).unit.app polY).app ⊤ (σ i)) = 𝔓.σ i) :
    ∃ 𝔓' : polY.ProjPresentation Z.fY N, (∀ i, 𝔓'.σ i = σ i) ∧ IsClosedImmersion 𝔓'.toProj := by
  have hnil : IsNilpotent (RingHom.ker (Ideal.Quotient.mk I)) :=
    ⟨2, by rw [Ideal.mk_ker, hI]; rfl⟩
  obtain ⟨_, hg, _⟩ := isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hnil Z.fY X.f Z.gY Z.isPullback
  obtain ⟨𝔓', h𝔓'⟩ := exists_projPresentation_of_lifted_sections
    (R := T') (S := T' ⧸ I) (f := Z.fY) (f₀ := X.f) Z.gY hg.1
    hpolY X.pol_isInvertible e 𝔓 σ hσ
  obtain ⟨P₀, hP₀, _, hpb⟩ := 𝔓'.exists_baseChange_of_isPullback
    (R := T') (A := T' ⧸ I) Z.isPullback
  obtain ⟨Q₀, hQ₀, hQ₀σ⟩ := P₀.exists_of_iso e
  have hQ : Q₀.toProj = 𝔓.toProj := by
    apply Q₀.toProj_eq_of_forall_sections_eq 𝔓
    intro i
    rw [hQ₀σ, hP₀, h𝔓']
    exact hσ i
  have hc : P₀.toProj = 𝔓.toProj := hQ₀.symm.trans hQ
  rw [hc] at hpb
  exact ⟨𝔓', congrFun h𝔓', isClosedImmersion_toProj_of_squareZero_pullback I hI 𝔓' 𝔓 hpb h𝔓⟩

#print axioms sections_restrict_surjective_of_HSucc_subsingleton_aux
#print axioms closedImmersionBySections_of_lifted_sections_aux

end HodgeLean.Foundations.Library.Families.ThetaModuliSmoothVeryAmple
