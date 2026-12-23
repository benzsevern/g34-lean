module

public import HodgeLean.Foundations.Library.Hilbert.HilbertProjectiveChartsDefs
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeProofs
import HodgeLean.Foundations.Library.BaseChange.ExactTailKernelBaseChange
import HodgeLean.Foundations.Library.Hilbert.HilbertChartEmbedding
import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistStepsHalves
import HodgeLean.Ported.FLT.Theorems.Thm_Module_Projective_exists_ideal_fg_forall_tmul_eq_zero_iff_map_eq_bot

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistStepsProofs

open HodgeLean.Foundations.Library.Hilbert
open AlgebraicGeometry.Scheme.Modules MonoidalCategory Opposite
open HodgeLean.Foundations.Library.BaseChange
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (J testAt)

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem globalTensor_eq_zero_of_restrictions {R B : Type} [CommRing R] [CommRing B]
    [Algebra R B] {W : Scheme.{0}} (f : W ⟶ Spec (.of R)) [IsSeparated f] (M : W.Modules)
    (K : W.OrderedAffineCover)
    (hflat : ∀ V : W.Opens, IsAffineOpen V → Module.Flat R (sectionModuleOverBase f M V))
    (hvan : ∀ q, Subsingleton ((toOModulePresheaf f M).HSucc K q))
    (x : sectionModuleOverBase f M ⊤)
    (hzero : ∀ i, (1 : B) ⊗ₜ[R] sectionRestrictionOverBase f M
      (le_top : K.U i ≤ ⊤) x = 0) :
    (1 : B) ⊗ₜ[R] x = 0 := by
  let F := toOModulePresheaf f M
  have hex : ∀ q, LinearMap.range (F.d K q) = LinearMap.ker (F.d K (q + 1)) := by
    intro q
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (F.d_comp_d K q) y)
    · intro y hy
      have htop := Submodule.Quotient.subsingleton_iff.mp (hvan q)
      have hmem : (⟨y, hy⟩ : LinearMap.ker (F.d K (q + 1))) ∈
          (LinearMap.range (F.d K q)).comap (LinearMap.ker (F.d K (q + 1))).subtype := by
        rw [htop]
        trivial
      exact hmem
  have hinj := (exact_tail_kernel_baseChange_bijective (A := B)
    (fun q => ModuleCat.of R (F.cochain K q)) (F.d K) (orderedCech_flat f M hflat K)
    ⟨Fintype.card K.ι, fun q hq => F.cochain_subsingleton_of_card_le K q hq⟩ hex 0).1
  let e := globalSectionsEquivOrderedH0 f M K
  suffices ht : (1 : B) ⊗ₜ[R] e x = 0 by
    have he := congrArg (TensorProduct.congr (LinearEquiv.refl R B) e.symm) ht
    simpa only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply,
      map_zero] using he
  apply hinj
  apply Subtype.ext
  rw [TwoChartCech.kerBaseChangeHom_apply_coe, LinearMap.baseChange_tmul, map_zero]
  let coords := TensorProduct.congr (LinearEquiv.refl R B) (F.cochainZeroEquiv K)
  apply coords.injective
  change coords ((1 : B) ⊗ₜ[R] (F.d K 0).ker.subtype (e x)) = coords 0
  unfold coords
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, map_zero]
  apply AffineSectionBaseChangeProofs.eq_of_lTensor_proj_eq
  intro i
  rw [LinearMap.lTensor_tmul, LinearMap.proj_apply, map_zero]
  have hres := F.res_res (le_of_eq (K.vertex_inter i).symm)
    (le_top : K.inter (K.vertex i) ≤ ⊤) (show F.obj ⊤ from x)
  exact (congrArg (fun z : F.obj (K.U i) => (1 : B) ⊗ₜ[R] z) hres).trans (hzero i)

private theorem gradedTwistSectionMap_restrict {R : Type} [CommRing R] {n : ℕ} {W : Scheme.{0}}
    (ι : W ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R)) [IsClosedImmersion ι]
    (d : ℕ) (i : Fin (n + 1)) (s : homogeneousSubmodule (Fin (n + 1)) R d) :
    sectionRestrictionOverBase (ι ≫ ProjSpace.π R n)
      (QuotientTwistComparison.restrictedTwist ι d)
      (le_top : ι ⁻¹ᵁ ProjSpace.standardOpen R n i ≤ ⊤) (gradedTwistSectionMap ι d s) =
    (QuotientTwistComparison.coordinateFrame_isFrameOn ι d i).sectionEquivOverBase
      (ι ≫ ProjSpace.π R n) le_top le_rfl (testAt ι d i s) := by
  let P := Proj (homogeneousSubmodule (Fin (n + 1)) R)
  let F := toOModulePresheaf (ι ≫ ProjSpace.π R n) (QuotientTwistComparison.restrictedTwist ι d)
  let D := ι ⁻¹ᵁ ProjSpace.standardOpen R n i
  let x : F.obj (ι ⁻¹ᵁ (⊤ : P.Opens)) := ((pullbackPushforwardAdjunction ι).unit.app
    ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤ (ProjSpace.polynomialTwistingSection R n d s)
  have hres := F.res_res (le_top : D ≤ ⊤)
    (Scheme.Hom.preimage_top ι).ge x
  have hframe := GradedTwistSectionsProofs.restrict_unit_polynomialTwistingSection ι d i s
  exact hres.trans hframe

set_option maxHeartbeats 400000 in
private theorem gradedTwist_chartTensor_test {R : Type} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {W : Scheme.{0}}
    (ι : W ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) R)) [IsClosedImmersion ι]
    (hflat : ∀ d (V : W.Opens), IsAffineOpen V →
      Module.Flat R (sectionModuleOverBase (ι ≫ ProjSpace.π R n)
        (QuotientTwistComparison.restrictedTwist ι d) V)) :
    ∃ b : ℕ, ∀ d ≥ b, ∀ (B : Type) [CommRing B] [Algebra R B]
      (s : homogeneousSubmodule (Fin (n + 1)) R d),
      (∀ i : Fin (n + 1), (1 : B) ⊗ₜ[R]
        (show (OModulePresheaf.unit (ι ≫ ProjSpace.π R n)).obj
          (ι ⁻¹ᵁ ProjSpace.standardOpen R n i) from testAt ι d i s) = 0) →
      (1 : B) ⊗ₜ[R] (Submodule.Quotient.mk s :
        homogeneousSubmodule (Fin (n + 1)) R d ⧸
          (J ι).comap (homogeneousSubmodule (Fin (n + 1)) R d).subtype) = 0 := by
  let f := ι ≫ ProjSpace.π R n
  let K := ProjSpace.stdCoverPullback ι
  have _ := isQuasicoherent_unit_module W
  have _ := isFiniteType_unit_module W
  obtain ⟨d₁, hsections⟩ := gradedTwistQuotient_equiv_eventually R ι
  obtain ⟨d₂, hvan⟩ := finite_twist_HSucc_subsingleton ι (𝟙_ W.Modules)
  refine ⟨max d₁ d₂, fun d hd B _ _ s hs => ?_⟩
  let M := QuotientTwistComparison.restrictedTwist ι d
  obtain ⟨e, he⟩ := hsections d (le_of_max_le_left hd)
  apply (TensorProduct.congr (LinearEquiv.refl R B) e).injective
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, he, map_zero]
  refine globalTensor_eq_zero_of_restrictions f M K (hflat d)
    (fun q => CechSchemeIsoTransport.hSucc_subsingleton_of_iso f (λ_ M).symm K q
      (hvan d (le_of_max_le_right hd) q)) _ ?_
  intro i
  let E := (QuotientTwistComparison.coordinateFrame_isFrameOn ι d i.down).sectionEquivOverBase
    f le_top le_rfl
  change (1 : B) ⊗ₜ[R] sectionRestrictionOverBase f M
    (le_top : ι ⁻¹ᵁ ProjSpace.standardOpen R n i.down ≤ ⊤) (gradedTwistSectionMap ι d s) = 0
  rw [gradedTwistSectionMap_restrict]
  have hzero := congrArg (TensorProduct.congr (LinearEquiv.refl R B) E) (hs i.down)
  exact hzero.trans (map_zero _)

private theorem one_tmul_eq_zero_of_appLE {H X T : Scheme.{0}} (q : X ⟶ H) (t : T ⟶ H)
    (U : H.affineOpens) (V : T.affineOpens) (W : X.affineOpens)
    (hV : V.1 ≤ t ⁻¹ᵁ U.1) (hW : W.1 ≤ q ⁻¹ᵁ U.1) (x : Γ(X, W))
    (hx : ((pullback.fst q t).app W.1).hom x = 0) :
    letI := (t.appLE U.1 V.1 hV).hom.toAlgebra
    letI := (q.appLE U.1 W.1 hW).hom.toAlgebra
    (1 : Γ(T, V)) ⊗ₜ[Γ(H, U)] x = 0 := by
  let a := pullback.fst q t
  let b := pullback.snd q t
  let D := a ⁻¹ᵁ W.1 ⊓ b ⁻¹ᵁ V.1
  let r := q.appLE U.1 W.1 hW
  let s := t.appLE U.1 V.1 hV
  let aW := a.appLE W.1 D inf_le_left
  let bV := b.appLE V.1 D inf_le_right
  let _ : Algebra Γ(H, U) Γ(T, V) := s.hom.toAlgebra
  let _ : Algebra Γ(H, U) Γ(X, W) := r.hom.toAlgebra
  let _ : Algebra Γ(T, V) Γ(pullback q t, D) := bV.hom.toAlgebra
  let _ : Algebra Γ(X, W) Γ(pullback q t, D) := aW.hom.toAlgebra
  let _ : Algebra Γ(H, U) Γ(pullback q t, D) := (s ≫ bV).hom.toAlgebra
  have hpo : IsPushout r s aW bV :=
    (isIso_pushoutSection_iff (IsPullback.of_hasPullback q t) hV hW rfl).mp
      (isIso_pushoutSection_of_isAffineOpen (IsPullback.of_hasPullback q t) hV hW rfl U.2 V.2 W.2)
  let _ : IsScalarTower Γ(H, U) Γ(T, V) Γ(pullback q t, D) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower Γ(H, U) Γ(X, W) Γ(pullback q t, D) :=
    IsScalarTower.of_algebraMap_eq fun y => ConcreteCategory.congr_hom hpo.w.symm y
  let _ : Algebra.IsPushout Γ(H, U) Γ(T, V) Γ(X, W) Γ(pullback q t, D) :=
    CommRingCat.isPushout_iff_isPushout.mp hpo.flip
  apply (Algebra.IsPushout.equiv Γ(H, U) Γ(T, V) Γ(X, W) Γ(pullback q t, D)).injective
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul, map_zero]
  change (a.appLE W.1 D inf_le_left).hom x = 0
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, hx, map_zero]

private theorem chartEmbedding_testTensor_eq_zero {S A H T : Scheme.{0}} (p : A ⟶ S)
    [IsProjective p] (h : H ⟶ S) (Z : (pullback p h).IdealSheafData) (U : H.affineOpens)
    (t : T ⟶ H) (V : T.affineOpens) (hV : V.1 ≤ t ⁻¹ᵁ U.1)
    (d : ℕ) (i : Fin ((chartPresentation p).ambientDimension + 1))
    (s : homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U) d)
    (hs : ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app (chartOpen p h Z U i)).hom
      (chartRingHom p h Z U i s.1) = 0) :
    letI := (t.appLE U.1 V.1 hV).hom.toAlgebra
    (1 : Γ(T, V)) ⊗ₜ[Γ(H, U)]
      (show (OModulePresheaf.unit (chartEmbedding p h Z U ≫
        ProjSpace.π Γ(H, U) (chartPresentation p).ambientDimension)).obj
          ((chartEmbedding p h Z U) ⁻¹ᵁ
            ProjSpace.standardOpen Γ(H, U) (chartPresentation p).ambientDimension i)
        from testAt (chartEmbedding p h Z U) d i s) = 0 := by
  let R := Γ(H, U)
  let q := Z.subschemeι ≫ pullback.snd p h
  let W : Z.subscheme.affineOpens := ⟨chartOpen p h Z U i, chartOpen_isAffineOpen p h Z U i⟩
  let E := chartEmbedding p h Z U
  let f := E ≫ ProjSpace.π R (chartPresentation p).ambientDimension
  let D := E ⁻¹ᵁ ProjSpace.standardOpen R (chartPresentation p).ambientDimension i
  let j := (chartFamilyOpen p h Z U).ι
  have hD : D ≤ j ⁻¹ᵁ W.1 := (chartEmbedding_preimage_basicOpen p h Z U i).le
  let v := j.appLE W.1 D hD
  let _ : Algebra R Γ(T, V) := (t.appLE U.1 V.1 hV).hom.toAlgebra
  let _ : Algebra R Γ(Z.subscheme, W) := (q.appLE U.1 W.1 inf_le_left).hom.toAlgebra
  have hv (r : R) : v.hom ((q.appLE U.1 W.1 inf_le_left).hom r) =
      (f.constToPresheaf.app (op D)).hom r := by
    have hle : D ≤ j ⁻¹ᵁ (chartFamilyOpen p h Z U) := hD.trans (j.preimage_mono inf_le_left)
    have hL : (chartFamilyOpen p h Z U).topIso.inv ≫
        (chartFamilyOpen p h Z U).toScheme.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op =
        j.appLE (chartFamilyOpen p h Z U) D hle := by
      rw [chartEmbedding_topIso_inv_eq, Scheme.Hom.appLE_map]
    have hR : Z.subscheme.presheaf.map (homOfLE (inf_le_left :
        W.1 ≤ chartFamilyOpen p h Z U)).op ≫ v =
        j.appLE (chartFamilyOpen p h Z U) D hle :=
      Scheme.Hom.map_appLE _ _ _
    have hcoeff := congrArg
      (fun g : (chartFamilyOpen p h Z U).toScheme ⟶ Spec (.of R) =>
        (g.constToPresheaf.app (op D)).hom r) (chartEmbedding_π p h Z U)
    have hrestrict := congrArg
      (fun g : Γ(Z.subscheme, chartFamilyOpen p h Z U) ⟶ Γ((chartFamilyOpen p h Z U).toScheme, D) =>
        g.hom ((q.app U.1).hom r)) (hR.trans hL.symm)
    have hbase := chartBaseMap_appLE p h Z U D r
    exact hrestrict.trans (hbase.symm.trans hcoeff.symm)
  let L : Γ(Z.subscheme, W) →ₗ[R] (OModulePresheaf.unit f).obj D :=
    { toFun := v.hom
      map_add' := v.hom.map_add
      map_smul' := fun r x => by
        change v.hom (((q.appLE U.1 W.1 inf_le_left).hom r) * x) =
          (f.constToPresheaf.app (op D)).hom r * v.hom x
        rw [map_mul, hv] }
  have hz := one_tmul_eq_zero_of_appLE q t U V W hV inf_le_left (chartRingHom p h Z U i s.1) hs
  have hl := congrArg (L.lTensor Γ(T, V)) hz
  rw [LinearMap.lTensor_tmul, map_zero] at hl
  rw [chartEmbedding_testAt]
  exact hl

private theorem one_tmul_eq_zero_of_affine_restrictions {H T : Scheme.{0}} (t : T ⟶ H)
    (U : H.affineOpens) (Q : Type) [AddCommGroup Q] [Module Γ(H, U) Q]
    [Module.Finite Γ(H, U) Q] [Module.Projective Γ(H, U) Q] (x : Q)
    (hx : ∀ (V : T.affineOpens) (hV : V.1 ≤ t ⁻¹ᵁ U.1),
      letI := (t.appLE U.1 V.1 hV).hom.toAlgebra
      (1 : Γ(T, V)) ⊗ₜ[Γ(H, U)] x = 0) :
    letI := (t.app U.1).hom.toAlgebra
    (1 : Γ(T, t ⁻¹ᵁ U.1)) ⊗ₜ[Γ(H, U)] x = 0 := by
  obtain ⟨I, -, hI⟩ := Module.Projective.exists_ideal_fg_forall_tmul_eq_zero_iff_map_eq_bot
    Γ(H, U) Q x
  apply (hI _ (t.app U.1).hom).mpr
  rw [Ideal.map_eq_bot_iff_le_ker]
  intro a ha
  rw [RingHom.mem_ker]
  apply TopCat.Presheaf.section_ext T.sheaf
  intro y hy
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU : V ≤ t ⁻¹ᵁ U.1⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open hy (t ⁻¹ᵁ U.1).2
  have hmap := (hI _ (t.appLE U.1 V hVU).hom).mp (hx ⟨V, hV⟩ hVU)
  have h0 : (t.appLE U.1 V hVU).hom a = 0 := (Ideal.map_eq_bot_iff_le_ker _).mp hmap ha
  change T.presheaf.germ _ y hy ((t.app U.1).hom a) = T.presheaf.germ _ y hy 0
  have hg : T.presheaf.germ _ y hy ((t.app U.1).hom a) =
      T.presheaf.germ V y hyV ((t.appLE U.1 V hVU).hom a) := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rw [hg, h0, map_zero, map_zero]

/-- The reverse high-twist base-change comparison, read on the standard charts of `Z_T`. -/
theorem chartIdeal_highTwist_baseChange_injective_aux {S A H : Scheme.{0}} (p : A ⟶ S)
    [IsProjective p] (h : H ⟶ S) [IsLocallyNoetherian H] (Z : (pullback p h).IdealSheafData)
    (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) (U : H.affineOpens) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (T : Scheme.{0}) (t : T ⟶ H), t ⁻¹ᵁ U.1 = ⊤ →
      ∀ s : homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U) m,
        letI := (t.app U.1).hom.toAlgebra;
        (∀ i, ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app
            (chartOpen p h Z U i)).hom
          (chartRingHom p h Z U i
            (s : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)))
            = 0) →
        (1 : Γ(T, t ⁻¹ᵁ U.1)) ⊗ₜ[Γ(H, U)]
            (Submodule.mkQ (((chartIdeal p h Z U).restrictScalars Γ(H, U)).comap
              (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1))
                Γ(H, U) m).subtype) s) = 0 := by
  have _ : IsNoetherianRing Γ(H, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨b, hb⟩ := gradedTwist_chartTensor_test (chartEmbedding p h Z U)
    (chartEmbedding_flatSections p h Z U hflat)
  obtain ⟨c, hc⟩ := chartIdeal_highTwist_projective_of_flat p h Z U hflat
  refine ⟨max b c, fun m hm T t _ s => ?_⟩
  let _ := (t.app U.1).hom.toAlgebra
  intro hs
  let Q := twistQuotient Γ(H, U) (chartPresentation p).ambientDimension m (chartIdeal p h Z U)
  have _ : Module.Finite Γ(H, U) Q :=
    twistQuotient_finite Γ(H, U) (chartPresentation p).ambientDimension m (chartIdeal p h Z U)
  have _ : Module.Projective Γ(H, U) Q := hc m (le_of_max_le_right hm)
  apply one_tmul_eq_zero_of_affine_restrictions t U Q
  intro V hV
  let _ := (t.appLE U.1 V.1 hV).hom.toAlgebra
  have hz := hb m (le_of_max_le_left hm) Γ(T, V) s
  rw [chartEmbedding_J p h Z U] at hz
  exact hz (fun i => chartEmbedding_testTensor_eq_zero p h Z U t V hV m i s (hs i))

#print axioms chartIdeal_highTwist_baseChange_injective_aux

end HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistStepsProofs
