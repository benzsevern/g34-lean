module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
import HodgeLean.Foundations.Library.Hilbert.HilbertKernelEvaluation
import all HodgeLean.Foundations.Library.Hilbert.HilbertKernelEvaluationProofs
import HodgeLean.Foundations.Library.BaseChange.AffineOpenTensorEquiv
import HodgeLean.Adapters.IntersectionProductScafPart02Part1
import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeLean.Foundations.LefschetzOneOne.GagaRingedLocalDetection
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.AffineEpi
import Mathlib.Algebra.Homology.ShortComplex.Exact
import HodgeLean.Foundations.Library.BaseChange.AffinePullbackQuasicoherent
import HodgeLean.Foundations.Library.BaseChange.LocalizationQuasicoherentGlobal
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Localization.SectionLocalization
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.InvertibleExactness

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

-- In a line frame every linear functional is a scalar multiple of the frame.
private theorem coefficientSpan_eq_frameSpan {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (v : A →ₗ[R] B) (e : B ≃ₗ[R] R) :
    Ideal.span {a : R | ∃ (s : A) (l : B →ₗ[R] R), a = l (v s)} =
      Ideal.span (Set.range fun s => e (v s)) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨s, l, rfl⟩
    have hv : v s = e (v s) • e.symm 1 := by
      apply e.injective
      rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
    rw [congrArg l hv, map_smul, smul_eq_mul, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, rfl⟩)
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    exact Ideal.subset_span ⟨s, e.toLinearMap, rfl⟩

-- Compatible generators suffice to compare the framed images after scalar extension.
private theorem map_frameSpan_of_span_range {R S A A' : Type} [CommRing R] [CommRing S]
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module S A']
    (σ : R →+* S) (u : A → A') (v : A →ₗ[R] R) (w : A' →ₗ[S] S)
    (hu : Submodule.span S (Set.range u) = ⊤) (hw : ∀ a, w (u a) = σ (v a)) :
    (Ideal.span (Set.range v)).map σ = Ideal.span (Set.range w) := by
  let J : Ideal S := (Ideal.span (Set.range v)).map σ
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨a, rfl⟩
    change σ (v a) ∈ Ideal.span (Set.range w)
    rw [← hw]
    exact Ideal.subset_span ⟨u a, rfl⟩
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨a', rfl⟩
    change w a' ∈ J
    have hspan : Submodule.span S (Set.range u) ≤ Submodule.comap w (J : Submodule S S) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      change w (u a) ∈ J
      rw [hw]
      exact Ideal.mem_map_of_mem σ (Ideal.subset_span ⟨a, rfl⟩)
    apply hspan
    rw [hu]
    exact Submodule.mem_top

namespace GrassmannianDegreeQuotientProofs

-- Transport the kernel to the kernel of the pushforward restriction, then
-- identify evaluation by applying the inverse adjunction correspondence.
private theorem evaluatedKernelTransport
    {Y T : Scheme.{0}} (p : Y ⟶ T) {A F : T.Modules} {M N : Y.Modules}
    (a : (Scheme.Modules.pullback p).obj A ⟶ M) (u : A ⟶ F) (q : M ⟶ N)
    (hs : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _ a))
    (hu : f5sheaf_QuotIso u
      (((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _ a) ≫
        (Scheme.Modules.pushforward p).map q)) :
    ∃ e : kernel u ≅ kernel ((Scheme.Modules.pushforward p).map q),
      (Scheme.Modules.pullback p).map (kernel.ι u) ≫ a =
        (Scheme.Modules.pullback p).map e.hom ≫
          (Scheme.Modules.pullback p).map (kernel.ι ((Scheme.Modules.pushforward p).map q)) ≫
          (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app M := by
  let P := Scheme.Modules.pullback p
  let R := Scheme.Modules.pushforward p
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  let c := adj.homEquiv _ _ a
  letI : IsIso c := hs
  obtain ⟨b, hb⟩ := hu
  let e := kernel.mapIso u (R.map q) (asIso c) b hb
  have he : e.hom ≫ kernel.ι (R.map q) = kernel.ι u ≫ c := by
    simp only [e, kernel.mapIso_hom, kernel.map, kernel.lift_ι, asIso_hom]
  have ha : P.map c ≫ adj.counit.app M = a := by
    have hc := adj.homEquiv_counit (g := adj.homEquiv _ _ a)
    rw [Equiv.symm_apply_apply] at hc
    exact hc.symm
  refine ⟨e, ?_⟩
  change P.map (kernel.ι u) ≫ a =
    P.map e.hom ≫ P.map (kernel.ι (R.map q)) ≫ adj.counit.app M
  rw [← Category.assoc, ← P.map_comp, he, P.map_comp, Category.assoc, ha]

private theorem coefficientIdeal_precomposeIso
    {Y : Scheme.{0}} {K K' L : Y.Modules} (e : K ≅ K') (v : K' ⟶ L) :
    coefficientIdealOfModuleMap (e.hom ≫ v) = coefficientIdealOfModuleMap v := by
  unfold coefficientIdealOfModuleMap
  congr 1
  funext U
  congr 1
  ext a
  constructor
  · rintro ⟨s, l, rfl⟩
    exact ⟨e.hom.app U.1 s, l, rfl⟩
  · rintro ⟨s, l, rfl⟩
    refine ⟨e.inv.app U.1 s, l, ?_⟩
    change l (v.app U.1 s) = l ((e.inv ≫ e.hom ≫ v).app U.1 s)
    rw [← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- The projective degree twist remains a line module on the product.
Source: EGA II, §2.5, the twisting invertible sheaf on projective space. -/
theorem productDegreeTwist_line_aux (n d : ℕ) (T : Over (Spec ↧ℂ)) :
    f5_IsLocallyFreeOfRank 1
      ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
        (projectiveDegreeTwist n d)) := by
  let L := ProjSpace.twistingSheaf ℂ n
  have inv : L.IsInvertible := ProjSpace.isInvertible_twistingSheaf ℂ n
  obtain ⟨U, σ, hσ, hcover⟩ := inv.exists_frame_cover
  have invPow : (L.tensorPow d).IsInvertible := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ ⨆ j, U j := by
      rw [hcover]
      trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨U j, hj,
      ((hσ j).tensorPowSection_monoidalV2 d).nonempty_pullback_iso_unit (U j) le_rfl le_rfl⟩
  let r := pullback.fst (degreeProjectiveSpace n).hom T.hom
  intro x
  obtain ⟨W, hx, ⟨e⟩⟩ := (invPow.pullback r).exists_trivialization x
  exact ⟨W, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback W.ι).app _ ≪≫ e ≪≫
    (coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit W.toScheme.ringCatSheaf)).symm⟩⟩

open Scheme.Modules Opposite in
private theorem basicOpenLocalization_qcqsPushforward {X Y : Scheme.{0}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent]
    (U : Y.affineOpens) (a : Γ(Y, U.1)) :
    BasicOpenLocalization ((pushforward f).obj M) U.1 a := by
  have h := basicOpenLocalization_of_isQuasicoherent_of_qcqs M
    (f.isCompact_preimage U.2.isCompact) (f.isQuasiSeparated_preimage U.2.isQuasiSeparated)
    (f.app U.1 a)
  unfold BasicOpenLocalization at h ⊢
  have ht (V : X.Opens) (hle : V ≤ f ⁻¹ᵁ U.1)
      (he : X.basicOpen (f.app U.1 a) = V) :
      (∀ x : Γ(M, V), ∃ (n : ℕ) (y : Γ(M, f ⁻¹ᵁ U.1)),
        M.presheaf.map (homOfLE hle).op y =
          X.presheaf.map (homOfLE hle).op ((f.app U.1 a) ^ n) • x) ∧
      (∀ y : Γ(M, f ⁻¹ᵁ U.1), M.presheaf.map (homOfLE hle).op y = 0 →
        ∃ n : ℕ, (f.app U.1 a) ^ n • y = 0) := by
    subst V
    exact h
  have h' := ht (f ⁻¹ᵁ Y.basicOpen a)
    ((TopologicalSpace.Opens.map f.base).map (homOfLE (Y.basicOpen_le a))).le
    (Scheme.preimage_basicOpen f a).symm
  have hnat (n : ℕ) :
      X.presheaf.map ((TopologicalSpace.Opens.map f.base).map
          (homOfLE (Y.basicOpen_le a))).op ((f.app U.1 a) ^ n) =
        f.app (Y.basicOpen a)
          (Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op (a ^ n)) := by
    rw [← map_pow]
    exact congrArg (fun k : Γ(Y, U.1) ⟶ Γ(X, f ⁻¹ᵁ Y.basicOpen a) => k (a ^ n))
      (f.naturality (homOfLE (Y.basicOpen_le a)).op).symm
  constructor
  · intro x
    obtain ⟨n, y, hy⟩ := h'.1 (show Γ(M, f ⁻¹ᵁ Y.basicOpen a) from x)
    refine ⟨n, y, ?_⟩
    change M.presheaf.map _ y =
      f.app (Y.basicOpen a) (Y.presheaf.map _ (a ^ n)) •
        (show Γ(M, f ⁻¹ᵁ Y.basicOpen a) from x)
    rw [← hnat]
    exact hy
  · intro y hy
    obtain ⟨n, hn⟩ := h'.2 (show Γ(M, f ⁻¹ᵁ U.1) from y) hy
    refine ⟨n, ?_⟩
    change f.app U.1 (a ^ n) • (show Γ(M, f ⁻¹ᵁ U.1) from y) = 0
    rw [map_pow]
    exact hn

open Scheme.Modules AffinePullbackQuasicoherent in
private theorem pullbackQuasicoherent
    {X Y : Scheme.{0}} (g : X ⟶ Y) (M : Y.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pullback g).obj M).IsQuasicoherent := by
  classical
  let N := (Scheme.Modules.pullback g).obj M
  let B := {UV : Y.affineOpens × X.affineOpens // UV.2.1 ≤ g ⁻¹ᵁ UV.1.1}
  let W (i : B) : X.Opens := i.1.2.1
  have hc : (⨆ i, W i) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open
        (show g x ∈ (⊤ : Y.Opens) from trivial) (⊤ : Y.Opens).isOpen
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ g ⁻¹ᵁ U from hxU) (g ⁻¹ᵁ U).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, hxV⟩
  let Q : N.QuasicoherentData :=
    { I := B
      X := W
      coversTop := by rwa [Opens.coversTop_iff]
      presentation := fun i => by
        let U := i.1.1.1
        let V := W i
        have hU : IsAffineOpen U := i.1.1.2
        have hV : IsAffineOpen V := i.1.2.2
        let ε := g.appLE U V i.2
        let M₀ := (Scheme.Modules.pullback hU.fromSpec).obj M
        letI : M₀.IsQuasicoherent := BaseChange.affineChartPullback_quasicoherent M U hU
        let M₁ := (Scheme.Modules.pullback (Spec.map ε)).obj M₀
        letI : M₁.IsQuasicoherent :=
          affineSpecPullback_isQuasicoherent Γ(Y, U) Γ(X, V) ε M₀
        let e := (restrictFunctorIsoPullback hV.fromSpec).app N ≪≫
          (pullbackComp hV.fromSpec g).app M ≪≫
          (pullbackCongr (IsAffineOpen.SpecMap_appLE_fromSpec g hU hV i.2).symm).app M ≪≫
          ((pullbackComp (Spec.map ε) hU.fromSpec).app M).symm
        letI : (N.restrict hV.fromSpec).IsQuasicoherent :=
          (SheafOfModules.isQuasicoherent (Spec Γ(X, V)).ringCatSheaf).prop_of_iso
            ((sheafOfModulesEquivalence (Spec Γ(X, V))).functor.mapIso e.symm)
            (inferInstanceAs M₁.IsQuasicoherent)
        exact pullbackPresentationOfAffineRestriction N V hV
          (pullbackPresentationOfSpec (N.restrict hV.fromSpec)) }
  exact Q.isQuasicoherent

open Scheme.Modules MonoidalCategory in
/-- Pulling the kernel of the relative degree restriction back to the product
gives a quasi-coherent module.
Source: Stacks Project, Tag 01LA, kernels and pullbacks of quasi-coherent modules. -/
theorem pulledDegreeRestrictionKernel_quasicoherent_aux
    {n d : ℕ} {T : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    ((Scheme.Modules.pullback p).obj (kernel ((Scheme.Modules.pushforward p).map q))).IsQuasicoherent :=
  by
    intro p q
    let r := pullback.fst (degreeProjectiveSpace n).hom T.hom
    let L := projectiveDegreeTwist n d
    let M := (Scheme.Modules.pullback r).obj L
    let N := (Scheme.Modules.pullback J.subschemeι).obj M
    let R := Scheme.Modules.pushforward p
    let X := (degreeProjectiveSpace n).left
    let O : X.Modules := 𝟙_ X.Modules
    letI : O.IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        (coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit X.ringCatSheaf))
        (inferInstanceAs ((SheafOfModules.free (R := X.ringCatSheaf) (Fin 1)).IsQuasicoherent))
    letI : L.IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        ((sheafOfModulesEquivalence X).functor.mapIso (λ_ L))
        (ProjSpace.isQuasicoherent_tensor_twistingSheaf ℂ n O d)
    letI : M.IsQuasicoherent := pullbackQuasicoherent r L
    letI : N.IsQuasicoherent := pullbackQuasicoherent J.subschemeι M
    letI : ((Scheme.Modules.pushforward J.subschemeι).obj N).IsQuasicoherent :=
      isQuasicoherent_affinePushforward J.subschemeι N
    letI : (kernel q).IsQuasicoherent :=
      isQuasicoherent_kernel (M := M) (N := (Scheme.Modules.pushforward J.subschemeι).obj N) q
    letI : IsProper p := inferInstanceAs
      (IsProper (pullback.snd (ProjSpace.π ℂ n) T.hom))
    letI : (R.obj (kernel q)).IsQuasicoherent :=
      isQuasicoherent_of_basicOpenLocalization _ (basicOpenLocalization_qcqsPushforward p _)
    letI : (kernel (R.map q)).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent T.left.ringCatSheaf).prop_of_iso
        ((sheafOfModulesEquivalence T.left).functor.mapIso (PreservesKernel.iso R q))
        (inferInstanceAs (R.obj (kernel q)).IsQuasicoherent)
    exact pullbackQuasicoherent p (kernel (R.map q))

#print axioms pulledDegreeRestrictionKernel_quasicoherent_aux

end GrassmannianDegreeQuotientProofs

open scoped TensorProduct in
private theorem coefficientSpan_baseChange {R S A B : Type}
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module.Projective R B]
    (v : A →ₗ[R] B) :
    (coefficientSpan v).map (algebraMap R S) = coefficientSpan (v.baseChange S) := by
  classical
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨x, l, rfl⟩
    let l' := (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp (l.baseChange S)
    refine Ideal.subset_span ⟨(1 : S) ⊗ₜ[R] x, l', ?_⟩
    change algebraMap R S (l (v x)) =
      TensorProduct.AlgebraTensorModule.rid R S S (l.baseChange S (v.baseChange S (1 ⊗ₜ[R] x)))
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
  · apply Ideal.span_le.mpr
    rintro _ ⟨x, l, rfl⟩
    let J := (coefficientSpan v).map (algebraMap R S)
    change l (v.baseChange S x) ∈ J
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact J.zero_mem
    | tmul a x =>
      obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective R B)
      have hsum : (s (v x)).sum (fun z c => c • z) = v x := by
        simpa only [Finsupp.linearCombination_apply, id_eq] using hs (v x)
      rw [LinearMap.baseChange_tmul, ← hsum]
      simp only [Finsupp.sum, TensorProduct.tmul_sum, map_sum]
      apply Ideal.sum_mem
      intro z _
      have hscaled (r : R) (y : B) :
          l (a ⊗ₜ[R] (r • y)) = l (a ⊗ₜ[R] y) * algebraMap R S r := by
        have ht : a ⊗ₜ[R] (r • y) = algebraMap R S r • (a ⊗ₜ[R] y) := by
          calc
            _ = (r • a) ⊗ₜ[R] y := TensorProduct.tmul_smul r a y
            _ = (algebraMap R S r • a) ⊗ₜ[R] y :=
              congrArg (fun b : S => b ⊗ₜ[R] y) (algebraMap_smul S r a).symm
            _ = _ := (TensorProduct.smul_tmul' (algebraMap R S r) a y).symm
        calc
          _ = l (algebraMap R S r • (a ⊗ₜ[R] y)) := congrArg l ht
          _ = _ := (l.map_smul _ _).trans (mul_comm _ _)
      rw [hscaled]
      exact J.mul_mem_left _ (Ideal.mem_map_of_mem _ (Ideal.subset_span
        ⟨x, (Finsupp.lapply z).comp s, rfl⟩))
    | add x y hx hy =>
      rw [map_add, map_add]
      exact J.add_mem hx hy

open scoped TensorProduct in
open Scheme.Modules BaseChange in
private theorem affineTensorCoordinates
    {X Y : Scheme.{0}} (g : X ⟶ Y) (M : Y.Modules) [M.IsQuasicoherent]
    (U : Y.affineOpens) (V : X.affineOpens) (h : V.1 ≤ g ⁻¹ᵁ U.1) :
    letI : Algebra Γ(Y, U) Γ(X, V) := (g.appLE U.1 V.1 h).hom.toAlgebra
    ∃ e : Γ(X, V) ⊗[Γ(Y, U)] Γ(M, U.1) ≃ₗ[Γ(X, V)] Γ((Scheme.Modules.pullback g).obj M, V.1),
      ∀ s, e ((1 : Γ(X, V)) ⊗ₜ[Γ(Y, U)] s) = sectionUnitOn g M U.1 V.1 h s := by
  let R := Γ(Y, U)
  let S := Γ(X, V)
  let ε := g.appLE U.1 V.1 h
  letI : Algebra R S := ε.hom.toAlgebra
  let a := U.2.fromSpec
  let b := V.2.fromSpec
  let N := (Scheme.Modules.pullback g).obj M
  let M₀ := (Scheme.Modules.pullback a).obj M
  letI : M₀.IsQuasicoherent := affineChartPullback_quasicoherent M U.1 U.2
  have sq : b ≫ g = Spec.map ε ≫ a :=
    (IsAffineOpen.SpecMap_appLE_fromSpec g U.2 V.2 h).symm
  let q := (pullbackComp b g).app M ≪≫ (pullbackCongr sq).app M ≪≫
    ((pullbackComp (Spec.map ε) a).app M).symm
  let eV := affineChartSectionsEquiv N V.1 V.2
  let eU := affineChartSectionsEquiv M U.1 U.2
  let eQ := ((moduleSpecΓFunctor (R := S)).mapIso q).toLinearEquiv
  let eT := affineModuleTensorEquiv R S ε M₀
  let e := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) eU).trans
    (eT.symm.trans (eQ.symm.trans eV.symm))
  refine ⟨e, fun s => ?_⟩
  change eV.symm (eQ.symm (eT.symm
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) eU (1 ⊗ₜ[R] s)))) = _
  apply eV.symm_apply_eq.mpr
  apply eQ.symm_apply_eq.mpr
  apply eT.symm_apply_eq.mpr
  rw [TensorProduct.AlgebraTensorModule.congr_tmul]
  have hs := sectionUnitOn_square g b a (Spec.map ε) sq M
    U.1 V.1 ⊤ ⊤ h (affineChart_preimage U.1 U.2).ge
    (affineChart_preimage V.1 V.2).ge le_top s
  have hq : q.hom.app ⊤ (eV (sectionUnitOn g M U.1 V.1 h s)) =
      sectionUnitOn (Spec.map ε) M₀ ⊤ ⊤ le_top (eU s) := by
    have hcomp : q.hom ≫ (pullbackComp (Spec.map ε) a).hom.app M =
        (pullbackComp b g).hom.app M ≫ (pullbackCongr sq).hom.app M := by
      simp only [q, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc,
        Iso.inv_hom_id_app, Category.comp_id]
    apply (ConcreteCategory.bijective_of_isIso
      (((pullbackComp (Spec.map ε) a).hom.app M).app ⊤)).injective
    change (((pullbackComp (Spec.map ε) a).hom.app M).app ⊤)
      (q.hom.app ⊤ (eV (sectionUnitOn g M U.1 V.1 h s))) = _
    exact (congrArg (fun φ :
      (Scheme.Modules.pullback b).obj N ⟶ (Scheme.Modules.pullback (Spec.map ε ≫ a)).obj M =>
        φ.app ⊤ (eV (sectionUnitOn g M U.1 V.1 h s))) hcomp).trans hs
  have ht (z : Γ(M₀, ⊤)) :
      sectionUnitOn (Spec.map ε) M₀ ⊤ ⊤ le_top z =
        ((pullbackPushforwardAdjunction (Spec.map ε)).unit.app M₀).app ⊤ z := by
    exact congrArg (fun φ => φ
      (((pullbackPushforwardAdjunction (Spec.map ε)).unit.app M₀).app ⊤ z))
      (((Scheme.Modules.pullback (Spec.map ε)).obj M₀).presheaf.map_id _)
  have hq' := hq.trans (ht (eU s))
  change (1 : S) ⊗ₜ[R] eU s = eT (q.hom.app ⊤ (eV (sectionUnitOn g M U.1 V.1 h s)))
  rw [hq']
  exact (affineModuleTensorEquiv_unit R S ε M₀ (eU s)).symm

open scoped TensorProduct in
open Scheme.Modules BaseChange in
private theorem coefficientSpan_pullbackAffine
    {X Y : Scheme.{0}} (g : X ⟶ Y) {K L : Y.Modules} [K.IsQuasicoherent] [L.IsQuasicoherent]
    (v : K ⟶ L) (U : Y.affineOpens) (V : X.affineOpens) (h : V.1 ≤ g ⁻¹ᵁ U.1)
    [Module.Projective Γ(Y, U) Γ(L, U.1)] :
    (coefficientSpan (sectionLinearMap v U.1)).map (g.appLE U.1 V.1 h).hom =
      coefficientSpan (sectionLinearMap ((Scheme.Modules.pullback g).map v) V.1) := by
  let R := Γ(Y, U)
  let S := Γ(X, V)
  letI : Algebra R S := (g.appLE U.1 V.1 h).hom.toAlgebra
  obtain ⟨a, ha⟩ := affineTensorCoordinates g K U V h
  obtain ⟨b, hb⟩ := affineTensorCoordinates g L U V h
  let m := (sectionLinearMap v U.1).baseChange S
  let w := sectionLinearMap ((Scheme.Modules.pullback g).map v) V.1
  have hunit (x : Γ(K, U.1)) : w (a ((1 : S) ⊗ₜ[R] x)) =
      b (m ((1 : S) ⊗ₜ[R] x)) := by
    rw [ha]
    change w (sectionUnitOn g K U.1 V.1 h x) =
      b ((sectionLinearMap v U.1).baseChange S ((1 : S) ⊗ₜ[R] x))
    rw [LinearMap.baseChange_tmul, hb]
    have hn := (pullbackPushforwardAdjunction g).unit.naturality v
    have he := congrArg (fun φ : K ⟶
      ((Scheme.Modules.pullback g ⋙ pushforward g).obj L) => φ.app U.1 x) hn
    change (((pullbackPushforwardAdjunction g).unit.app L).app U.1) (v.app U.1 x) =
      ((Scheme.Modules.pullback g).map v).app (g ⁻¹ᵁ U.1)
        (((pullbackPushforwardAdjunction g).unit.app K).app U.1 x) at he
    change ((Scheme.Modules.pullback g).map v).app V.1
      (((Scheme.Modules.pullback g).obj K).presheaf.map (homOfLE h).op
        (((pullbackPushforwardAdjunction g).unit.app K).app U.1 x)) = _
    exact (f5sheaf_hom_naturality_apply ((Scheme.Modules.pullback g).map v)
      (homOfLE h) _).symm.trans (congrArg
        (fun z : Γ((Scheme.Modules.pullback g).obj L, g ⁻¹ᵁ U.1) =>
          ((Scheme.Modules.pullback g).obj L).presheaf.map (homOfLE h).op z) he.symm)
  have hw (x : S ⊗[R] Γ(K, U.1)) : w (a x) = b (m x) := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul c x =>
      have hc : c ⊗ₜ[R] x = c • ((1 : S) ⊗ₜ[R] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, a.map_smul, w.map_smul, m.map_smul, b.map_smul, hunit]
    | add x y hx hy => simp only [map_add, hx, hy]
  change (coefficientSpan (sectionLinearMap v U.1)).map (algebraMap R S) = coefficientSpan w
  rw [coefficientSpan_baseChange]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨x, l, rfl⟩
    exact Ideal.subset_span ⟨a x, l.comp b.symm.toLinearMap, by
      change l (m x) = l (b.symm (w (a x)))
      rw [hw, b.symm_apply_apply]⟩
  · rintro _ ⟨x, l, rfl⟩
    exact Ideal.subset_span ⟨a.symm x, l.comp b.toLinearMap, by
      have he := hw (a.symm x)
      rw [a.apply_symm_apply] at he
      exact congrArg l he⟩

open Scheme.Modules in
private theorem pullbackLocallyFree
    {X Y : Scheme.{0}} (g : X ⟶ Y) {k : ℕ} {L : Y.Modules} (hL : f5_IsLocallyFreeOfRank k L) :
    f5_IsLocallyFreeOfRank k ((Scheme.Modules.pullback g).obj L) := by
  intro x
  obtain ⟨U, hu, ⟨e⟩⟩ := hL (g x)
  let V := g ⁻¹ᵁ U
  let j := g.resLE U V le_rfl
  have w : V.ι ≫ g = j ≫ U.ι := (Scheme.Hom.resLE_comp_ι g le_rfl).symm
  let e₀ := (restrictFunctorIsoPullback U.ι).app L
  refine ⟨V, hu, ⟨?_⟩⟩
  exact (restrictFunctorIsoPullback V.ι).app _ ≪≫
    (pullbackComp V.ι g).app L ≪≫ (pullbackCongr w).app L ≪≫
    ((pullbackComp j U.ι).app L).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (e₀.symm ≪≫ e) ≪≫ f5sheaf_pullbackFreeIso j (Fin k)

theorem coefficientIdealOfModuleMap_comap_aux
    {X Y : Scheme.{0}} (g : X ⟶ Y) {K L : Y.Modules} (v : K ⟶ L)
    (hK : K.IsQuasicoherent) (hL : f5_IsLocallyFreeOfRank 1 L) :
    (coefficientIdealOfModuleMap v).comap g =
      coefficientIdealOfModuleMap ((Scheme.Modules.pullback g).map v) := by
  letI := hK
  letI := line_isQuasicoherent hL
  have hLg := pullbackLocallyFree g hL
  have hKg := GrassmannianDegreeQuotientProofs.pullbackQuasicoherent g K
  classical
  let C := {UV : Y.affineOpens × X.affineOpens // UV.2.1 ≤ g ⁻¹ᵁ UV.1.1}
  let W (i : C) : X.affineOpens := i.1.2
  have hcover : (⨆ i, (W i).1) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open
        (show g x ∈ (⊤ : Y.Opens) from trivial) (⊤ : Y.Opens).isOpen
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ g ⁻¹ᵁ U from hxU) (g ⁻¹ᵁ U).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, hxV⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top W hcover
  intro i
  let U := i.1.1
  let V := W i
  rw [HodgeLean.Adapters.IntersectionProductScaf_comap_ideal_affine_charts g _ U V i.2,
    coefficientIdealOfModuleMap_ideal_aux v hK hL U,
    coefficientIdealOfModuleMap_ideal_aux _ hKg hLg V]
  letI := line_sections_projective hL U
  exact coefficientSpan_pullbackAffine g v U V i.2

open Scheme.Modules in
private theorem locallyFree_quasicoherent {Y : Scheme.{0}} {L : Y.Modules} {k : ℕ}
    (hL : f5_IsLocallyFreeOfRank k L) : L.IsQuasicoherent := by
  classical
  choose U hx he using hL
  letI (x : Y) : (L.over (U x)).IsQuasicoherent := by
    let E := overEquiv (U x)
    let R := Y.ringCatSheaf.over (U x)
    let S := (U x).toScheme.ringCatSheaf
    let F : SheafOfModules S ⥤ SheafOfModules R := E.inverse
    letI : F.IsLeftAdjoint := E.symm.isLeftAdjoint_functor
    letI : PreservesColimitsOfShape (Discrete (Fin k)) F := inferInstance
    let t : F.obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R :=
      (U x).sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf
    let e := (overFunctorEquiv (U x)).app L ≪≫ (he x).some
    let f := SheafOfModules.mapFreeIso (R := S) (S := R) F (Fin k) t.symm
    let ei := E.unitIso.app (L.over (U x)) ≪≫ F.mapIso e ≪≫ f.symm
    exact (SheafOfModules.isQuasicoherent R).prop_of_iso ei.symm
      (inferInstanceAs ((SheafOfModules.free (R := R) (Fin k)).IsQuasicoherent))
  apply SheafOfModules.IsQuasicoherent.of_coversTop L U
  rw [Opens.coversTop_iff]
  exact top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩

open Scheme.Modules in
private theorem affineEpiToFree_splits {Y : Scheme.{0}} [IsAffine Y]
    {M N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (q : M ⟶ N) [Epi q] {k : ℕ} (e : N ≅ f5sheaf_free Y (Fin k)) :
    ∃ s : N ⟶ M, s ≫ q = 𝟙 N := by
  have h := q.app_surjective_of_epi_of_isAffineOpen ⊤ (isAffineOpen_top Y)
  classical
  choose a ha using fun j : Fin k => h ((f5sheaf_ιFree j ≫ e.inv).app ⊤ (1 : Γ(Y, (⊤ : Y.Opens))))
  let t : f5sheaf_free Y (Fin k) ⟶ M :=
    Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan _)
      fun j => M.unitHomEquiv.symm (M.topSection (a j))
  refine ⟨e.hom ≫ t, ?_⟩
  suffices ht : t ≫ q = e.inv by rw [Category.assoc, ht, e.hom_inv_id]
  apply f5sheaf_free_hom_ext
  intro j
  rw [← Category.assoc, show f5sheaf_ιFree j ≫ t = M.unitHomEquiv.symm
    (M.topSection (a j)) from Cofan.IsColimit.fac _ _ _]
  let l := SheafOfModules.sectionsMap q (M.topSection (a j))
  let r := N.unitHomEquiv (f5sheaf_ιFree j ≫ e.inv)
  have ht : l.val (Opposite.op (⊤ : Y.Opens)) = r.val (Opposite.op (⊤ : Y.Opens)) := by
    change q.app ⊤ ((M.topSection (a j)).val (Opposite.op ⊤)) = _
    exact (congrArg (fun z : Γ(M, (⊤ : Y.Opens)) => q.app ⊤ z)
      (SheafOfModules.topSection_top M (a j))).trans (ha j)
  apply N.unitHomEquiv.injective
  calc
    _ = l := (SheafOfModules.unitHomEquiv_comp_apply _ q).trans
      (congrArg (SheafOfModules.sectionsMap q) (M.unitHomEquiv.apply_symm_apply _))
    _ = r := ?_
  apply PresheafOfModules.sections_ext
  intro V
  change l.val V = r.val V
  let i := V.unop.leTop.op
  exact (PresheafOfModules.sections_property l i).symm.trans
    ((congrArg (fun z : Γ(N, (⊤ : Y.Opens)) => N.val.map i z) ht).trans
      (PresheafOfModules.sections_property r i))

private theorem preservesKernel_of_section {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasZeroObject D] {M N : C}
    (q : M ⟶ N) [HasKernel q] (s : N ⟶ M) (hs : s ≫ q = 𝟙 N)
    (F : C ⥤ D) [F.Additive] : PreservesLimit (parallelPair q 0) F := by
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have h : (𝟙 M - q ≫ s) ≫ q = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self]
  let r := kernel.lift q (𝟙 M - q ≫ s) h
  let sp : S.Splitting :=
    { r := r
      s := s
      f_r := by
        change kernel.ι q ≫ r = 𝟙 _
        apply (cancel_mono (kernel.ι q)).mp
        simp only [Category.assoc, r, kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
          kernel.condition_assoc, zero_comp, sub_zero, Category.id_comp]
      s_g := hs
      id := by
        change r ≫ kernel.ι q + q ≫ s = 𝟙 M
        rw [kernel.lift_ι, sub_add_cancel] }
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel q)
  exact (isLimitMapConeForkEquiv' F (kernel.condition q)).symm (sp.map F).fIsKernel

open Scheme.Modules in
private theorem pullback_preserves_locallyFreeKernel
    {X Y : Scheme.{0}} (g : X ⟶ Y) {M N : Y.Modules} [M.IsQuasicoherent]
    (q : M ⟶ N) [Epi q] {k : ℕ} (hN : f5_IsLocallyFreeOfRank k N) :
    PreservesLimit (parallelPair q 0) (Scheme.Modules.pullback g) := by
  letI := locallyFree_quasicoherent hN
  let P := Scheme.Modules.pullback g
  suffices h : IsIso (kernelComparison q P) by
    letI := h
    exact PreservesKernel.of_iso_comparison P q
  apply HodgeLean.Foundations.LefschetzOneOne.sheafModuleMap_isIso_of_over_cover
  intro x
  obtain ⟨W, hx, ⟨e⟩⟩ := hN (g x)
  obtain ⟨_, ⟨U₀, hU, rfl⟩, hxU, hUW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
  let U : Y.Opens := U₀
  let V : X.Opens := g ⁻¹ᵁ U
  let j := g.resLE U V le_rfl
  let A := restrictFunctor U.ι
  let B := restrictFunctor V.ι
  let D := Scheme.Modules.pullback j
  haveI : IsAffine U.toScheme := hU
  have hle : U ≤ W := hUW
  let i : U.toScheme ⟶ W.toScheme := Y.homOfLE hle
  letI : IsOpenImmersion (i ≫ W.ι) := by
    rw [show i ≫ W.ι = U.ι from Y.homOfLE_ι hle]
    infer_instance
  letI : IsOpenImmersion i := IsOpenImmersion.of_comp i W.ι
  let eU := (f5sheaf_restrictNest hle).app N ≪≫
    (restrictFunctor i).mapIso e ≪≫ (f5sheaf_restrictFreeIso i (Fin k)).symm
  obtain ⟨s, hs⟩ := affineEpiToFree_splits (A.map q) eU
  letI : PreservesLimit (parallelPair (A.map q) 0) D :=
    preservesKernel_of_section (A.map q) s hs D
  letI : PreservesFiniteLimits A := preservesFiniteLimits_restrictFunctor U.ι
  letI : PreservesFiniteLimits B := preservesFiniteLimits_restrictFunctor V.ι
  have hd : parallelPair q 0 ⋙ A ≅ parallelPair (A.map q) 0 := by
    simpa only [Functor.comp_map, parallelPair_map_left, parallelPair_map_right,
      Functor.map_zero] using diagramIsoParallelPair (parallelPair q 0 ⋙ A)
  letI : PreservesLimit (parallelPair q 0 ⋙ A) D := preservesLimit_of_iso_diagram D hd.symm
  have hcomm : j ≫ U.ι = V.ι ≫ g := Scheme.Hom.resLE_comp_ι g le_rfl
  let E : A ⋙ D ≅ P ⋙ B :=
    Functor.isoWhiskerRight (restrictFunctorIsoPullback U.ι) D ≪≫
      pullbackComp j U.ι ≪≫ pullbackCongr hcomm ≪≫ (pullbackComp V.ι g).symm ≪≫
      Functor.isoWhiskerLeft P (restrictFunctorIsoPullback V.ι).symm
  letI : PreservesLimit (parallelPair q 0) (P ⋙ B) := preservesLimit_of_natIso _ E
  have heq : B.map (kernelComparison q P) ≫ kernelComparison (P.map q) B =
      kernelComparison q (P ⋙ B) := by
    apply (cancel_mono (kernel.ι (B.map (P.map q)))).mp
    rw [Category.assoc, kernelComparison_comp_ι (P.map q) B, ← B.map_comp,
      kernelComparison_comp_ι q P]
    exact (kernelComparison_comp_ι q (P ⋙ B)).symm
  haveI : IsIso (B.map (kernelComparison q P)) := by
    rw [← isIso_comp_right_iff _ (kernelComparison (P.map q) B), heq]
    infer_instance
  refine ⟨V, hxU, ?_⟩
  let v := kernelComparison q P
  let C := (overEquiv V).functor
  let e₀ := (overFunctorEquiv V).app (P.obj (kernel q))
  let e₁ := (overFunctorEquiv V).app (kernel (P.map q))
  have hn : C.map (v.over V) ≫ e₁.hom = e₀.hom ≫ B.map v :=
    (overFunctorEquiv V).hom.naturality v
  have hc : IsIso (e₀.hom ≫ B.map v) := inferInstance
  rw [← hn] at hc
  haveI : IsIso (C.map (v.over V)) := (isIso_comp_right_iff _ e₁.hom).mp hc
  exact isIso_of_reflects_iso _ C

namespace GrassmannianDegreeQuotientProofs

private theorem coefficientIdeal_postcomposeIso
    {Y : Scheme.{0}} {K L L' : Y.Modules} (e : L ≅ L') (v : K ⟶ L) :
    coefficientIdealOfModuleMap (v ≫ e.hom) = coefficientIdealOfModuleMap v := by
  unfold coefficientIdealOfModuleMap
  congr 1
  funext U
  congr 1
  ext a
  constructor
  · rintro ⟨s, l, rfl⟩
    exact ⟨s, l.comp (sectionLinearMap e.hom U.1), rfl⟩
  · rintro ⟨s, l, rfl⟩
    refine ⟨s, l.comp (sectionLinearMap e.inv U.1), ?_⟩
    change l (v.app U.1 s) = l ((v ≫ e.hom ≫ e.inv).app U.1 s)
    rw [e.hom_inv_id, Category.comp_id]

open Scheme.Modules in
private theorem pullbackCongr_free {X Y : Scheme.{0}} {g h : X ⟶ Y}
    (eq : g = h) (ι : Type) :
    (pullbackCongr eq).hom.app (f5sheaf_free Y ι) ≫ (f5sheaf_pullbackFreeIso h ι).hom =
      (f5sheaf_pullbackFreeIso g ι).hom := by
  subst h
  rw [show (pullbackCongr (rfl : g = g)).hom.app (f5sheaf_free Y ι) = 𝟙 _ from rfl,
    Category.id_comp]

open Scheme.Modules in
private theorem pullbackEvaluation_comp {A B C : Scheme.{0}} (g : A ⟶ B)
    (r : B ⟶ C) (r' : A ⟶ C) (hr : g ≫ r = r')
    {ι : Type} {L : C.Modules} (a : f5sheaf_free C ι ⟶ L) :
    (Scheme.Modules.pullback g).map (f5sheaf_pb r a) ≫
      ((pullbackComp g r ≪≫ pullbackCongr hr).app L).hom =
      (f5sheaf_pullbackFreeIso g ι).hom ≫ f5sheaf_pb r' a := by
  subst r'
  let P := Scheme.Modules.pullback g
  let E := pullbackComp g r
  let B := (f5sheaf_pullbackFreeIso g ι)
  let C₀ := (f5sheaf_pullbackFreeIso r ι)
  let D := (f5sheaf_pullbackFreeIso (g ≫ r) ι)
  have hc : E.app _ ≪≫ D = P.mapIso C₀ ≪≫ B :=
    Iso.ext (f5sheaf_pullbackComp_free g r ι)
  have hi : D.inv ≫ E.inv.app _ = B.inv ≫ P.map C₀.inv :=
    congrArg Iso.inv hc
  have hn := E.hom.naturality a
  change P.map ((Scheme.Modules.pullback r).map a) ≫ E.hom.app L =
    E.hom.app (f5sheaf_free C ι) ≫ (Scheme.Modules.pullback (g ≫ r)).map a at hn
  calc
    _ = P.map C₀.inv ≫ P.map ((Scheme.Modules.pullback r).map a) ≫ E.hom.app L := by
      change P.map (f5sheaf_pb r a) ≫ E.hom.app L ≫
        (pullbackCongr (rfl : g ≫ r = g ≫ r)).hom.app L = _
      rw [show (pullbackCongr (rfl : g ≫ r = g ≫ r)).hom.app L = 𝟙 _ from rfl,
        Category.comp_id, f5sheaf_pb, P.map_comp, Category.assoc]
    _ = P.map C₀.inv ≫ E.hom.app _ ≫ (Scheme.Modules.pullback (g ≫ r)).map a := by rw [hn]
    _ = B.hom ≫ D.inv ≫ (Scheme.Modules.pullback (g ≫ r)).map a := by
      have hFree : P.map C₀.inv ≫ E.hom.app _ = B.hom ≫ D.inv := by
        calc
          _ = B.hom ≫ (B.inv ≫ P.map C₀.inv) ≫ E.hom.app _ := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
          _ = _ := by rw [← hi, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
      rw [← Category.assoc, hFree, Category.assoc]
    _ = _ := rfl

end GrassmannianDegreeQuotientProofs

namespace GrassmannianDegreeQuotientProofs

open Scheme.Modules in
/-- Transport the coefficient ideal from the locus to the degree kernel on the new base.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, diagram (**). -/
theorem pullback_locusDegreeIdeal_eq_evaluatedKernel_aux
    {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let r := pullback.fst (degreeProjectiveSpace n).hom T.hom
    (grassmannianLocusDegreeIdeal i).comap (productMap (degreeProjectiveSpace n) f) =
      coefficientIdealOfModuleMap
        ((Scheme.Modules.pullback p).map
            (kernel.ι (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i))) ≫
          (f5sheaf_pullbackFreeIso p (Fin (projectiveDegreeRank n d))).hom ≫
          f5sheaf_pb r (projectiveDegreeEvaluation n d)) := by
  intro p r
  let X := degreeProjectiveSpace n
  let D := Fin (projectiveDegreeRank n d)
  let g := productMap X f
  let pH := pullback.snd X.hom H.hom
  let rH := pullback.fst X.hom H.hom
  let q := grassmannianLocusSectionQuotient i
  let L := projectiveDegreeTwist n d
  let a := projectiveDegreeEvaluation n d
  let P := Scheme.Modules.pullback g
  let F := Scheme.Modules.pullback f.left
  let A := Scheme.Modules.pullback p
  let B := Scheme.Modules.pullback pH
  let u := f5sheaf_pb f.left q
  have hp : g ≫ pH = p ≫ f.left :=
    CategoryTheory.Limits.pullback.lift_snd (r ≫ 𝟙 X.left) (p ≫ f.left) _
  have hr : g ≫ rH = r :=
    (CategoryTheory.Limits.pullback.lift_fst (r ≫ 𝟙 X.left) (p ≫ f.left) _).trans
      (Category.comp_id r)
  let S := i.left ≫ pullback.snd f5_complexStructure
    (f5_grassmannian k (projectiveDegreeRank n d)).hom
  letI : Epi q := by
    change Epi ((f5sheaf_pullbackFreeIso S D).inv ≫
      (Scheme.Modules.pullback S).map (f5sheaf_univπ k (projectiveDegreeRank n d)))
    infer_instance
  letI : (f5sheaf_free H.left D).IsQuasicoherent := inferInstance
  have hQ : f5_IsLocallyFreeOfRank k ((Scheme.Modules.pullback S).obj
      (f5sheaf_univQ k (projectiveDegreeRank n d))) :=
    pullbackLocallyFree S f5sheaf_univQ_locallyFree
  letI := locallyFree_quasicoherent hQ
  letI : (kernel q).IsQuasicoherent := isQuasicoherent_kernel q
  letI : PreservesLimit (parallelPair q 0) F :=
    pullback_preserves_locallyFreeKernel f.left q hQ
  let e := PreservesKernel.iso F q ≪≫
    kernel.mapIso (F.map q) u (f5sheaf_pullbackFreeIso f.left D) (Iso.refl _) (by
      change F.map q ≫ 𝟙 _ = (f5sheaf_pullbackFreeIso f.left D).hom ≫
        (f5sheaf_pullbackFreeIso f.left D).inv ≫ F.map q
      rw [Category.comp_id, Iso.hom_inv_id_assoc])
  have he : e.hom ≫ kernel.ι u =
      F.map (kernel.ι q) ≫ (f5sheaf_pullbackFreeIso f.left D).hom := by
    simp only [e, Iso.trans_hom, Category.assoc, kernel.mapIso_hom, kernel.map,
      kernel.lift_ι, PreservesKernel.iso_hom, kernelComparison_comp_ι_assoc]
  let E := pullbackComp g pH ≪≫ pullbackCongr hp ≪≫ (pullbackComp p f.left).symm
  let J := (pullbackComp g rH ≪≫ pullbackCongr hr).app L
  let v := B.map (kernel.ι q) ≫ (f5sheaf_pullbackFreeIso pH D).hom ≫ f5sheaf_pb rH a
  let w := A.map (kernel.ι u) ≫ (f5sheaf_pullbackFreeIso p D).hom ≫ f5sheaf_pb r a
  let K := (E.app (kernel q)) ≪≫ A.mapIso e
  have hFree :
      E.hom.app (f5sheaf_free H.left D) ≫ A.map (f5sheaf_pullbackFreeIso f.left D).hom ≫
          (f5sheaf_pullbackFreeIso p D).hom =
        P.map (f5sheaf_pullbackFreeIso pH D).hom ≫ (f5sheaf_pullbackFreeIso g D).hom := by
    rw [← f5sheaf_pullbackComp_free p f.left D, ← f5sheaf_pullbackComp_free g pH D]
    simp only [E, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_app_assoc, ← pullbackCongr_free hp D]
  have hEval : P.map v ≫ J.hom = K.hom ≫ w := by
    have hn := E.hom.naturality (kernel.ι q)
    change P.map (B.map (kernel.ι q)) ≫ E.hom.app (f5sheaf_free H.left D) =
      E.hom.app (kernel q) ≫ A.map (F.map (kernel.ι q)) at hn
    have hPull : P.map (f5sheaf_pb rH a) ≫ J.hom =
        (f5sheaf_pullbackFreeIso g D).hom ≫ f5sheaf_pb r a :=
      pullbackEvaluation_comp g rH r hr a
    simp only [v, w, K, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
      Category.assoc]
    rw [hPull, ← Category.assoc (P.map (f5sheaf_pullbackFreeIso pH D).hom),
      ← hFree, Category.assoc, Category.assoc,
      ← Category.assoc (P.map (B.map (kernel.ι q))), hn, Category.assoc]
    simp only [← A.map_comp_assoc, he]
  change (coefficientIdealOfModuleMap v).comap g = coefficientIdealOfModuleMap w
  rw [coefficientIdealOfModuleMap_comap_aux g v (pullbackQuasicoherent pH (kernel q))
    (productDegreeTwist_line_aux n d H), ← coefficientIdeal_postcomposeIso J (P.map v), hEval]
  exact coefficientIdeal_precomposeIso K w

end GrassmannianDegreeQuotientProofs

theorem grassmannianLocusTwistQuotient_baseChange_aux
    {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H)
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    IsIso (projectiveDegreeSectionComparison n d T) →
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) →
    f5sheaf_QuotIso
      (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i))
      (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map q) →
    f5sheaf_QuotIso
      (hilbertTwistRestriction
        ((grassmannianLocusDegreeIdeal i).comap (productMap (degreeProjectiveSpace n) f))
        (projectiveDegreeTwist n d))
      q := by
  intro p q hSource hgen hDegree
  let r := pullback.fst (degreeProjectiveSpace n).hom T.hom
  let a := (f5sheaf_pullbackFreeIso p (Fin (projectiveDegreeRank n d))).hom ≫
    f5sheaf_pb r (projectiveDegreeEvaluation n d)
  let u := f5sheaf_pb f.left (grassmannianLocusSectionQuotient i)
  obtain ⟨e, he⟩ :=
    GrassmannianDegreeQuotientProofs.evaluatedKernelTransport p a u q hSource hDegree
  have hIdeal : (grassmannianLocusDegreeIdeal i).comap
      (productMap (degreeProjectiveSpace n) f) = J := by
    calc
      _ = coefficientIdealOfModuleMap ((Scheme.Modules.pullback p).map (kernel.ι u) ≫ a) :=
        GrassmannianDegreeQuotientProofs.pullback_locusDegreeIdeal_eq_evaluatedKernel_aux i f
      _ = hilbertIdealOfSectionQuotient p ((Scheme.Modules.pushforward p).map q) := by
        rw [he]
        exact GrassmannianDegreeQuotientProofs.coefficientIdeal_precomposeIso
          ((Scheme.Modules.pullback p).mapIso e) _
      _ = J := hilbertIdealOfSectionQuotient_recover p J _
        (GrassmannianDegreeQuotientProofs.productDegreeTwist_line_aux n d T)
        (GrassmannianDegreeQuotientProofs.pulledDegreeRestrictionKernel_quasicoherent_aux J) hgen
  rw [hIdeal]
  exact f5sheaf_QuotIso.refl q

end HodgeLean.Foundations.Library.Hilbert
