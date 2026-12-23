module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.HilbertKernelEvaluationDefs
import HodgeLean.Foundations.Algebraic.GrassmannianSheafGlue
import HodgeLean.Foundations.Library.BaseChange.AffinePullbackQuasicoherent
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import all HodgeLean.Foundations.Library.Hilbert.RelativeHilbertKernelRecoveryProofs
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.AffineEpi
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Localization.SectionLocalization
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Localization.Module

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

private def sectionLinearMap {Y : Scheme.{0}} {M N : Y.Modules}
    (r : M ⟶ N) (U : Y.Opens) : Γ(M, U) →ₗ[Γ(Y, U)] Γ(N, U) :=
  (r.val.app (Opposite.op U)).hom

private def coefficientSpan {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (v : A →ₗ[R] B) : Ideal R :=
  Ideal.span {a | ∃ (x : A) (l : B →ₗ[R] R), a = l (v x)}

private theorem map_coefficientSpan {R S A A' B B' : Type}
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [Module S A']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] [Module S B']
    [IsScalarTower R S A'] [IsScalarTower R S B'] [Module.Projective R B]
    (D : Submonoid R) [IsLocalization D S]
    (a : A →ₗ[R] A') (b : B →ₗ[R] B')
    [IsLocalizedModule D a] [IsLocalizedModule D b]
    (v : A →ₗ[R] B) (w : A' →ₗ[S] B') (hw : ∀ x, w (a x) = b (v x)) :
    Ideal.map (algebraMap R S) (coefficientSpan v) = coefficientSpan w := by
  classical
  let ι : R →ₗ[R] S := Algebra.linearMap R S
  haveI : IsLocalizedModule D ι := inferInstanceAs
    (IsLocalizedModule D (Algebra.linearMap R S))
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨x, l, rfl⟩
    let l' := IsLocalizedModule.mapExtendScalars D b ι S l
    have he : l' (w (a x)) = algebraMap R S (l (v x)) := by
      rw [hw]
      change IsLocalizedModule.mapExtendScalars D b ι S l (b (v x)) = ι (l (v x))
      rw [IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply]
    change algebraMap R S (l (v x)) ∈ coefficientSpan w
    exact Ideal.subset_span ⟨a x, l', he.symm⟩
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, l, rfl⟩
    let J := Ideal.map (algebraMap R S) (coefficientSpan v)
    obtain ⟨⟨y, d⟩, hd⟩ := IsLocalizedModule.surj D a x
    have hd' : (algebraMap R S (d : R)) • x = a y := by
      rw [algebraMap_smul]
      exact hd
    have hscale : algebraMap R S (d : R) * l (w x) = l (b (v y)) := by
      rw [← smul_eq_mul, ← l.map_smul, ← w.map_smul, hd', hw]
    obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective R B)
    have hsum : (s (v y)).sum (fun z c => c • z) = v y := by
      simpa only [Finsupp.linearCombination_apply, id_eq] using hs (v y)
    have hmem : l (b (v y)) ∈ J := by
      rw [← hsum]
      simp only [Finsupp.sum, map_sum]
      apply Ideal.sum_mem
      intro z _
      have hz : b (s (v y) z • z) = algebraMap R S (s (v y) z) • b z :=
        (b.map_smul _ _).trans (algebraMap_smul S _ _).symm
      rw [hz, l.map_smul, smul_eq_mul, mul_comm]
      have hc : s (v y) z ∈ coefficientSpan v :=
        Ideal.subset_span ⟨y, (Finsupp.lapply z).comp s, rfl⟩
      exact Ideal.mul_mem_left J _ (Ideal.mem_map_of_mem (algebraMap R S) hc)
    obtain ⟨u, hu⟩ := IsLocalization.map_units S d
    rw [hscale.symm, ← hu] at hmem
    have hcancel := Ideal.mul_mem_left J (↑u⁻¹ : S) hmem
    change l (w x) ∈ J
    rwa [← mul_assoc, u.inv_mul, one_mul] at hcancel

open Scheme.Modules in
private theorem line_isQuasicoherent {Y : Scheme.{0}} {L : Y.Modules}
    (hL : f5_IsLocallyFreeOfRank 1 L) : L.IsQuasicoherent := by
  classical
  choose U hx he using hL
  have htop : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  letI (x : Y) : (L.over (U x)).IsQuasicoherent := by
    let e := (overFunctorEquiv (U x)).app L ≪≫ (he x).some ≪≫
      coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit (U x).toScheme.ringCatSheaf)
    let F := (overEquiv (U x)).inverse
    let t := (U x).sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf
    let R := Y.ringCatSheaf.over (U x)
    let f : SheafOfModules.free (R := R) (Fin 1) ≅ SheafOfModules.unit R :=
      coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit R)
    let ei := (overEquiv (U x)).unitIso.app (L.over (U x)) ≪≫ F.mapIso e ≪≫ t ≪≫ f.symm
    exact (SheafOfModules.isQuasicoherent R).prop_of_iso ei.symm
      (inferInstanceAs ((SheafOfModules.free (R := R) (Fin 1)).IsQuasicoherent))
  apply SheafOfModules.IsQuasicoherent.of_coversTop L U
  rw [Opens.coversTop_iff]
  exact htop

open Scheme.Modules in
private def line_restrictUnitIso {Y : Scheme.{0}} {L : Y.Modules}
    {V W : Y.Opens} (h : V ≤ W)
    (e : L.restrict W.ι ≅ SheafOfModules.free (Fin 1)) :
    L.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf :=
  (f5sheaf_restrictNest h).app L ≪≫
    (restrictFunctor (Y.homOfLE h)).mapIso
      (e ≪≫ coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit W.toScheme.ringCatSheaf)) ≪≫
    restrictUnitIso (Y.homOfLE h)

open Scheme.Modules in
private def line_sectionEquiv_image {X Y : Scheme.{0}} {L : Y.Modules}
    (u : X ⟶ Y) [IsOpenImmersion u]
    (e : L.restrict u ≅ SheafOfModules.unit X.ringCatSheaf) (V : X.Opens) :
    Γ(L, u ''ᵁ V) ≃ₗ[Γ(Y, u ''ᵁ V)] Γ(Y, u ''ᵁ V) := by
  let t := (L.restrictAppIso u V).inv
  let l : Γ(L.restrict u, V) →ₗ[Γ(X, V)] Γ(X, V) := sectionLinearMap e.hom V
  let r := (u.appIso V).inv
  let g := r.hom.toAddMonoidHom.comp (l.toAddMonoidHom.comp t.hom)
  refine LinearEquiv.ofBijective
    { toAddHom := g.toAddHom
      map_smul' := fun a x => ?_ } ?_
  · have ht := congrArg (fun k : Γ(L, u ''ᵁ V) ⟶ Γ(L.restrict u, V) => k x)
      (L.smul_restrictAppIso_inv u V a)
    change t (a • x) = (u.appIso V).hom a • t x at ht
    change r (l (t (a • x))) = a • r (l (t x))
    rw [ht, l.map_smul]
    change r ((u.appIso V).hom a * l (t x)) = a * r (l (t x))
    exact (r.hom.map_mul _ _).trans
      (congrArg (fun b => b * r (l (t x))) (Iso.hom_inv_id_apply (u.appIso V) a))
  · change Function.Bijective (fun x => r (l (t x)))
    let E := SheafOfModules.evaluation X.ringCatSheaf (Opposite.op V)
    have hl : Function.Bijective l := by
      change Function.Bijective ((E.mapIso e).hom)
      exact ConcreteCategory.bijective_of_isIso (E.mapIso e).hom
    exact (ConcreteCategory.bijective_of_isIso r).comp
      (hl.comp (ConcreteCategory.bijective_of_isIso t))

private theorem line_sections_nonempty_equiv {Y : Scheme.{0}} {L : Y.Modules}
    (V : Y.Opens) (e : L.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf) :
    Nonempty (Γ(L, V) ≃ₗ[Γ(Y, V)] Γ(Y, V)) := by
  have he : Nonempty (Γ(L, V.ι ''ᵁ ⊤) ≃ₗ[Γ(Y, V.ι ''ᵁ ⊤)] Γ(Y, V.ι ''ᵁ ⊤)) :=
    ⟨line_sectionEquiv_image V.ι e ⊤⟩
  rwa [V.ι.image_top_eq_opensRange, V.opensRange_ι] at he

open Scheme.Modules in
private theorem line_sections_projective {Y : Scheme.{0}} {L : Y.Modules}
    (hL : f5_IsLocallyFreeOfRank 1 L) (U : Y.affineOpens) :
    Module.Projective Γ(Y, U) Γ(L, U.1) := by
  classical
  letI := line_isQuasicoherent hL
  let R : CommRingCat := Γ(Y, U)
  let s : Set R := {f | Nonempty (Γ(L, Y.basicOpen f) ≃ₗ[Γ(Y, Y.basicOpen f)]
      Γ(Y, Y.basicOpen f))}
  have hs : Ideal.span s = ⊤ := by
    apply U.2.iSup_basicOpen_eq_self_iff.mp
    apply le_antisymm
    · exact iSup_le fun f => Y.basicOpen_le f.1
    · intro x hx
      obtain ⟨W, hxW, e⟩ := hL x
      obtain ⟨f, hf, hxf⟩ := U.2.exists_basicOpen_le ⟨x, hxW⟩ hx
      exact TopologicalSpace.Opens.mem_iSup.mpr
        ⟨⟨f, line_sections_nonempty_equiv _ (line_restrictUnitIso hf e.some)⟩, hxf⟩
  let S (f : s) : CommRingCat := Γ(Y, Y.basicOpen f.1)
  let σ (f : s) : R →+* S f :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le f.1)).op).hom
  let (f : s) : Algebra R (S f) := (σ f).toAlgebra
  let B (f : s) : ModuleCat (S f) := ModuleCat.of (S f) Γ(L, Y.basicOpen f.1)
  let (f : s) : Module R (B f) := Module.compHom (B f) (σ f)
  have (f : s) : IsScalarTower R (S f) (B f) := IsScalarTower.of_compHom R (S f) (B f)
  have (f : s) : IsLocalization.Away f.1 (S f) := U.2.isLocalization_basicOpen f.1
  let b (f : s) : Γ(L, U.1) →ₗ[R] B f :=
    (L.val.map (homOfLE (Y.basicOpen_le f.1)).op).hom
  have (f : s) : IsLocalizedModule.Away f.1 (b f) :=
    isLocalizedModule_basicOpen_of_isQuasicoherent_of_qcqs L
      U.2.isCompact U.2.isQuasiSeparated f.1
  haveI : Module.FinitePresentation R Γ(L, U.1) :=
    Module.FinitePresentation.of_localizationSpan' s hs (Rₚ := fun f => S f) (Mₚ := fun f => B f) b
      fun f => Module.FinitePresentation.of_equiv f.2.some.symm
  haveI : Module.Flat R Γ(L, U.1) := by
    apply Module.flat_of_isLocalized_span R Γ(L, U.1) s hs (fun f => B f) b
    intro f
    haveI : Module.Flat R (S f) := IsLocalization.flat (S f) (Submonoid.powers f.1)
    haveI : Module.Flat (S f) (B f) := (Module.Flat.equiv_iff f.2.some).mpr inferInstance
    exact Module.Flat.trans R (S f) (B f)
  exact Module.Flat.projective_of_finitePresentation

open Scheme.Modules in
private theorem coefficientSpan_basicOpen {Y : Scheme.{0}} {K L : Y.Modules}
    [K.IsQuasicoherent] [L.IsQuasicoherent] (v : K ⟶ L)
    (U : Y.affineOpens) (f : Γ(Y, U)) [Module.Projective Γ(Y, U) Γ(L, U.1)] :
    (coefficientSpan (sectionLinearMap v U.1)).map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom =
      coefficientSpan (sectionLinearMap v (Y.basicOpen f)) := by
  let R : CommRingCat := Γ(Y, U)
  let S : CommRingCat := Γ(Y, Y.basicOpen f)
  let σ : R →+* S := (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom
  letI : Algebra R S := σ.toAlgebra
  let A : ModuleCat S := ModuleCat.of S Γ(K, Y.basicOpen f)
  let B : ModuleCat S := ModuleCat.of S Γ(L, Y.basicOpen f)
  letI : Module R A := Module.compHom A σ
  letI : Module R B := Module.compHom B σ
  haveI : IsScalarTower R S A := IsScalarTower.of_compHom R S A
  haveI : IsScalarTower R S B := IsScalarTower.of_compHom R S B
  haveI : IsLocalization.Away f S := U.2.isLocalization_basicOpen f
  let a : Γ(K, U.1) →ₗ[R] A := (K.val.map (homOfLE (Y.basicOpen_le f)).op).hom
  let b : Γ(L, U.1) →ₗ[R] B := (L.val.map (homOfLE (Y.basicOpen_le f)).op).hom
  haveI : IsLocalizedModule.Away f a :=
    isLocalizedModule_basicOpen_of_isQuasicoherent_of_qcqs K U.2.isCompact U.2.isQuasiSeparated f
  haveI : IsLocalizedModule.Away f b :=
    isLocalizedModule_basicOpen_of_isQuasicoherent_of_qcqs L U.2.isCompact U.2.isQuasiSeparated f
  exact map_coefficientSpan (Submonoid.powers f) a b (sectionLinearMap v U.1)
    (sectionLinearMap v (Y.basicOpen f)) fun x =>
      (f5sheaf_hom_naturality_apply v (homOfLE (Y.basicOpen_le f)) x).symm

theorem coefficientIdealOfModuleMap_ideal_aux
    {Y : Scheme.{0}} {K L : Y.Modules} (v : K ⟶ L)
    (hK : K.IsQuasicoherent) (hL : f5_IsLocallyFreeOfRank 1 L) (U : Y.affineOpens) :
    (coefficientIdealOfModuleMap v).ideal U =
      Ideal.span {a : Γ(Y, U) | ∃ (s : Γ(K, U.1)) (l : Γ(L, U.1) →ₗ[Γ(Y, U)] Γ(Y, U)),
      a = l (v.val.app (Opposite.op U.1) s)} := by
  letI := hK
  letI := line_isQuasicoherent hL
  let J : Y.IdealSheafData :=
    { ideal := fun V => coefficientSpan (sectionLinearMap v V.1)
      map_ideal_basicOpen := fun V f => by
        letI := line_sections_projective hL V
        exact coefficientSpan_basicOpen v V f }
  change (Scheme.IdealSheafData.ofIdeals J.ideal).ideal U = J.ideal U
  rw [Scheme.IdealSheafData.ofIdeals_ideal]

#print axioms coefficientIdealOfModuleMap_ideal_aux

private theorem evaluatedKernel_factors {Y T : Scheme.{0}} (p : Y ⟶ T)
    {M F : Y.Modules} (r : M ⟶ F) :
    let P := Scheme.Modules.pullback p
    let R := Scheme.Modules.pushforward p
    let adj := Scheme.Modules.pullbackPushforwardAdjunction p
    Epi (adj.counit.app (kernel r)) →
    ∃ e : P.obj (kernel (R.map r)) ⟶ kernel r, Epi e ∧
      P.map (kernel.ι (R.map r)) ≫ adj.counit.app M = e ≫ kernel.ι r := by
  dsimp only
  intro hgen
  let P := Scheme.Modules.pullback p
  let R := Scheme.Modules.pushforward p
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  let k := PreservesKernel.iso R r
  refine ⟨P.map k.inv ≫ adj.counit.app (kernel r), inferInstance, ?_⟩
  have hn : P.map (R.map (kernel.ι r)) ≫ adj.counit.app M =
      adj.counit.app (kernel r) ≫ kernel.ι r :=
    adj.counit.naturality (kernel.ι r)
  have hk : k.inv ≫ R.map (kernel.ι r) = kernel.ι (R.map r) :=
    PreservesKernel.iso_inv_ι R r
  calc
    _ = P.map (k.inv ≫ R.map (kernel.ι r)) ≫ adj.counit.app M := by rw [hk]
    _ = (P.map k.inv ≫ adj.counit.app (kernel r)) ≫ kernel.ι r := by
      rw [P.map_comp, Category.assoc, hn, ← Category.assoc]

private theorem coefficientSpan_eq_of_range {R A A' B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [AddCommGroup B] [Module R B] (v : A →ₗ[R] B) (w : A' →ₗ[R] B)
    (h : LinearMap.range v = LinearMap.range w) : coefficientSpan v = coefficientSpan w := by
  have le_of_le {C D : Type} [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
      (m : C →ₗ[R] B) (n : D →ₗ[R] B) (hle : LinearMap.range m ≤ LinearMap.range n) :
      coefficientSpan m ≤ coefficientSpan n := by
    apply Ideal.span_le.mpr
    rintro _ ⟨x, l, rfl⟩
    obtain ⟨y, hy⟩ := hle (LinearMap.mem_range_self m x)
    exact Ideal.subset_span ⟨y, l, congrArg l hy.symm⟩
  exact (le_of_le v w h.le).antisymm (le_of_le w v h.ge)

private theorem coefficientSpan_eq_of_line {R A B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (v : A →ₗ[R] B) (e : B ≃ₗ[R] R) (J : Ideal R)
    (h : ∀ z : B, z ∈ LinearMap.range v ↔ e z ∈ J) : coefficientSpan v = J := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, l, rfl⟩
    have hz : v x = e (v x) • e.symm 1 := by
      apply e.injective
      rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
    rw [congrArg l hz, map_smul, smul_eq_mul, mul_comm]
    exact Ideal.mul_mem_left J _ ((h _).mp (LinearMap.mem_range_self v x))
  · intro a ha
    have hz := (h (e.symm a)).mpr (by simpa only [e.apply_symm_apply] using ha)
    obtain ⟨x, hx⟩ := hz
    exact Ideal.subset_span ⟨x, e.toLinearMap, by change a = e (v x); rw [hx, e.apply_symm_apply]⟩

open Scheme.Modules in
private theorem mem_range_kernel_app {Y : Scheme.{0}} {M N : Y.Modules}
    (r : M ⟶ N) (U : Y.Opens) (z : Γ(M, U)) :
    z ∈ LinearMap.range (sectionLinearMap (kernel.ι r) U) ↔ r.app U z = 0 := by
  let E := toPresheafOfModules Y ⋙
    PresheafOfModules.evaluation Y.ringCatSheaf.obj (Opposite.op U)
  haveI : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let k := PreservesKernel.iso E r ≪≫ ModuleCat.kernelIsoKer (E.map r)
  have hk : k.hom ≫ ModuleCat.ofHom (E.map r).hom.ker.subtype = E.map (kernel.ι r) := by
    simp only [k, Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  constructor
  · rintro ⟨x, rfl⟩
    have hx := congrArg (fun a : E.obj (kernel r) ⟶ E.obj M => a.hom x) hk
    change (k.hom x).val = sectionLinearMap (kernel.ι r) U x at hx
    rw [← hx]
    exact (k.hom x).property
  · intro hz
    let y : (E.map r).hom.ker := ⟨z, hz⟩
    refine ⟨k.inv y, ?_⟩
    have hy : k.hom (k.inv y) = y := ConcreteCategory.congr_hom k.inv_hom_id y
    exact (ConcreteCategory.congr_hom hk (k.inv y)).symm.trans (congrArg Subtype.val hy)

open Scheme.Modules in
private theorem lineRestriction_coefficients_image {X Y : Scheme.{0}} (I : Y.IdealSheafData)
    (M : Y.Modules) (u : X ⟶ Y) [IsOpenImmersion u]
    (e : M.restrict u ≅ SheafOfModules.unit X.ringCatSheaf) (V : X.affineOpens) :
    let r := (pullbackPushforwardAdjunction I.subschemeι).unit.app M
    let W : Y.affineOpens := ⟨u ''ᵁ V.1, V.2.image_of_isOpenImmersion u⟩
    coefficientSpan (sectionLinearMap (kernel.ι r) W.1) = I.ideal W := by
  dsimp only
  let r := (pullbackPushforwardAdjunction I.subschemeι).unit.app M
  let W : Y.affineOpens := ⟨u ''ᵁ V.1, V.2.image_of_isOpenImmersion u⟩
  let f := pullback.fst u I.subschemeι
  let g := pullback.snd u I.subschemeι
  have sq : IsPullback f g u I.subschemeι := IsPullback.of_hasPullback _ _
  obtain ⟨c, hc⟩ := ((restrict_unit_quotIso sq M).comp_left e.inv).trans
    (unit_of_trivialization f e)
  let E := line_sectionEquiv_image u e V.1
  apply coefficientSpan_eq_of_line _ E
  intro z
  rw [mem_range_kernel_app]
  let t := (M.restrictAppIso u V.1).inv
  let x : Γ(X, V.1) := e.hom.app V.1 (t z)
  have hx : e.inv.app V.1 x = t z := by
    exact ConcreteCategory.congr_hom (congrArg (fun k => Hom.app k V.1) e.hom_inv_id) (t z)
  have hh := ConcreteCategory.congr_hom (congrArg (fun k => Hom.app k V.1) hc) x
  change c.hom.app V.1 (((restrictFunctor u).map r).app V.1 (e.inv.app V.1 x)) =
    f.app V.1 x at hh
  rw [hx] at hh
  change c.hom.app V.1 (r.app W.1 z) = f.app V.1 x at hh
  have hzero : r.app W.1 z = 0 ↔ f.app V.1 x = 0 := by
    rw [← hh]
    have hi : Function.LeftInverse (c.inv.app V.1) (c.hom.app V.1) := fun y =>
      ConcreteCategory.congr_hom (congrArg (fun k => Hom.app k V.1) c.hom_inv_id) y
    exact (map_eq_zero_iff (c.hom.app V.1).hom hi.injective).symm
  haveI : QuasiCompact f := MorphismProperty.of_isPullback sq.flip inferInstance
  have hker := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion I.subschemeι f g u sq V
  rw [I.ker_subschemeι, Scheme.Hom.ker_apply] at hker
  let A : CommRingCat := Γ(X, V.1)
  let B : CommRingCat := Γ(Y, W.1)
  let C : CommRingCat := Γ(_, f ⁻¹ᵁ V.1)
  let α : A →+* B := (u.appIso V.1).inv.hom
  let β : A →+* C := (f.app V.1).hom
  change RingHom.ker β = (I.ideal W).comap α at hker
  have hm : x ∈ RingHom.ker β ↔ α x ∈ I.ideal W :=
    Iff.of_eq (congrArg (fun J : Ideal A => x ∈ J) hker)
  have hz : x ∈ RingHom.ker β ↔ β x = 0 :=
    RingHom.mem_ker (R := A) (S := C) (f := β) (r := x)
  exact hzero.trans (hz.symm.trans hm)

open Scheme.Modules Scheme.Modules.AffinePullbackQuasicoherent in
private theorem closedPullback_isQuasicoherent {X Y : Scheme.{0}} (p : X ⟶ Y)
    [IsClosedImmersion p] (M : Y.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pullback p).obj M).IsQuasicoherent := by
  let N := (Scheme.Modules.pullback p).obj M
  let q : N.QuasicoherentData :=
    { I := Y.affineOpens
      X := fun U => p ⁻¹ᵁ U.1
      coversTop := by
        rw [Opens.coversTop_iff]
        exact Scheme.Hom.iSup_preimage_eq_top p (iSup_affineOpens_eq_top Y)
      presentation := fun U => by
        let V := p ⁻¹ᵁ U.1
        have hV : IsAffineOpen V := U.2.preimage p
        let M₀ := (Scheme.Modules.pullback U.2.fromSpec).obj M
        letI : M₀.IsQuasicoherent :=
          BaseChange.affineChartPullback_quasicoherent M U.1 U.2
        let M₁ := (Scheme.Modules.pullback (Spec.map (p.app U.1))).obj M₀
        letI : M₁.IsQuasicoherent :=
          affineSpecPullback_isQuasicoherent Γ(Y, U.1) Γ(X, V) (p.app U.1) M₀
        let e := BaseChange.affineChartPullbackIso p M U.1 U.2 hV
        let e' := ((restrictFunctorIsoPullback hV.fromSpec).app N) ≪≫ e
        letI : (N.restrict hV.fromSpec).IsQuasicoherent :=
          (SheafOfModules.isQuasicoherent (Spec Γ(X, V)).ringCatSheaf).prop_of_iso
            ((sheafOfModulesEquivalence (Spec Γ(X, V))).functor.mapIso e'.symm)
            (inferInstanceAs M₁.IsQuasicoherent)
        exact pullbackPresentationOfAffineRestriction N V hV
          (pullbackPresentationOfSpec (N.restrict hV.fromSpec)) }
  exact q.isQuasicoherent

theorem hilbertIdealOfSectionQuotient_recover_aux
    {Y T : Scheme.{0}} (p : Y ⟶ T) (I : Y.IdealSheafData) (M : Y.Modules)
    (hM : f5_IsLocallyFreeOfRank 1 M) :
    let r := (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app M
    let q := (Scheme.Modules.pushforward p).map r
    ((Scheme.Modules.pullback p).obj (kernel q)).IsQuasicoherent →
      Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel r)) →
      hilbertIdealOfSectionQuotient p q = I := by
  dsimp only
  intro hsrc hgen
  let r := (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app M
  let q := (Scheme.Modules.pushforward p).map r
  let v := (Scheme.Modules.pullback p).map (kernel.ι q) ≫
    (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app M
  obtain ⟨e, he, hv⟩ := evaluatedKernel_factors p r hgen
  letI := hsrc
  letI : M.IsQuasicoherent := line_isQuasicoherent hM
  let N := (Scheme.Modules.pullback I.subschemeι).obj M
  letI : N.IsQuasicoherent := closedPullback_isQuasicoherent I.subschemeι M
  letI : IsAffineHom I.subschemeι := inferInstance
  letI : ((Scheme.Modules.pushforward I.subschemeι).obj N).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_affinePushforward I.subschemeι N
  letI : (kernel r).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_kernel (M := M)
      (N := (Scheme.Modules.pushforward I.subschemeι).obj N) r
  letI := he
  classical
  let ι := {U : Y.affineOpens // Nonempty
    (M.restrict U.1.ι ≅ SheafOfModules.unit U.1.toScheme.ringCatSheaf)}
  let U : ι → Y.affineOpens := Subtype.val
  have hcover : (⨆ j, (U j).1) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨V, hxV, ht⟩ := hM x
    obtain ⟨_, ⟨W : Y.Opens, hW, rfl⟩, hxW, hWV⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨⟨W, hW⟩, ⟨line_restrictUnitIso hWV ht.some⟩⟩, hxW⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U hcover
  intro j
  let W := U j
  change (coefficientIdealOfModuleMap v).ideal W = I.ideal W
  rw [coefficientIdealOfModuleMap_ideal_aux v hsrc hM W]
  change coefficientSpan (sectionLinearMap v W.1) = I.ideal W
  have hsur := Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen e W.1 W.2
  have hrange : LinearMap.range (sectionLinearMap v W.1) =
      LinearMap.range (sectionLinearMap (kernel.ι r) W.1) := by
    ext z
    change (∃ x, v.app W.1 x = z) ↔ (∃ x, (kernel.ι r).app W.1 x = z)
    have hw (x : Γ((Scheme.Modules.pullback p).obj (kernel q), W.1)) :
        v.app W.1 x = (kernel.ι r).app W.1 (e.app W.1 x) :=
      ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k W.1) hv) x
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨e.app W.1 x, (hw x).symm.trans hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hsur x
      exact ⟨y, (hw y).trans ((congrArg ((kernel.ι r).app W.1) hy).trans hx)⟩
  rw [coefficientSpan_eq_of_range _ _ hrange]
  haveI : IsAffine W.1.toScheme := W.2
  let V : W.1.toScheme.affineOpens := ⟨⊤, isAffineOpen_top W.1.toScheme⟩
  let W' : Y.affineOpens := ⟨W.1.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion W.1.ι⟩
  have hW : W' = W :=
    Subtype.ext (W.1.ι.image_top_eq_opensRange.trans W.1.opensRange_ι)
  have hlocal : coefficientSpan (sectionLinearMap (kernel.ι r) W'.1) = I.ideal W' :=
    lineRestriction_coefficients_image I M W.1.ι j.2.some V
  exact hW ▸ hlocal

#print axioms hilbertIdealOfSectionQuotient_recover_aux

end HodgeLean.Foundations.Library.Hilbert
