module

public import HodgeLean.Foundations.Library.Hilbert.FittingRankLocus
public import HodgeLean.Foundations.Algebraic.GrassmannianSheafFree
import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensorProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningCoherence
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentification
import HodgeLean.Ported.Hironaka.Scheme.Modules.Sections
import Mathlib.RingTheory.Localization.Free
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.Modules
open HodgeLean.Foundations.Algebraic
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert.FittingRankWindowProofs

open Fitting
open BaseChange.PushforwardBaseChangeChartTensorProofs (chartTensorEquiv)

private def affineRestrictionFreeEquiv {X : Scheme.{0}} (M : X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U) {r : ℕ}
    (e : M.restrict U.ι ≅ SheafOfModules.free (Fin r)) :
    Γ(M, U) ≃ₗ[Γ(X, U)] (Fin r → Γ(X, U)) := by
  let A := Γ(X, U)
  let i := hU.isoSpec.inv
  have hi : i ≫ U.ι = hU.fromSpec := rfl
  let eSpec : M.restrict hU.fromSpec ≅ f5sheaf_free (Spec A) (Fin r) :=
    (restrictFunctorCongr hi).symm.app M ≪≫ (restrictFunctorComp i U.ι).app M ≪≫
      (restrictFunctorIsoPullback i).app (M.restrict U.ι) ≪≫
      (Scheme.Modules.pullback i).mapIso e ≪≫ f5_pullbackFreeIso i (Fin r)
  let eSections := (moduleSpecΓFunctor (R := A)).mapIso
    (eSpec ≪≫ (tildeFinsupp (Fin r)).symm)
  exact (M.topSectionsEquiv hU).trans
    (eSections.toLinearEquiv.trans
      (((tilde.toTildeΓNatIso (R := A)).symm.app (ModuleCat.of A (Fin r →₀ A))).toLinearEquiv.trans
        (Finsupp.linearEquivFunOnFinite A A (Fin r))))

private def affineRestrictionFreeOfEquiv {X : Scheme.{0}} (M : X.Modules)
    [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {r : ℕ}
    (b : Γ(M, U) ≃ₗ[Γ(X, U)] (Fin r → Γ(X, U))) :
    M.restrict U.ι ≅ SheafOfModules.free (Fin r) := by
  let A := Γ(X, U)
  let i := hU.isoSpec.inv
  let j := hU.isoSpec.hom
  have hi : i ≫ U.ι = hU.fromSpec := rfl
  letI : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let M₀ := M.restrict hU.fromSpec
  let b₀ := (M.topSectionsEquiv hU).symm.trans (b.trans
    (Finsupp.linearEquivFunOnFinite A A (Fin r)).symm)
  let e₀ : M₀ ≅ f5sheaf_free (Spec A) (Fin r) :=
    (asIso M₀.fromTildeΓ).symm ≪≫ (tilde.functor A).mapIso b₀.toModuleIso ≪≫ tildeFinsupp (Fin r)
  let eSource : (Scheme.Modules.pullback i).obj (M.restrict U.ι) ≅ M₀ :=
    (restrictFunctorIsoPullback i).symm.app (M.restrict U.ι) ≪≫
      (restrictFunctorComp i U.ι).symm.app M ≪≫ (restrictFunctorCongr hi).app M
  let eId : (Scheme.Modules.pullback j).obj
      ((Scheme.Modules.pullback i).obj (M.restrict U.ι)) ≅ M.restrict U.ι :=
    (pullbackComp j i).app _ ≪≫ (pullbackCongr hU.isoSpec.hom_inv_id).app _ ≪≫ (pullbackId _).app _
  exact eId.symm ≪≫ (Scheme.Modules.pullback j).mapIso (eSource ≪≫ e₀) ≪≫
    f5_pullbackFreeIso j (Fin r)

set_option maxHeartbeats 400000 in
private theorem fittingSheaves_of_locallyFree {X : Scheme.{0}} (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] {r : ℕ} (hr : f5_IsLocallyFreeOfRank r M) :
    (∀ k < r, fittingIdealSheaf M k = ⊥) ∧ fittingIdealSheaf M r = ⊤ := by
  classical
  have hchart (x : X) :
      ∃ U : X.affineOpens, x ∈ U.1 ∧ Nonempty (Γ(M, U.1) ≃ₗ[Γ(X, U.1)] (Fin r → Γ(X, U.1))) := by
    obtain ⟨W, hxW, ⟨e⟩⟩ := hr x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW : U ≤ W⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
    let V : X.Opens := U
    let i := X.homOfLE hUW
    have hi : i ≫ W.ι = V.ι := X.homOfLE_ι hUW
    let eU : M.restrict V.ι ≅ SheafOfModules.free (Fin r) :=
      (restrictFunctorCongr hi).symm.app M ≪≫ (restrictFunctorComp i W.ι).app M ≪≫
        (restrictFunctorIsoPullback i).app (M.restrict W.ι) ≪≫
        (Scheme.Modules.pullback i).mapIso e ≪≫ f5_pullbackFreeIso i (Fin r)
    exact ⟨⟨U, hU⟩, hxU, ⟨affineRestrictionFreeEquiv M hU eU⟩⟩
  choose U hxU he using hchart
  have hcover : ⨆ x, (U x).1 = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hxU x⟩
  have hrank (x : X) :
      letI := moduleFinite_sections M (U x)
      IsFittingRank Γ(X, (U x).1) Γ(M, (U x).1) r := by
    letI := moduleFinite_sections M (U x)
    exact isFittingRank_of_linearEquiv (he x).some
  refine ⟨fun k hk => Scheme.IdealSheafData.ext_of_iSup_eq_top U hcover ?_,
    Scheme.IdealSheafData.ext_of_iSup_eq_top U hcover ?_⟩
  · intro x
    exact (hrank x).1 k hk
  · intro x
    exact (hrank x).2

set_option maxHeartbeats 400000 in
private theorem locallyFree_near_of_sectionRank {X : Scheme.{0}} (M : X.Modules)
    [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    [Module.FinitePresentation Γ(X, U) Γ(M, U)] {r : ℕ}
    (h : IsFittingRank Γ(X, U) Γ(M, U) r) {x : X} (hx : x ∈ U) :
    ∃ V : X.Opens, x ∈ V ∧ Nonempty (M.restrict V.ι ≅ SheafOfModules.free (Fin r)) := by
  let R := Γ(X, U)
  let N := Γ(M, U)
  let p := hU.primeIdealOf ⟨x, hx⟩
  obtain ⟨e⟩ := (isFittingRank_iff_localization r).1 h p.asIdeal
  let E := (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl N).trans e
  let b := (Pi.basisFun (Localization.AtPrime p.asIdeal) (Fin r)).map E.symm
  obtain ⟨a, ha, b', _⟩ :=
    Module.FinitePresentation.exists_basis_localizedModule_powers
      p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl N)
      (Localization.AtPrime p.asIdeal) b
  let V := X.basicOpen a
  let B := Γ(X, V)
  let N' := Γ(M, V)
  have hxV : x ∈ V := by
    have hpx : hU.fromSpec p = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
    exact hpx ▸ (fromSpec_mem_basicOpen_iff hU p a).2 ha
  let l := X.basicOpen_le a
  letI : Algebra R B := (X.presheaf.map (homOfLE l).op).hom.toAlgebra
  letI : Module R N' := Module.compHom N' (algebraMap R B)
  letI : IsScalarTower R B N' := IsScalarTower.of_compHom _ _ _
  letI : IsLocalization.Away a B := hU.isLocalization_basicOpen a
  letI : IsLocalizedModule (Submonoid.powers a) (M.resₗ l) :=
    M.isLocalizedModule_resₗ_basicOpen hU a
  let eB := IsLocalization.algEquiv (Submonoid.powers a) (Localization.Away a) B
  letI : Module (Localization.Away a) N' := Module.compHom N' eB.toRingEquiv.toRingHom
  have hc : eB.toRingEquiv.toRingHom.comp (algebraMap R (Localization.Away a)) = algebraMap R B :=
    RingHom.ext eB.commutes
  letI : IsScalarTower R (Localization.Away a) N' :=
    IsScalarTower.of_algebraMap_smul fun c z => congrArg (fun d : B => d • z) (DFunLike.congr_fun hc c)
  let eN := (IsLocalizedModule.iso (Submonoid.powers a) (M.resₗ l)).extendScalarsOfIsLocalization
    (Submonoid.powers a) (Localization.Away a)
  let bV := (b'.map eN).mapCoeffs eB.toRingEquiv (fun _ _ => rfl)
  exact ⟨V, hxV, ⟨affineRestrictionFreeOfEquiv M (hU.basicOpen a) bV.equivFun⟩⟩

set_option maxHeartbeats 400000 in
/-- The Fitting rank condition on tensor coordinates agrees with local freeness of the actual
pulled-back sheaf. Finite presentation on test charts comes from the Noetherian source charts. -/
theorem pullbackRank_iff {S T : Scheme.{0}} [IsLocallyNoetherian S] (g : T ⟶ S)
    (M : S.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (r : ℕ) :
    IsPullbackLocallyFreeOfRank M g r ↔ f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback g).obj M) := by
  let N := (Scheme.Modules.pullback g).obj M
  letI : N.IsQuasicoherent := HilbertFibreIdentificationProofs.pullback_isQuasicoherent g M
  letI : N.IsFiniteType := pullback_isFiniteType_of_isQuasicoherent g M
  rw [isPullbackLocallyFreeOfRank_iff]
  constructor
  · intro h x
    obtain ⟨_, ⟨U, hU, rfl⟩, hgx, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hx, hVU : V ≤ g ⁻¹ᵁ U⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open hgx (g ⁻¹ᵁ U).isOpen
    letI : Algebra Γ(S, U) Γ(T, V) := (g.appLE U V hVU).hom.toAlgebra
    letI : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    letI := moduleFinite_sections M ⟨U, hU⟩
    letI := Module.finitePresentation_of_finite Γ(S, U) Γ(M, U)
    let e := chartTensorEquiv g M U hU V hV hVU
    letI := Module.FinitePresentation.of_equiv e
    exact locallyFree_near_of_sectionRank N hV ((isFittingRank_congr e r).1 (h ⟨U, hU⟩ ⟨V, hV⟩ hVU)) hx
  · intro h U V hVU
    obtain ⟨hbot, htop⟩ := fittingSheaves_of_locallyFree N h
    letI : Algebra Γ(S, U.1) Γ(T, V.1) := (g.appLE U.1 V.1 hVU).hom.toAlgebra
    letI := moduleFinite_sections M U
    letI := moduleFinite_sections N V
    have hrank : IsFittingRank Γ(T, V.1) Γ(N, V.1) r := by
      refine ⟨fun k hk => ?_, ?_⟩
      · change (fittingIdealSheaf N k).ideal V = ⊥
        rw [hbot k hk]
        rfl
      · change (fittingIdealSheaf N r).ideal V = ⊤
        rw [htop]
        rfl
    exact (isFittingRank_congr (chartTensorEquiv g M U.1 U.2 V.1 V.2 hVU) r).2 hrank

/-- A finite intersection of open-and-kernel conditions is represented by the corresponding
intersection of opens and sum of ideal sheaves. -/
theorem existsUnique_lift_intersection {S : Scheme.{0}} {ι : Type} [Finite ι]
    (U : ι → S.Opens) (K : ι → S.IdealSheafData) {T : Scheme.{0}} (g : T ⟶ S) :
    let V := ⨅ i, U i
    let I := (⨆ i, K i).comap V.ι
    (∃! h : T ⟶ I.subscheme, h ≫ I.subschemeι ≫ V.ι = g) ↔
      ∀ i, (∀ x : T, g x ∈ U i) ∧ K i ≤ g.ker := by
  intro V I
  constructor
  · rintro ⟨h, rfl, -⟩ i
    refine ⟨fun x => ?_, ?_⟩
    · apply (iInf_le U i : V ≤ U i)
      rw [← Category.assoc, Scheme.Hom.comp_apply]
      exact (h ≫ I.subschemeι) x |>.property
    · have hI : I ≤ (h ≫ I.subschemeι).ker :=
        (exists_lift_subschemeι_iff I _).1 ⟨h, rfl⟩
      have hK := (Scheme.IdealSheafData.le_map_iff_comap_le).2 hI
      rw [Scheme.IdealSheafData.map_ker, Category.assoc] at hK
      exact (le_iSup K i).trans hK
  · intro h
    have hRange : Set.range g ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      change g x ∈ ((⨅ i, U i : S.Opens) : Set S)
      rw [Opens.coe_iInf, Set.mem_iInter]
      exact fun i => (h i).1 x
    let k := IsOpenImmersion.lift V.ι g hRange
    have hk : k ≫ V.ι = g := IsOpenImmersion.lift_fac V.ι g hRange
    have hI : I ≤ k.ker := by
      apply Scheme.IdealSheafData.le_map_iff_comap_le.1
      rw [Scheme.IdealSheafData.map_ker, hk, iSup_le_iff]
      exact fun i => (h i).2
    obtain ⟨f, hf⟩ := (exists_lift_subschemeι_iff I _).2 hI
    have hf' : f ≫ I.subschemeι ≫ V.ι = g := by rw [← Category.assoc, hf, hk]
    exact ⟨f, hf', fun f' hf'' => (cancel_mono (I.subschemeι ≫ V.ι)).1 (hf''.trans hf'.symm)⟩

/-- Finite simultaneous rank conditions, including ranks with no natural-number value, give
a closed subscheme of an open. The empty test scheme always has a unique lift. -/
theorem finiteRankConditions_factor {S : Scheme.{0}} [IsLocallyNoetherian S]
    {ι : Type} [Finite ι] (M : ι → S.Modules)
    (hqc : ∀ i, (M i).IsQuasicoherent) (hft : ∀ i, (M i).IsFiniteType) (v : ι → ℚ) :
    ∃ (V : S.Opens) (I : V.toScheme.IdealSheafData), ∀ {T : Scheme.{0}} (g : T ⟶ S),
      (∃! h : T ⟶ I.subscheme, h ≫ I.subschemeι ≫ V.ι = g) ↔
        ∀ i, IsEmpty T ∨ ∃ r : ℕ, (r : ℚ) = v i ∧
          f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback g).obj (M i)) := by
  classical
  by_cases hr : ∀ i, ∃ r : ℕ, (r : ℚ) = v i
  · choose r hr using hr
    let U (i : ι) : S.Opens :=
      letI := hqc i
      letI := hft i
      fittingRankOpen (M i) (r i)
    let K (i : ι) : S.IdealSheafData :=
      letI := hqc i
      letI := hft i
      fittingRankIdeal (M i) (r i)
    refine ⟨⨅ i, U i, _, fun g => (existsUnique_lift_intersection U K g).trans ?_⟩
    refine forall_congr' fun i => ?_
    letI := hqc i
    letI := hft i
    refine (exists_lift_fittingRankLocusι_iff (M i) g (r i)).symm.trans
      ((fittingRankLocus_iff_local (M i) g (r i)).trans
        ((pullbackRank_iff g (M i) (r i)).trans ?_))
    constructor
    · exact fun h => Or.inr ⟨r i, hr i, h⟩
    · rintro (h | ⟨s, hs, h⟩)
      · exact fun x => (h.false x).elim
      · obtain rfl : s = r i := by exact_mod_cast hs.trans (hr i).symm
        exact h
  · obtain ⟨i₀, h₀⟩ := not_forall.mp hr
    let U : PUnit.{1} → S.Opens := fun _ => ⊥
    let K : PUnit.{1} → S.IdealSheafData := fun _ => ⊥
    refine ⟨⨅ i, U i, _, fun {T} g => (existsUnique_lift_intersection U K g).trans ?_⟩
    constructor
    · intro h i
      exact Or.inl ⟨fun x => (h PUnit.unit).1 x⟩
    · intro h i
      rcases h i₀ with h | ⟨r, hr, -⟩
      · exact ⟨fun x => (h.false x).elim, bot_le⟩
      · exact (h₀ ⟨r, hr⟩).elim

/-- Restrict a local frame along the inverse image of its trivializing open. -/
theorem locallyFree_pullback {X Y : Scheme.{0}} (g : X ⟶ Y)
    {r : ℕ} {M : Y.Modules} (hM : f5_IsLocallyFreeOfRank r M) :
    f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback g).obj M) := by
  intro x
  obtain ⟨U, hu, ⟨e⟩⟩ := hM (g x)
  let V := g ⁻¹ᵁ U
  let j := g.resLE U V le_rfl
  have w : V.ι ≫ g = j ≫ U.ι := (Scheme.Hom.resLE_comp_ι g le_rfl).symm
  let e₀ := (restrictFunctorIsoPullback U.ι).app M
  refine ⟨V, hu, ⟨?_⟩⟩
  exact (restrictFunctorIsoPullback V.ι).app _ ≪≫
    (pullbackComp V.ι g).app M ≪≫ (pullbackCongr w).app M ≪≫
    ((pullbackComp j U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (e₀.symm ≪≫ e) ≪≫ f5sheaf_pullbackFreeIso j (Fin r)

theorem locallyFree_of_iso {X : Scheme.{0}} {r : ℕ} {M N : X.Modules}
    (e : M ≅ N) (h : f5_IsLocallyFreeOfRank r M) :
    f5_IsLocallyFreeOfRank r N := by
  intro x
  obtain ⟨U, hx, ⟨i⟩⟩ := h x
  exact ⟨U, hx, ⟨(restrictFunctor U.ι).mapIso e.symm ≪≫ i⟩⟩

private theorem idealWindow {S : Scheme.{0}} [CompactSpace S] [IsLocallyNoetherian S]
    (J : ℕ → S.IdealSheafData) (D : ℕ) :
    ∃ E ≥ D, ∀ d ≥ D, J d ≤ ⨆ i : ↥(Finset.Icc D E), J i := by
  classical
  have hnbhd (z : S) : ∃ U : S.affineOpens, z ∈ U.1 := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    exact ⟨⟨U, hU⟩, hzU⟩
  choose U hU using hnbhd
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun z => ((U z).1 : Set S))
    (fun z => (U z).1.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hU x⟩)
  have hcover : ⨆ z : ↥F, (U z).1 = ⊤ := by
    apply top_unique
    intro x _
    have hx := hF (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨z, hz, hx⟩ := hx
    exact Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hx⟩
  have hlocal (z : S) :
      ∃ k : ℕ, ∀ e : ℕ, (J (D + e)).ideal (U z) ≤ partialSups (fun i => (J (D + i)).ideal (U z)) k := by
    let R := Γ(S, (U z).1)
    letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian (U z)
    let f : ℕ → Ideal R := fun i => (J (D + i)).ideal (U z)
    obtain ⟨k, hk⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).2
      inferInstance (partialSups f)
    refine ⟨k, fun e => ?_⟩
    change f e ≤ partialSups f k
    rw [hk (max k e) (le_max_left _ _)]
    exact le_partialSups_of_le f (le_max_right _ _)
  choose k hk using hlocal
  let E := D + F.sup k
  refine ⟨E, Nat.le_add_right _ _, fun d hd => ?_⟩
  apply Scheme.IdealSheafData.le_of_iSup_eq_top (fun z : ↥F => U z) hcover
  intro z
  change (J d).ideal (U z) ≤ _
  rw [← Nat.add_sub_of_le hd]
  refine (hk z (d - D)).trans (partialSups_le_iff.2 fun e he => ?_)
  have hek : e ≤ F.sup k := he.trans (Finset.le_sup z.property)
  have hmem : D + e ∈ Finset.Icc D E := Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, Nat.add_le_add_left hek _⟩
  exact (le_iSup (fun i : ↥(Finset.Icc D E) => J i) ⟨D + e, hmem⟩) (U z)

private def rationalRankOpen {S : Scheme.{0}} (M : S.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (v : ℚ) : S.Opens := by
  classical
  exact if h : ∃ r : ℕ, (r : ℚ) = v then fittingRankOpen M h.choose else ⊥

private def rationalRankIdeal {S : Scheme.{0}} (M : S.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (v : ℚ) : S.IdealSheafData := by
  classical
  exact if h : ∃ r : ℕ, (r : ℚ) = v then fittingRankIdeal M h.choose else ⊥

private theorem rationalRank_iff {S T : Scheme.{0}} [IsLocallyNoetherian S] (g : T ⟶ S)
    (M : S.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (v : ℚ) :
    ((∀ x : T, g x ∈ rationalRankOpen M v) ∧ rationalRankIdeal M v ≤ g.ker) ↔
      IsEmpty T ∨ ∃ r : ℕ, (r : ℚ) = v ∧
        f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback g).obj M) := by
  classical
  by_cases hr : ∃ r : ℕ, (r : ℚ) = v
  · rw [rationalRankOpen, rationalRankIdeal, dif_pos hr, dif_pos hr]
    refine (exists_lift_fittingRankLocusι_iff M g hr.choose).symm.trans
      ((fittingRankLocus_iff_local M g hr.choose).trans ((pullbackRank_iff g M hr.choose).trans ?_))
    constructor
    · exact fun h => Or.inr ⟨hr.choose, hr.choose_spec, h⟩
    · rintro (h | ⟨s, hs, h⟩)
      · exact fun x => (h.false x).elim
      · obtain rfl : s = hr.choose := by exact_mod_cast hs.trans hr.choose_spec.symm
        exact h
  · rw [rationalRankOpen, rationalRankIdeal, dif_neg hr, dif_neg hr]
    constructor
    · exact fun h => Or.inl ⟨fun x => h.1 x⟩
    · rintro (h | ⟨s, hs, -⟩)
      · exact ⟨fun x => (h.false x).elim, bot_le⟩
      · exact (hr ⟨s, hs⟩).elim

/-- A finite interval of rank conditions controls the entire tail if degree `D` already determines
all later ranks at geometric points. The additional equations stabilize on the Noetherian base. -/
theorem finiteRankConditions_detect_tail {S : Scheme.{0}} [CompactSpace S] [IsLocallyNoetherian S]
    (M : ℕ → S.Modules) (hqc : ∀ d, (M d).IsQuasicoherent)
    (hft : ∀ d, (M d).IsFiniteType) (v : ℕ → ℚ) (D : ℕ)
    (hgeom : ∀ (K : Type) [Field K] [IsAlgClosed K] (u : Spec (CommRingCat.of K) ⟶ S),
      (∃ r : ℕ, (r : ℚ) = v D ∧ f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback u).obj (M D))) →
      ∀ d ≥ D, ∃ r : ℕ, (r : ℚ) = v d ∧ f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback u).obj (M d))) :
    ∃ E ≥ D, ∀ {T : Scheme.{0}} (g : T ⟶ S),
      (∀ d ∈ Finset.Icc D E, IsEmpty T ∨ ∃ r : ℕ, (r : ℚ) = v d ∧
        f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback g).obj (M d))) →
      ∀ d ≥ D, IsEmpty T ∨ ∃ r : ℕ, (r : ℚ) = v d ∧
        f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback g).obj (M d)) := by
  let U (d : ℕ) : S.Opens :=
    letI := hqc d
    letI := hft d
    rationalRankOpen (M d) (v d)
  let J (d : ℕ) : S.IdealSheafData :=
    letI := hqc d
    letI := hft d
    rationalRankIdeal (M d) (v d)
  have hRank {T : Scheme.{0}} (g : T ⟶ S) (d : ℕ) :
      ((∀ x : T, g x ∈ U d) ∧ J d ≤ g.ker) ↔
        IsEmpty T ∨ ∃ r : ℕ, (r : ℚ) = v d ∧
          f5_IsLocallyFreeOfRank r ((Scheme.Modules.pullback g).obj (M d)) := by
    letI := hqc d
    letI := hft d
    exact rationalRank_iff g (M d) (v d)
  obtain ⟨E, hDE, hE⟩ := idealWindow J D
  refine ⟨E, hDE, fun {T} g hw d hd => (hRank g d).1 ⟨?_, ?_⟩⟩
  · intro x
    obtain hEmpty | ⟨r, hr, hfree⟩ := hw D (Finset.mem_Icc.mpr ⟨le_rfl, hDE⟩)
    · exact (hEmpty.false x).elim
    · let K := AlgebraicClosure (T.residueField x)
      let u : Spec (CommRingCat.of K) ⟶ T :=
        Spec.map (CommRingCat.ofHom (algebraMap (T.residueField x) K)) ≫ T.fromSpecResidueField x
      have hu : u (IsLocalRing.closedPoint K) = x := Scheme.fromSpecResidueField_apply x _
      have hD := locallyFree_of_iso ((pullbackComp u g).app (M D))
        (locallyFree_pullback u hfree)
      have hp := ((hRank (u ≫ g) d).2 (Or.inr (hgeom K (u ≫ g) ⟨r, hr, hD⟩ d hd))).1
        (IsLocalRing.closedPoint K)
      change g (u (IsLocalRing.closedPoint K)) ∈ U d at hp
      rw [hu] at hp
      exact hp
  · exact (hE d hd).trans (iSup_le fun i => ((hRank g i).2 (hw i i.property)).2)

/-- At a one-point affine scheme the trivializing open is the whole scheme. -/
theorem sectionsEquiv_of_locallyFree_of_subsingleton {X : Scheme.{0}} [IsAffine X]
    [Subsingleton X] [Nonempty X] (M : X.Modules) {r : ℕ} (h : f5_IsLocallyFreeOfRank r M) :
    Nonempty (Γ(M, ⊤) ≃ₗ[Γ(X, ⊤)] (Fin r → Γ(X, ⊤))) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  have hU : U = ⊤ := top_unique fun y _ => (Subsingleton.elim x y) ▸ hx
  subst U
  exact ⟨affineRestrictionFreeEquiv M (isAffineOpen_top X) e⟩

/-- Sections of a finite type quasicoherent sheaf of fixed local rank on an affine open are flat. -/
theorem flat_sections_of_locallyFree {X : Scheme.{0}} (N : X.Modules)
    [N.IsQuasicoherent] [N.IsFiniteType] {r : ℕ} (h : f5_IsLocallyFreeOfRank r N)
    (U : X.affineOpens) : Module.Flat Γ(X, U.1) Γ(N, U.1) := by
  let R := Γ(X, U.1)
  let M := Γ(N, U.1)
  letI := moduleFinite_sections N U
  obtain ⟨hbot, htop⟩ := fittingSheaves_of_locallyFree N h
  have hrank : IsFittingRank R M r := by
    refine ⟨fun k hk => ?_, ?_⟩
    · change (fittingIdealSheaf N k).ideal U = ⊥
      rw [hbot k hk]
      rfl
    · change (fittingIdealSheaf N r).ideal U = ⊤
      rw [htop]
      rfl
  apply Module.flat_of_localized_maximal
  intro p hp
  haveI : p.IsPrime := hp.isPrime
  obtain ⟨e⟩ := (isFittingRank_iff_localization r).1 hrank p
  let E := (LocalizedModule.equivTensorProduct p.primeCompl M).trans e
  let hflat : Module.Flat (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    Module.Flat.of_linearEquiv E
  letI := hflat
  exact Module.Flat.trans R (Localization.AtPrime p) (LocalizedModule p.primeCompl M)

#print axioms pullbackRank_iff
#print axioms existsUnique_lift_intersection
#print axioms finiteRankConditions_factor
#print axioms finiteRankConditions_detect_tail

end HodgeLean.Foundations.Library.Hilbert.FittingRankWindowProofs
