module

public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafSerreVanishing
public import HodgeLean.Foundations.Library.BaseChange.FiniteCoherentPushforward
public import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
public import HodgeLean.Foundations.Library.Hilbert.PushforwardProjection
public import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs
public import HodgeLean.Foundations.Library.BaseChange.FlatHighTwistBaseChange

/-! # Proofs for Serre vanishing on a finite scheme over projective space (library unit)

The body of `finite_twist_HSucc_subsingleton` (`ClosedSubschemeSerreVanishing`): for a finite
morphism `ι : W ⟶ ℙⁿ_R` (a closed immersion in the application) over a Noetherian ring and a
quasicoherent `F` of finite type on `W`, positive Čech cohomology of `F ⊗ ι^* 𝒪(d)` on the pulled
back standard cover vanishes from some twist on. It is read off the ported Serre vanishing on
`ℙⁿ_R` (`ProjSpace.exists_twisting_bound_subsingleton_HSucc`) applied to `ι_* F`, through the
projection isomorphism `ι_* F ⊗ 𝒪(d) ≅ ι_* (F ⊗ ι^* 𝒪(d))` (`pushforwardProjectionMap_isIso`) and
the affine pushforward comparison of Čech complexes (`pushforwardHSuccEquiv`).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeLean.Foundations.Library.Hilbert

namespace ClosedSubschemeSerreVanishingProofs

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Body of `finite_twist_HSucc_subsingleton`. -/
theorem finite_twist_HSucc_subsingleton_aux {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ c : ℕ, ∀ d ≥ c, ∀ q : ℕ,
      Subsingleton ((toOModulePresheaf (ι ≫ ProjSpace.π R n)
        (F ⊗ (Scheme.Modules.pullback ι).obj
          ((ProjSpace.twistingSheaf R n).tensorPow d))).HSucc
          (ProjSpace.stdCoverPullback ι) q) := by
  have : ((pushforward ι).obj F).IsQuasicoherent := isQuasicoherent_affinePushforward ι F
  have : ((pushforward ι).obj F).IsFiniteType := isFiniteType_finitePushforward ι F
  obtain ⟨c, hc⟩ :=
    ProjSpace.exists_twisting_bound_subsingleton_HSucc R n ((pushforward ι).obj F)
  refine ⟨c, fun d hd q => ?_⟩
  have hL : ((ProjSpace.twistingSheaf R n).tensorPow d).IsInvertible :=
    HilbertCohomologyInputsProofs.isInvertible_tensorPow
      (ProjSpace.isInvertible_twistingSheaf R n) d
  have := pushforwardProjectionMap_isIso ι F ((ProjSpace.twistingSheaf R n).tensorPow d) hL
  have h1 := hc d hd q
  have h2 : Subsingleton ((toOModulePresheaf
      ((𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))) ≫ ProjSpace.π R n)
      ((pushforward ι).obj (F ⊗ (Scheme.Modules.pullback ι).obj
        ((ProjSpace.twistingSheaf R n).tensorPow d)))).HSucc
      (ProjSpace.stdCoverPullback
        (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))))
      q) :=
    CechSchemeIsoTransport.hSucc_subsingleton_of_iso _
      (asIso (pushforwardProjectionMap ι F ((ProjSpace.twistingSheaf R n).tensorPow d))).symm
      _ q h1
  have h3 : Subsingleton ((toOModulePresheaf (ProjSpace.π R n)
      ((pushforward ι).obj (F ⊗ (Scheme.Modules.pullback ι).obj
        ((ProjSpace.twistingSheaf R n).tensorPow d)))).HSucc
      (ProjSpace.stdCoverPullback
        (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))))
      q) :=
    Eq.mp (congrArg (fun f => Subsingleton ((toOModulePresheaf f
      ((pushforward ι).obj (F ⊗ (Scheme.Modules.pullback ι).obj
        ((ProjSpace.twistingSheaf R n).tensorPow d)))).HSucc
      (ProjSpace.stdCoverPullback
        (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))))
      q)) (Category.id_comp (ProjSpace.π R n))) h2
  exact @Equiv.subsingleton _ _
    (pushforwardHSuccEquiv ι (ProjSpace.π R n)
      (F ⊗ (Scheme.Modules.pullback ι).obj ((ProjSpace.twistingSheaf R n).tensorPow d))
      (ProjSpace.stdCoverPullback
        (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)))) q).symm.toEquiv h3

/-- The pulled-back twist `ι^* 𝒪(d)` is invertible. -/
theorem pullback_twist_isInvertible {R : Type u} [CommRing R] {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (d : ℕ) :
    ((Scheme.Modules.pullback ι).obj
      ((ProjSpace.twistingSheaf R n).tensorPow d)).IsInvertible :=
  (HilbertCohomologyInputsProofs.isInvertible_tensorPow
    (ProjSpace.isInvertible_twistingSheaf R n) d).pullback ι

/-- `F ⊗ ι^* 𝒪(d)` is quasicoherent for quasicoherent `F`. -/
theorem twist_isQuasicoherent {R : Type u} [CommRing R] {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (F : W.Modules) [F.IsQuasicoherent] (d : ℕ) :
    (F ⊗ (Scheme.Modules.pullback ι).obj
      ((ProjSpace.twistingSheaf R n).tensorPow d)).IsQuasicoherent := by
  have h1 := IsInvertible.isQuasicoherent_tensorPow F (pullback_twist_isInvertible ι d) 1
  exact (SheafOfModules.isQuasicoherent W.ringCatSheaf).prop_of_iso
    (whiskerLeftIso F (tensorPowOneIso _)) h1

/-- `F ⊗ ι^* 𝒪(d)` is of finite type for `F` of finite type. -/
theorem twist_isFiniteType {R : Type u} [CommRing R] {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (F : W.Modules) [F.IsFiniteType] (d : ℕ) :
    (F ⊗ (Scheme.Modules.pullback ι).obj
      ((ProjSpace.twistingSheaf R n).tensorPow d)).IsFiniteType := by
  have h1 := IsInvertible.isFiniteType_tensorPow F (pullback_twist_isInvertible ι d) 1
  exact SheafOfModules.IsFiniteType.of_iso (R := W.ringCatSheaf)
    (M := tensor (X := W) F (((Scheme.Modules.pullback ι).obj
      ((ProjSpace.twistingSheaf R n).tensorPow d)).tensorPow 1))
    (N := (F ⊗ (Scheme.Modules.pullback ι).obj ((ProjSpace.twistingSheaf R n).tensorPow d) :
      W.Modules))
    (whiskerLeftIso F (tensorPowOneIso _)) h1

/-- Body of `finite_twist_serreHypothesis`: the vanishing in the exact form of the `hserre`
hypothesis of `projective_flat_highTwist_universalBaseChange`. -/
theorem finite_twist_serreHypothesis_aux {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ D : ℕ, ∀ d ≥ D, ∃ L : W.OrderedAffineCover, ∀ q : ℕ,
      Subsingleton ((toOModulePresheaf (ι ≫ ProjSpace.π R n)
        (F ⊗ (Scheme.Modules.pullback ι).obj
          ((ProjSpace.twistingSheaf R n).tensorPow d))).HSucc L q) := by
  obtain ⟨c, hc⟩ := finite_twist_HSucc_subsingleton_aux ι F
  exact ⟨c, fun d hd => ⟨ProjSpace.stdCoverPullback ι, hc d hd⟩⟩

/-- Body of `finite_twist_universalBaseChange`. -/
theorem finite_twist_universalBaseChange_aux {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    [IsProjective (ι ≫ ProjSpace.π R n)]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hflat : ∀ d (U : W.Opens), IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase (ι ≫ ProjSpace.π R n)
        (F ⊗ (Scheme.Modules.pullback ι).obj
          ((ProjSpace.twistingSheaf R n).tensorPow d)) U)) :
    ∃ m₀ : ℕ, ∀ d ≥ m₀,
      (∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (geometricSectionComparison (ι ≫ ProjSpace.π R n)
          (Limits.pullback.snd (ι ≫ ProjSpace.π R n) (Scheme.TwoAffineOpenCover.specMap R A))
          (Limits.pullback.fst (ι ≫ ProjSpace.π R n) (Scheme.TwoAffineOpenCover.specMap R A))
          Limits.pullback.condition
          (F ⊗ (Scheme.Modules.pullback ι).obj
            ((ProjSpace.twistingSheaf R n).tensorPow d)) ⊤)) ∧
      ∀ (𝔭 : PrimeSpectrum R)
        (K : (Limits.pullback (ι ≫ ProjSpace.π R n)
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
        (q : ℕ), Subsingleton ((toOModulePresheaf
          (Limits.pullback.snd (ι ≫ ProjSpace.π R n)
            (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
          ((Scheme.Modules.pullback (Limits.pullback.fst (ι ≫ ProjSpace.π R n)
            (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj
              (F ⊗ (Scheme.Modules.pullback ι).obj
                ((ProjSpace.twistingSheaf R n).tensorPow d)))).HSucc K q) := by
  have : ∀ d, (F ⊗ (Scheme.Modules.pullback ι).obj
      ((ProjSpace.twistingSheaf R n).tensorPow d)).IsQuasicoherent :=
    fun d => twist_isQuasicoherent ι F d
  have : ∀ d, (F ⊗ (Scheme.Modules.pullback ι).obj
      ((ProjSpace.twistingSheaf R n).tensorPow d)).IsFiniteType :=
    fun d => twist_isFiniteType ι F d
  exact HodgeLean.Foundations.Library.BaseChange.projective_flat_highTwist_universalBaseChange
    (ι ≫ ProjSpace.π R n)
    (fun d => F ⊗ (Scheme.Modules.pullback ι).obj ((ProjSpace.twistingSheaf R n).tensorPow d))
    hflat (finite_twist_serreHypothesis_aux ι F)

/-- Spanning sections move along an isomorphism `Mp ≅ ι_* M`: if the restrictions of global
sections `t a` of `Mp` span `Γ(Mp, U)` over `Γ(X, U)`, then their images, read as global sections
of `M`, span `Γ(M, ι⁻¹ U)` over `Γ(Y, ι⁻¹ U)`. -/
theorem pushforward_span_eq_top {X Y : Scheme.{u}} (ι : Y ⟶ X) {Mp : X.Modules}
    {M : Y.Modules} (e : Mp ≅ (pushforward ι).obj M) {I : Type u} (t : I → Γ(Mp, ⊤))
    (U : X.Opens)
    (hspan : Submodule.span Γ(X, U)
      (Set.range fun a => Mp.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (t a)) = ⊤) :
    Submodule.span Γ(Y, ι ⁻¹ᵁ U)
      (Set.range fun a => M.presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ U ≤ ⊤)).op
        (e.hom.app ⊤ (t a))) = ⊤ := by
  let T : Submodule Γ(Y, ι ⁻¹ᵁ U) Γ(M, ι ⁻¹ᵁ U) := Submodule.span Γ(Y, ι ⁻¹ᵁ U)
    (Set.range fun a => M.presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ U ≤ ⊤)).op
      (e.hom.app ⊤ (t a)))
  have key : ∀ x : Γ(Mp, U), e.hom.app U x ∈ T := by
    intro x
    have hx : x ∈ Submodule.span Γ(X, U)
        (Set.range fun a => Mp.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (t a)) := by
      rw [hspan]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      have hn : e.hom.app U (Mp.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (t a)) =
          ((pushforward ι).obj M).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
            (e.hom.app ⊤ (t a)) :=
        ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op)
          (t a)
      rw [hn]
      exact Submodule.subset_span ⟨a, rfl⟩
    | zero =>
      rw [map_zero]
      exact T.zero_mem
    | add y z _ _ hy hz =>
      rw [map_add]
      exact T.add_mem hy hz
    | smul r y _ hy =>
      rw [Scheme.Modules.Hom.app_smul]
      exact T.smul_mem (ι.app U r) hy
  refine top_unique fun y _ => ?_
  have hy : e.hom.app U (e.inv.app U y) = y :=
    ConcreteCategory.congr_hom (congrArg (fun φ => Scheme.Modules.Hom.app φ U) e.inv_hom_id) y
  have hk := key (e.inv.app U y)
  rwa [hy] at hk

/-- The spanning data on `ℙⁿ_R` behind `ProjSpace.exists_twisting_bound_generatingSections`
(its first half, restated with the spans exposed): for `G` quasicoherent of finite type, from
some twist on finitely many global sections of `G ⊗ 𝒪(d)` span every coordinate chart. -/
theorem exists_twisting_bound_span {R : Type u} [CommRing R] {n : ℕ}
    (G : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).Modules)
    [SheafOfModules.IsQuasicoherent
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) G]
    [SheafOfModules.IsFiniteType
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) G] :
    ∃ N : ℕ, ∀ d ≥ N, ∃ (I : Type u) (_ : Finite I)
      (t : I → Γ(G ⊗ (ProjSpace.twistingSheaf R n).tensorPow d, ⊤)),
      ∀ i : ULift.{u} (Fin (n + 1)),
        Submodule.span Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R),
            ProjSpace.twistingCover R n i)
          (Set.range (fun a : I => (G ⊗ (ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
            (homOfLE (le_top : ProjSpace.twistingCover R n i ≤ ⊤)).op (t a))) = ⊤ := by
  classical
  obtain ⟨r, s, hs, N, hN⟩ := ProjSpace.exists_finite_generators_twisting_extensions R n G
  refine ⟨N, fun d hd => ?_⟩
  obtain ⟨z, hz⟩ := hN d hd
  let M : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).Modules :=
    G ⊗ (ProjSpace.twistingSheaf R n).tensorPow d
  let I : Type u := ULift.{u} (Σ i : Fin (n + 1), Fin (r i))
  let t : I → Γ(M, ⊤) := fun a => z a.down.1 a.down.2
  refine ⟨I, inferInstance, t, fun i => ?_⟩
  let c : Γ((ProjSpace.twistingSheaf R n).tensorPow d, ProjSpace.twistingCover R n i) :=
    ((ProjSpace.twistingSheaf R n).tensorPow d).presheaf.map
      (homOfLE (le_top : ProjSpace.twistingCover R n i ≤ ⊤)).op
      (tensorPowSection (ProjSpace.twistingCoordinateSection R n i.down) d)
  let l : Γ(G, ProjSpace.twistingCover R n i) →ₗ[Γ(Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R), ProjSpace.twistingCover R n i)]
      Γ(M, ProjSpace.twistingCover R n i) :=
    { toFun := fun m => tensorSections m c
      map_add' := fun m m' => tensorSections_add_left m m' c
      map_smul' := fun a m => tensorSections_smul_left a m c }
  have hl : Function.Surjective l :=
    (IsFrameOn.bijective_tensorSections G
      ((ProjSpace.isFrameOn_twistingCoordinateSection R n i.down).tensorPowSection_monoidalV2 d)
      le_top le_rfl).2
  let P : Submodule Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R),
      ProjSpace.twistingCover R n i) Γ(M, ProjSpace.twistingCover R n i) :=
    Submodule.span _
      (Set.range (fun a : I => M.presheaf.map
        (homOfLE (le_top : ProjSpace.twistingCover R n i ≤ ⊤)).op (t a)))
  have hgen : Submodule.span _ (Set.range (s i.down)) ≤ P.comap l := by
    apply Submodule.span_le.mpr
    rintro m ⟨a, rfl⟩
    change l (s i.down a) ∈ P
    have heq : M.presheaf.map
        (homOfLE (le_top : ProjSpace.twistingCover R n i ≤ ⊤)).op
        (t (ULift.up ⟨i.down, a⟩)) = l (s i.down a) := hz i.down a
    rw [← heq]
    exact Submodule.subset_span (Set.mem_range_self (show I from ULift.up ⟨i.down, a⟩))
  rw [hs i.down] at hgen
  apply top_unique
  intro y _
  obtain ⟨m, rfl⟩ := hl y
  exact hgen (show m ∈ (⊤ : Submodule _ Γ(G, ProjSpace.twistingCover R n i)) from
    Submodule.mem_top)

/-- Body of `finite_twist_generatingSections`. -/
theorem finite_twist_generatingSections_aux {R : Type u} [CommRing R] {n : ℕ} {W : Scheme.{u}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    (F : W.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ N : ℕ, ∀ d ≥ N,
      ∃ G : (F ⊗ (Scheme.Modules.pullback ι).obj
        ((ProjSpace.twistingSheaf R n).tensorPow d)).GeneratingSections, G.IsFiniteType := by
  have : ((pushforward ι).obj F).IsQuasicoherent := isQuasicoherent_affinePushforward ι F
  have : ((pushforward ι).obj F).IsFiniteType := isFiniteType_finitePushforward ι F
  obtain ⟨N, hN⟩ := exists_twisting_bound_span ((pushforward ι).obj F)
  refine ⟨N, fun d hd => ?_⟩
  obtain ⟨I, hI, t, ht⟩ := hN d hd
  have hL : ((ProjSpace.twistingSheaf R n).tensorPow d).IsInvertible :=
    HilbertCohomologyInputsProofs.isInvertible_tensorPow
      (ProjSpace.isInvertible_twistingSheaf R n) d
  have := pushforwardProjectionMap_isIso ι F ((ProjSpace.twistingSheaf R n).tensorPow d) hL
  have := twist_isQuasicoherent ι F d
  let e := asIso (pushforwardProjectionMap ι F ((ProjSpace.twistingSheaf R n).tensorPow d))
  let t' : I → Γ(F ⊗ (Scheme.Modules.pullback ι).obj
      ((ProjSpace.twistingSheaf R n).tensorPow d), ⊤) := fun a => e.hom.app ⊤ (t a)
  have hspan := fun i => pushforward_span_eq_top ι e t (ProjSpace.twistingCover R n i) (ht i)
  have hAffine : ∀ i : ULift.{u} (Fin (n + 1)),
      IsAffineOpen (ι ⁻¹ᵁ ProjSpace.twistingCover R n i) :=
    fun i => (Proj.isAffineOpen_basicOpen _ (MvPolynomial.X i.down)
      (ProjSpace.X_mem_one R n i.down) one_pos).preimage ι
  have hcover : ⨆ i, ι ⁻¹ᵁ ProjSpace.twistingCover R n i = ⊤ :=
    Scheme.Hom.iSup_preimage_eq_top ι (ProjSpace.iSup_twistingCover R n)
  exact ⟨generatingSectionsOfAffineSpans _ t' (fun i => ι ⁻¹ᵁ ProjSpace.twistingCover R n i)
      hAffine hcover hspan,
    generatingSectionsOfAffineSpans_isFiniteType _ t' _ hAffine hcover hspan⟩

end ClosedSubschemeSerreVanishingProofs

end HodgeLean.Foundations.Library.Hilbert
