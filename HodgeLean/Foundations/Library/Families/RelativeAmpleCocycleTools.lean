module

public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_invariant_affineCover_cocycle_basicOpen_eq_of_finite_of_isImmersion_proj
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.Frames
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_closedImmersionBySections_of_forall_isPullback_away
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_baseChange_of_isPullback
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj

@[expose] public section

/-! # Ample cocycles and relative very ampleness: tools for step E2′ (HM-A2P-pol)

Three tools for step E2′ of the polarization block of the glued family
(`SatisfyingGluedFamilyAmpleCocycle.lean`), all with bodies:
* `closedImmersionBySections_of_locIsoOnBase`: on a proper scheme over an affine base `Spec S`, an invertible sheaf
  locally isomorphic over `Spec S` to a sheaf that embeds by sections also embeds by sections (FLT's locality of
  embedding by sections on basic opens, and its base change of projective presentations);
* `exists_affineCover_cocycle_of_isImmersion_proj`: a scheme with an immersion into `ℙᵐ_B`, `B` Noetherian, has a
  finite affine open cover `V` with sections `w i j ∈ Γ(V i)`, `w i i = 1`, the cocycle identity and
  `D(w i j) = V i ⊓ V j` (FLT's invariant-cocycle theorem at the trivial group);
* `affineCover_cocycle_of_isFrameOn`: sections `s i` of a module that are frames on opens `W i`, with
  `s j = w i j • s i` on `W i`, give `w i i = 1` and the cocycle identity;
* `exists_isFrameOn_affineCover_overSpec`: a sheaf that embeds a scheme by sections over `Spec R` has global
  sections that are frames on the affine opens `toProj⁻¹ D₊(xᵢ)`, with ratios `toProj^*(xⱼ/xᵢ)` whose non-vanishing
  loci are the pairwise intersections.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle

/-- **An immersion into projective space gives an ample cocycle.** A scheme `X` with an immersion into `ℙᵐ_B`, for
a Noetherian ring `B`, has a finite affine open cover `V` and sections `w i j ∈ Γ(X, V i)` with `w i i = 1`, the
cocycle identity on `V i ⊓ V j` and `D(w i j) = V i ⊓ V j` (the restrictions of `x_j / x_i` for suitable
coordinates). `X` is quasi-compact because `ℙᵐ_B` is a Noetherian scheme. Source: EGA II (1961), Thm. 4.5.2 and
Prop. 4.5.10 (an immersion into projective space over an affine base gives an ample sheaf whose sections have
affine non-vanishing loci covering; citation not checked against the text); FLT port of
anthropics/fermats-last-theorem at 6e837e75,
`Scheme.exists_invariant_affineCover_cocycle_basicOpen_eq_of_finite_of_isImmersion_proj` (applied at the trivial
group; checked against source). -/
theorem exists_affineCover_cocycle_of_isImmersion_proj (B : Type) [CommRing B] [IsNoetherianRing B]
    {X : Scheme.{0}} {m : ℕ} (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B))
    (hι : IsImmersion ι) :
    ∃ (r : ℕ) (V : Fin r → X.Opens) (_ : ∀ i, IsAffineOpen (V i)) (_ : (⨆ i, V i) = ⊤)
      (w : ∀ i : Fin r, Fin r → Γ(X, V i)),
      (∀ i, w i i = 1) ∧
      (∀ i j k : Fin r,
        X.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (w i k) =
          X.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (w i j) *
            X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (w j k)) ∧
      (∀ i j : Fin r, X.basicOpen (w i j) = V i ⊓ V j) := by
  have : IsLocallyNoetherian (Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B)) :=
    LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π B m)
  have : CompactSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B)) :=
    QuasiCompact.compactSpace_of_compactSpace (ProjSpace.π B m)
  have : IsNoetherian (Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) B)) := ⟨⟩
  have := hι
  have : TopologicalSpace.NoetherianSpace X := ι.isEmbedding.isInducing.noetherianSpace
  obtain ⟨r, U, -, w, hU, hcov, hw1, hw2, hw3, -⟩ :=
    Scheme.exists_invariant_affineCover_cocycle_basicOpen_eq_of_finite_of_isImmersion_proj B X
      (ι ≫ ProjSpace.π B m) ⟨m, ι, hι, rfl⟩ Unit 1 (fun _ => Category.id_comp _)
  exact ⟨r, U, hU, hcov, w, hw1, hw2, hw3⟩

/-- Restricting a restriction of a module section from `⊤` to `W` and then to `W'` is the restriction from `⊤`
to `W'`.
Source: Mathlib `TopCat.Presheaf` functoriality (`Functor.map_comp`). -/
theorem map_homOfLE_map_le_top {X : Scheme.{u}} (E : X.Modules) {W W' : X.Opens} (h : W' ≤ W) (x : Γ(E, ⊤)) :
    E.presheaf.map (homOfLE h).op (E.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op x) =
      E.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op x := by
  rw [← CategoryTheory.comp_apply, ← E.presheaf.map_comp]
  rfl

/-- **Frames give the cocycle identity.** If global sections `s i` of a module `E` are frames on opens `W i` and
`s j = w i j • s i` on `W i`, then `w i i = 1` and `w i k = w i j * w j k` on `W i ⊓ W j`.
Source: EGA 0_I (1960), §5.4.5 (transition functions of an invertible sheaf with local generators satisfy the
cocycle identity; citation not checked against the text). -/
theorem affineCover_cocycle_of_isFrameOn {X : Scheme.{u}} {E : X.Modules} {q : ℕ}
    (W : Fin q → X.Opens) (s : Fin q → Γ(E, ⊤)) (w : ∀ i : Fin q, Fin q → Γ(X, W i))
    (hs : ∀ i, Scheme.Modules.IsFrameOn (s i) (W i))
    (hw : ∀ i j, E.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s j) =
      w i j • E.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)) :
    (∀ i, w i i = 1) ∧
      (∀ i j k : Fin q,
        X.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (w i k) =
          X.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (w i j) *
            X.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (w j k)) := by
  refine ⟨fun i => ?_, fun i j k => ?_⟩
  · apply (hs i (le_top : W i ≤ ⊤) le_rfl).1
    change w i i • E.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i) =
      (1 : Γ(X, W i)) • E.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)
    rw [one_smul]
    exact (hw i i).symm
  · have hres : ∀ (a b : Fin q) (hab : W i ⊓ W j ≤ W a),
        E.presheaf.map (homOfLE (le_top : W i ⊓ W j ≤ ⊤)).op (s b) =
          X.presheaf.map (homOfLE hab).op (w a b) •
            E.presheaf.map (homOfLE (le_top : W i ⊓ W j ≤ ⊤)).op (s a) := by
      intro a b hab
      have h := congrArg (E.presheaf.map (homOfLE hab).op) (hw a b)
      rw [Scheme.Modules.map_smul, map_homOfLE_map_le_top, map_homOfLE_map_le_top] at h
      exact h
    apply (hs i (le_top : W i ⊓ W j ≤ ⊤) inf_le_left).1
    change X.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (w i k) •
        E.presheaf.map (homOfLE (le_top : W i ⊓ W j ≤ ⊤)).op (s i) =
      (X.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (w i j) *
          X.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (w j k)) •
        E.presheaf.map (homOfLE (le_top : W i ⊓ W j ≤ ⊤)).op (s i)
    rw [← hres i k inf_le_left, mul_comm, mul_smul, ← hres i j inf_le_left, ← hres j k inf_le_right]

/-- The image of `Spec S_r ⟶ Spec S` lies in `D(r)`.
Source: Mathlib `PrimeSpectrum.localization_away_comap_range`. -/
theorem spec_map_algebraMap_mem_basicOpen {S : Type u} [CommRing S] (r : S) (B : Type u) [CommRing B]
    [Algebra S B] [IsLocalization.Away r B] (y : ↥(Spec (CommRingCat.of B))) :
    (Spec.map (CommRingCat.ofHom (algebraMap S B))) y ∈ PrimeSpectrum.basicOpen r := by
  have hy : PrimeSpectrum.comap (algebraMap S B) y ∈ Set.range (PrimeSpectrum.comap (algebraMap S B)) := ⟨y, rfl⟩
  rw [PrimeSpectrum.localization_away_comap_range B r] at hy
  exact hy

/-- **Very ampleness by sections is unchanged by a local isomorphism over the base.** Let `f : A ⟶ Spec S` be
proper, and `𝓜`, `𝓜'` sheaves on `A` with `𝓜` invertible and locally isomorphic to `𝓜'` over `Spec S`. If `𝓜'`
embeds `A` into `ℙᴺ_S` by global sections, so does `𝓜`: cover `Spec S` by finitely many basic opens `D(r i)` on
whose preimages `𝓜 ≅ 𝓜'`; the presentation of `𝓜'` base-changes to each `Spec S_{r i}`, and embedding by sections
is local on such covers. Source: EGA II (1961), Prop. 4.4.10 (relative very ampleness over an affine base is
local on the base; citation not checked against the text); FLT port of anthropics/fermats-last-theorem at
6e837e75, `Scheme.Modules.closedImmersionBySections_of_forall_isPullback_away` and
`Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback` (checked against source). -/
theorem closedImmersionBySections_of_locIsoOnBase {S : Type u} [CommRing S] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of S)) (hf : IsProper f) {𝓜 𝓜' : A.Modules}
    (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (h : Polarisation.LocIsoOnBase f 𝓜 𝓜')
    (h' : Scheme.Modules.ClosedImmersionBySections 𝓜' f) :
    Scheme.Modules.ClosedImmersionBySections 𝓜 f := by
  obtain ⟨N, 𝔓, h𝔓⟩ := h'
  have hpt : ∀ s : ↥(Spec (CommRingCat.of S)), ∃ (t : S) (U : (Spec (CommRingCat.of S)).Opens),
      s ∈ PrimeSpectrum.basicOpen t ∧
        (∀ x : ↥(Spec (CommRingCat.of S)), x ∈ PrimeSpectrum.basicOpen t → x ∈ U) ∧
        Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj 𝓜 ≅
          (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj 𝓜') := by
    intro s
    obtain ⟨U, hsU, he⟩ := h s
    obtain ⟨_, ⟨t, rfl⟩, hst, htU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hsU U.isOpen
    exact ⟨t, U, hst, fun x hx => htU hx, he⟩
  choose t U hst htU e using hpt
  have hspan : Ideal.span (Set.range t) = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
    exact eq_top_iff.2 fun s _ => TopologicalSpace.Opens.mem_iSup.2 ⟨s, hst s⟩
  obtain ⟨T, hT, hTspan⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  choose pt hpt using fun x : T => hT x.2
  let ε : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let r : Fin (Fintype.card T) → S := fun i => t (pt (ε i))
  have hr : Ideal.span (Set.range r) = ⊤ := by
    have hrange : Set.range r = (T : Set S) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        change t (pt (ε i)) ∈ (T : Set S)
        rw [hpt]
        exact (ε i).2
      · intro hx
        refine ⟨ε.symm ⟨x, hx⟩, ?_⟩
        change t (pt (ε (ε.symm ⟨x, hx⟩))) = x
        rw [Equiv.apply_symm_apply, hpt]
    rw [hrange]
    exact hTspan
  let φ : ∀ i, Spec (CommRingCat.of (Localization.Away (r i))) ⟶ Spec (CommRingCat.of S) := fun i =>
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i))))
  refine Scheme.Modules.closedImmersionBySections_of_forall_isPullback_away r hr
    (fun i => Localization.Away (r i)) f (fun i => pullback.snd f (φ i)) (fun i => pullback.fst f (φ i))
    (fun i => IsPullback.of_hasPullback f (φ i)) hf 𝓜 h𝓜
    (fun i => (Scheme.Modules.pullback (pullback.fst f (φ i))).obj 𝓜') (fun i => ?_) (fun i => ?_)
  · have hmem : Set.range (pullback.fst f (φ i)) ⊆ Set.range (f ⁻¹ᵁ U (pt (ε i))).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      change f ((pullback.fst f (φ i)) x) ∈ U (pt (ε i))
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact htU (pt (ε i)) _ (spec_map_algebraMap_mem_basicOpen (r i) (Localization.Away (r i)) _)
    let k := IsOpenImmersion.lift (f ⁻¹ᵁ U (pt (ε i))).ι (pullback.fst f (φ i)) hmem
    have hk : k ≫ (f ⁻¹ᵁ U (pt (ε i))).ι = pullback.fst f (φ i) := IsOpenImmersion.lift_fac _ _ _
    exact (Scheme.Modules.pullbackCongr hk.symm).app 𝓜 ≪≫
      ((Scheme.Modules.pullbackComp k (f ⁻¹ᵁ U (pt (ε i))).ι).app 𝓜).symm ≪≫
      (Scheme.Modules.pullback k).mapIso (e (pt (ε i))).some ≪≫
      (Scheme.Modules.pullbackComp k (f ⁻¹ᵁ U (pt (ε i))).ι).app 𝓜' ≪≫
      (Scheme.Modules.pullbackCongr hk).app 𝓜'
  · obtain ⟨𝔓', -, -, hsq⟩ :=
      HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback
        (IsPullback.of_hasPullback f (φ i)) 𝔓
    exact ⟨N, 𝔓', MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq h𝔓⟩

/-- **Frames of a sheaf that embeds by sections.** If `𝓜` embeds `A` by sections over `Spec R` (a projective
presentation `σ`, `toProj : A ⟶ ℙᴺ_R` with `toProj` a closed immersion), then the sections `σ i` are frames on the
affine opens `W i = toProj⁻¹ D₊(xᵢ)`, which cover `A`, with `σ k = w i k • σ i` on `W i` for
`w i k = toProj^*(x_k / x_i)`, and `D(w i k) = W i ⊓ W k`. Source: EGA II (1961), Prop. 4.5.10 and §4.4.3 (the
coordinate charts of an immersion into projective space; citation not checked against the text); the NYLL port's
`Scheme.Modules.ProjPresentation` (fields `frame`, `app_ratio_smul`; checked against source). -/
theorem exists_isFrameOn_affineCover_overSpec {R : Type u} [CommRing R] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) {𝓜 : A.Modules} (h : Scheme.Modules.ClosedImmersionBySections 𝓜 f) :
    ∃ (q : ℕ) (W : Fin q → A.Opens) (_ : ∀ i, IsAffineOpen (W i)) (_ : (⨆ i, W i) = ⊤)
      (s : Fin q → Γ(𝓜, ⊤)) (w : ∀ i : Fin q, Fin q → Γ(A, W i)),
      (∀ i, Scheme.Modules.IsFrameOn (s i) (W i)) ∧
      (∀ i k, 𝓜.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s k) =
        w i k • 𝓜.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op (s i)) ∧
      (∀ i k, A.basicOpen (w i k) = W i ⊓ W k) := by
  obtain ⟨N, 𝔓, h𝔓⟩ := h
  refine ⟨N + 1, fun i => 𝔓.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X i), fun i => ?_, ?_, 𝔓.σ, fun i k => 𝔓.toProj.app
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i))
      (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio R N i k)), fun i => ?_,
    fun i k => (𝔓.app_ratio_smul i k).symm, fun i k => ?_⟩
  · exact (Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R N i) one_pos).preimage 𝔓.toProj
  · exact Scheme.Hom.iSup_preimage_eq_top 𝔓.toProj
      (Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) MvPolynomial.X
        (ProjSpace.irrelevant_le_span_X R N))
  · intro W' hW'top hW'
    exact 𝔓.frame i W' hW'
  · have hX : (MvPolynomial.X k : MvPolynomial (Fin (N + 1)) R) ∈
        MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 1 := ProjSpace.X_mem_one R N k
    refine (Scheme.preimage_basicOpen 𝔓.toProj _).symm.trans ?_
    exact congrArg (𝔓.toProj ⁻¹ᵁ ·)
      ((AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech.proj_basicOpen_awayMk
        i hX).trans (Proj.basicOpen_mul _ _ _))

end HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle
