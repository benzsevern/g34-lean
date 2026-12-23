module

public import HodgeLean.Adapters.NormalConeB3Defs

@[expose] public section

/-! # Diagonal cone coefficient: localization of the conormal algebra

The conormal algebra `Sym(I/I²)` commutes with localization away from an element, so the
conormal algebras of an ideal sheaf form a coequifibered diagram on the small affine Zariski site.
Over a Noetherian scheme the glued normal bundle is Noetherian.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry
universe u

section loc
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (f : R) [IsLocalization.Away f S]
  (I : Ideal R)

local notation "A" => a3b3_conormalAlg I
local notation "J" => I.map (algebraMap R S)
local notation "B" => a3b3_conormalAlg (I.map (algebraMap R S))
local notation "Sym" => SymmetricAlgebra S (Ideal.Cotangent (I.map (algebraMap R S)))
local notation "L" => Localization.Away (algebraMap R (a3b3_conormalAlg I) f)

/-- The localization map on scalars, `S → A_f`. -/
private def a3b3_locScalar : S →+* L :=
  IsLocalization.Away.lift f (g := (algebraMap A L).comp (algebraMap R A))
    (IsLocalization.Away.algebraMap_isUnit (S := L) (algebraMap R A f))

private theorem a3b3_locScalar_algebraMap (r : R) :
    a3b3_locScalar (S := S) f I (algebraMap R S r) = algebraMap A L (algebraMap R A r) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem a3b3_loc_isUnit_end (x : Submonoid.powers f) :
    IsUnit (algebraMap R (Module.End R L) x) := by
  rw [Module.End.isUnit_iff]
  have hu : IsUnit (algebraMap R L x) := by
    obtain ⟨n, hn⟩ := x.2
    rw [← hn, map_pow, IsScalarTower.algebraMap_apply R A L]
    exact (IsLocalization.Away.algebraMap_isUnit (S := L) (algebraMap R A f)).pow n
  obtain ⟨u, hu⟩ := hu
  refine ⟨fun a b h => ?_, fun b => ⟨(↑u⁻¹ : L) * b, ?_⟩⟩
  · simp only [Module.algebraMap_end_apply, Algebra.smul_def, ← hu] at h
    simpa using congrArg (fun t => (↑u⁻¹ : L) * t) h
  · simp only [Module.algebraMap_end_apply, Algebra.smul_def, ← hu, ← mul_assoc,
      Units.mul_inv, one_mul]

private theorem a3b3_loc_tower :
    @IsScalarTower R S L _ (a3b3_locScalar (S := S) f I).toAlgebra.toSMul _ := by
  let := (a3b3_locScalar (S := S) f I).toAlgebra
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  rw [RingHom.algebraMap_toAlgebra, a3b3_locScalar_algebraMap, IsScalarTower.algebraMap_apply R A L]

/-- The degree-one part of the inverse, `J → A_f`, as an `R`-linear map. -/
private def a3b3_locLinR : J →ₗ[R] L :=
  IsLocalizedModule.lift (Submonoid.powers f) (Algebra.idealMap S I)
    ((Algebra.linearMap A L).restrictScalars R ∘ₗ a3b3_conormalι I) (a3b3_loc_isUnit_end f I)

private theorem a3b3_locLinR_idealMap (x : I) :
    a3b3_locLinR (S := S) f I (Algebra.idealMap S I x) = algebraMap A L (a3b3_conormalι I x) :=
  IsLocalizedModule.lift_apply _ _ _ _ x


/-- Multiplication by `f` is injective on `A_f`. -/
private theorem a3b3_loc_pow_smul_eq_zero {n : ℕ} {x : L} (h : (f ^ n) • x = 0) : x = 0 := by
  have hu := (a3b3_loc_isUnit_end f I ⟨f ^ n, n, rfl⟩)
  rw [Module.End.isUnit_iff] at hu
  apply hu.1
  rw [LinearMap.map_zero, Module.algebraMap_end_apply]
  exact h

private theorem a3b3_locScalar_eq_zero (j : S) (hj : j ∈ J) :
    a3b3_locScalar (S := S) f I j = 0 := by
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) S).1 hj
  apply a3b3_loc_pow_smul_eq_zero f I (n := n)
  have := congrArg (a3b3_locScalar (S := S) f I) ha
  rw [map_mul, a3b3_locScalar_algebraMap, a3b3_locScalar_algebraMap,
    a3b3_conormalAlg_algebraMap_eq_zero I _ a.2, map_zero] at this
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A L, mul_comm]
  exact this

/-- The inverse on degree-one classes, as an `S`-linear map. -/
private def a3b3_locLin :
    letI := (a3b3_locScalar (S := S) f I).toAlgebra
    J →ₗ[S] L :=
  letI := (a3b3_locScalar (S := S) f I).toAlgebra
  haveI := a3b3_loc_tower (S := S) f I
  (a3b3_locLinR (S := S) f I).extendScalarsOfIsLocalization (Submonoid.powers f) S

private theorem a3b3_locLin_apply (x : J) :
    letI := (a3b3_locScalar (S := S) f I).toAlgebra
    a3b3_locLin (S := S) f I x = a3b3_locLinR (S := S) f I x := rfl

private theorem a3b3_locLinR_mul (x y : J) : a3b3_locLinR (S := S) f I (x * y) = 0 := by
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha⟩ := IsLocalizedModule.surj (Submonoid.powers f)
    (Algebra.idealMap S I) x
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalizedModule.surj (Submonoid.powers f)
    (Algebra.idealMap S I) y
  apply a3b3_loc_pow_smul_eq_zero f I (n := m + n)
  have hab : (f ^ (m + n)) • (x * y) = Algebra.idealMap S I (a * b) := by
    apply Subtype.ext
    have ha' : (f ^ m) • (x : S) = algebraMap R S a := congrArg Subtype.val ha
    have hb' : (f ^ n) • (y : S) = algebraMap R S b := congrArg Subtype.val hb
    change (f ^ (m + n)) • ((x : S) * y) = algebraMap R S (a * b)
    rw [Algebra.smul_def] at ha' hb' ⊢
    rw [map_mul, ← ha', ← hb', pow_add, map_mul]
    ring
  rw [← LinearMap.map_smul, hab, a3b3_locLinR_idealMap, a3b3_conormalι_mul, map_zero]


/-- The inverse on symmetric algebras. -/
private def a3b3_locInvSym : SymmetricAlgebra S (I.map (algebraMap R S)).Cotangent →+* L :=
  letI := (a3b3_locScalar (S := S) f I).toAlgebra
  (SymmetricAlgebra.lift (Ideal.Cotangent.lift (a3b3_locLin (S := S) f I)
    (fun x y => by rw [a3b3_locLin_apply]; exact a3b3_locLinR_mul (S := S) f I x y))).toRingHom

private theorem a3b3_locInvSym_algebraMap (s : S) :
    a3b3_locInvSym (S := S) f I (algebraMap S Sym s) =
      a3b3_locScalar (S := S) f I s := by
  let := (a3b3_locScalar (S := S) f I).toAlgebra
  exact (SymmetricAlgebra.lift _).commutes s

private theorem a3b3_locInvSym_ι (x : J) :
    a3b3_locInvSym (S := S) f I 
      (SymmetricAlgebra.ι S _ ((I.map (algebraMap R S)).toCotangent x)) =
      a3b3_locLinR (S := S) f I x := by
  let := (a3b3_locScalar (S := S) f I).toAlgebra
  change SymmetricAlgebra.lift _ 
      (SymmetricAlgebra.ι S _ ((I.map (algebraMap R S)).toCotangent x)) = _
  rw [SymmetricAlgebra.lift_ι_apply, Ideal.Cotangent.lift_toCotangent]
  rfl

/-- The inverse `B → A_f`. -/
private def a3b3_locInv : B →+* L :=
  Ideal.Quotient.lift _ (a3b3_locInvSym (S := S) f I) (fun a ha => by
    have hle : (I.map (algebraMap R S)).map (algebraMap S (Sym)) ≤
        RingHom.ker (a3b3_locInvSym (S := S) f I) := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.mem_ker, a3b3_locInvSym_algebraMap]
      exact a3b3_locScalar_eq_zero (S := S) f I b hb
    exact hle ha)

private theorem a3b3_locInv_algebraMap (s : S) :
    a3b3_locInv (S := S) f I (algebraMap S B s) = a3b3_locScalar (S := S) f I s := by
  rw [IsScalarTower.algebraMap_apply S (Sym) B]
  exact a3b3_locInvSym_algebraMap (S := S) f I s

private theorem a3b3_locInv_ι (x : J) :
    a3b3_locInv (S := S) f I (a3b3_conormalι J x) = a3b3_locLinR (S := S) f I x :=
  a3b3_locInvSym_ι f I x

/-- The forward map `A_f → B`. -/
private def a3b3_locFwd : L →+* B :=
  IsLocalization.Away.lift (algebraMap R A f) (g := a3b3_conormalMap (algebraMap R S) I J le_rfl)
    (by
      rw [a3b3_conormalMap_algebraMap]
      exact (IsLocalization.Away.algebraMap_isUnit (S := S) f).map _)

private theorem a3b3_locFwd_algebraMap (a : A) :
    a3b3_locFwd (S := S) f I (algebraMap A L a) = a3b3_conormalMap (algebraMap R S) I J le_rfl a :=
  IsLocalization.Away.lift_eq _ _ _

private theorem a3b3_locInv_comp_conormalMap :
    (a3b3_locInv (S := S) f I).comp (a3b3_conormalMap (algebraMap R S) I J le_rfl) =
      algebraMap A L := by
  apply a3b3_conormalAlg_ringHom_ext
  · intro r
    rw [RingHom.comp_apply, a3b3_conormalMap_algebraMap, a3b3_locInv_algebraMap,
      a3b3_locScalar_algebraMap]
  · intro x
    rw [RingHom.comp_apply, a3b3_conormalMap_ι, a3b3_locInv_ι]
    exact a3b3_locLinR_idealMap (S := S) f I x

private theorem a3b3_locFwd_comp_locScalar :
    (a3b3_locFwd (S := S) f I).comp (a3b3_locScalar (S := S) f I) = algebraMap S B := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  ext r
  simp only [RingHom.comp_apply, a3b3_locScalar_algebraMap, a3b3_locFwd_algebraMap,
    a3b3_conormalMap_algebraMap]

private theorem a3b3_locFwd_locLinR (x : J) :
    a3b3_locFwd (S := S) f I (a3b3_locLinR (S := S) f I x) = a3b3_conormalι J x := by
  have hu : ∀ s : Submonoid.powers f, IsUnit (algebraMap R (Module.End R B) s) := by
    intro s
    rw [Module.End.isUnit_iff]
    have hs : IsUnit (algebraMap S B (algebraMap R S s)) :=
      (IsLocalization.map_units S ⟨s.1, s.2⟩).map _
    obtain ⟨u, hu⟩ := hs
    refine ⟨fun a b h => ?_, fun b => ⟨(↑u⁻¹ : B) * b, ?_⟩⟩
    · simp only [Module.algebraMap_end_apply, Algebra.smul_def,
        IsScalarTower.algebraMap_apply R S B, ← hu] at h
      simpa using congrArg (fun t => (↑u⁻¹ : B) * t) h
    · simp only [Module.algebraMap_end_apply, Algebra.smul_def,
        IsScalarTower.algebraMap_apply R S B, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
  let g₁ : J →ₗ[R] B :=
    { toFun := fun x => a3b3_locFwd (S := S) f I (a3b3_locLinR (S := S) f I x)
      map_add' := fun x y => by rw [map_add, (a3b3_locFwd (S := S) f I).map_add]
      map_smul' := fun r x => by
        rw [LinearMap.map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
          IsScalarTower.algebraMap_apply R A L, a3b3_locFwd_algebraMap,
          a3b3_conormalMap_algebraMap, ← IsScalarTower.algebraMap_apply R S B] }
  let g₂ : J →ₗ[R] B := (a3b3_conormalι J).restrictScalars R
  have := IsLocalizedModule.ext (Submonoid.powers f) (Algebra.idealMap S I) hu
    (j := g₁) (k := g₂) (by
      ext x
      change a3b3_locFwd (S := S) f I (a3b3_locLinR (S := S) f I (Algebra.idealMap S I x)) =
        a3b3_conormalι J (Algebra.idealMap S I x)
      rw [a3b3_locLinR_idealMap, a3b3_locFwd_algebraMap, a3b3_conormalMap_ι]
      rfl)
  exact LinearMap.congr_fun this x

/-- The conormal algebra commutes with localization away from an element: for `S = R_f` and
`J = I S`, the functorial map `Sym(I/I²) → Sym(J/J²)` is a localization away from `f`.
Source: Atiyah–Macdonald, Proposition 3.3; Fulton, *Intersection Theory*, second edition,
Appendix B.7.1. -/
theorem a3b3_conormalMap_isLocalizationAway :
    @IsLocalization.Away A _ (algebraMap R A f) B _
      (a3b3_conormalMap (algebraMap R S) I J le_rfl).toAlgebra := by
  let := (a3b3_conormalMap (algebraMap R S) I J le_rfl).toAlgebra
  have h₁ : (a3b3_locInv (S := S) f I).comp (a3b3_locFwd (S := S) f I) = RingHom.id L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R A f))
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, a3b3_locFwd_algebraMap]
    exact RingHom.congr_fun (a3b3_locInv_comp_conormalMap (S := S) f I) a
  have h₂ : (a3b3_locFwd (S := S) f I).comp (a3b3_locInv (S := S) f I) = RingHom.id B := by
    apply a3b3_conormalAlg_ringHom_ext
    · intro s
      rw [RingHom.comp_apply, a3b3_locInv_algebraMap, ← RingHom.comp_apply,
        a3b3_locFwd_comp_locScalar]
      rfl
    · intro x
      rw [RingHom.comp_apply, a3b3_locInv_ι, a3b3_locFwd_locLinR]
      rfl
  let e : L ≃ₐ[A] B :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (a3b3_locFwd (S := S) f I)
      (a3b3_locInv (S := S) f I) h₂ h₁)
      (fun a => a3b3_locFwd_algebraMap (S := S) f I a)
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (algebraMap R A f)) e

end loc

/-- The localization property for an arbitrary ring map presenting a localization, and an ideal
equal to the extended ideal.
Source: Atiyah–Macdonald, Proposition 3.3; Fulton, *Intersection Theory*, second edition,
Appendix B.7.1. -/
theorem a3b3_conormalMap_isLocalizationAway' {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : R) (hφ : @IsLocalization.Away R _ f S _ φ.toAlgebra) (I : Ideal R)
    (J : Ideal S) (hJ : I.map φ = J) (h : I.map φ ≤ J) :
    @IsLocalization.Away (a3b3_conormalAlg I) _ (algebraMap R (a3b3_conormalAlg I) f)
      (a3b3_conormalAlg J) _ (a3b3_conormalMap φ I J h).toAlgebra := by
  let := φ.toAlgebra
  subst hJ
  exact a3b3_conormalMap_isLocalizationAway f I

open Scheme.AffineZariskiSite in
/-- The conormal algebras of an ideal sheaf localize: over a basic open `D(f)` of an affine `U`,
`Sym(I(D f)/I(D f)²)` is the localization of `Sym(I(U)/I(U)²)` away from `f`.
Source: Fulton, *Intersection Theory*, second edition, Appendix B.7.1; Mathlib,
`coequifibered_iff_forall_isLocalizationAway` and `Scheme.IdealSheafData.map_ideal`. -/
theorem a3b3_normalDiagramMap_coequifibered (X : Scheme.{u}) (I : X.IdealSheafData) :
    (a3b3_normalDiagramMap X I).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U f => ?_
  have hloc := U.2.isLocalization_basicOpen f
  exact a3b3_conormalMap_isLocalizationAway' _ f hloc _ _
    (I.map_ideal (U := ⟨(U.basicOpen f).1, (U.basicOpen f).2⟩) (V := ⟨U.1, U.2⟩)
      (toOpens_mono (U.basicOpen_le f))) _

/-! ## Noetherianity of the normal bundle -/

/-- The symmetric algebra of a finite module is of finite type: it is generated by the images of
finitely many module generators.
Source: Mathlib, `SymmetricAlgebra.induction` and `Algebra.FiniteType`. -/
theorem a3b3_symmetricAlgebra_finiteType (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Algebra.FiniteType R (SymmetricAlgebra R M) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨⟨s.image (SymmetricAlgebra.ι R M), ?_⟩⟩
  rw [Finset.coe_image, eq_top_iff]
  intro a ha
  clear ha
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | ι x =>
    have hx : x ∈ Submodule.span R (s : Set M) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact Algebra.subset_adjoin ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy => rw [map_smul]; exact Subalgebra.smul_mem _ hy r
  | mul a b ha hb => exact mul_mem ha hb
  | add a b ha hb => exact add_mem ha hb

/-- Over a Noetherian ring the conormal algebra is Noetherian (Hilbert basis theorem).
Source: Atiyah–Macdonald, Corollary 7.7; Mathlib, `Algebra.FiniteType.isNoetherianRing`. -/
theorem a3b3_conormalAlg_isNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (a3b3_conormalAlg I) := by
  have : Module.Finite R I := Module.Finite.of_fg (IsNoetherian.noetherian I)
  have : Module.Finite R I.Cotangent :=
    Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
  have := a3b3_symmetricAlgebra_finiteType R I.Cotangent
  have : Algebra.FiniteType R (a3b3_conormalAlg I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R _) (Ideal.Quotient.mkₐ_surjective R _)
  exact Algebra.FiniteType.isNoetherianRing R _

/-- The normal bundle of an ideal sheaf on a Noetherian scheme is Noetherian: its charts are spectra
of Noetherian rings, and the charts over finitely many affine opens cover it.
Source: Hartshorne, *Algebraic Geometry*, II, Proposition 3.2; Mathlib,
`isLocallyNoetherian_iff_openCover` and `RelativeGluingData.preimage_toBase_eq_range_ι`. -/
theorem a3b3_normalBundle_isNoetherian_of (X : Scheme.{u}) [IsNoetherian X]
    (I : X.IdealSheafData) (H : (a3b3_normalDiagramMap X I).Coequifibered) :
    IsNoetherian (a3b3_normalBundle X I H) := by
  set d := Scheme.AffineZariskiSite.relativeGluingData H
  have hR : ∀ U : X.AffineZariskiSite,
      IsNoetherianRing (a3b3_conormalAlg (I.ideal ⟨U.1, U.2⟩)) := fun U => by
    have := IsLocallyNoetherian.component_noetherian (X := X) ⟨U.1, U.2⟩
    exact a3b3_conormalAlg_isNoetherianRing _
  have hloc : IsLocallyNoetherian d.glued := by
    rw [isLocallyNoetherian_iff_openCover d.cover]
    intro U
    have := hR U
    change IsLocallyNoetherian (Spec (CommRingCat.of _))
    infer_instance
  have hcpt : CompactSpace d.glued := by
    obtain ⟨s, hs⟩ := (isCompact_univ (X := X)).elim_finite_subcover
      (fun U : X.affineOpens => (U.1 : Set X)) (fun U => U.1.isOpen) (fun x _ => by
        obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
          ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
        exact Set.mem_iUnion.2 ⟨U, hU⟩)
    have huniv : (Set.univ : Set d.glued) =
        ⋃ U ∈ s, Set.range (d.cover.f (⟨U.1, U.2⟩ : X.AffineZariskiSite)) := by
      refine (Set.eq_univ_of_forall fun x => ?_).symm
      obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (d.toBase x)))
      refine Set.mem_iUnion₂.2 ⟨U, hU, ?_⟩
      have h := d.preimage_toBase_eq_range_ι (⟨U.1, U.2⟩ : X.AffineZariskiSite)
      have hx' : d.toBase x ∈ Set.range
          ((Scheme.AffineZariskiSite.directedCover X).f ⟨U.1, U.2⟩) := by
        simpa using hx
      rw [← Set.mem_preimage, h] at hx'
      exact hx'
    refine ⟨?_⟩
    rw [huniv]
    refine s.isCompact_biUnion fun U _ => ?_
    have : CompactSpace (d.cover.X (⟨U.1, U.2⟩ : X.AffineZariskiSite)) := by
      change CompactSpace (Spec (CommRingCat.of _))
      infer_instance
    exact isCompact_range (d.cover.f _).continuous
  exact { toIsLocallyNoetherian := hloc, toCompactSpace := hcpt }

end HodgeLean.Adapters
