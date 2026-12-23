module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyLocalRestriction

@[expose] public section

/-! # Local intersection assembly: FiniteAlgebraTor

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: localized homology lengths of a base Tor complex
are lengths of the same construction over the localized algebra. -/
theorem a3sv_baseTor_locLen {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (N : ModuleCat.{u} A) (P : PrimeSpectrum B) (i : ℕ) :
    a3e_locLen P ((a3sv_baseTorComplex f N).homology i) =
      Module.length (Localization.AtPrime P.asIdeal)
        ((a3sv_baseTorComplex ((algebraMap B (Localization.AtPrime P.asIdeal)).comp f) N).homology i) := by
  exact a3sv_baseTor_locLen_model (D := Localization.AtPrime P.asIdeal) f N P i

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: base-ring Tor against a localized algebra has
length equal to localized Tor homology weighted by the residue-field length. -/
theorem a3sv_baseTor_length_atPrime {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [Algebra A B] (N : ModuleCat.{u} A) (P : PrimeSpectrum B)
    [IsLocalHom (algebraMap A (Localization.AtPrime P.asIdeal))] (i : ℕ) :
    Module.length A (((Tor (ModuleCat.{u} A) i).obj
      ((ModuleCat.restrictScalars (algebraMap A (Localization.AtPrime P.asIdeal))).obj
        (ModuleCat.of (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal)))).obj N) =
      a3e_locLen P ((a3sv_baseTorComplex (algebraMap A B) N).homology i) *
        Module.length (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField (Localization.AtPrime P.asIdeal)) := by
  let D := Localization.AtPrime P.asIdeal
  rw [← (a3sv_baseTorHomologyIso (algebraMap A D) N i).toLinearEquiv.length_eq]
  let H := (a3sv_baseTorComplex (algebraMap A D) N).homology i
  letI : Module A H := Module.compHom H (algebraMap A D)
  haveI : IsScalarTower A D H := ⟨fun a d h => by
    change (a • d) • h = (algebraMap A D a) • (d • h)
    rw [Algebra.smul_def, mul_smul]⟩
  have hloc := a3sv_baseTor_locLen (algebraMap A B) N P i
  change a3e_locLen P ((a3sv_baseTorComplex (algebraMap A B) N).homology i) =
    Module.length D H at hloc
  exact (IsLocalRing.length_restrictScalars A D H).trans
    (congrArg (fun n => n * Module.length (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField D)) hloc.symm)

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the finite algebra Tor pairing is the sum of its
localized homology coefficients, weighted by lengths of the prime quotients. -/
theorem a3sv_baseTor_chi_sum {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsNoetherianRing A] (f : A →+* B) (hf : f.Finite)
    (N : ModuleCat.{0} A) [Module.Finite A N]
    (hproper : ∀ Q : PrimeSpectrum A,
      Module.annihilator A ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) ≤ Q.asIdeal →
      Module.annihilator A N ≤ Q.asIdeal → Q = IsLocalRing.closedPoint A) (m : ℕ) :
    a3s_chi m ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) N =
      ∑ P ∈ a3sv_finiteAlgebraFiber f hf (IsLocalRing.closedPoint A),
        a3i_complexCycleCoeff m (a3sv_baseTorComplex f N) P *
          ((@Module.length A (B ⧸ P.asIdeal) _ _
            (Module.compHom (B ⧸ P.asIdeal) f)).toNat : ℤ) := by
  letI := f.toAlgebra
  haveI : Module.Finite A B := hf
  haveI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  haveI : Module.Finite A ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) := hf
  rw [← a3sv_baseTorEuler_eq_chi f N m]
  apply a3sv_complexEuler_restrictScalars_sum f _
    (a3sv_finiteAlgebraFiber_antichain f hf _) _ m
    (a3sv_baseTor_homology_finite f hf N)
  · intro i hi P hP
    exact (a3sv_mem_finiteAlgebraFiber f hf _ P).mpr
      (a3sv_baseTor_support_over_closedPoint f hf N hproper i P hP)
  · intro i hi
    rw [(a3sv_baseTorHomologyIso f N i).toLinearEquiv.length_eq]
    exact a3s_length_tor_ne_top _ N i hproper

/-- IntersectionProductSV: a finite fiber of a proper morphism has an affine
target neighborhood on which the morphism is finite. -/
theorem a3sv_exists_affine_finite_neighborhood {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] (y : Y) (hy : (f ⁻¹' {y}).Finite) :
    ∃ V : Y.Opens, y ∈ V ∧ IsAffineOpen V ∧ IsFinite (f ∣_ V) := by
  obtain ⟨V, hyV, hV⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y hy
  haveI : IsFinite (f ∣_ V) := hV
  obtain ⟨U, hU, hyU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show (⟨y, hyV⟩ : V.toScheme) ∈ (⊤ : V.toScheme.Opens) from trivial)
  refine ⟨V.ι ''ᵁ U, ⟨⟨y, hyV⟩, hyU, rfl⟩, hU.image_of_isOpenImmersion V.ι, ?_⟩
  haveI : MorphismProperty.RespectsIso (@AlgebraicGeometry.IsFinite.{u}) := by
    apply MorphismProperty.RespectsIso.mk
    · intro X Y Z e g hg
      letI := hg
      infer_instance
    · intro X Y Z e g hg
      letI := hg
      infer_instance
  exact (MorphismProperty.arrow_mk_iso_iff (P := @AlgebraicGeometry.IsFinite.{u})
    (morphismRestrictRestrict f V U)).mp inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a surjective ring map identifies the quotient by
its kernel with its target, viewed as a module over its source. -/
def a3sv_quotientModuleIso {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (I : Ideal A) (hI : RingHom.ker f = I) :
    ModuleCat.of A (A ⧸ I) ≅ (ModuleCat.restrictScalars f).obj (ModuleCat.of B B) := by
  letI := f.toAlgebra
  exact ((Ideal.quotientEquivAlgOfEq A hI.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hf)).toLinearEquiv.toModuleIso


/-- IntersectionProductSV: the stalk of a prime closed subscheme is the
quotient of the ambient stalk by the corresponding prime ideal. -/
def a3sv_componentStalkModuleIso (X : Scheme.{u}) [IsNoetherian X] (u : X)
    (t : cycleComponent X u) :
    ModuleCat.of (X.presheaf.stalk (cycleComponentι X u t))
      (X.presheaf.stalk (cycleComponentι X u t) ⧸ a3i_stalkIdeal X (cycleComponentι X u t) u) ≅
    (ModuleCat.restrictScalars ((cycleComponentι X u).stalkMap t).hom).obj
      (ModuleCat.of ((cycleComponent X u).presheaf.stalk t)
        ((cycleComponent X u).presheaf.stalk t)) :=
  a3sv_quotientModuleIso _ ((cycleComponentι X u).stalkMap_surjective t) _
    (a3y_ker_stalkMap X u t)

/-- IntersectionProductSV: the Tor pairing of a localized algebra is its
localized homology Euler coefficient times the residue-field length. -/
theorem a3sv_baseTor_chi_atPrime {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [Algebra A B] (N : ModuleCat.{0} A) (P : PrimeSpectrum B)
    [IsLocalHom (algebraMap A (Localization.AtPrime P.asIdeal))] (m : ℕ) :
    a3s_chi m
      ((ModuleCat.restrictScalars (algebraMap A (Localization.AtPrime P.asIdeal))).obj
        (ModuleCat.of (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal))) N =
      a3i_complexCycleCoeff m (a3sv_baseTorComplex (algebraMap A B) N) P *
        ((Module.length (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField (Localization.AtPrime P.asIdeal))).toNat : ℤ) := by
  unfold a3s_chi a3i_complexCycleCoeff
  simp only [a3sv_baseTor_length_atPrime, ENat.toNat_mul, Nat.cast_mul, Finset.sum_mul,
    mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: over a local base with proper common support,
the Tor pairing of a finite algebra is the sum of its localized Tor pairings. -/
theorem a3sv_finiteAlgebra_chi_sum {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra A B]
    (hf : (algebraMap A B).Finite) (N : ModuleCat.{0} A) [Module.Finite A N]
    (hproper : ∀ Q : PrimeSpectrum A,
      Module.annihilator A ((ModuleCat.restrictScalars (algebraMap A B)).obj
        (ModuleCat.of B B)) ≤ Q.asIdeal →
      Module.annihilator A N ≤ Q.asIdeal → Q = IsLocalRing.closedPoint A) (m : ℕ) :
    a3s_chi m ((ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)) N =
      ∑ P ∈ a3sv_finiteAlgebraFiber (algebraMap A B) hf (IsLocalRing.closedPoint A),
        a3s_chi m
          ((ModuleCat.restrictScalars (algebraMap A (Localization.AtPrime P.asIdeal))).obj
            (ModuleCat.of (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal))) N := by
  rw [a3sv_baseTor_chi_sum (algebraMap A B) hf N hproper m]
  apply Finset.sum_congr rfl
  intro P hP
  have hP' := (a3sv_mem_finiteAlgebraFiber (algebraMap A B) hf _ P).mp hP
  haveI := a3sv_finiteAlgebraFiber_isMaximal (algebraMap A B) hf P hP'
  haveI := a3sv_isLocalHom_atPrime (A := A) P.asIdeal (congrArg PrimeSpectrum.asIdeal hP')
  rw [a3sv_baseTor_chi_atPrime]
  congr 2
  have he := a3sv_quotient_length_residue (A := A) P.asIdeal
  have hmod : Module.compHom (B ⧸ P.asIdeal) (algebraMap A B) =
      (inferInstance : Module A (B ⧸ P.asIdeal)) := by
    apply Module.ext
    funext a b
    exact IsScalarTower.algebraMap_smul B a b
  simpa +instances only [hmod] using congrArg ENat.toNat he

/-- IntersectionProductSV: contraction to the maximal ideal of a localized
base is equivalent to contraction to its original prime. -/
theorem a3sv_localizationFiber_condition {R S A B : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B] [IsLocalRing A]
    (P : PrimeSpectrum R) [IsLocalization.AtPrime A P.asIdeal] (Q : PrimeSpectrum B) :
    PrimeSpectrum.comap (algebraMap A B) Q = IsLocalRing.closedPoint A ↔
      PrimeSpectrum.comap (algebraMap R S) (PrimeSpectrum.comap (algebraMap S B) Q) = P := by
  have hsq : PrimeSpectrum.comap (algebraMap R A) (PrimeSpectrum.comap (algebraMap A B) Q) =
      PrimeSpectrum.comap (algebraMap R S) (PrimeSpectrum.comap (algebraMap S B) Q) := by
    apply PrimeSpectrum.ext
    change (Q.asIdeal.comap (algebraMap A B)).comap (algebraMap R A) =
      (Q.asIdeal.comap (algebraMap S B)).comap (algebraMap R S)
    rw [Ideal.comap_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq R A B,
      ← IsScalarTower.algebraMap_eq R S B]
  have hmax : PrimeSpectrum.comap (algebraMap R A) (IsLocalRing.closedPoint A) = P :=
    PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal A P.asIdeal)
  constructor
  · intro h
    rw [← hsq, h, hmax]
  · intro h
    apply PrimeSpectrum.localization_comap_injective A P.asIdeal.primeCompl
    rw [hsq, h, hmax]


/-- IntersectionProductSV: localization of an algebra along a base prime
identifies its original fiber with the closed fiber over the localized base. -/
def a3sv_localizationFiberEquiv {R S A B : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B] [IsLocalRing A]
    (P : PrimeSpectrum R) [IsLocalization.AtPrime A P.asIdeal]
    [IsLocalization (P.asIdeal.primeCompl.map (algebraMap R S)) B] :
    {Q : PrimeSpectrum B // PrimeSpectrum.comap (algebraMap A B) Q = IsLocalRing.closedPoint A} ≃
      {Q : PrimeSpectrum S // PrimeSpectrum.comap (algebraMap R S) Q = P} := by
  let M := P.asIdeal.primeCompl.map (algebraMap R S)
  let e := IsLocalization.primeSpectrumOrderIso M B
  refine Equiv.ofBijective (fun Q => ⟨PrimeSpectrum.comap (algebraMap S B) Q.val,
    (a3sv_localizationFiber_condition P Q.val).mp Q.property⟩) ⟨?_, ?_⟩
  · intro Q Q' h
    apply Subtype.ext
    exact PrimeSpectrum.localization_comap_injective B M (congrArg Subtype.val h)
  · intro Q
    have hd : Disjoint (M : Set S) (Q.val.asIdeal : Set S) := by
      apply Set.disjoint_left.mpr
      rintro s ⟨r, hr, rfl⟩ hs
      have he := congrArg PrimeSpectrum.asIdeal Q.property
      have : r ∈ P.asIdeal := he ▸ hs
      exact hr this
    let q := e.symm ⟨Q.val, hd⟩
    have he : PrimeSpectrum.comap (algebraMap S B) q = Q.val :=
      congrArg Subtype.val (e.apply_symm_apply ⟨Q.val, hd⟩)
    refine ⟨⟨q, (a3sv_localizationFiber_condition (S := S) P q).mpr ?_⟩, ?_⟩
    · rw [he]
      exact Q.property
    · exact Subtype.ext he

/-- IntersectionProductSV: the coordinate prime of an affine point is the
prime defining the localization of its ring of global sections. -/
theorem a3sv_affine_primeIdealOf (X : Scheme.{u}) [IsAffine X] (x : X) :
    (isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩ = X.isoSpec.hom x := by
  rw [IsAffineOpen.primeIdealOf_eq_map_closedPoint]
  rfl

/-- IntersectionProductSV: affine coordinates identify a scheme fiber with
the fiber of the corresponding map on prime spectra. -/
def a3sv_affineFiberEquiv {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (y : Y) :
    {x : X // f x = y} ≃
      {P : PrimeSpectrum Γ(X, ⊤) // PrimeSpectrum.comap f.appTop.hom P = Y.isoSpec.hom y} := by
  have hn (x : X) : PrimeSpectrum.comap f.appTop.hom (X.isoSpec.hom x) =
      Y.isoSpec.hom (f x) := congrArg (fun g : X ⟶ Spec Γ(Y, ⊤) => g x)
        (Scheme.isoSpec_hom_naturality f)
  refine Equiv.ofBijective (fun x => ⟨X.isoSpec.hom x.val, by rw [hn, x.property]⟩) ⟨?_, ?_⟩
  · intro x x' h
    exact Subtype.ext (X.isoSpec.hom.homeomorph.injective (congrArg Subtype.val h))
  · intro P
    obtain ⟨x, hx⟩ := X.isoSpec.hom.homeomorph.surjective P.val
    change X.isoSpec.hom x = P.val at hx
    have hxy : f x = y := Y.isoSpec.hom.homeomorph.injective (by
      change Y.isoSpec.hom (f x) = Y.isoSpec.hom y
      rw [← hn, hx]
      exact P.property)
    exact ⟨⟨x, hxy⟩, Subtype.ext hx⟩


set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a ring equivalence compatible with the base maps
identifies the corresponding restricted regular modules. -/
def a3sv_algebraUnitModuleIso {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : A →+* C) (e : B ≃+* C) (he : e.toRingHom.comp f = g) :
    (ModuleCat.restrictScalars f).obj (ModuleCat.of B B) ≅
      (ModuleCat.restrictScalars g).obj (ModuleCat.of C C) := by
  let l : ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) ≃ₗ[A]
      ((ModuleCat.restrictScalars g).obj (ModuleCat.of C C)) :=
    { e.toAddEquiv with
      map_smul' := fun a b => by
        change e (f a * (show B from b)) = g a * e b
        rw [map_mul]
        exact congrArg (fun c => c * e b) (congrArg (fun h : A →+* C => h a) he) }
  exact l.toModuleIso


set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: restriction from a component stalk along a flat
ambient map gives the ambient quotient Tor pairing with its residue degree. -/
theorem a3sv_componentStalk_chi_restrict {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) [Flat f] (u : X) (t : cycleComponent X u)
    (N : ModuleCat.{u} (Y.presheaf.stalk (f (cycleComponentι X u t)))) (m : ℕ) :
    a3s_chi m
      ((ModuleCat.restrictScalars ((cycleComponentι X u ≫ f).stalkMap t).hom).obj
        (ModuleCat.of ((cycleComponent X u).presheaf.stalk t) ((cycleComponent X u).presheaf.stalk t))) N =
      a3s_chi m
        (ModuleCat.of (X.presheaf.stalk (cycleComponentι X u t))
          (X.presheaf.stalk (cycleComponentι X u t) ⧸ a3i_stalkIdeal X (cycleComponentι X u t) u))
        ((ModuleCat.extendScalars (f.stalkMap (cycleComponentι X u t)).hom).obj N) *
        (a1p_degree f (cycleComponentι X u t) : ℤ) := by
  let e := ModuleCat.restrictScalarsComp'App (f.stalkMap (cycleComponentι X u t)).hom
    ((cycleComponentι X u).stalkMap t).hom ((cycleComponentι X u ≫ f).stalkMap t).hom
    (by rw [Scheme.Hom.stalkMap_comp]; rfl)
    (ModuleCat.of ((cycleComponent X u).presheaf.stalk t) ((cycleComponent X u).presheaf.stalk t))
  rw [a3s_chi_congr e N m, a3sv_chi_stalk_restrictScalars]
  rw [← a3s_chi_congr (a3sv_componentStalkModuleIso X u t)]

/-- IntersectionProductSV: an equivalence over the original algebra is also
compatible with a localized base when both scalar towers agree. -/
theorem a3sv_localization_algEquiv_commutes {R S A C D : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing C] [CommRing D]
    [Algebra R S] [Algebra R A] [Algebra R C] [Algebra R D]
    [Algebra S C] [Algebra S D] [Algebra A C] [Algebra A D]
    [IsScalarTower R S C] [IsScalarTower R S D]
    [IsScalarTower R A C] [IsScalarTower R A D]
    (M : Submonoid R) [IsLocalization M A] (e : C ≃ₐ[S] D) :
    e.toRingHom.comp (algebraMap A C) = algebraMap A D := by
  apply IsLocalization.ringHom_ext M
  ext r
  change e (algebraMap A C (algebraMap R A r)) = algebraMap A D (algebraMap R A r)
  rw [← IsScalarTower.algebraMap_apply R A C, ← IsScalarTower.algebraMap_apply R A D,
    IsScalarTower.algebraMap_apply R S C, IsScalarTower.algebraMap_apply R S D, e.commutes]


/-- IntersectionProductSV: two localizations of the same algebra at a prime
have isomorphic regular modules over a common localized base. -/
def a3sv_localization_modelModuleIso {R S A C D : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing C] [CommRing D]
    [Algebra R S] [Algebra R A] [Algebra R C] [Algebra R D]
    [Algebra S C] [Algebra S D] [Algebra A C] [Algebra A D]
    [IsScalarTower R S C] [IsScalarTower R S D]
    [IsScalarTower R A C] [IsScalarTower R A D]
    (M : Submonoid R) [IsLocalization M A] (Q : PrimeSpectrum S)
    [IsLocalization.AtPrime C Q.asIdeal] [IsLocalization.AtPrime D Q.asIdeal] :
    (ModuleCat.restrictScalars (algebraMap A C)).obj (ModuleCat.of C C) ≅
      (ModuleCat.restrictScalars (algebraMap A D)).obj (ModuleCat.of D D) := by
  let e := IsLocalization.algEquiv Q.asIdeal.primeCompl C D
  exact a3sv_algebraUnitModuleIso _ _ e.toRingEquiv
    (a3sv_localization_algEquiv_commutes M e)

/-- IntersectionProductSV: intersecting the generic point with one prime
has that prime as its sole geometric component. -/
theorem a3sv_comps_generic (X : Scheme.{u}) [IsNoetherian X] [IsIntegral X] (u : X) :
    a3y_comps (genericPoint X) u = {u} := by
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · intro hz
    obtain ⟨_, huz, hmin⟩ := a3y_comps_spec _ _ hz
    exact (hmin u (genericPoint_specializes u) specializes_rfl huz).symm
  · intro h
    subst h
    obtain ⟨z', hz', hz'z⟩ := a3y_exists_comp (genericPoint X) z
      (genericPoint_specializes z) specializes_rfl
    obtain ⟨_, hzz', _⟩ := a3y_comps_spec _ _ hz'
    rwa [(hz'z.antisymm hzz').eq] at hz'


/-- IntersectionProductSV: the generic point meets every prime properly. -/
theorem a3sv_generic_meetProperly (X : Scheme.{u}) [IsNoetherian X] [IsIntegral X] (u : X) :
    a3i_MeetProperly X (genericPoint X) u := by
  intro w hw
  have hz : (ccm3_primeIdeal X (genericPoint X) ⊔ ccm3_primeIdeal X u).subschemeι w ∈
      a3y_comps (genericPoint X) u := ⟨w, hw, rfl⟩
  rw [a3sv_comps_generic, Set.mem_singleton_iff] at hz
  rw [hz, HodgeLean.RealDefs.coheight_genericPoint, zero_add]


/-- IntersectionProductSV: a finite module supported on one prime closure
has Tor pairing equal to its generic length times the prime pairing. -/
theorem a3sv_stalk_prime_devissage (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (u v T : X.left)
    (hu : u ⤳ T) (hv : v ⤳ T)
    (hT : Order.coheight T = Order.coheight u + Order.coheight v)
    (hproper : ∀ P : PrimeSpectrum (X.left.presheaf.stalk T),
      a3i_stalkIdeal X.left T u ≤ P.asIdeal → a3i_stalkIdeal X.left T v ≤ P.asIdeal →
        P = IsLocalRing.closedPoint _)
    (m : ℕ) (hm : ringKrullDim (X.left.presheaf.stalk T) ≤ m)
    (M : ModuleCat.{0} (X.left.presheaf.stalk T)) [Module.Finite (X.left.presheaf.stalk T) M]
    (hM : ∀ P ∈ Module.support (X.left.presheaf.stalk T) M,
      a3i_stalkIdeal X.left T u ≤ P.asIdeal) :
    a3s_chi m M (ModuleCat.of (X.left.presheaf.stalk T)
      (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T v)) =
      ((a3e_locLen (a3y_pt T u hu) M).toNat : ℤ) *
        a3s_chi m (ModuleCat.of (X.left.presheaf.stalk T)
          (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T u))
          (ModuleCat.of (X.left.presheaf.stalk T)
            (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T v)) := by
  have he := a3sv_stalk_pair_devissage X (genericPoint X.left) u v T
    (a3sv_generic_meetProperly X.left u) (genericPoint_specializes T) hu hv
    (by simpa only [HodgeLean.RealDefs.coheight_genericPoint, zero_add] using hT)
    (fun P _ hPu hPv => hproper P hPu hPv) m hm M (fun P hP => ⟨
      (a3sv_stalkIdeal_le_prime_iff X.left T (genericPoint X.left)
        (genericPoint_specializes T) P).mpr (genericPoint_specializes _), hM P hP⟩)
  have hc : a3y_compsAt X (genericPoint X.left) u T = {u} := by
    ext t
    simp only [a3y_compsAt, Finset.mem_filter, Set.Finite.mem_toFinset,
      a3sv_comps_generic, Set.mem_singleton_iff, Finset.mem_singleton]
    exact and_iff_left_of_imp (fun h => h.symm ▸ hu)
  rw [hc, Finset.sum_singleton] at he
  simpa only [a3y_ptOr, dif_pos hu] using he

/-- IntersectionProductSV: a finite stalk module supported on finitely many
prime closures expands into their generic lengths in a proper Tor pairing. -/
theorem a3sv_stalk_cycle_devissage (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (u T : X.left)
    (hu : u ⤳ T) (W : Finset X.left)
    (hw : ∀ w ∈ W, w ⤳ T)
    (hT : ∀ w ∈ W, Order.coheight T = Order.coheight w + Order.coheight u)
    (hproper : ∀ w ∈ W, ∀ P : PrimeSpectrum (X.left.presheaf.stalk T),
      a3i_stalkIdeal X.left T w ≤ P.asIdeal → a3i_stalkIdeal X.left T u ≤ P.asIdeal →
        P = IsLocalRing.closedPoint _)
    (m : ℕ) (hm : ringKrullDim (X.left.presheaf.stalk T) ≤ m)
    (M : ModuleCat.{0} (X.left.presheaf.stalk T)) [Module.Finite (X.left.presheaf.stalk T) M]
    (hM : ∀ P ∈ Module.support (X.left.presheaf.stalk T) M,
      ∃ w ∈ W, a3i_stalkIdeal X.left T w ≤ P.asIdeal) :
    a3s_chi m M (ModuleCat.of (X.left.presheaf.stalk T)
      (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T u)) =
      ∑ w ∈ W, ((a3e_locLen (a3y_ptOr X T w) M).toNat : ℤ) *
        a3s_chi m (ModuleCat.of (X.left.presheaf.stalk T)
          (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T w))
          (ModuleCat.of (X.left.presheaf.stalk T)
            (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T u)) := by
  classical
  have := a3c_isRegularLocalRing_stalk X T
  let A := X.left.presheaf.stalk T
  let U := ModuleCat.of A (A ⧸ a3i_stalkIdeal X.left T u)
  let Z : Set (PrimeSpectrum A) := {P | ∃ w ∈ W, a3i_stalkIdeal X.left T w ≤ P.asIdeal}
  let F := W.image (a3y_ptOr X T)
  have hpt (w : X.left) (h : w ∈ W) : a3y_ptOr X T w = a3y_pt T w (hw w h) := by
    simp only [a3y_ptOr, dif_pos (hw w h)]
  have hmin : ∀ P ∈ Z, ∀ Q ∈ F, P ≤ Q → P = Q := by
    rintro P ⟨w, hwW, hwP⟩ Q hQ hPQ
    obtain ⟨w', hw'W, rfl⟩ := Finset.mem_image.mp hQ
    rw [hpt w' hw'W] at hPQ ⊢
    have h1 := (a3sv_stalkIdeal_le_prime_iff X.left T w (hw w hwW) P).mp hwP
    have h2 : X.left.fromSpecStalk T P ⤳ w' := by
      have h := ((PrimeSpectrum.le_iff_specializes _ _).mp hPQ).map
        (X.left.fromSpecStalk T).continuous
      simpa only [a3y_fromSpecStalk_pt] using h
    have hew : w = w' := a3y_eq_of_specializes (h1.trans h2) (le_of_eq
      (ENat.add_left_injective_of_ne_top (a3c_coheight_ne_top X.left u)
        ((hT w' hw'W).symm.trans (hT w hwW))))
    have hep : X.left.fromSpecStalk T P = w' := (h2.antisymm (hew ▸ h1)).eq
    rw [← a3y_pt_fromSpecStalk T P]
    apply PrimeSpectrum.ext
    change a3i_stalkIdeal X.left T (X.left.fromSpecStalk T P) = a3i_stalkIdeal X.left T w'
    rw [hep]
  have hlow : ∀ P ∈ Z, P ∉ F → a3s_chi m (ModuleCat.of A (A ⧸ P.asIdeal)) U = 0 := by
    rintro P ⟨w, hwW, hwP⟩ hPF
    apply a3sv_pair_prime_vanishing X (genericPoint X.left) w u T
      (a3sv_generic_meetProperly X.left w) (genericPoint_specializes T) (hw w hwW) hu
      (by simpa only [HodgeLean.RealDefs.coheight_genericPoint, zero_add] using hT w hwW)
      (fun Q _ hwQ huQ => hproper w hwW Q hwQ huQ) P
      ((a3sv_stalkIdeal_le_prime_iff X.left T (genericPoint X.left)
        (genericPoint_specializes T) P).mpr (genericPoint_specializes _)) hwP ?_ m hm
    intro hc
    rw [a3sv_comps_generic, Set.mem_singleton_iff] at hc
    apply hPF
    apply Finset.mem_image.mpr
    refine ⟨w, hwW, ?_⟩
    rw [hpt w hwW]
    apply PrimeSpectrum.ext
    change a3i_stalkIdeal X.left T w = P.asIdeal
    rw [← hc]
    exact congrArg PrimeSpectrum.asIdeal (a3y_pt_fromSpecStalk T P)
  have he := (a3w_chi_devissage_top m
    (lt_of_le_of_lt hm (by exact_mod_cast Nat.lt_succ_self m)) U Z F
    (by
      rintro P ⟨w, hwW, hwP⟩ huP
      exact hproper w hwW P hwP (by simpa only [U, A, Ideal.annihilator_quotient] using huP))
    hmin hlow M hM).1
  rw [he, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro w hwW
    rw [hpt w hwW]
    rfl
  · intro w hwW w' hw'W heq
    rw [hpt w hwW, hpt w' hw'W] at heq
    exact a3y_pt_injective T w w' _ _ heq

/-- IntersectionProductSV: at the expected codimension, a proper pair of
prime closures has common stalk support only at the maximal ideal. -/
theorem a3sv_pair_stalk_support (X : Scheme) [IsLocallyNoetherian X]
    (u v T : X) (hp : a3i_MeetProperly X u v) (hu : u ⤳ T) (hv : v ⤳ T)
    (hT : Order.coheight T = Order.coheight u + Order.coheight v)
    (P : PrimeSpectrum (X.presheaf.stalk T))
    (hP : a3i_stalkIdeal X T u ≤ P.asIdeal)
    (hQ : a3i_stalkIdeal X T v ≤ P.asIdeal) : P = IsLocalRing.closedPoint _ := by
  have hup := (a3sv_stalkIdeal_le_prime_iff X T u hu P).mp hP
  have hvp := (a3sv_stalkIdeal_le_prime_iff X T v hv P).mp hQ
  obtain ⟨s, hs, hsp⟩ := a3y_exists_comp u v hup hvp
  have hdim : Order.coheight T ≤ Order.coheight (X.fromSpecStalk T P) := by
    rw [hT, ← a3y_coheight_comps u v hp hs]
    exact Order.coheight_anti (Scheme.le_iff_specializes.mpr hsp)
  have he := a3y_eq_of_specializes (a3y_specializes_fromSpecStalk T P) hdim
  apply (X.fromSpecStalk T).isEmbedding.injective
  simpa only [Scheme.fromSpecStalk_closedPoint] using he


/-- IntersectionProductSV: the finite set of pullback components passing
through a chosen source point. -/
def a3sv_pullbackComponentsAt {X Y : Scheme} [IsNoetherian X]
    (f : X ⟶ Y) (v : Y) (T : X) : Finset X := by
  classical
  exact (a3c_support_finite (ccm3_flatPullbackPrime f v)).toFinset.filter (fun w => w ⤳ T)


/-- IntersectionProductSV: membership in the local pullback component set
means nonzero pullback coefficient and specialization to the chosen point. -/
theorem a3sv_mem_pullbackComponentsAt {X Y : Scheme} [IsNoetherian X]
    (f : X ⟶ Y) (v : Y) (T w : X) :
    w ∈ a3sv_pullbackComponentsAt f v T ↔ ccm3_flatPullbackPrime f v w ≠ 0 ∧ w ⤳ T := by
  classical
  simp only [a3sv_pullbackComponentsAt, Finset.mem_filter, Set.Finite.mem_toFinset,
    Function.mem_support]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the support of an extended prime quotient is the
inverse image of its original support on prime spectra. -/
theorem a3sv_extendQuot_support {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal A) (P : PrimeSpectrum B) :
    P ∈ Module.support B ((ModuleCat.extendScalars f).obj (ModuleCat.of A (A ⧸ I))) ↔
      I ≤ P.asIdeal.comap f := by
  letI := f.toAlgebra
  have e : (ModuleCat.extendScalars f).obj (ModuleCat.of A (A ⧸ I)) ≅
      ModuleCat.of B (B ⧸ I.map f) := a3w_extQuot I
  rw [e.toLinearEquiv.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
  exact Ideal.map_le_iff_le_comap


/-- IntersectionProductSV: every prime in the support of a pulled-back stalk
quotient specializes from a component of the scheme-theoretic inverse image. -/
theorem a3sv_pullback_stalk_support {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (v : Y.left) (T : X.left) (hv : v ⤳ f.left T)
    (P : PrimeSpectrum (X.left.presheaf.stalk T))
    (hP : P ∈ Module.support (X.left.presheaf.stalk T)
      ((ModuleCat.extendScalars (f.left.stalkMap T).hom).obj
        (ModuleCat.of (Y.left.presheaf.stalk (f.left T))
          (Y.left.presheaf.stalk (f.left T) ⧸ a3i_stalkIdeal Y.left (f.left T) v)))) :
    ∃ w : X.left, ccm3_flatPullbackPrime f.left v w ≠ 0 ∧
      w ⤳ T ∧ a3i_stalkIdeal X.left T w ≤ P.asIdeal := by
  have hI := (a3sv_extendQuot_support (f.left.stalkMap T).hom _ P).mp hP
  have hvq := (a3sv_stalkIdeal_le_prime_iff Y.left (f.left T) v hv
    (PrimeSpectrum.comap (f.left.stalkMap T).hom P)).mp hI
  have he : Y.left.fromSpecStalk (f.left T)
      (PrimeSpectrum.comap (f.left.stalkMap T).hom P) =
      f.left (X.left.fromSpecStalk T P) :=
    congrArg (fun g : Spec (X.left.presheaf.stalk T) ⟶ Y.left => g P)
      (Scheme.SpecMap_stalkMap_fromSpecStalk f.left (x := T))
  rw [he] at hvq
  obtain ⟨w, hw, hwq⟩ := a3sv_exists_pullback_component f v _ hvq
  have hwT := hwq.trans (a3y_specializes_fromSpecStalk T P)
  exact ⟨w, hw, hwT, (a3sv_stalkIdeal_le_prime_iff X.left T w hwT P).mpr hwq⟩

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a pulled-back stalk quotient expands over the
local pullback components in a proper ambient Tor pairing. -/
theorem a3sv_pullback_stalk_devissage {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (u T : X.left) (v : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hu : u ⤳ T) (hv : v ⤳ f.left T)
    (hT : Order.coheight T = Order.coheight u + Order.coheight v)
    (m : ℕ) (hm : ringKrullDim (X.left.presheaf.stalk T) ≤ m) :
    let N := (ModuleCat.extendScalars (f.left.stalkMap T).hom).obj
      (ModuleCat.of (Y.left.presheaf.stalk (f.left T))
        (Y.left.presheaf.stalk (f.left T) ⧸ a3i_stalkIdeal Y.left (f.left T) v))
    a3s_chi m N (ModuleCat.of (X.left.presheaf.stalk T)
      (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T u)) =
      ∑ w ∈ a3sv_pullbackComponentsAt f.left v T,
        ((a3e_locLen (a3y_ptOr X T w) N).toNat : ℤ) *
          a3s_chi m (ModuleCat.of (X.left.presheaf.stalk T)
            (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T w))
            (ModuleCat.of (X.left.presheaf.stalk T)
              (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T u)) := by
  intro N
  letI := (f.left.stalkMap T).hom.toAlgebra
  haveI : Module.Finite (X.left.presheaf.stalk T) N := Module.Finite.of_surjective
    (a3w_extQuot (B := X.left.presheaf.stalk T) (a3i_stalkIdeal Y.left (f.left T) v)).inv.hom
    ((a3w_extQuot (B := X.left.presheaf.stalk T) (a3i_stalkIdeal Y.left (f.left T) v)).symm.toLinearEquiv.surjective)
  have hmem := a3sv_mem_pullbackComponentsAt f.left v T
  have hcodim (w : X.left) (hw : w ∈ a3sv_pullbackComponentsAt f.left v T) :
      Order.coheight w = Order.coheight v := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top Y.left v)
    exact (ccm3_flatPullbackPrime_codimension_aux f n v hn.symm w ((hmem w).mp hw).1).trans hn
  refine a3sv_stalk_cycle_devissage X u T hu _
    (fun w hw => ((hmem w).mp hw).2)
    (fun w hw => by rw [hcodim w hw, add_comm]; exact hT) ?_ m hm N ?_
  · intro w hw P hwP huP
    apply a3sv_pair_stalk_support X.left u w T (hp w ((hmem w).mp hw).1)
      hu ((hmem w).mp hw).2 (by rw [hcodim w hw]; exact hT) P huP hwP
  · intro P hP
    obtain ⟨w, hw, hwT, hwP⟩ := a3sv_pullback_stalk_support f v T hv P hP
    exact ⟨w, (hmem w).mpr ⟨hw, hwT⟩, hwP⟩

/-- IntersectionProductSV: the map to a component stalk kills exactly the
prime of its image in the target stalk. -/
theorem a3sv_componentStalkMap_kernel {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) (u : X) (t : cycleComponent X u) :
    RingHom.ker ((cycleComponentι X u ≫ f).stalkMap t).hom =
      a3i_stalkIdeal Y (f (cycleComponentι X u t)) (f u) := by
  have hu : u ⤳ cycleComponentι X u t := by
    have h := ((genericPoint_spec (cycleComponent X u)).specializes
      (Set.mem_univ t)).map (cycleComponentι X u).continuous
    simpa only [a3m_cycleComponentι_genericPoint] using h
  rw [Scheme.Hom.stalkMap_comp]
  change (RingHom.ker ((cycleComponentι X u).stalkMap t).hom).comap
    (f.stalkMap (cycleComponentι X u t)).hom = _
  rw [a3y_ker_stalkMap, a3y_comap_stalkIdeal f hu]

/-- IntersectionProductSV: in a finite domain algebra every nonzero element
divides a nonzero element coming from the base. -/
theorem a3sv_finiteDomain_exists_base_multiple {A B : Type u} [CommRing A] [CommRing B]
    [IsDomain B] (f : A →+* B) (hf : f.Finite) (b : B) (hb : b ≠ 0) :
    ∃ a : A, a ∉ RingHom.ker f ∧ b ∣ f a := by
  letI := f.toAlgebra
  haveI : Module.Finite A B := hf
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let R := A ⧸ RingHom.ker f
  letI : Algebra R B := f.kerLift.toAlgebra
  haveI : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Module.Finite R B := Module.Finite.of_restrictScalars_finite A R B
  obtain ⟨c, d, hd, he⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul R (1 : B) hb
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
  refine ⟨a, fun ha => hd (Ideal.Quotient.eq_zero_iff_mem.mpr ha), c, ?_⟩
  change f a * 1 = b * c at he
  simpa only [mul_one] using he


/-- IntersectionProductSV: the fraction ring of a finite domain algebra is
obtained by inverting the base elements outside the kernel. -/
theorem a3sv_finiteDomain_fraction_localization {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [IsDomain B]
    (f : A →+* B) (hf : f.Finite) (P : PrimeSpectrum A)
    (hP : P.asIdeal = RingHom.ker f) [Algebra B C] [IsFractionRing B C] :
    IsLocalization (P.asIdeal.primeCompl.map f) C := by
  apply (IsLocalization.iff_of_le_of_exists_dvd
    (S := C) (P.asIdeal.primeCompl.map f) (nonZeroDivisors B) ?_ ?_).mpr inferInstance
  · rintro b ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun h => ha (hP.symm ▸ RingHom.mem_ker.mpr h))
  · intro b hb
    obtain ⟨a, ha, hd⟩ := a3sv_finiteDomain_exists_base_multiple f hf b
      (nonZeroDivisors.ne_zero hb)
    exact ⟨f a, ⟨a, by change a ∉ P.asIdeal; simpa only [hP] using ha, rfl⟩, hd⟩


/-- IntersectionProductSV: generic length of a finite domain algebra can be
computed in a fraction-ring model over any model of the localized base. -/
theorem a3sv_finiteDomain_locLen {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [IsDomain B]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Algebra A D] [Algebra D C] [IsScalarTower A D C]
    (hf : (algebraMap A B).Finite) [IsFractionRing B C]
    (P : PrimeSpectrum A) (hP : P.asIdeal = RingHom.ker (algebraMap A B))
    [IsLocalization.AtPrime D P.asIdeal] :
    a3e_locLen P B = Module.length D C := by
  haveI : IsLocalization (P.asIdeal.primeCompl.map (algebraMap A B)) C :=
    a3sv_finiteDomain_fraction_localization (C := C) (algebraMap A B) hf P hP
  haveI : IsLocalizedModule P.asIdeal.primeCompl
      (IsScalarTower.toAlgHom A B C).toLinearMap :=
    by
    apply isLocalizedModule_iff_isLocalization.mpr
    change IsLocalization (P.asIdeal.primeCompl.map (algebraMap A B)) C
    exact a3sv_finiteDomain_fraction_localization (C := C) (algebraMap A B) hf P hP
  exact a3q_locLen_eq_length P B C (IsScalarTower.toAlgHom A B C).toLinearMap

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the stalk maps of a closed-immersion pullback form a commuting square. -/
theorem a3sv_closed_pullback_stalk_square
    {W Z C D : Scheme} (t : W ⟶ Z) (i : C ⟶ Z) (j : D ⟶ W) (s : D ⟶ C)
    [IsClosedImmersion i] [IsClosedImmersion j] (h : IsPullback j s t i) (d : D) :
    let e := Z.presheaf.stalkCongr (Inseparable.of_eq
      (congrArg (fun k : D ⟶ Z => k d) h.w))
    t.stalkMap (j d) ≫ (j).stalkMap d =
      e.hom ≫ i.stalkMap (s d) ≫ (s).stalkMap d := by
  dsimp only
  rw [← Scheme.Hom.stalkMap_comp, ← Scheme.Hom.stalkMap_comp]
  exact Scheme.Hom.stalkMap_congr_hom _ _ h.w d


/-- IntersectionProductSV: a morphism from a local spectrum factors through the stalk at its closed-point image. -/
theorem a3sv_factor_fromSpecStalk_at_closedPoint
    {X : Scheme} (R : CommRingCat) [IsLocalRing R]
    (k : Spec R ⟶ X) (x : X) (hx : k (IsLocalRing.closedPoint R) = x) :
    ∃ r : X.presheaf.stalk x ⟶ R,
      Spec.map r ≫ X.fromSpecStalk x = k := by
  subst x
  exact ⟨Scheme.stalkClosedPointTo k, Scheme.Spec_stalkClosedPointTo_fromSpecStalk k⟩


open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the stalk kernel of a pulled-back closed immersion is the extended stalk kernel. -/
theorem a3sv_closed_pullback_stalk_kernel
    {W Z C D : Scheme} (t : W ⟶ Z) (i : C ⟶ Z) (j : D ⟶ W) (s : D ⟶ C)
    [IsClosedImmersion i] [IsClosedImmersion j] (h : IsPullback j s t i) (d : D) :
    let e := Z.presheaf.stalkCongr (Inseparable.of_eq
      (congrArg (fun k : D ⟶ Z => k d) h.w))
    RingHom.ker ((j).stalkMap d).hom =
      (RingHom.ker (e.hom ≫ i.stalkMap (s d)).hom).map
        (t.stalkMap (j d)).hom := by
  let w := j d
  let c := s d
  let e := Z.presheaf.stalkCongr (Inseparable.of_eq
    (congrArg (fun k : D ⟶ Z => k d) h.w))
  let f := t.stalkMap w
  let p := e.hom ≫ i.stalkMap c
  let q := (j).stalkMap d
  let g := (s).stalkMap d
  have hcomm : f ≫ q = p ≫ g := a3sv_closed_pullback_stalk_square t i j s h d
  let J := (RingHom.ker p.hom).map f.hom
  have hle : J ≤ RingHom.ker q.hom := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    change RingHom.ker p.hom ≤ RingHom.ker (f ≫ q).hom
    rw [hcomm]
    intro a ha
    change g.hom (p.hom a) = 0
    rw [ha, map_zero]
  let D := (W.presheaf.stalk w) ⧸ J
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top q.hom) hle
  letI : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hJ
  letI : IsLocalRing D := IsLocalRing.of_surjective' (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective
  let v : W.presheaf.stalk w ⟶ CommRingCat.of D := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have : IsLocalHom v.hom := IsLocalHom.of_surjective v.hom Ideal.Quotient.mk_surjective
  have hp : Function.Surjective p.hom :=
    (i.stalkMap_surjective c).comp (ConcreteCategory.bijective_of_isIso e.hom).2
  have hpv : RingHom.ker p.hom ≤ RingHom.ker (f ≫ v).hom := by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f.hom ha)
  let l : C.presheaf.stalk c ⟶ CommRingCat.of D :=
    CommRingCat.ofHom (p.hom.liftOfSurjective hp ⟨(f ≫ v).hom, hpv⟩)
  have hpl : p ≫ l = f ≫ v := by
    exact CommRingCat.hom_ext (RingHom.liftOfSurjective_comp p.hom hp _)
  let kw := Spec.map v ≫ W.fromSpecStalk w
  let kc := Spec.map l ≫ C.fromSpecStalk c
  have hcone : kw ≫ t = kc ≫ i := by
    dsimp only [kw, kc]
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc]
    have he : Spec.map e.hom ≫ Z.fromSpecStalk (t w) = Z.fromSpecStalk (i c) :=
      by
        dsimp only [e, TopCat.Presheaf.stalkCongr]
        exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
    change Spec.map (f ≫ v) ≫ Z.fromSpecStalk (t w) = _
    rw [← hpl]
    dsimp only [p]
    rw [Category.assoc, Spec.map_comp, Category.assoc, he]
  let k := h.lift kw kc hcone
  have hkd : k (IsLocalRing.closedPoint (CommRingCat.of D)) = d := by
    apply (j).isClosedEmbedding.injective
    change (k ≫ j) _ = w
    rw [h.lift_fst]
    change W.fromSpecStalk w (Spec.map v (IsLocalRing.closedPoint (CommRingCat.of D))) = w
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨r, hr⟩ := a3sv_factor_fromSpecStalk_at_closedPoint (CommRingCat.of D) k d hkd
  have hqr : q ≫ r = v := by
    apply Spec.map_injective
    apply (cancel_mono (W.fromSpecStalk w)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, hr]
    exact h.lift_fst ..
  apply le_antisymm _ hle
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change v.hom a = 0
  rw [← hqr]
  change r.hom (q.hom a) = 0
  rw [ha, map_zero]


/-- IntersectionProductSV: equal scheme points give the same stalk prime
under the canonical identification of their stalks. -/
theorem a3sv_stalkIdeal_comap_congr (X : Scheme) (x y u : X) (h : x = y) :
    (a3i_stalkIdeal X y u).comap (X.presheaf.stalkCongr (Inseparable.of_eq h)).hom.hom =
      a3i_stalkIdeal X x u := by
  subst y
  simp [TopCat.Presheaf.stalkCongr]


open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the inverse-image subscheme stalk is cut out by
the extension of the target prime ideal along the stalk map. -/
theorem a3sv_inverseStalk_kernel {X Y : Scheme} [IsNoetherian Y]
    (f : X ⟶ Y) (v : Y) (y : (ccm3_inverseIdeal f v).subscheme) :
    RingHom.ker ((ccm3_inverseIdeal f v).subschemeι.stalkMap y).hom =
      (a3i_stalkIdeal Y (f ((ccm3_inverseIdeal f v).subschemeι y)) v).map
        (f.stalkMap ((ccm3_inverseIdeal f v).subschemeι y)).hom := by
  let I := ccm3_primeIdeal Y v
  let J := ccm3_inverseIdeal f v
  let g := Scheme.IdealSheafData.subschemeMap J I f (I.le_map_comap f)
  have h : IsPullback J.subschemeι g f I.subschemeι :=
    isPullback_of_isClosedImmersion J.subschemeι I.subschemeι g f
      (Scheme.IdealSheafData.subschemeMap_subschemeι J I f (I.le_map_comap f)).symm
      (by rw [I.ker_subschemeι, J.ker_subschemeι]; rfl)
  have hk := a3y_ker_stalkMap Y v (g y)
  change RingHom.ker (I.subschemeι.stalkMap (g y)).hom =
    a3i_stalkIdeal Y (I.subschemeι (g y)) v at hk
  rw [a3sv_closed_pullback_stalk_kernel f I.subschemeι J.subschemeι g h y]
  congr 1
  change (RingHom.ker (I.subschemeι.stalkMap (g y)).hom).comap
    (Y.presheaf.stalkCongr (Inseparable.of_eq
      (congrArg (fun k : J.subscheme ⟶ Y => k y) h.w))).hom.hom = _
  rw [hk]
  exact a3sv_stalkIdeal_comap_congr Y _ _ v
    (congrArg (fun k : J.subscheme ⟶ Y => k y) h.w)


/-- IntersectionProductSV: inverse-image multiplicity is the length of the
quotient by the extended target prime in the ambient source stalk. -/
theorem a3sv_inverseStalk_length {X Y : Scheme} [IsNoetherian Y]
    (f : X ⟶ Y) (v : Y) (y : (ccm3_inverseIdeal f v).subscheme) :
    Module.length (X.presheaf.stalk ((ccm3_inverseIdeal f v).subschemeι y))
      (X.presheaf.stalk ((ccm3_inverseIdeal f v).subschemeι y) ⧸
        (a3i_stalkIdeal Y (f ((ccm3_inverseIdeal f v).subschemeι y)) v).map
          (f.stalkMap ((ccm3_inverseIdeal f v).subschemeι y)).hom) =
      ccm3_genericLength f v y :=
  a3l_length_quot_ker _ ((ccm3_inverseIdeal f v).subschemeι.stalkMap_surjective y) _
    (a3sv_inverseStalk_kernel f v y)

/-- IntersectionProductSV: the localized length of a quotient is the length
of the quotient by its extended ideal in any local ring model. -/
theorem a3sv_locLen_quotient_model {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (P : PrimeSpectrum A) [IsLocalization.AtPrime B P.asIdeal] (I : Ideal A) :
    a3e_locLen P (A ⧸ I) = Module.length B (B ⧸ I.map (algebraMap A B)) := by
  rw [a3q_locLen_eq_length (B := B) P (A ⧸ I) (B ⊗[A] (A ⧸ I))
    (TensorProduct.mk A B (A ⧸ I) 1)]
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toLinearEquiv.length_eq


/-- IntersectionProductSV: extending a target stalk prime commutes with
specialization of the source stalk. -/
theorem a3sv_pullback_quotient_map {X Y : Scheme.{u}} (f : X ⟶ Y) {w T : X}
    (h : w ⤳ T) (v : Y) (hv : v ⤳ f w) :
    ((a3i_stalkIdeal Y (f T) v).map (f.stalkMap T).hom).map
      (X.presheaf.stalkSpecializes h).hom =
        (a3i_stalkIdeal Y (f w) v).map (f.stalkMap w).hom := by
  rw [← a3q_map_stalkIdeal Y (h.map f.continuous) hv, Ideal.map_map, Ideal.map_map]
  congr 1
  exact congrArg CommRingCat.Hom.hom (f.stalkSpecializes_stalkMap w T h).symm


/-- IntersectionProductSV: once the truncation reaches the regular local
dimension, the prime quotient Tor pairing is Serre's multiplicity. -/
theorem a3sv_chi_quotients_eq_serreMult (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (T u v : X.left) (m : ℕ)
    (hm : ringKrullDim (X.left.presheaf.stalk T) ≤ m) :
    a3s_chi m (ModuleCat.of (X.left.presheaf.stalk T)
      (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T u))
      (ModuleCat.of (X.left.presheaf.stalk T)
        (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T v)) = a3i_serreMult X.left T u v := by
  haveI := a3c_isRegularLocalRing_stalk X T
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top X.left T)
  have hcd : ringKrullDim (X.left.presheaf.stalk T) ≤ c := by
    rw [ringKrullDim_stalk_eq_coheight, ← hc]
    rfl
  have hcm : c ≤ m := by
    rw [ringKrullDim_stalk_eq_coheight, ← hc] at hm
    exact_mod_cast hm
  rw [← a3w_chi_eq_of_le _ _ hcd hcm]
  exact (a3z_serreMult_eq_chi T u v c hc).symm



end HodgeLean.Adapters
