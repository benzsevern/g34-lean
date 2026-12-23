module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyFiniteAlgebraTor

@[expose] public section

/-! # Local intersection assembly: AffineStalks

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: localizing a pulled-back stalk quotient at a
component gives the quotient by the extended prime in the component's ambient stalk. -/
theorem a3sv_pullback_stalk_locLen {X Y : Scheme.{0}} (f : X ⟶ Y) {w T : X}
    (h : w ⤳ T) (v : Y) (hv : v ⤳ f w) :
    a3e_locLen (a3y_pt T w h)
      ((ModuleCat.extendScalars (f.stalkMap T).hom).obj
        (ModuleCat.of (Y.presheaf.stalk (f T)) (Y.presheaf.stalk (f T) ⧸ a3i_stalkIdeal Y (f T) v))) =
      Module.length (X.presheaf.stalk w)
        (X.presheaf.stalk w ⧸ (a3i_stalkIdeal Y (f w) v).map (f.stalkMap w).hom) := by
  letI := (f.stalkMap T).hom.toAlgebra
  have e : (ModuleCat.extendScalars (f.stalkMap T).hom).obj
      (ModuleCat.of (Y.presheaf.stalk (f T)) (Y.presheaf.stalk (f T) ⧸ a3i_stalkIdeal Y (f T) v)) ≅
      ModuleCat.of (X.presheaf.stalk T)
        (X.presheaf.stalk T ⧸ (a3i_stalkIdeal Y (f T) v).map (f.stalkMap T).hom) :=
    a3w_extQuot (a3i_stalkIdeal Y (f T) v)
  rw [a3e_locLen_congr _ e.toLinearEquiv]
  letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  haveI : IsLocalization.AtPrime (X.presheaf.stalk w) (a3y_pt T w h).asIdeal :=
    a3q_isLocalization_stalkSpecializes X h
  rw [a3sv_locLen_quotient_model (B := X.presheaf.stalk w)]
  rw [show algebraMap (X.presheaf.stalk T) (X.presheaf.stalk w) =
    (X.presheaf.stalkSpecializes h).hom from rfl, a3sv_pullback_quotient_map f h v hv]

/-- IntersectionProductSV: the flat pullback cycle coefficient is the
localized length of the pulled-back quotient at any specialization. -/
theorem a3sv_pullback_coeff_locLen {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (v : Y.left) (T w : X.left) (h : w ⤳ T)
    (hw : ccm3_flatPullbackPrime f.left v w ≠ 0) :
    ccm3_flatPullbackPrime f.left v w =
      ((a3e_locLen (a3y_pt T w h)
        ((ModuleCat.extendScalars (f.left.stalkMap T).hom).obj
          (ModuleCat.of (Y.left.presheaf.stalk (f.left T))
            (Y.left.presheaf.stalk (f.left T) ⧸ a3i_stalkIdeal Y.left (f.left T) v)))).toNat : ℚ) := by
  obtain ⟨y, rfl, hy⟩ := (ccm3_flatPullbackPrime_support_aux f v w).mp hw
  rw [ccm3_flatPullbackPrime_coeff_aux f v y hy,
    a3sv_pullback_stalk_locLen f.left h v (a3sv_flatPullback_specializes f v _ hw),
    a3sv_inverseStalk_length]

/-- IntersectionProductSV: the coefficient of intersecting a prime with a
flat pullback is the ambient stalk Tor pairing of its pulled-back quotient. -/
theorem a3sv_pullback_intersect_coeff_chi {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (u T : X.left) (v : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hu : u ⤳ T) (hv : v ⤳ f.left T)
    (hT : Order.coheight T = Order.coheight u + Order.coheight v)
    (m : ℕ) (hm : ringKrullDim (X.left.presheaf.stalk T) ≤ m) :
    (∑ᶠ w : X.left, ccm3_flatPullbackPrime f.left v w * a3i_intersectPrime X.left u w T) =
      (a3s_chi m (ModuleCat.of (X.left.presheaf.stalk T)
        (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T u))
        ((ModuleCat.extendScalars (f.left.stalkMap T).hom).obj
          (ModuleCat.of (Y.left.presheaf.stalk (f.left T))
            (Y.left.presheaf.stalk (f.left T) ⧸ a3i_stalkIdeal Y.left (f.left T) v))) : ℚ) := by
  classical
  let N := (ModuleCat.extendScalars (f.left.stalkMap T).hom).obj
    (ModuleCat.of (Y.left.presheaf.stalk (f.left T))
      (Y.left.presheaf.stalk (f.left T) ⧸ a3i_stalkIdeal Y.left (f.left T) v))
  let U := ModuleCat.of (X.left.presheaf.stalk T)
    (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T u)
  have hs : Function.support (fun w : X.left =>
      ccm3_flatPullbackPrime f.left v w * a3i_intersectPrime X.left u w T) ⊆
      (a3sv_pullbackComponentsAt f.left v T : Set X.left) := by
    intro w hw
    obtain ⟨hw', hi⟩ := mul_ne_zero_iff.mp hw
    exact (a3sv_mem_pullbackComponentsAt f.left v T w).mpr
      ⟨hw', (a3y_comps_spec u w (a3z_intersectPrime_ne_zero X.left u w T hi)).2.1⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  change _ = (a3s_chi m U N : ℚ)
  rw [a3s_chi_symm m U N, a3sv_pullback_stalk_devissage f u T v hp hu hv hT m hm]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hw', hwT⟩ := (a3sv_mem_pullbackComponentsAt f.left v T w).mp hw
  have hcw : Order.coheight w = Order.coheight v := by
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top Y.left v)
    exact (ccm3_flatPullbackPrime_codimension_aux f c v hc.symm w hw').trans hc
  rw [a3z_intersectPrime_apply_of_proper X.left u w T (hp w hw') hu hwT
    (by rw [hcw]; exact hT)]
  rw [a3y_ptOr, dif_pos hwT, ← a3sv_pullback_coeff_locLen f v T w hwT hw']
  congr 1
  rw [a3s_chi_symm m, a3sv_chi_quotients_eq_serreMult X T u w m hm]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a degree-weighted source intersection coefficient
is the target-stalk Tor pairing of the source component stalk. -/
theorem a3sv_pullback_weighted_point {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (u : X.left) (t : cycleComponent X.left u) (v : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hv : v ⤳ f.left (cycleComponentι X.left u t))
    (ht : Order.coheight (cycleComponentι X.left u t) = Order.coheight u + Order.coheight v)
    (m : ℕ) (hm : ringKrullDim (X.left.presheaf.stalk (cycleComponentι X.left u t)) ≤ m) :
    (∑ᶠ w : X.left, ccm3_flatPullbackPrime f.left v w *
      a3i_intersectPrime X.left u w (cycleComponentι X.left u t)) *
        (a1p_degree f.left (cycleComponentι X.left u t) : ℚ) =
      (a3s_chi m
        ((ModuleCat.restrictScalars ((cycleComponentι X.left u ≫ f.left).stalkMap t).hom).obj
          (ModuleCat.of ((cycleComponent X.left u).presheaf.stalk t)
            ((cycleComponent X.left u).presheaf.stalk t)))
        (ModuleCat.of (Y.left.presheaf.stalk (f.left (cycleComponentι X.left u t)))
          (Y.left.presheaf.stalk (f.left (cycleComponentι X.left u t)) ⧸
            a3i_stalkIdeal Y.left (f.left (cycleComponentι X.left u t)) v)) : ℚ) := by
  have hu : u ⤳ cycleComponentι X.left u t := by
    have h := ((genericPoint_spec (cycleComponent X.left u)).specializes
      (Set.mem_univ t)).map (cycleComponentι X.left u).continuous
    simpa only [a3m_cycleComponentι_genericPoint] using h
  rw [a3sv_pullback_intersect_coeff_chi f u _ v hp hu hv ht m hm,
    a3sv_componentStalk_chi_restrict]
  simp only [Int.cast_mul, Int.cast_natCast]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: finiteness on an affine target neighborhood
gives a finite map on its rings of sections. -/
theorem a3sv_finite_restrict_sections {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    (hV : IsAffineOpen V) [IsFinite (f ∣_ V)] :
    IsAffineOpen (f ⁻¹ᵁ V) ∧ (f.app V).hom.Finite := by
  haveI : IsAffine V.toScheme := hV
  refine ⟨isAffine_of_isAffineHom (f ∣_ V), ?_⟩
  have hf := (f ∣_ V).finite_appTop
  rw [morphismRestrict_appTop, CommRingCat.hom_comp,
    RingHom.finite_respectsIso.cancel_right_isIso] at hf
  have hf : (f.app (V.ι ''ᵁ ⊤)).hom.Finite := hf
  rwa [Scheme.Opens.ι_image_top] at hf


/-- IntersectionProductSV: a finite proper fiber has affine coordinates
with a finite source algebra. -/
theorem a3sv_exists_finite_affine_sections {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] (y : Y) (hy : (f ⁻¹' {y}).Finite) :
    ∃ V : Y.Opens, y ∈ V ∧ IsAffineOpen V ∧ IsAffineOpen (f ⁻¹ᵁ V) ∧
      (f.app V).hom.Finite := by
  obtain ⟨V, hyV, hV, hf⟩ := a3sv_exists_affine_finite_neighborhood f y hy
  haveI : IsFinite (f ∣_ V) := hf
  exact ⟨V, hyV, hV, a3sv_finite_restrict_sections f V hV⟩

/-- IntersectionProductSV: the natural residue-field length of a stalk map
is its cycle pushforward degree. -/
theorem a3sv_stalk_residue_length_toNat {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    letI := (f.stalkMap x).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    (Module.length (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField (X.presheaf.stalk x))).toNat = a1p_degree f x := by
  letI := (f.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have hmod : (f.residueFieldMap x).hom.toAlgebra.toModule =
      (inferInstance : Module (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
        (IsLocalRing.ResidueField (X.presheaf.stalk x))) := by
    apply Module.ext
    funext a b
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := Y.presheaf.stalk (f x)) a
    rfl
  rw [Module.length_eq_rank, Cardinal.toNat_toENat]
  unfold a1p_degree Module.finrank
  rw [hmod]
  rfl

/-- IntersectionProductSV: the generic stalk of an integral scheme has
restricted length equal to its residue degree over the target stalk. -/
theorem a3sv_genericStalk_length_degree {X Y : Scheme.{u}} [IsIntegral X] (f : X ⟶ Y) :
    (Module.length (Y.presheaf.stalk (f (genericPoint X)))
      ((ModuleCat.restrictScalars (f.stalkMap (genericPoint X)).hom).obj
        (ModuleCat.of (X.presheaf.stalk (genericPoint X)) (X.presheaf.stalk (genericPoint X))))).toNat =
      a1p_degree f (genericPoint X) := by
  letI := (f.stalkMap (genericPoint X)).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f (genericPoint X)))
      (X.presheaf.stalk (genericPoint X))) := inferInstanceAs
    (IsLocalHom (f.stalkMap (genericPoint X)).hom)
  have hl := IsLocalRing.length_restrictScalars (Y.presheaf.stalk (f (genericPoint X)))
    (X.presheaf.stalk (genericPoint X)) (X.presheaf.stalk (genericPoint X))
  have hone : Module.length (X.presheaf.stalk (genericPoint X))
      (X.presheaf.stalk (genericPoint X)) = 1 := by
    change Module.length X.functionField X.functionField = 1
    exact Module.length_eq_one _ _
  rw [hone, one_mul] at hl
  change (Module.length (Y.presheaf.stalk (f (genericPoint X)))
    (X.presheaf.stalk (genericPoint X))).toNat = _
  rw [hl]
  exact a3sv_stalk_residue_length_toNat f _
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: affine coordinates identify a geometric fiber
with the primes above the coordinate prime of its target point. -/
def a3sv_affineOpenFiberEquiv {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) :
    {x : X // f x = y} ≃
      {P : PrimeSpectrum Γ(X, f ⁻¹ᵁ V) //
        P.comap (f.app V).hom = hV.primeIdealOf ⟨y, hy⟩} := by
  let e := hW.isoSpec.hom.homeomorph
  have hn (x : f ⁻¹ᵁ V) :
      (hW.primeIdealOf x).comap (f.app V).hom =
        hV.primeIdealOf ⟨f x, x.property⟩ := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      IsAffineOpen.comap_primeIdealOf_appLE V hV (f ⁻¹ᵁ V) hW le_rfl x.property
  refine Equiv.ofBijective (fun x => ⟨hW.primeIdealOf ⟨x, by
    change f x ∈ V
    rw [x.property]
    exact hy⟩, ?_⟩) ⟨?_, ?_⟩
  · rw [hn]
    congr 1
    exact Subtype.ext x.property
  · intro x x' h
    apply Subtype.ext
    have he := congrArg hW.fromSpec (congrArg Subtype.val h)
    simpa only [hW.fromSpec_primeIdealOf] using he
  · intro P
    obtain ⟨x, hx⟩ := e.surjective P.val
    change hW.primeIdealOf x = P.val at hx
    have hxy : f x.val = y := by
      have he : hV.primeIdealOf ⟨f x.val, x.property⟩ = hV.primeIdealOf ⟨y, hy⟩ := by
        rw [← hn, hx]
        exact P.property
      have he' := congrArg hV.fromSpec he
      simpa only [hV.fromSpec_primeIdealOf] using he'
    exact ⟨⟨x.val, hxy⟩, Subtype.ext hx⟩

/-- IntersectionProductSV: the affine section algebra localized along
the target stalk. -/
abbrev a3sv_affineStalkAlgebra {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (y : Y) (hy : y ∈ V) :=
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  (Y.presheaf.stalk y) ⊗[Γ(Y, V)] Γ(X, f ⁻¹ᵁ V)


/-- IntersectionProductSV: a finite affine section algebra remains finite
after passage to the target stalk. -/
theorem a3sv_affineStalkAlgebra_finite {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (y : Y) (hy : y ∈ V) (hf : (f.app V).hom.Finite) :
    (algebraMap (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy)).Finite := by
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  haveI : Module.Finite Γ(Y, V) Γ(X, f ⁻¹ᵁ V) := hf
  apply RingHom.finite_algebraMap.mpr
  exact Module.Finite.base_change Γ(Y, V) (Y.presheaf.stalk y) Γ(X, f ⁻¹ᵁ V)


/-- IntersectionProductSV: the stalk base change of an integral affine
source is a domain whenever the chosen target point lies under a source point. -/
theorem a3sv_affineStalkAlgebra_isDomain {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) (V : Y.Opens) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (f ⁻¹ᵁ V)) (x : X) (hx : f x ∈ V) :
    IsDomain (a3sv_affineStalkAlgebra f V (f x) hx) := by
  let R := Γ(Y, V)
  let S := Γ(X, f ⁻¹ᵁ V)
  let A := Y.presheaf.stalk (f x)
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨f x, hx⟩
  let B := A ⊗[R] S
  letI : Algebra S B := Algebra.TensorProduct.rightAlgebra
  let P := hV.primeIdealOf ⟨f x, hx⟩
  let Q := hW.primeIdealOf ⟨x, hx⟩
  haveI : Nonempty (f ⁻¹ᵁ V) := ⟨⟨x, hx⟩⟩
  haveI : IsLocalization.AtPrime A P.asIdeal := hV.isLocalization_stalk ⟨f x, hx⟩
  haveI : IsLocalization (P.asIdeal.primeCompl.map (algebraMap R S)) B :=
    IsLocalization.tensorRight A P.asIdeal.primeCompl
  apply IsLocalization.isDomain_of_le_nonZeroDivisors B
    (M := P.asIdeal.primeCompl.map (algebraMap R S))
  rintro s ⟨r, hr, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  intro he
  have hn : Q.comap (f.app V).hom = P := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      IsAffineOpen.comap_primeIdealOf_appLE V hV (f ⁻¹ᵁ V) hW le_rfl hx
  apply hr
  change r ∈ P.asIdeal
  rw [← hn]
  change (f.app V).hom r ∈ Q.asIdeal
  rw [show (f.app V).hom r = 0 from he]
  exact Q.asIdeal.zero_mem

/-- IntersectionProductSV: the section algebra over the target stalk maps
naturally to every source stalk above that target point. -/
def a3sv_affineStalkAlgebra_toStalk {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (x : X) (hx : f x ∈ V) :
    a3sv_affineStalkAlgebra f V (f x) hx →+* X.presheaf.stalk x := by
  let R := Γ(Y, V)
  let S := Γ(X, f ⁻¹ᵁ V)
  let A := Y.presheaf.stalk (f x)
  let C := X.presheaf.stalk x
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨f x, hx⟩
  letI : Algebra A C := (f.stalkMap x).hom.toAlgebra
  letI : Algebra R C := ((f.stalkMap x).hom.comp (Y.presheaf.germ V (f x) hx).hom).toAlgebra
  haveI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' rfl
  let g : S →ₐ[R] C :=
    { (X.presheaf.germ (f ⁻¹ᵁ V) x hx).hom with
      commutes' := fun r => (f.germ_stalkMap_apply V x hx r).symm }
  exact (Algebra.TensorProduct.lift (Algebra.ofId A C) g
    (fun _ _ => Commute.all _ _)).toRingHom


/-- IntersectionProductSV: the natural source-stalk map extends the
target stalk map. -/
theorem a3sv_affineStalkAlgebra_toStalk_left {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (x : X) (hx : f x ∈ V) :
    (a3sv_affineStalkAlgebra_toStalk f V x hx).comp
      (algebraMap (Y.presheaf.stalk (f x)) (a3sv_affineStalkAlgebra f V (f x) hx)) =
      (f.stalkMap x).hom := by
  ext a
  simp only [a3sv_affineStalkAlgebra_toStalk, RingHom.comp_apply,
    Algebra.TensorProduct.algebraMap_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl


/-- IntersectionProductSV: the natural source-stalk map extends the
source germ map on affine sections. -/
theorem a3sv_affineStalkAlgebra_toStalk_right {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (x : X) (hx : f x ∈ V) :
    letI := (f.app V).hom.toAlgebra
    letI := Y.presheaf.algebra_section_stalk ⟨f x, hx⟩
    letI : Algebra Γ(X, f ⁻¹ᵁ V) (a3sv_affineStalkAlgebra f V (f x) hx) :=
      Algebra.TensorProduct.rightAlgebra
    (a3sv_affineStalkAlgebra_toStalk f V x hx).comp
      (algebraMap Γ(X, f ⁻¹ᵁ V) (a3sv_affineStalkAlgebra f V (f x) hx)) =
      (X.presheaf.germ (f ⁻¹ᵁ V) x hx).hom := by
  ext s
  simp [a3sv_affineStalkAlgebra_toStalk,
    Algebra.TensorProduct.right_algebraMap_apply]

/-- IntersectionProductSV: compatibility over the unlocalized base
extends uniquely across localization of that base. -/
theorem a3sv_localization_scalarTower {R S A B C : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra R C]
    [Algebra S B] [Algebra S C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower R S B] [IsScalarTower R S C]
    [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower S B C]
    (M : Submonoid R) [IsLocalization M A] : IsScalarTower A B C := by
  apply IsScalarTower.of_algebraMap_eq'
  apply IsLocalization.ringHom_ext M
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R A B,
    IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq S B C, ← IsScalarTower.algebraMap_eq R S C,
    ← IsScalarTower.algebraMap_eq R A C]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: localization of the finite affine stalk algebra
at a fiber prime is the corresponding source stalk as a target-stalk module. -/
def a3sv_affineStalkAlgebra_stalkIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (x : X) (hx : f x ∈ V) :
    letI := (f.app V).hom.toAlgebra
    letI := Y.presheaf.algebra_section_stalk ⟨f x, hx⟩
    letI : Algebra Γ(X, f ⁻¹ᵁ V) (a3sv_affineStalkAlgebra f V (f x) hx) :=
      Algebra.TensorProduct.rightAlgebra
    ∀ (Q : PrimeSpectrum (a3sv_affineStalkAlgebra f V (f x) hx)),
      Q.comap (algebraMap Γ(X, f ⁻¹ᵁ V) (a3sv_affineStalkAlgebra f V (f x) hx)) =
        hW.primeIdealOf ⟨x, hx⟩ →
      ((ModuleCat.restrictScalars
        (algebraMap (Y.presheaf.stalk (f x)) (Localization.AtPrime Q.asIdeal))).obj
          (ModuleCat.of (Localization.AtPrime Q.asIdeal) (Localization.AtPrime Q.asIdeal)) ≅
      (ModuleCat.restrictScalars (f.stalkMap x).hom).obj
          (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) := by
  let R := Γ(Y, V)
  let S := Γ(X, f ⁻¹ᵁ V)
  let A := Y.presheaf.stalk (f x)
  let C := X.presheaf.stalk x
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨f x, hx⟩
  let B := A ⊗[R] S
  letI : Algebra S B := Algebra.TensorProduct.rightAlgebra
  intro Q hQ
  let D := Localization.AtPrime Q.asIdeal
  let P := hV.primeIdealOf ⟨f x, hx⟩
  letI : Algebra S C := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  letI : Algebra A C := (f.stalkMap x).hom.toAlgebra
  letI : Algebra R C := ((X.presheaf.germ (f ⁻¹ᵁ V) x hx).hom.comp (f.app V).hom).toAlgebra
  haveI : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun r =>
    (f.germ_stalkMap_apply V x hx r).symm
  haveI : IsLocalization.AtPrime A P.asIdeal := hV.isLocalization_stalk ⟨f x, hx⟩
  haveI : IsLocalization (P.asIdeal.primeCompl.map (algebraMap R S)) B :=
    IsLocalization.tensorRight A P.asIdeal.primeCompl
  haveI : IsLocalization.AtPrime D (Q.comap (algebraMap S B)).asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (P.asIdeal.primeCompl.map (algebraMap R S)) D Q.asIdeal
  haveI : IsLocalization.AtPrime C (Q.comap (algebraMap S B)).asIdeal := by
    rw [hQ]
    exact hW.isLocalization_stalk ⟨x, hx⟩
  exact a3sv_localization_modelModuleIso (R := R) (S := S) (A := A)
    (C := D) (D := C) P.asIdeal.primeCompl (Q.comap (algebraMap S B))

/-- IntersectionProductSV: localization into a domain stalk is injective
when the source section ring is a domain. -/
theorem a3sv_localization_algebraMap_injective {S B C : Type u}
    [CommRing S] [CommRing B] [CommRing C] [IsDomain S]
    [Algebra S B] [Algebra S C] [Algebra B C] [IsScalarTower S B C]
    (M : Submonoid S) [IsLocalization M B]
    (hC : Function.Injective (algebraMap S C)) :
    Function.Injective (algebraMap B C) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm ?_ bot_le
  intro b hb
  obtain ⟨⟨s, m⟩, he⟩ := IsLocalization.surj M b
  have hs : algebraMap S C s = 0 := by
    rw [IsScalarTower.algebraMap_apply S B C, ← he, map_mul,
      RingHom.mem_ker.mp hb, zero_mul]
  have hs0 : s = 0 := hC (by simpa using hs)
  have he0 : b * algebraMap S B m = 0 := by simpa [hs0] using he
  exact (IsLocalization.map_units B m).mul_left_eq_zero.mp he0

/-- IntersectionProductSV: the natural map from an integral affine stalk
algebra to a source stalk is injective. -/
theorem a3sv_affineStalkAlgebra_toStalk_injective {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) (V : Y.Opens) (hV : IsAffineOpen V)
    (x : X) (hx : f x ∈ V) :
    Function.Injective (a3sv_affineStalkAlgebra_toStalk f V x hx) := by
  let R := Γ(Y, V)
  let S := Γ(X, f ⁻¹ᵁ V)
  let A := Y.presheaf.stalk (f x)
  let C := X.presheaf.stalk x
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨f x, hx⟩
  let B := A ⊗[R] S
  letI : Algebra S B := Algebra.TensorProduct.rightAlgebra
  letI : Algebra S C := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  letI : Algebra B C := (a3sv_affineStalkAlgebra_toStalk f V x hx).toAlgebra
  haveI : IsScalarTower S B C := IsScalarTower.of_algebraMap_eq'
    (a3sv_affineStalkAlgebra_toStalk_right f V x hx).symm
  let P := hV.primeIdealOf ⟨f x, hx⟩
  haveI : Nonempty (f ⁻¹ᵁ V) := ⟨⟨x, hx⟩⟩
  haveI : IsLocalization.AtPrime A P.asIdeal := hV.isLocalization_stalk ⟨f x, hx⟩
  haveI : IsLocalization (P.asIdeal.primeCompl.map (algebraMap R S)) B :=
    IsLocalization.tensorRight A P.asIdeal.primeCompl
  exact a3sv_localization_algebraMap_injective (B := B) (C := C)
    (P.asIdeal.primeCompl.map (algebraMap R S)) (germ_injective_of_isIntegral X x hx)


/-- IntersectionProductSV: the finite affine stalk algebra and any source
stalk above its base point have the same kernel over the target stalk. -/
theorem a3sv_affineStalkAlgebra_kernel {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) (V : Y.Opens) (hV : IsAffineOpen V) (x : X) (hx : f x ∈ V) :
    RingHom.ker (algebraMap (Y.presheaf.stalk (f x))
      (a3sv_affineStalkAlgebra f V (f x) hx)) = RingHom.ker (f.stalkMap x).hom := by
  rw [← a3sv_affineStalkAlgebra_toStalk_left f V x hx,
    RingHom.ker_comp_of_injective _ (a3sv_affineStalkAlgebra_toStalk_injective f V hV x hx)]

/-- IntersectionProductSV: a stalk map from an integral source has kernel
the stalk prime of the image of the generic point. -/
theorem a3sv_integral_stalkMap_kernel {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) (x : X) :
    RingHom.ker (f.stalkMap x).hom = a3i_stalkIdeal Y (f x) (f (genericPoint X)) := by
  have he := a3y_comap_stalkIdeal f (genericPoint_specializes x)
  rw [a3c_stalkIdeal_genericPoint] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the generic localized length of the finite
affine stalk algebra equals the residue degree of the source generic point. -/
theorem a3sv_affineStalkAlgebra_genericLength {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) (V : Y.Opens) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (f ⁻¹ᵁ V)) (x : X) (hx : f x ∈ V)
    (hf : (f.app V).hom.Finite) :
    (a3e_locLen (a3y_pt (f x) (f (genericPoint X))
      ((genericPoint_specializes x).map f.continuous))
      (a3sv_affineStalkAlgebra f V (f x) hx)).toNat = a1p_degree f (genericPoint X) := by
  let R := Γ(Y, V)
  let S := Γ(X, f ⁻¹ᵁ V)
  let A := Y.presheaf.stalk (f x)
  let C := X.presheaf.stalk x
  let D := Y.presheaf.stalk (f (genericPoint X))
  let K := X.functionField
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨f x, hx⟩
  let B := A ⊗[R] S
  letI : Algebra S B := Algebra.TensorProduct.rightAlgebra
  letI : Algebra S C := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  letI : Algebra B K := ((algebraMap C K).comp
    (a3sv_affineStalkAlgebra_toStalk f V x hx)).toAlgebra
  let h := (genericPoint_specializes x).map f.continuous
  letI : Algebra A D := (Y.presheaf.stalkSpecializes h).hom.toAlgebra
  letI : Algebra D K := (f.stalkMap (genericPoint X)).hom.toAlgebra
  letI : Algebra A K := ((f.stalkMap (genericPoint X)).hom.comp
    (Y.presheaf.stalkSpecializes h).hom).toAlgebra
  haveI : IsScalarTower A D K := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A B K := by
    apply IsScalarTower.of_algebraMap_eq'
    change (f.stalkMap (genericPoint X)).hom.comp (Y.presheaf.stalkSpecializes h).hom =
      ((algebraMap C K).comp (a3sv_affineStalkAlgebra_toStalk f V x hx)).comp
        (algebraMap A B)
    rw [RingHom.comp_assoc, a3sv_affineStalkAlgebra_toStalk_left]
    exact congrArg CommRingCat.Hom.hom
      (f.stalkSpecializes_stalkMap (genericPoint X) x (genericPoint_specializes x))
  haveI : Nonempty (f ⁻¹ᵁ V) := ⟨⟨x, hx⟩⟩
  haveI : IsScalarTower S C K := functionField_isScalarTower X (f ⁻¹ᵁ V) ⟨x, hx⟩
  haveI : IsScalarTower S B K := by
    apply IsScalarTower.of_algebraMap_eq'
    change algebraMap S K = ((algebraMap C K).comp
      (a3sv_affineStalkAlgebra_toStalk f V x hx)).comp (algebraMap S B)
    rw [RingHom.comp_assoc, a3sv_affineStalkAlgebra_toStalk_right]
    exact IsScalarTower.algebraMap_eq S C K
  let P := hV.primeIdealOf ⟨f x, hx⟩
  haveI : IsLocalization.AtPrime A P.asIdeal := hV.isLocalization_stalk ⟨f x, hx⟩
  haveI : IsLocalization (P.asIdeal.primeCompl.map (algebraMap R S)) B :=
    IsLocalization.tensorRight A P.asIdeal.primeCompl
  haveI : IsDomain B := a3sv_affineStalkAlgebra_isDomain f V hV hW x hx
  haveI : IsFractionRing S K := functionField_isFractionRing_of_isAffineOpen X (f ⁻¹ᵁ V) hW
  haveI : IsFractionRing B K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (P.asIdeal.primeCompl.map (algebraMap R S)) B K
  let q := a3y_pt (f x) (f (genericPoint X)) h
  haveI : IsLocalization.AtPrime D q.asIdeal := a3q_isLocalization_stalkSpecializes Y h
  have hq : q.asIdeal = RingHom.ker (algebraMap A B) := by
    rw [a3sv_affineStalkAlgebra_kernel f V hV x hx, a3sv_integral_stalkMap_kernel]
    rfl
  have hl := a3sv_finiteDomain_locLen (A := A) (B := B) (C := K) (D := D)
    (a3sv_affineStalkAlgebra_finite f V (f x) hx hf) q hq
  change (a3e_locLen q B).toNat = _
  rw [hl]
  exact a3sv_genericStalk_length_degree f

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: local Tor pairings in affine fiber coordinates
are the Tor pairings of the corresponding source stalks. -/
theorem a3sv_affineStalkAlgebra_chi_atFiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y v : Y) (hy : y ∈ V) (t : X) (ht : f t = y) :
    letI := (f.app V).hom.toAlgebra
    letI := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
    letI : Algebra Γ(X, f ⁻¹ᵁ V) (a3sv_affineStalkAlgebra f V y hy) :=
      Algebra.TensorProduct.rightAlgebra
    ∀ (Q : PrimeSpectrum (a3sv_affineStalkAlgebra f V y hy)),
      Q.comap (algebraMap Γ(X, f ⁻¹ᵁ V) (a3sv_affineStalkAlgebra f V y hy)) =
        hW.primeIdealOf ⟨t, by change f t ∈ V; rw [ht]; exact hy⟩ →
      ∀ m : ℕ,
      a3s_chi m
        ((ModuleCat.restrictScalars
          (algebraMap (Y.presheaf.stalk y) (Localization.AtPrime Q.asIdeal))).obj
            (ModuleCat.of (Localization.AtPrime Q.asIdeal) (Localization.AtPrime Q.asIdeal)))
        (ModuleCat.of (Y.presheaf.stalk y) (Y.presheaf.stalk y ⧸ a3i_stalkIdeal Y y v)) =
      a3s_chi m ((ModuleCat.restrictScalars (f.stalkMap t).hom).obj
          (ModuleCat.of (X.presheaf.stalk t) (X.presheaf.stalk t)))
        (ModuleCat.of (Y.presheaf.stalk (f t)) (Y.presheaf.stalk (f t) ⧸ a3i_stalkIdeal Y (f t) v)) := by
  subst y
  intro Q hQ m
  exact a3s_chi_congr (a3sv_affineStalkAlgebra_stalkIso f V hV hW t hy Q hQ) _ m

/-- IntersectionProductSV: the finite-algebra Euler sum can be indexed by
the subtype of primes in its closed fiber. -/
theorem a3sv_finiteAlgebra_chi_finsum {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra A B]
    (hf : (algebraMap A B).Finite) (N : ModuleCat.{0} A) [Module.Finite A N]
    (hproper : ∀ Q : PrimeSpectrum A,
      Module.annihilator A ((ModuleCat.restrictScalars (algebraMap A B)).obj
        (ModuleCat.of B B)) ≤ Q.asIdeal →
      Module.annihilator A N ≤ Q.asIdeal → Q = IsLocalRing.closedPoint A) (m : ℕ) :
    a3s_chi m ((ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)) N =
      ∑ᶠ P : {P : PrimeSpectrum B //
          P.comap (algebraMap A B) = IsLocalRing.closedPoint A},
        a3s_chi m
          ((ModuleCat.restrictScalars (algebraMap A (Localization.AtPrime P.val.asIdeal))).obj
            (ModuleCat.of (Localization.AtPrime P.val.asIdeal) (Localization.AtPrime P.val.asIdeal))) N := by
  rw [a3sv_finiteAlgebra_chi_sum hf N hproper m]
  let F (P : PrimeSpectrum B) := a3s_chi m
    ((ModuleCat.restrictScalars (algebraMap A (Localization.AtPrime P.asIdeal))).obj
      (ModuleCat.of (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal))) N
  change (∑ P ∈ a3sv_finiteAlgebraFiber (algebraMap A B) hf (IsLocalRing.closedPoint A), F P) =
    ∑ᶠ P : {P : PrimeSpectrum B // P.comap (algebraMap A B) = IsLocalRing.closedPoint A}, F P.val
  rw [finsum_subtype_eq_finsum_cond]
  have hs : {P : PrimeSpectrum B | P.comap (algebraMap A B) = IsLocalRing.closedPoint A} =
      (a3sv_finiteAlgebraFiber (algebraMap A B) hf (IsLocalRing.closedPoint A) : Set _) := by
    ext P
    exact (a3sv_mem_finiteAlgebraFiber (algebraMap A B) hf _ P).symm
  change _ = ∑ᶠ P ∈ {P : PrimeSpectrum B | P.comap (algebraMap A B) = IsLocalRing.closedPoint A}, _
  rw [hs, finsum_mem_coe_finset]


/-- IntersectionProductSV: the annihilator of a restricted regular module
is the kernel of the defining algebra map. -/
theorem a3sv_annihilator_algebraUnit {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) :
    Module.annihilator A ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) =
      RingHom.ker f := by
  ext a
  rw [Module.mem_annihilator, RingHom.mem_ker]
  constructor
  · intro h
    have h1 := h (1 : B)
    change f a * 1 = 0 at h1
    simpa only [mul_one] using h1
  · intro h b
    change f a * (show B from b) = 0
    rw [h, zero_mul]


set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the finite affine algebra Tor pairing is the
sum of source-stalk Tor pairings over its geometric fiber. -/
theorem a3sv_affineStalkAlgebra_chi_fiber {X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (f : X ⟶ Y) (V : Y.Opens) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (f ⁻¹ᵁ V)) (y v : Y) (hy : y ∈ V)
    (hf : (f.app V).hom.Finite)
    (hproper : ∀ P : PrimeSpectrum (Y.presheaf.stalk y),
      RingHom.ker (algebraMap (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy)) ≤ P.asIdeal →
      a3i_stalkIdeal Y y v ≤ P.asIdeal → P = IsLocalRing.closedPoint _) (m : ℕ) :
    a3s_chi m ((ModuleCat.restrictScalars
      (algebraMap (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy))).obj
        (ModuleCat.of (a3sv_affineStalkAlgebra f V y hy) (a3sv_affineStalkAlgebra f V y hy)))
      (ModuleCat.of (Y.presheaf.stalk y) (Y.presheaf.stalk y ⧸ a3i_stalkIdeal Y y v)) =
    ∑ᶠ t : {t : X // f t = y},
      a3s_chi m ((ModuleCat.restrictScalars (f.stalkMap t.val).hom).obj
          (ModuleCat.of (X.presheaf.stalk t.val) (X.presheaf.stalk t.val)))
        (ModuleCat.of (Y.presheaf.stalk (f t.val))
          (Y.presheaf.stalk (f t.val) ⧸ a3i_stalkIdeal Y (f t.val) v)) := by
  let R := Γ(Y, V)
  let S := Γ(X, f ⁻¹ᵁ V)
  let A := Y.presheaf.stalk y
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  let B := A ⊗[R] S
  letI : Algebra S B := Algebra.TensorProduct.rightAlgebra
  let P := hV.primeIdealOf ⟨y, hy⟩
  haveI : IsLocalization.AtPrime A P.asIdeal := hV.isLocalization_stalk ⟨y, hy⟩
  haveI : IsLocalization (P.asIdeal.primeCompl.map (algebraMap R S)) B :=
    IsLocalization.tensorRight A P.asIdeal.primeCompl
  let N := ModuleCat.of A (A ⧸ a3i_stalkIdeal Y y v)
  have hp : ∀ Q : PrimeSpectrum A,
      Module.annihilator A ((ModuleCat.restrictScalars (algebraMap A B)).obj
        (ModuleCat.of B B)) ≤ Q.asIdeal → Module.annihilator A N ≤ Q.asIdeal →
        Q = IsLocalRing.closedPoint A := by
    simpa only [N, a3sv_annihilator_algebraUnit, Ideal.annihilator_quotient] using hproper
  rw [a3sv_finiteAlgebra_chi_finsum (a3sv_affineStalkAlgebra_finite f V y hy hf) N hp m]
  let e₁ := a3sv_localizationFiberEquiv (R := R) (S := S) (A := A) (B := B) P
  let e₂ := a3sv_affineOpenFiberEquiv f V hV hW y hy
  let e := e₁.trans e₂.symm
  apply finsum_eq_of_bijective e e.bijective
  intro Q
  have he := congrArg Subtype.val (e₂.apply_symm_apply (e₁ Q))
  change hW.primeIdealOf ⟨(e Q).val, _⟩ = Q.val.comap (algebraMap S B) at he
  exact a3sv_affineStalkAlgebra_chi_atFiber f V hV hW y v hy (e Q).val (e Q).property
    Q.val he.symm m

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: devissage of the finite affine stalk algebra
expresses its proper Tor pairing using the generic image multiplicity. -/
theorem a3sv_affineStalkAlgebra_chi_generic {X : Scheme.{0}} [IsIntegral X]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y.left) (V : Y.left.Opens) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (f ⁻¹ᵁ V)) (x : X) (hx : f x ∈ V)
    (hf : (f.app V).hom.Finite) (v : Y.left)
    (hp : a3i_MeetProperly Y.left (f (genericPoint X)) v)
    (hv : v ⤳ f x)
    (ht : Order.coheight (f x) = Order.coheight (f (genericPoint X)) + Order.coheight v)
    (m : ℕ) (hm : ringKrullDim (Y.left.presheaf.stalk (f x)) ≤ m) :
    a3s_chi m ((ModuleCat.restrictScalars
      (algebraMap (Y.left.presheaf.stalk (f x)) (a3sv_affineStalkAlgebra f V (f x) hx))).obj
        (ModuleCat.of (a3sv_affineStalkAlgebra f V (f x) hx) (a3sv_affineStalkAlgebra f V (f x) hx)))
      (ModuleCat.of (Y.left.presheaf.stalk (f x))
        (Y.left.presheaf.stalk (f x) ⧸ a3i_stalkIdeal Y.left (f x) v)) =
      (a1p_degree f (genericPoint X) : ℤ) * a3i_serreMult Y.left (f x) (f (genericPoint X)) v := by
  let A := Y.left.presheaf.stalk (f x)
  let B := a3sv_affineStalkAlgebra f V (f x) hx
  let M := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  haveI : Module.Finite A M := a3sv_affineStalkAlgebra_finite f V (f x) hx hf
  have hu := (genericPoint_specializes x).map f.continuous
  have hk : Module.annihilator A M = a3i_stalkIdeal Y.left (f x) (f (genericPoint X)) := by
    rw [a3sv_annihilator_algebraUnit, a3sv_affineStalkAlgebra_kernel f V hV x hx,
      a3sv_integral_stalkMap_kernel]
  have he := a3sv_stalk_prime_devissage Y (f (genericPoint X)) v (f x) hu hv ht
    (a3sv_pair_stalk_support Y.left _ _ _ hp hu hv ht) m hm M
    (fun P hP => hk ▸ Module.annihilator_le_of_mem_support hP)
  rw [a3sv_chi_quotients_eq_serreMult Y (f x) (f (genericPoint X)) v m hm] at he
  have hg : (a3e_locLen (a3y_pt (f x) (f (genericPoint X)) hu) M).toNat =
      a1p_degree f (genericPoint X) := by
    have hmod : Module.compHom B (algebraMap A B) = (inferInstance : Module A B) := by
      apply Module.ext
      funext a b
      exact (Algebra.smul_def a b).symm
    simpa +instances only [M, ModuleCat.restrictScalars, ModuleCat.RestrictScalars.obj',
      ModuleCat.of, hmod] using a3sv_affineStalkAlgebra_genericLength f V hV hW x hx hf
  rwa [hg] at he

/-- IntersectionProductSV: every specialization of the generic image of
a proper integral source has a point above it. -/
theorem a3sv_proper_integral_fiber_nonempty {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) [IsProper f] (y : Y) (hy : f (genericPoint X) ⤳ y) :
    ∃ x : X, f x = y := by
  apply closure_minimal (Set.singleton_subset_iff.mpr
    (show f (genericPoint X) ∈ Set.range f from ⟨genericPoint X, rfl⟩))
    f.isClosedMap.isClosed_range
  exact specializes_iff_mem_closure.mp hy


/-- IntersectionProductSV: the sum of source-stalk Tor pairings over a
finite proper fiber is the generic degree times the image-prime pairing. -/
theorem a3sv_proper_integral_tor_fiber {X : Scheme.{0}} [IsIntegral X]
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y.left) [IsProper f] (y v : Y.left)
    (hfin : (f ⁻¹' {y}).Finite) (hu : f (genericPoint X) ⤳ y)
    (hp : a3i_MeetProperly Y.left (f (genericPoint X)) v) (hv : v ⤳ y)
    (ht : Order.coheight y = Order.coheight (f (genericPoint X)) + Order.coheight v)
    (m : ℕ) (hm : ringKrullDim (Y.left.presheaf.stalk y) ≤ m) :
    (∑ᶠ t : {t : X // f t = y},
      a3s_chi m ((ModuleCat.restrictScalars (f.stalkMap t.val).hom).obj
          (ModuleCat.of (X.presheaf.stalk t.val) (X.presheaf.stalk t.val)))
        (ModuleCat.of (Y.left.presheaf.stalk (f t.val))
          (Y.left.presheaf.stalk (f t.val) ⧸ a3i_stalkIdeal Y.left (f t.val) v))) =
      (a1p_degree f (genericPoint X) : ℤ) * a3i_serreMult Y.left y (f (genericPoint X)) v := by
  obtain ⟨x, rfl⟩ := a3sv_proper_integral_fiber_nonempty f y hu
  obtain ⟨V, hx, hV, hW, hf⟩ := a3sv_exists_finite_affine_sections f (f x) hfin
  have hproper : ∀ P : PrimeSpectrum (Y.left.presheaf.stalk (f x)),
      RingHom.ker (algebraMap (Y.left.presheaf.stalk (f x))
        (a3sv_affineStalkAlgebra f V (f x) hx)) ≤ P.asIdeal →
      a3i_stalkIdeal Y.left (f x) v ≤ P.asIdeal → P = IsLocalRing.closedPoint _ := by
    rw [a3sv_affineStalkAlgebra_kernel f V hV x hx, a3sv_integral_stalkMap_kernel]
    exact a3sv_pair_stalk_support Y.left _ _ _ hp hu hv ht
  rw [← a3sv_affineStalkAlgebra_chi_fiber f V hV hW (f x) v hx hf hproper m]
  exact a3sv_affineStalkAlgebra_chi_generic Y f V hV hW x hx hf v hp hv ht m hm

/-- IntersectionProductSV: source-prime points over a target intersection
component have the expected source intersection codimension. -/
theorem a3sv_source_prime_fiber_coheight {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left] (u : X.left) (v z : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hd : 0 < a1p_degree f.left u) (hz : z ∈ a3y_comps (f.left u) v)
    (q : X.left) (huq : u ⤳ q) (hfq : f.left q = z) :
    Order.coheight q = Order.coheight u + Order.coheight v := by
  obtain ⟨w, hw, hqw⟩ := a3sv_point_over_image_component f u v z hp hd hz q huq hfq
  rw [a3y_coheight_comps u w (hp w hw) hqw]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top Y.left v)
  rw [ccm3_flatPullbackPrime_codimension_aux f n v hn.symm w hw, hn]


/-- IntersectionProductSV: the pullback intersection coefficient vanishes
away from the closure of the source prime. -/
theorem a3sv_pullback_intersect_eq_zero_of_not_specializes
    {X Y : Scheme.{u}} [IsNoetherian X] (f : X ⟶ Y) (u t : X) (v : Y)
    (hu : ¬ u ⤳ t) :
    (∑ᶠ w : X, ccm3_flatPullbackPrime f v w * a3i_intersectPrime X u w t) = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro w
  have hi : a3i_intersectPrime X u w t = 0 := by
    by_contra h
    exact hu (a3y_comps_spec u w (a3z_intersectPrime_ne_zero X u w t h)).1
  rw [hi, mul_zero]


/-- IntersectionProductSV: the ambient fiber coefficient sum is supported
on the source prime and can be indexed by its component scheme. -/
theorem a3sv_pullback_fiber_reindex {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) (u : X) (v z : Y) :
    (∑ᶠ t : f ⁻¹' {z},
      (∑ᶠ w : X, ccm3_flatPullbackPrime f v w * a3i_intersectPrime X u w t) *
        (a1p_degree f t : ℚ)) =
    ∑ᶠ t : {t : cycleComponent X u // (cycleComponentι X u ≫ f) t = z},
      (∑ᶠ w : X, ccm3_flatPullbackPrime f v w *
        a3i_intersectPrime X u w (cycleComponentι X u t.val)) *
          (a1p_degree f (cycleComponentι X u t.val) : ℚ) := by
  classical
  let e : {t : cycleComponent X u // (cycleComponentι X u ≫ f) t = z} → f ⁻¹' {z} :=
    fun t => ⟨cycleComponentι X u t.val, t.property⟩
  have hi : Function.Injective e := by
    intro t t' h
    have he : (e t).val = (e t').val := congrArg (fun s : f ⁻¹' {z} => s.val) h
    exact Subtype.ext ((cycleComponentι X u).isClosedEmbedding.injective he)
  let F (t : f ⁻¹' {z}) : ℚ :=
    (∑ᶠ w : X, ccm3_flatPullbackPrime f v w * a3i_intersectPrime X u w t) *
      (a1p_degree f t : ℚ)
  have hs : Function.support F ⊆ Set.range e := by
    intro t ht
    have hu : u ⤳ t.val := by
      by_contra h
      exact ht (by simp only [F, a3sv_pullback_intersect_eq_zero_of_not_specializes f u t v h, zero_mul])
    have hr : t.val ∈ Set.range (cycleComponentι X u) := by
      rw [range_cycleComponentι]
      exact specializes_iff_mem_closure.mp hu
    obtain ⟨q, hq⟩ := hr
    refine ⟨⟨q, ?_⟩, Subtype.ext hq⟩
    change f (cycleComponentι X u q) = z
    rw [hq]
    exact t.property
  change (∑ᶠ t, F t) = ∑ᶠ t, F (e t)
  rw [← finsum_mem_range hi, finsum_mem_def, Set.indicator_eq_self.mpr hs]


end HodgeLean.Adapters
