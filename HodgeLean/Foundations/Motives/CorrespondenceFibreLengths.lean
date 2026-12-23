module

public import HodgeLean.Foundations.Motives.CorrespondenceDegreeBaseChange

@[expose] public section

/-! # Length decompositions over geometric fibres
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
universe u

/-- The local multiplicity of a ring as its own module is the length of its local ring.
Source: Fulton, Intersection Theory, second edition, §1.5. -/
theorem locLen_ring_eq_local_length {B : Type u} [CommRing B] (P : PrimeSpectrum B) :
    a3e_locLen P B =
      Module.length (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal) := by
  exact a3q_locLen_eq_length P B (Localization.AtPrime P.asIdeal)
    (Algebra.linearMap B (Localization.AtPrime P.asIdeal))

/-- Length over an Artinian local base decomposes over all localizations of a finite algebra.
Source: Atiyah–Macdonald, Introduction to Commutative Algebra, Theorem 8.7. -/
theorem finite_artinian_length_finsum
    {A B : Type u} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] :
    Module.length A B = ∑ᶠ P : PrimeSpectrum B,
      Module.length A (Localization.AtPrime P.asIdeal) := by
  classical
  haveI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  haveI : IsArtinianRing B := IsArtinianRing.of_finite A B
  letI : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  have hF : ∀ P ∈ (Finset.univ : Finset (PrimeSpectrum B)),
      ∀ Q ∈ (Finset.univ : Finset (PrimeSpectrum B)), P ≤ Q → P = Q := by
    intro P hP Q hQ hPQ
    apply PrimeSpectrum.ext
    exact (IsArtinianRing.isMaximal_of_isPrime P.asIdeal).eq_of_le Q.isPrime.ne_top hPQ
  have h := a3sv_length_restrictScalars_sum (algebraMap A B) Finset.univ hF B
    (fun P hP => Finset.mem_univ P)
  have hm : Module.compHom B (algebraMap A B) = (inferInstance : Module A B) :=
    compHom_algebraMap_module
  have hq (P : PrimeSpectrum B) : Module.compHom (B ⧸ P.asIdeal) (algebraMap A B) =
      (inferInstance : Module A (B ⧸ P.asIdeal)) := compHom_algebraMap_module
  have he : Module.length A B = ∑ P : PrimeSpectrum B,
      a3e_locLen P B * Module.length A (B ⧸ P.asIdeal) := by
    simpa +instances only [hm, hq] using h
  rw [finsum_eq_sum_of_fintype]
  refine he.trans (Finset.sum_congr rfl fun P hP => ?_)
  haveI : P.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P.asIdeal
  haveI : IsLocalHom (algebraMap A (Localization.AtPrime P.asIdeal)) :=
    artinian_base_isLocalHom_atPrime P.asIdeal
  rw [locLen_ring_eq_local_length, a3sv_quotient_length_residue]
  exact (IsLocalRing.length_restrictScalars A (Localization.AtPrime P.asIdeal)
    (Localization.AtPrime P.asIdeal)).symm

/-- Over an Artinian local base every prime of a finite algebra lies in the closed fibre.
Source: Atiyah–Macdonald, Introduction to Commutative Algebra, Proposition 8.1. -/
theorem finite_artinian_length_closed_fibre
    {A B : Type u} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] :
    Module.length A B = ∑ᶠ P : {P : PrimeSpectrum B //
        P.comap (algebraMap A B) = IsLocalRing.closedPoint A},
      Module.length A (Localization.AtPrime P.val.asIdeal) := by
  rw [finite_artinian_length_finsum]
  have hp (P : PrimeSpectrum B) :
      P.comap (algebraMap A B) = IsLocalRing.closedPoint A := by
    apply PrimeSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal
      (IsArtinianRing.isMaximal_of_isPrime (P.asIdeal.comap (algebraMap A B)))
  let e : PrimeSpectrum B ≃ {P : PrimeSpectrum B //
      P.comap (algebraMap A B) = IsLocalRing.closedPoint A} :=
    { toFun := fun P => ⟨P, hp P⟩
      invFun := Subtype.val
      left_inv := fun P => rfl
      right_inv := fun P => Subtype.ext rfl }
  exact finsum_eq_of_bijective e e.bijective (fun P => rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Affine localization computes the target-stalk length of a source stalk.
Source: Mathlib, IsAffineOpen.isLocalization_stalk; localization uniqueness. -/
theorem affineStalkAlgebra_length_at_fibre {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (x : X) (hx : f x ∈ V) :
    letI := (f.app V).hom.toAlgebra
    letI := Y.presheaf.algebra_section_stalk ⟨f x, hx⟩
    letI : Algebra Γ(X, f ⁻¹ᵁ V) (a3sv_affineStalkAlgebra f V (f x) hx) :=
      Algebra.TensorProduct.rightAlgebra
    ∀ (Q : PrimeSpectrum (a3sv_affineStalkAlgebra f V (f x) hx)),
      Q.comap (algebraMap Γ(X, f ⁻¹ᵁ V) (a3sv_affineStalkAlgebra f V (f x) hx)) =
        hW.primeIdealOf ⟨x, hx⟩ →
      Module.length (Y.presheaf.stalk (f x)) (Localization.AtPrime Q.asIdeal) =
        Module.length (Y.presheaf.stalk (f x))
          ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj
            (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x))) := by
  intro Q hQ
  have he := (a3sv_affineStalkAlgebra_stalkIso f V hV hW x hx Q hQ).toLinearEquiv.length_eq
  have hm : Module.compHom (Localization.AtPrime Q.asIdeal)
      (algebraMap (Y.presheaf.stalk (f x)) (Localization.AtPrime Q.asIdeal)) =
      (inferInstance : Module (Y.presheaf.stalk (f x)) (Localization.AtPrime Q.asIdeal)) :=
    compHom_algebraMap_module
  simpa +instances only [ModuleCat.restrictScalars, ModuleCat.RestrictScalars.obj',
    ModuleCat.of, hm] using he

set_option backward.isDefEq.respectTransparency false in
/-- A finite affine algebra over an Artinian target stalk decomposes into source-stalk lengths over its fibre.
Source: Fulton, Intersection Theory, second edition, §1.7, generic-length computation. -/
theorem affineStalkAlgebra_length_fibre {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) [IsArtinianRing (Y.presheaf.stalk y)]
    (hf : (f.app V).hom.Finite) :
    Module.length (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) =
      ∑ᶠ t : {t : X // f t = y},
        Module.length (Y.presheaf.stalk (f t.val))
          ((ModuleCat.restrictScalars (f.stalkMap t.val).hom).obj
            (ModuleCat.of (X.presheaf.stalk t.val) (X.presheaf.stalk t.val))) := by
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
  haveI : Module.Finite A B := RingHom.finite_algebraMap.mp
    (a3sv_affineStalkAlgebra_finite f V y hy hf)
  rw [finite_artinian_length_closed_fibre]
  let e₁ := a3sv_localizationFiberEquiv (R := R) (S := S) (A := A) (B := B) P
  let e₂ := a3sv_affineOpenFiberEquiv f V hV hW y hy
  let e := e₁.trans e₂.symm
  apply finsum_eq_of_bijective e e.bijective
  intro Q
  have he := congrArg Subtype.val (e₂.apply_symm_apply (e₁ Q))
  change hW.primeIdealOf ⟨(e Q).val, _⟩ = Q.val.comap (algebraMap S B) at he
  have aux (t : X) (ht : f t = y)
      (Q : PrimeSpectrum B)
      (hQ : Q.comap (algebraMap S B) =
        hW.primeIdealOf ⟨t, by change f t ∈ V; rw [ht]; exact hy⟩) :
      Module.length A (Localization.AtPrime Q.asIdeal) =
        Module.length (Y.presheaf.stalk (f t))
          ((ModuleCat.restrictScalars (f.stalkMap t).hom).obj
            (ModuleCat.of (X.presheaf.stalk t) (X.presheaf.stalk t))) := by
    subst y
    exact affineStalkAlgebra_length_at_fibre f V hV hW t hy Q hQ
  exact aux (e Q).val (e Q).property Q.val he.symm

/-- A source stalk contributes its intrinsic length times its residue-field pushforward degree.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem stalk_length_toNat_eq_local_length_mul_degree
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    (Module.length (Y.presheaf.stalk (f x))
      ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj
        (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))).toNat =
      (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat * a1p_degree f x := by
  letI := (f.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  change (Module.length (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)).toNat = _
  rw [IsLocalRing.length_restrictScalars (Y.presheaf.stalk (f x))
    (X.presheaf.stalk x) (X.presheaf.stalk x), ENat.toNat_mul,
    a3sv_stalk_residue_length_toNat f x]

/-- Finite affine coordinates give a finite geometric fibre at every point of the chosen open.
Source: Mathlib, Algebra.QuasiFinite.finite_comap_preimage_singleton. -/
theorem finite_affine_fibre {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) (hf : (f.app V).hom.Finite) :
    Finite {t : X // f t = y} := by
  let R := Γ(Y, V)
  let S := Γ(X, f ⁻¹ᵁ V)
  letI := (f.app V).hom.toAlgebra
  have hf' : (algebraMap R S).Finite := hf
  haveI : Module.Finite R S := RingHom.finite_algebraMap.mp hf'
  have hT : {Q : PrimeSpectrum S |
      Q.comap (f.app V).hom = hV.primeIdealOf ⟨y, hy⟩}.Finite :=
    Algebra.QuasiFinite.finite_comap_preimage_singleton (R := R) (S := S)
      (hV.primeIdealOf ⟨y, hy⟩)
  let e := a3sv_affineOpenFiberEquiv f V hV hW y hy
  letI : Fintype {t : X // f t = y} := @Fintype.ofEquiv _ _ hT.fintype e.symm
  infer_instance

/-- Finite affine coordinates express target-stalk length as the weighted sum of intrinsic fibre lengths.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem affineStalkAlgebra_length_toNat_fibre {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) [IsArtinianRing (Y.presheaf.stalk y)]
    (hf : (f.app V).hom.Finite) :
    (Module.length (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy)).toNat =
      ∑ᶠ t : {t : X // f t = y},
        (Module.length (X.presheaf.stalk t.val) (X.presheaf.stalk t.val)).toNat *
          a1p_degree f t.val := by
  classical
  haveI : Finite {t : X // f t = y} := finite_affine_fibre f V hV hW y hy hf
  letI : Fintype {t : X // f t = y} := Fintype.ofFinite _
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  haveI : Module.Finite (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) :=
    RingHom.finite_algebraMap.mp (a3sv_affineStalkAlgebra_finite f V y hy hf)
  have hlen : Module.length (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) ≠ ⊤ :=
    Module.length_ne_top
  have h := affineStalkAlgebra_length_fibre f V hV hW y hy hf
  rw [finsum_eq_sum_of_fintype] at h
  have he := congrArg ENat.toNat h
  rw [ENat.toNat_sum (ENat.sum_ne_top.mp (h ▸ hlen))] at he
  rw [finsum_eq_sum_of_fintype]
  refine he.trans (Finset.sum_congr rfl fun t ht => ?_)
  exact stalk_length_toNat_eq_local_length_mul_degree f t.val

/-- The sum of local fibre degrees of a finite free affine algebra retains the target multiplicity.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem finite_free_affine_fibre_degree {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) [IsArtinianRing (Y.presheaf.stalk y)]
    [Module.Free (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy)]
    (hf : (f.app V).hom.Finite) :
    Module.finrank (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) *
        (Module.length (Y.presheaf.stalk y) (Y.presheaf.stalk y)).toNat =
      ∑ᶠ t : {t : X // f t = y},
        (Module.length (X.presheaf.stalk t.val) (X.presheaf.stalk t.val)).toNat *
          a1p_degree f t.val := by
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  haveI : Module.Finite (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) :=
    RingHom.finite_algebraMap.mp (a3sv_affineStalkAlgebra_finite f V y hy hf)
  have h := affineStalkAlgebra_length_toNat_fibre f V hV hW y hy hf
  rw [Module.length_of_free_of_finite (Y.presheaf.stalk y)
    (a3sv_affineStalkAlgebra f V y hy), ENat.toNat_mul, ENat.toNat_natCast] at h
  exact h

/-- Source stalks above an Artinian target stalk are Artinian when finite affine coordinates are available.
Source: Atiyah–Macdonald, Introduction to Commutative Algebra, Theorem 8.5. -/
theorem finite_affine_source_stalk_artinian {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (x : X) (hx : f x ∈ V) [IsArtinianRing (Y.presheaf.stalk (f x))]
    (hf : (f.app V).hom.Finite) : IsArtinianRing (X.presheaf.stalk x) := by
  classical
  let A := Y.presheaf.stalk (f x)
  let C := X.presheaf.stalk x
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨f x, hx⟩
  let B := a3sv_affineStalkAlgebra f V (f x) hx
  haveI : Module.Finite A B := RingHom.finite_algebraMap.mp
    (a3sv_affineStalkAlgebra_finite f V (f x) hx hf)
  haveI : Finite {t : X // f t = f x} := finite_affine_fibre f V hV hW (f x) hx hf
  letI : Fintype {t : X // f t = f x} := Fintype.ofFinite _
  let F (t : {t : X // f t = f x}) : ℕ∞ :=
    Module.length (Y.presheaf.stalk (f t.val))
      ((ModuleCat.restrictScalars (f.stalkMap t.val).hom).obj
        (ModuleCat.of (X.presheaf.stalk t.val) (X.presheaf.stalk t.val)))
  have h : Module.length A B = ∑ t, F t := by
    simpa only [finsum_eq_sum_of_fintype] using
      affineStalkAlgebra_length_fibre f V hV hW (f x) hx hf
  have hlenB : Module.length A B ≠ ⊤ := Module.length_ne_top
  have hsum : (∑ t, F t) ≠ ⊤ := h ▸ hlenB
  have hbound : F ⟨x, rfl⟩ ≤ ∑ t, F t :=
    Finset.single_le_sum (f := F) (fun t ht => zero_le)
      (Finset.mem_univ (⟨x, rfl⟩ : {t : X // f t = f x}))
  have hlen : F ⟨x, rfl⟩ ≠ ⊤ := ne_top_of_le_ne_top hsum hbound
  letI : Algebra A C := (f.stalkMap x).hom.toAlgebra
  have hfin : IsFiniteLength A C := Module.length_ne_top_iff.mp hlen
  haveI : IsArtinian A C := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
  exact isArtinian_of_tower A (inferInstance : IsArtinian A C)

/-- An Artinian scheme stalk occurs at the generic point of an irreducible component.
Source: Hartshorne, Algebraic Geometry, Proposition II.3.2 and Exercise II.3.20. -/
theorem artinian_stalk_mem_genericPoints (X : Scheme.{u}) (x : X)
    [IsArtinianRing (X.presheaf.stalk x)] : x ∈ genericPoints X := by
  haveI : Ring.KrullDimLE 0 (X.presheaf.stalk x) :=
    Ring.KrullDimLE.mk₀ fun I hI => by
      letI := hI
      exact IsArtinianRing.isMaximal_of_isPrime I
  have hk := (Ring.krullDimLE_iff (n := 0) (R := X.presheaf.stalk x)).mp inferInstance
  rw [ringKrullDim_stalk_eq_coheight x] at hk
  have hz : Order.coheight x = 0 := le_antisymm (by exact_mod_cast hk) bot_le
  let C : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let z := genericPoints.ofComponent C
  have hs : z.val ⤳ x := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  have hxz : x ≤ z.val := Scheme.le_iff_specializes.mpr hs
  have hzx : z.val ≤ x := (Order.coheight_eq_zero.mp hz) hxz
  have he : x = z.val := ((Scheme.le_iff_specializes.mp hzx).antisymm hs).eq
  rw [he]
  exact z.property

/-- Finite affine coordinates compute the coefficient of the pushed fundamental cycle over an Artinian stalk.
Source: Fulton, Intersection Theory, second edition, §1.7, the generic coefficient calculation. -/
theorem pushforward_fundCycle_coefficient_finite_affine
    {X Y : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ Y) [QuasiCompact f]
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) [IsArtinianRing (Y.presheaf.stalk y)]
    (hf : (f.app V).hom.Finite) :
    a1p_pushforward f (a2g_fundCycle (𝟙 X)) y =
      ((Module.length (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy)).toNat : ℚ) := by
  classical
  haveI : Finite {t : X // f t = y} := finite_affine_fibre f V hV hW y hy hf
  letI : Fintype {t : X // f t = y} := Fintype.ofFinite _
  have hg (t : {t : X // f t = y}) : t.val ∈ genericPoints X := by
    have ht : f t.val ∈ V := by rw [t.property]; exact hy
    haveI : IsArtinianRing (Y.presheaf.stalk (f t.val)) := by rw [t.property]; infer_instance
    haveI : IsArtinianRing (X.presheaf.stalk t.val) :=
      finite_affine_source_stalk_artinian f V hV hW t.val ht hf
    exact artinian_stalk_mem_genericPoints X t.val
  have hc (t : {t : X // f t = y}) :
      a2g_fundCycle (𝟙 X) t.val =
        ((Module.length (X.presheaf.stalk t.val) (X.presheaf.stalk t.val)).toNat : ℚ) := by
    have he := IntersectionProductScaf_fundCycle_apply_embedded (𝟙 X)
      Function.injective_id (a2g_finite_genericPoints X) t.val
    change a2g_fundCycle (𝟙 X) t.val = _ at he
    rwa [ite_eq_left (hg t)] at he
  have hsum : a1p_pushforward f (a2g_fundCycle (𝟙 X)) y =
      ∑ᶠ t : {t : X // f t = y},
        a2g_fundCycle (𝟙 X) t.val * (a1p_degree f t.val : ℚ) := by
    change (∑ᶠ x ∈ f ⁻¹' {y}, a2g_fundCycle (𝟙 X) x * (a1p_degree f x : ℚ)) = _
    exact (finsum_subtype_eq_finsum_cond (fun x => f x = y)).symm
  rw [hsum]
  have he := congrArg (fun n : ℕ => (n : ℚ))
    (affineStalkAlgebra_length_toNat_fibre f V hV hW y hy hf)
  simp only [finsum_eq_sum_of_fintype, Nat.cast_sum, Nat.cast_mul] at he ⊢
  rw [he]
  exact Finset.sum_congr rfl fun t ht => congrArg (· * (a1p_degree f t.val : ℚ)) (hc t)

/-- A finite free affine algebra multiplies the target fundamental-cycle coefficient by its local rank.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem pushforward_fundCycle_coefficient_finite_free
    {X Y : Scheme.{u}} [NoetherianSpace X] [NoetherianSpace Y]
    (f : X ⟶ Y) [QuasiCompact f]
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) [IsArtinianRing (Y.presheaf.stalk y)]
    [Module.Free (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy)]
    (hf : (f.app V).hom.Finite) :
    a1p_pushforward f (a2g_fundCycle (𝟙 X)) y =
      (Module.finrank (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) : ℚ) *
        a2g_fundCycle (𝟙 Y) y := by
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  haveI : Module.Finite (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) :=
    RingHom.finite_algebraMap.mp (a3sv_affineStalkAlgebra_finite f V y hy hf)
  have he := IntersectionProductScaf_fundCycle_apply_embedded (𝟙 Y)
    Function.injective_id (a2g_finite_genericPoints Y) y
  change a2g_fundCycle (𝟙 Y) y = _ at he
  rw [ite_eq_left (artinian_stalk_mem_genericPoints Y y)] at he
  rw [pushforward_fundCycle_coefficient_finite_affine f V hV hW y hy hf, he,
    Module.length_of_free_of_finite (Y.presheaf.stalk y)
      (a3sv_affineStalkAlgebra f V y hy), ENat.toNat_mul, ENat.toNat_natCast, Nat.cast_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Finite affine coordinates of a flat morphism give a free algebra over each target stalk.
Source: Mathlib, Module.free_of_flat_of_isLocalRing. -/
theorem flat_finite_affineStalkAlgebra_free {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) (hf : (f.app V).hom.Finite) :
    Module.Free (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) := by
  let R := Γ(Y, V)
  let S := Γ(X, f ⁻¹ᵁ V)
  let A := Y.presheaf.stalk y
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have hflat : (algebraMap R S).Flat := by
    change (f.app V).hom.Flat
    simpa only [Scheme.Hom.appLE_eq_app] using f.flat_appLE hV hW le_rfl
  haveI : Module.Flat R S := RingHom.flat_algebraMap_iff.mp hflat
  haveI : Module.Finite A (a3sv_affineStalkAlgebra f V y hy) :=
    RingHom.finite_algebraMap.mp (a3sv_affineStalkAlgebra_finite f V y hy hf)
  haveI : Module.Flat A (a3sv_affineStalkAlgebra f V y hy) := inferInstance
  exact Module.free_of_flat_of_isLocalRing

/-- Flat finite affine coordinates give the rank formula for pushed fundamental-cycle coefficients.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem pushforward_fundCycle_coefficient_finite_flat
    {X Y : Scheme.{u}} [NoetherianSpace X] [NoetherianSpace Y]
    (f : X ⟶ Y) [QuasiCompact f] [Flat f]
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) [IsArtinianRing (Y.presheaf.stalk y)]
    (hf : (f.app V).hom.Finite) :
    a1p_pushforward f (a2g_fundCycle (𝟙 X)) y =
      (Module.finrank (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) : ℚ) *
        a2g_fundCycle (𝟙 Y) y := by
  haveI : Module.Free (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) :=
    flat_finite_affineStalkAlgebra_free f V hV hW y hy hf
  exact pushforward_fundCycle_coefficient_finite_free f V hV hW y hy hf

/-- At a generic target component, flat finite affine coordinates scale fundamental cycles by local rank.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem pushforward_fundCycle_coefficient_at_generic
    {X Y : Scheme.{u}} [NoetherianSpace X] [NoetherianSpace Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [QuasiCompact f] [Flat f]
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (y : Y) (hy : y ∈ V) (hygen : y ∈ genericPoints Y)
    (hf : (f.app V).hom.Finite) :
    a1p_pushforward f (a2g_fundCycle (𝟙 X)) y =
      (Module.finrank (Y.presheaf.stalk y) (a3sv_affineStalkAlgebra f V y hy) : ℚ) *
        a2g_fundCycle (𝟙 Y) y := by
  haveI : IsArtinianRing (Y.presheaf.stalk y) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp
      (IntersectionProductScaf_generic_stalk_length_finite Y y hygen))).2
  exact pushforward_fundCycle_coefficient_finite_flat f V hV hW y hy hf

/-- For a dominant integral map with flat finite affine coordinates, local rank at the generic point is its cycle degree.
Source: Fulton, Intersection Theory, second edition, §1.4 and §1.7. -/
theorem affineStalkAlgebra_generic_rank_degree
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [Flat f]
    (hdom : f (genericPoint X) = genericPoint Y)
    (V : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen (f ⁻¹ᵁ V))
    (hy : f (genericPoint X) ∈ V) (hf : (f.app V).hom.Finite) :
    Module.finrank (Y.presheaf.stalk (f (genericPoint X)))
      (a3sv_affineStalkAlgebra f V (f (genericPoint X)) hy) =
        a1p_degree f (genericPoint X) := by
  let A := Y.presheaf.stalk (f (genericPoint X))
  let B := a3sv_affineStalkAlgebra f V (f (genericPoint X)) hy
  letI := (f.app V).hom.toAlgebra
  letI := Y.presheaf.algebra_section_stalk ⟨f (genericPoint X), hy⟩
  haveI : Module.Finite A B := RingHom.finite_algebraMap.mp
    (a3sv_affineStalkAlgebra_finite f V (f (genericPoint X)) hy hf)
  haveI : Module.Free A B := flat_finite_affineStalkAlgebra_free f V hV hW _ hy hf
  have hη : Module.length (Y.presheaf.stalk (genericPoint Y))
      (Y.presheaf.stalk (genericPoint Y)) = 1 := by
    change Module.length Y.functionField Y.functionField = 1
    exact Module.length_eq_one _ _
  have hone : Module.length A A = 1 :=
    (congrArg (fun z : Y => Module.length (Y.presheaf.stalk z) (Y.presheaf.stalk z)) hdom).trans hη
  have h := a3sv_affineStalkAlgebra_genericLength f V hV hW (genericPoint X) hy hf
  rw [a3y_pt_self, a3y_locLen_closedPoint] at h
  change (Module.length A B).toNat = _ at h
  rw [Module.length_of_free_of_finite A B, hone, mul_one, ENat.toNat_natCast] at h
  exact h

end HodgeLean.Foundations.Motives
