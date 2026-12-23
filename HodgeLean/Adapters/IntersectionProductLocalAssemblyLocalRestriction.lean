module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyTotalEulerAssociativity

@[expose] public section

/-! # Local intersection assembly: LocalRestriction

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: restriction along a flat local map weights every
Tor length by the residue-field degree. -/
theorem a3sv_tor_length_restrictScalars {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] (hf : (algebraMap A B).Flat)
    (M : ModuleCat.{u} B) (N : ModuleCat.{u} A) (i : ℕ) :
    Module.length A (((Tor (ModuleCat.{u} A) i).obj
      ((ModuleCat.restrictScalars (algebraMap A B)).obj M)).obj N) =
      Module.length B (((Tor (ModuleCat.{u} B) i).obj M).obj
        ((ModuleCat.extendScalars (algebraMap A B)).obj N)) *
        Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) := by
  obtain ⟨e⟩ := a3f_tor_restrict (algebraMap A B) hf M N i
  rw [← e.toLinearEquiv.length_eq]
  let T := ((Tor (ModuleCat.{u} B) i).obj M).obj
    ((ModuleCat.extendScalars (algebraMap A B)).obj N)
  letI : Module A T := Module.compHom T (algebraMap A B)
  letI : IsScalarTower A B T := ⟨fun a b t => by
    change (a • b) • t = (algebraMap A B a) • (b • t)
    rw [Algebra.smul_def, mul_smul]⟩
  exact IsLocalRing.length_restrictScalars A B T

/-- IntersectionProductSV: the Tor Euler pairing transforms under a flat
local map by the residue-field degree. -/
theorem a3sv_chi_restrictScalars {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] (hf : (algebraMap A B).Flat)
    (M : ModuleCat.{u} B) (N : ModuleCat.{u} A) (m : ℕ) :
    a3s_chi m ((ModuleCat.restrictScalars (algebraMap A B)).obj M) N =
      a3s_chi m M ((ModuleCat.extendScalars (algebraMap A B)).obj N) *
        ((Module.length (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField B)).toNat : ℤ) := by
  unfold a3s_chi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [a3sv_tor_length_restrictScalars hf M N i, ENat.toNat_mul, Nat.cast_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the flat stalk Tor pairing transforms with the
residue degree used in cycle pushforward. -/
theorem a3sv_chi_stalk_restrictScalars {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (x : X) (M : ModuleCat.{u} (X.presheaf.stalk x))
    (N : ModuleCat.{u} (Y.presheaf.stalk (f x))) (m : ℕ) :
    a3s_chi m ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj M) N =
      a3s_chi m M ((ModuleCat.extendScalars (f.stalkMap x).hom).obj N) *
        (a1p_degree f x : ℤ) := by
  letI := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have h := a3sv_chi_restrictScalars (A := Y.presheaf.stalk (f x))
    (B := X.presheaf.stalk x) (Flat.stalkMap f x) M N m
  have hmod : (f.residueFieldMap x).hom.toAlgebra.toModule =
      (inferInstance : Module (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
        (IsLocalRing.ResidueField (X.presheaf.stalk x))) := by
    apply Module.ext
    funext a b
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := Y.presheaf.stalk (f x)) a
    rfl
  have hd : (Module.length (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField (X.presheaf.stalk x))).toNat = a1p_degree f x := by
    rw [Module.length_eq_rank, Cardinal.toNat_toENat]
    unfold a1p_degree Module.finrank
    rw [hmod]
    rfl
  rw [hd] at h
  exact h

/-- IntersectionProductSV: length after restriction of scalars decomposes over
an antichain containing the support of a finite module. -/
theorem a3sv_length_restrictScalars_sum {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (f : A →+* B) (F : Finset (PrimeSpectrum B))
    (hF : ∀ P ∈ F, ∀ Q ∈ F, P ≤ Q → P = Q)
    (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hM : Module.support B M ⊆ (F : Set (PrimeSpectrum B))) :
    @Module.length A M _ _ (Module.compHom M f) =
      ∑ P ∈ F, a3e_locLen P M *
        @Module.length A (B ⧸ P.asIdeal) _ _ (Module.compHom (B ⧸ P.asIdeal) f) := by
  classical
  revert hM
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime B
    (inferInstance : Module.Finite B M)
    (motive := fun X _ _ _ => Module.support B X ⊆ (F : Set (PrimeSpectrum B)) →
      @Module.length A X _ _ (Module.compHom X f) =
        ∑ P ∈ F, a3e_locLen P X *
          @Module.length A (B ⧸ P.asIdeal) _ _ (Module.compHom (B ⧸ P.asIdeal) f)) ?_ ?_ ?_
  · intro X _ _ _ _ _
    have hz : ∀ P : PrimeSpectrum B, a3e_locLen P X = 0 := fun _ => Module.length_eq_zero
    simp [hz, Module.length_eq_zero]
  · intro X _ _ _ Q e hX
    letI : Module A X := Module.compHom X f
    letI : Module A (B ⧸ Q.asIdeal) := Module.compHom (B ⧸ Q.asIdeal) f
    have hQ : Q ∈ Module.support B X := by
      rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    have he : @Module.length A X _ _ (Module.compHom X f) =
        @Module.length A (B ⧸ Q.asIdeal) _ _ (Module.compHom (B ⧸ Q.asIdeal) f) :=
      (show X ≃ₗ[A] (B ⧸ Q.asIdeal) from
        { e.toAddEquiv with map_smul' := fun a x => e.map_smul (f a) x }).length_eq
    rw [he]
    simp only [a3e_locLen_congr _ e]
    rw [Finset.sum_eq_single Q]
    · rw [a3e_locLen_quotient_self, one_mul]
    · intro P hP hne
      have hnle : ¬ Q ≤ P := fun h => hne (hF Q (hX hQ) P hP h).symm
      obtain ⟨s, hs, hs'⟩ := Set.not_subset.mp hnle
      rw [a3e_locLen_eq_zero P (B ⧸ Q.asIdeal) s hs']
      · exact zero_mul _
      · intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ hs
    · exact fun h => False.elim (h (hX hQ))
  · intro X₁ _ _ _ X₂ _ _ _ X₃ _ _ _ g h hg hh hex h₁ h₃ hX
    letI : Module A X₁ := Module.compHom X₁ f
    letI : Module A X₂ := Module.compHom X₂ f
    letI : Module A X₃ := Module.compHom X₃ f
    let g' : X₁ →ₗ[A] X₂ := { g.toAddHom with map_smul' := fun a x => g.map_smul (f a) x }
    let h' : X₂ →ₗ[A] X₃ := { h.toAddHom with map_smul' := fun a x => h.map_smul (f a) x }
    have e₁ := h₁ ((Module.support_subset_of_injective g hg).trans hX)
    have e₃ := h₃ ((Module.support_subset_of_surjective h hh).trans hX)
    rw [Module.length_eq_add_of_exact g' h' hg hh hex,
      e₁, e₃, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by rw [a3e_locLen_ses P g h hg hh hex, add_mul]

/-- IntersectionProductSV: finite modules supported on incomparable primes have finite length. -/
theorem a3sv_length_ne_top_of_antichain_support {B : Type u} [CommRing B]
    [IsNoetherianRing B] (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hM : ∀ P ∈ Module.support B M, ∀ Q ∈ Module.support B M, P ≤ Q → P = Q) :
    Module.length B M ≠ ⊤ := by
  rw [Module.length_ne_top_iff]
  apply a3c_isFiniteLength_of_supportDim_le_zero
  apply Order.krullDim_nonpos_iff_forall_isMax.mpr
  intro P Q hPQ
  have h := hM P P.2 Q Q.2 hPQ
  exact le_of_eq (Subtype.ext h.symm)

/-- IntersectionProductSV: localized lengths are finite on finite antichain support. -/
theorem a3sv_locLen_ne_top_of_antichain_support {B : Type u} [CommRing B]
    [IsNoetherianRing B] (F : Finset (PrimeSpectrum B))
    (hF : ∀ P ∈ F, ∀ Q ∈ F, P ≤ Q → P = Q)
    (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hM : Module.support B M ⊆ (F : Set (PrimeSpectrum B)))
    (P : PrimeSpectrum B) (hP : P ∈ F) : a3e_locLen P M ≠ ⊤ := by
  have hlen := a3sv_length_ne_top_of_antichain_support M
    (fun P hP Q hQ => hF P (hM hP) Q (hM hQ))
  have hid := a3sv_length_restrictScalars_sum (RingHom.id B) F hF M hM
  change Module.length B M =
    ∑ Q ∈ F, a3e_locLen Q M * Module.length B (B ⧸ Q.asIdeal) at hid
  apply ne_top_of_le_ne_top hlen
  calc
    a3e_locLen P M ≤ a3e_locLen P M * Module.length B (B ⧸ P.asIdeal) :=
      ENat.self_le_mul_right _ Module.length_pos.ne'
    _ ≤ ∑ Q ∈ F, a3e_locLen Q M * Module.length B (B ⧸ Q.asIdeal) :=
      Finset.single_le_sum (f := fun Q : PrimeSpectrum B =>
        a3e_locLen Q M * Module.length B (B ⧸ Q.asIdeal)) (fun Q _ => bot_le) hP
    _ = Module.length B M := hid.symm

/-- IntersectionProductSV: finite restricted lengths give a natural-number
sum of local multiplicities weighted by quotient lengths. -/
theorem a3sv_length_restrictScalars_toNat_sum {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (f : A →+* B) (F : Finset (PrimeSpectrum B))
    (hF : ∀ P ∈ F, ∀ Q ∈ F, P ≤ Q → P = Q)
    (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hM : Module.support B M ⊆ (F : Set (PrimeSpectrum B)))
    (hlen : @Module.length A M _ _ (Module.compHom M f) ≠ ⊤) :
    (@Module.length A M _ _ (Module.compHom M f)).toNat =
      ∑ P ∈ F, (a3e_locLen P M).toNat *
        (@Module.length A (B ⧸ P.asIdeal) _ _ (Module.compHom (B ⧸ P.asIdeal) f)).toNat := by
  have he := a3sv_length_restrictScalars_sum f F hF M hM
  rw [he] at hlen ⊢
  rw [ENat.toNat_sum (ENat.sum_ne_top.mp hlen)]
  simp only [ENat.toNat_mul]

/-- IntersectionProductSV: the quotient length at a maximal prime is the
residue-field length for the associated local ring map. -/
theorem a3sv_quotient_length_residue {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [Algebra A B] (P : Ideal B) [P.IsMaximal]
    [IsLocalHom (algebraMap A (Localization.AtPrime P))] :
    Module.length A (B ⧸ P) =
      Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField (Localization.AtPrime P)) := by
  let e := IsLocalization.AtPrime.equivQuotMaximalIdeal P (Localization.AtPrime P)
  have he := (e.restrictScalars A).toLinearEquiv.length_eq
  change Module.length A (B ⧸ P) = Module.length A (IsLocalRing.ResidueField (Localization.AtPrime P)) at he
  have hl : Module.length (Localization.AtPrime P) (IsLocalRing.ResidueField (Localization.AtPrime P)) = 1 := by
    rw [Module.length_eq_of_surjective (R := IsLocalRing.ResidueField (Localization.AtPrime P))
      (IsLocalRing.residue_surjective (R := Localization.AtPrime P))]
    exact Module.length_eq_one _ _
  rw [he, IsLocalRing.length_restrictScalars A (Localization.AtPrime P), hl, one_mul]

/-- IntersectionProductSV: restriction of scalars expresses the Euler characteristic
as the sum of localized homology-cycle coefficients with quotient-length weights. -/
theorem a3sv_complexEuler_restrictScalars_sum {A B : Type} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (f : A →+* B) (F : Finset (PrimeSpectrum B))
    (hF : ∀ P ∈ F, ∀ Q ∈ F, P ≤ Q → P = Q)
    (C : ChainComplex (ModuleCat.{0} B) ℕ) (m : ℕ)
    (hfinite : ∀ i, Module.Finite B (C.homology i))
    (hsupport : ∀ i ≤ m, Module.support B (C.homology i) ⊆ (F : Set (PrimeSpectrum B)))
    (hlen : ∀ i ≤ m, Module.length A
      ((ModuleCat.restrictScalars f).obj (C.homology i)) ≠ ⊤) :
    a3i_complexEuler m (((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj C) =
      ∑ P ∈ F, a3i_complexCycleCoeff m C P *
        ((@Module.length A (B ⧸ P.asIdeal) _ _
          (Module.compHom (B ⧸ P.asIdeal) f)).toNat : ℤ) := by
  have hlen_eq (i : ℕ) :
      Module.length A ((((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj C).homology i) =
        Module.length A ((ModuleCat.restrictScalars f).obj (C.homology i)) :=
    ((C.sc i).mapHomologyIso (ModuleCat.restrictScalars f)).toLinearEquiv.length_eq
  unfold a3i_complexEuler a3i_complexCycleCoeff
  simp only [hlen_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have := hfinite i
  have he := a3sv_length_restrictScalars_toNat_sum f F hF (C.homology i)
    (hsupport i hi') (hlen i hi')
  change (Module.length A ((ModuleCat.restrictScalars f).obj (C.homology i))).toNat = _ at he
  rw [he]
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun P _ => by ring

/-- IntersectionProductSV: a prime over the maximal ideal gives a local map
from the base ring to the localization. -/
theorem a3sv_isLocalHom_atPrime {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [Algebra A B] (P : Ideal B) [P.IsPrime]
    (hP : P.comap (algebraMap A B) = IsLocalRing.maximalIdeal A) :
    IsLocalHom (algebraMap A (Localization.AtPrime P)) := by
  apply (IsLocalRing.isLocalHom_iff_comap_closedPoint _).mpr
  apply PrimeSpectrum.ext
  change (IsLocalRing.maximalIdeal (Localization.AtPrime P)).comap
    (algebraMap A (Localization.AtPrime P)) = IsLocalRing.maximalIdeal A
  rw [IsScalarTower.algebraMap_eq A B (Localization.AtPrime P), ← Ideal.comap_comap]
  change ((IsLocalRing.maximalIdeal (Localization.AtPrime P)).under B).comap (algebraMap A B) = _
  rw [IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P, hP]

/-- IntersectionProductSV: a point of positive residue degree is a closed
point of its fiber under a separated morphism. -/
theorem a3sv_isClosed_asFiber_of_degree_pos {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] (x : X) (hx : 0 < a1p_degree f x) : IsClosed {f.asFiber x} := by
  letI := (f.residueFieldMap x).hom.toAlgebra
  haveI : Module.Finite (Y.residueField (f x)) (X.residueField x) :=
    Module.finite_of_finrank_pos hx
  haveI : IsFinite (Spec.map (f.residueFieldMap x)) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  haveI : IsProper (f.asFiberHom x ≫ f.fiberToSpecResidueField _) := by
    rw [f.asFiberHom_fiberToSpecResidueField]
    infer_instance
  haveI : IsSeparated (f.fiberToSpecResidueField (f x)) := by
    change IsSeparated (CategoryTheory.Limits.pullback.snd f (Y.fromSpecResidueField (f x)))
    infer_instance
  haveI : IsProper (f.asFiberHom x) := IsProper.of_comp _ (f.fiberToSpecResidueField _)
  rw [← f.range_asFiberHom x]
  exact (f.asFiberHom x).isClosedMap.isClosed_range

/-- IntersectionProductSV: a closed point with no proper generalization in a
Noetherian sober space is isolated. -/
theorem a3sv_isOpen_singleton_of_no_generalization {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.NoetherianSpace T] [QuasiSober T] (x : T) (hc : IsClosed ({x} : Set T))
    (hm : ∀ y : T, y ⤳ x → y = x) : IsOpen ({x} : Set T) := by
  have hg := (isIrreducible_irreducibleComponent (x := x)).isGenericPoint_genericPoint
    isClosed_irreducibleComponent
  have he := hm _ (hg.specializes mem_irreducibleComponent)
  have hcomp : irreducibleComponent x = {x} := by
    rw [← hg.def, he, hc.closure_eq]
  obtain ⟨U, hU, ⟨y, hy⟩, hsub⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  rw [hcomp] at hsub
  have hyx : y = x := hsub hy
  subst y
  have hUeq : U = {x} := hsub.antisymm (Set.singleton_subset_iff.mpr hy)
  rwa [hUeq] at hU

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a quasi-finite point has positive residue degree. -/
theorem a3sv_degree_pos_of_quasiFiniteAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (hx : f.QuasiFiniteAt x) : 0 < a1p_degree f x := by
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  haveI : Algebra.QuasiFinite A B := RingHom.quasiFinite_algebraMap.mp hx
  haveI : Algebra.QuasiFinite A (IsLocalRing.ResidueField B) :=
    inferInstanceAs (Algebra.QuasiFinite A (B ⧸ IsLocalRing.maximalIdeal B))
  haveI : Algebra.QuasiFinite (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
    Algebra.QuasiFinite.of_restrictScalars A _ _
  haveI : Module.Finite (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
    Module.Finite.of_quasiFinite
  have hmod : (f.residueFieldMap x).hom.toAlgebra.toModule =
      (inferInstance : Module (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)) := by
    apply Module.ext
    funext a b
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := A) a
    rfl
  unfold a1p_degree Module.finrank
  rw [hmod]
  exact Module.finrank_pos (R := IsLocalRing.ResidueField A) (M := IsLocalRing.ResidueField B)

/-- IntersectionProductSV: every point in a prime pullback cycle maps to a
specialization of that prime. -/
theorem a3sv_flatPullback_specializes {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (f : X ⟶ Y) (v : Y.left) (w : X.left)
    (hw : ccm3_flatPullbackPrime f.left v w ≠ 0) : v ⤳ f.left w := by
  obtain ⟨y, rfl, _⟩ := (ccm3_flatPullbackPrime_support_aux f v w).mp hw
  have hy : y.val ∈
      (ccm3_inverseIdeal f.left v).support := y.property
  have hs := Scheme.IdealSheafData.support_comap (ccm3_primeIdeal Y.left v) f.left
  change (ccm3_inverseIdeal f.left v).support = _ at hs
  exact specializes_iff_mem_closure.mpr (hs.le hy)

/-- IntersectionProductSV: a point over the closure of a prime specializes
from a component with nonzero pullback coefficient. -/
theorem a3sv_exists_pullback_component {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (f : X ⟶ Y) (v : Y.left) (x : X.left) (hx : v ⤳ f.left x) :
    ∃ w : X.left, ccm3_flatPullbackPrime f.left v w ≠ 0 ∧ w ⤳ x := by
  have hx' : x ∈ (ccm3_inverseIdeal f.left v).support := by
    rw [ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap]
    exact specializes_iff_mem_closure.mp hx
  let x' : (ccm3_inverseIdeal f.left v).subscheme := ⟨x, hx'⟩
  let C : irreducibleComponents (ccm3_inverseIdeal f.left v).subscheme :=
    ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x'⟩
  let w := genericPoints.ofComponent C
  refine ⟨(ccm3_inverseIdeal f.left v).subschemeι w.1,
    (ccm3_flatPullbackPrime_support_aux f v _).mpr ⟨w.1, rfl, w.2⟩, ?_⟩
  exact ((genericPoints.isGenericPoint_ofComponent C).specializes
    (show x' ∈ (C : Set _) from mem_irreducibleComponent)).map
      (ccm3_inverseIdeal f.left v).subschemeι.continuous

/-- IntersectionProductSV: a fiber-minimal point of positive degree is
quasi-finite on a Noetherian source. -/
theorem a3sv_quasiFiniteAt_of_fiber_minimal {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [IsSeparated f] (x : X)
    (hx : 0 < a1p_degree f x)
    (hm : ∀ y : X, f y = f x → y ⤳ x → y = x) : f.QuasiFiniteAt x := by
  letI : TopologicalSpace.NoetherianSpace (f.fiber (f x)) :=
    (f.fiberι (f x)).isEmbedding.isInducing.noetherianSpace
  apply Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr
  apply a3sv_isOpen_singleton_of_no_generalization _
    (a3sv_isClosed_asFiber_of_degree_pos f x hx)
  intro y hy
  apply (f.fiberι (f x)).isEmbedding.injective
  rw [f.fiberι_asFiber]
  apply hm
  · exact (f.fiberHomeo (f x) y).property
  · simpa only [f.fiberι_asFiber] using hy.map (f.fiberι (f x)).continuous

/-- IntersectionProductSV: properness against every pullback component makes
an expected-codimension intersection point minimal in the whole inverse image. -/
theorem a3sv_pullback_intersection_minimal {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (u : X.left) (v : Y.left) (t : X.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (ht : Order.coheight t = Order.coheight u + Order.coheight v)
    (q : X.left) (huq : u ⤳ q) (hvq : v ⤳ f.left q) (hqt : q ⤳ t) : q = t := by
  obtain ⟨w, hw, hwq⟩ := a3sv_exists_pullback_component f v q hvq
  obtain ⟨s, hs, hsq⟩ := a3y_exists_comp u w huq hwq
  have hwcodim : Order.coheight w = Order.coheight v := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top Y.left v)
    rw [← hn]
    exact ccm3_flatPullbackPrime_codimension_aux f n v hn.symm w hw
  have hst : s = t := a3y_eq_of_specializes (hsq.trans hqt) (by
    rw [a3y_coheight_comps u w (hp w hw) hs, hwcodim, ht])
  subst s
  exact (hqt.antisymm hsq).eq

/-- IntersectionProductSV: a positive-degree point of a proper pullback
intersection forces the source prime to have positive degree. -/
theorem a3sv_degree_pos_of_proper_pullback_point {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
    (u : X.left) (v : Y.left) (t : X.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hut : u ⤳ t) (hvt : v ⤳ f.left t)
    (ht : Order.coheight t = Order.coheight u + Order.coheight v)
    (hd : 0 < a1p_degree f.left t) : 0 < a1p_degree f.left u := by
  obtain ⟨tU, htU⟩ := a3z_exists_pt u hut
  let ι := cycleComponentι X.left u
  let j : a3m_component X u ⟶ X := Over.homMk ι rfl
  let g : a3m_component X u ⟶ Y := j ≫ f
  haveI : IsProper g.left := by
    change IsProper (cycleComponentι X.left u ≫ f.left)
    infer_instance
  have hgt : 0 < a1p_degree g.left tU := by
    apply (a1d_degree_pos_iff g tU).mpr
    change Order.height (f.left (ι tU)) = Order.height tU
    rw [show ι tU = t from htU, (a1d_degree_pos_iff f t).mp hd]
    rw [← htU]
    exact a3m_height_cycleComponentι X.left u tU
  have hg : g.left.QuasiFiniteAt tU := by
    apply a3sv_quasiFiniteAt_of_fiber_minimal g.left tU hgt
    intro y hgy hyt
    apply ι.isClosedEmbedding.injective
    have huy : u ⤳ ι y := by
      have h := ((genericPoint_spec (cycleComponent X.left u)).specializes
        (Set.mem_univ y)).map ι.continuous
      simpa only [ι, a3m_cycleComponentι_genericPoint] using h
    have hvy : v ⤳ f.left (ι y) := by
      have he : f.left (ι y) = f.left t := by
        change f.left (ι y) = f.left (ι tU) at hgy
        simpa only [show ι tU = t from htU] using hgy
      rw [he]
      exact hvt
    have hyit : ι y ⤳ t := by
      simpa only [show ι tU = t from htU] using hyt.map ι.continuous
    exact (a3sv_pullback_intersection_minimal f u v t hp ht (ι y) huy hvy hyit).trans htU.symm
  have hgen : g.left.QuasiFiniteAt (genericPoint (cycleComponent X.left u)) :=
    ((genericPoint_spec (cycleComponent X.left u)).specializes (Set.mem_univ tU)).mem_open
      g.left.isOpen_quasiFiniteAt hg
  have hpos := a3sv_degree_pos_of_quasiFiniteAt g.left _ hgen
  change 0 < a1p_degree (ι ≫ f.left) (genericPoint (cycleComponent X.left u)) at hpos
  rw [a1p_degree_comp_aux, a3m_cycleComponentι_genericPoint] at hpos
  by_contra hzero
  have hz : a1p_degree f.left u = 0 := Nat.eq_zero_of_not_pos hzero
  simp only [hz, zero_mul, lt_self_iff_false] at hpos

/-- IntersectionProductSV: a contracted prime has no nonzero degree-weighted
coefficient in its proper intersection with a prime pullback. -/
theorem a3sv_weighted_pullback_intersect_eq_zero_of_degree_zero
    {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left] (u : X.left) (v : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hu0 : a1p_degree f.left u = 0) (w t : X.left) :
    ccm3_flatPullbackPrime f.left v w * a3i_intersectPrime X.left u w t *
      (a1p_degree f.left t : ℚ) = 0 := by
  by_cases hw : ccm3_flatPullbackPrime f.left v w = 0
  · simp only [hw, zero_mul]
  by_cases hi : a3i_intersectPrime X.left u w t = 0
  · simp only [hi, mul_zero, zero_mul]
  by_cases hd : a1p_degree f.left t = 0
  · simp only [hd, Nat.cast_zero, mul_zero]
  have hcomp := a3z_intersectPrime_ne_zero X.left u w t hi
  obtain ⟨hut, hwt, _⟩ := a3y_comps_spec u w hcomp
  have hvt := (a3sv_flatPullback_specializes f v w hw).trans (hwt.map f.left.continuous)
  have ht : Order.coheight t = Order.coheight u + Order.coheight v := by
    rw [a3y_coheight_comps u w (hp w hw) hcomp]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top Y.left v)
    rw [ccm3_flatPullbackPrime_codimension_aux f n v hn.symm w hw, hn]
  have hpos := a3sv_degree_pos_of_proper_pullback_point f u v t hp hut hvt ht
    (Nat.pos_of_ne_zero hd)
  simp only [hu0, lt_self_iff_false] at hpos

/-- IntersectionProductSV: the prime projection coefficient identity when
the source prime is contracted. -/
theorem a3sv_proper_pushforward_mult_of_degree_zero {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
    (u : X.left) (v z : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hu0 : a1p_degree f.left u = 0) :
    (∑ᶠ t : f.left ⁻¹' {z},
      (∑ᶠ w : X.left, ccm3_flatPullbackPrime f.left v w * a3i_intersectPrime X.left u w t) *
        (a1p_degree f.left t : ℚ)) =
      (a1p_degree f.left u : ℚ) * a3i_intersectPrime Y.left (f.left u) v z := by
  rw [hu0, Nat.cast_zero, zero_mul]
  apply finsum_eq_zero_of_forall_eq_zero
  intro t
  rw [finsum_mul]
  exact finsum_eq_zero_of_forall_eq_zero fun w =>
    a3sv_weighted_pullback_intersect_eq_zero_of_degree_zero f u v hp hu0 w t


/-- IntersectionProductSV: a finite-type morphism over the ground field cannot
increase the dimension of the closure of a point. -/
theorem a3sv_height_image_le {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y)
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] (x : X.left) :
    Order.height (f.left x) ≤ Order.height x := by
  let : Algebra ℂ (X.left.residueField x) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appTop ≫ X.left.Γevaluation x).hom.toAlgebra
  let : Algebra ℂ (Y.left.residueField (f.left x)) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Y.hom.appTop ≫
      Y.left.Γevaluation (f.left x)).hom.toAlgebra
  let : Algebra (Y.left.residueField (f.left x)) (X.left.residueField x) :=
    (f.left.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower ℂ (Y.left.residueField (f.left x)) (X.left.residueField x) := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change _ = f.left.residueFieldMap x (Y.left.Γevaluation (f.left x) (Y.hom.appTop _))
    rw [Scheme.Γevaluation_naturality_apply]
    change _ = X.left.Γevaluation x ((Y.hom.appTop ≫ f.left.appTop) _)
    rw [← Scheme.Hom.comp_appTop, Over.w f]
    rfl
  obtain ⟨hfg, n, hn, htr⟩ := a1d_height_eq_trdeg x
  obtain ⟨-, m, hm, htr'⟩ := a1d_height_eq_trdeg (f.left x)
  have hadd := trdeg_add_eq ℂ (Y.left.residueField (f.left x)) (A := X.left.residueField x)
  rw [htr, htr'] at hadd
  rw [hn, hm]
  have hle : (m : Cardinal) ≤ n := le_self_add.trans hadd.le
  exact_mod_cast hle

/-- IntersectionProductSV: a codimension increment subtracts the same amount
from the dimension of a prime closure. -/
theorem a3sv_height_add_of_coheight_add (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [LocallyOfFiniteType X.hom] (u t : X.left) (c : ℕ∞)
    (ht : Order.coheight t = Order.coheight u + c) :
    Order.height t + c = Order.height u := by
  have he : (Order.height t + c) + Order.coheight u =
      Order.height u + Order.coheight u := by
    calc
      (Order.height t + c) + Order.coheight u = Order.height t + Order.coheight t := by
        rw [ht]
        ac_rfl
      _ = Order.height u + Order.coheight u :=
        (a3m_height_add_coheight X t).trans (a3m_height_add_coheight X u).symm
  have hfin := a3c_coheight_ne_top X.left u
  exact le_antisymm ((ENat.add_le_add_iff_right hfin).mp he.le)
    ((ENat.add_le_add_iff_right hfin).mp he.ge)

/-- IntersectionProductSV: a dimension bound for a common specialization
translates into the corresponding codimension bound. -/
theorem a3sv_coheight_add_le_of_height_add_le (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [LocallyOfFiniteType X.hom] (u t : X.left) (c : ℕ∞)
    (ht : Order.height t + c ≤ Order.height u) :
    Order.coheight u + c ≤ Order.coheight t := by
  obtain ⟨_, n, hn, _⟩ := a1d_height_eq_trdeg t
  have hfin : Order.height t ≠ ⊤ := by rw [hn]; exact ENat.natCast_ne_top n
  apply (ENat.add_le_add_iff_left hfin).mp
  calc
    Order.height t + (Order.coheight u + c) =
        (Order.height t + c) + Order.coheight u := by ac_rfl
    _ ≤ Order.height u + Order.coheight u := add_le_add ht le_rfl
    _ = Order.height t + Order.coheight t :=
      (a3m_height_add_coheight X u).trans (a3m_height_add_coheight X t).symm

/-- IntersectionProductSV: proper maps lift specializations from the image of
a point to its closure. -/
theorem a3sv_lift_specialization_of_proper {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] (u : X) (z : Y) (hz : f u ⤳ z) :
    ∃ t : X, u ⤳ t ∧ f t = z := by
  have hz' : z ∈ closure (f '' ({u} : Set X)) := by
    simpa only [Set.image_singleton] using specializes_iff_mem_closure.mp hz
  obtain ⟨t, ht, hft⟩ := f.isClosedMap.closure_image_subset {u} hz'
  exact ⟨t, specializes_iff_mem_closure.mpr ht, hft⟩

/-- IntersectionProductSV: proper intersection with all pullback components
bounds the dimension of every image point in that intersection. -/
theorem a3sv_height_common_pullback_le {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (u : X.left) (v : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (q : X.left) (huq : u ⤳ q) (hvq : v ⤳ f.left q) :
    Order.height (f.left q) + Order.coheight v ≤ Order.height u := by
  obtain ⟨w, hw, hwq⟩ := a3sv_exists_pullback_component f v q hvq
  obtain ⟨s, hs, hsq⟩ := a3y_exists_comp u w huq hwq
  have hcs : Order.coheight s = Order.coheight u + Order.coheight v := by
    rw [a3y_coheight_comps u w (hp w hw) hs]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top Y.left v)
    rw [ccm3_flatPullbackPrime_codimension_aux f n v hn.symm w hw, hn]
  calc
    Order.height (f.left q) + Order.coheight v ≤ Order.height q + Order.coheight v :=
      add_le_add (a3sv_height_image_le f q) le_rfl
    _ ≤ Order.height s + Order.coheight v :=
      add_le_add (Order.height_mono (Scheme.le_iff_specializes.mpr hsq)) le_rfl
    _ = Order.height u := a3sv_height_add_of_coheight_add X u s _ hcs

/-- IntersectionProductSV: properness of the source pullback intersections
descends to the image prime when its residue degree is positive. -/
theorem a3sv_image_meetProperly {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left] (u : X.left) (v : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hd : 0 < a1p_degree f.left u) : a3i_MeetProperly Y.left (f.left u) v := by
  intro z hz
  apply le_antisymm (a3m_coheight_component_le_of_smooth Y (f.left u) v z hz)
  obtain ⟨huz, hvz, _⟩ := a3m_component_spec (f.left u) v z hz
  obtain ⟨q, huq, hfq⟩ := a3sv_lift_specialization_of_proper f.left u _ huz
  have hvq : v ⤳ f.left q := hfq.symm ▸ hvz
  have hbound := a3sv_height_common_pullback_le f u v hp q huq hvq
  rw [hfq, ← (a1d_degree_pos_iff f u).mp hd] at hbound
  exact a3sv_coheight_add_le_of_height_add_le Y (f.left u) _ _ hbound

/-- IntersectionProductSV: over a component of the target intersection,
every point of the source prime is itself a source intersection component. -/
theorem a3sv_point_over_image_component {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left] (u : X.left) (v z : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hd : 0 < a1p_degree f.left u) (hz : z ∈ a3y_comps (f.left u) v)
    (q : X.left) (huq : u ⤳ q) (hfq : f.left q = z) :
    ∃ w : X.left, ccm3_flatPullbackPrime f.left v w ≠ 0 ∧ q ∈ a3y_comps u w := by
  have hvq : v ⤳ f.left q := hfq.symm ▸ (a3y_comps_spec (f.left u) v hz).2.1
  obtain ⟨w, hw, hwq⟩ := a3sv_exists_pullback_component f v q hvq
  obtain ⟨s, hs, hsq⟩ := a3y_exists_comp u w huq hwq
  have hcs : Order.coheight s = Order.coheight u + Order.coheight v := by
    rw [a3y_coheight_comps u w (hp w hw) hs]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top Y.left v)
    rw [ccm3_flatPullbackPrime_codimension_aux f n v hn.symm w hw, hn]
  have hsz : Order.height s ≤ Order.height z := by
    apply (ENat.add_le_add_iff_right (a3c_coheight_ne_top Y.left v)).mp
    rw [a3sv_height_add_of_coheight_add X u s _ hcs,
      a3sv_height_add_of_coheight_add Y (f.left u) z _
        (a3y_coheight_comps (f.left u) v (a3sv_image_meetProperly f u v hp hd) hz),
      (a1d_degree_pos_iff f u).mp hd]
  have hsq' : Order.height s ≤ Order.height q :=
    hsz.trans (by simpa only [hfq] using a3sv_height_image_le f q)
  have hcq : Order.coheight q ≤ Order.coheight s := by
    simpa only [add_zero] using a3sv_coheight_add_le_of_height_add_le X q s 0
      (by simpa only [add_zero] using hsq')
  have he : s = q := a3y_eq_of_specializes hsq hcq
  exact ⟨w, hw, he ▸ hs⟩

/-- IntersectionProductSV: the part of a fiber lying in the source prime is
finite over a target intersection component of positive generic degree. -/
theorem a3sv_finite_source_prime_fiber {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left] (u : X.left) (v z : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hd : 0 < a1p_degree f.left u) (hz : z ∈ a3y_comps (f.left u) v) :
    {q : X.left | u ⤳ q ∧ f.left q = z}.Finite := by
  have hfin := (a3c_support_finite (ccm3_flatPullbackPrime f.left v)).biUnion
    (fun w _ => a3y_comps_finite u w)
  apply hfin.subset
  intro q hq
  obtain ⟨w, hw, hqw⟩ := a3sv_point_over_image_component f u v z hp hd hz q hq.1 hq.2
  exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hw, hqw⟩⟩

/-- IntersectionProductSV: the source prime maps finitely near each target
intersection component when its generic degree is positive. -/
theorem a3sv_exists_finite_source_prime_neighborhood {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left] (u : X.left) (v z : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hd : 0 < a1p_degree f.left u) (hz : z ∈ a3y_comps (f.left u) v) :
    ∃ V : Y.left.Opens, z ∈ V ∧
      IsFinite ((cycleComponentι X.left u ≫ f.left) ∣_ V) := by
  let ι := cycleComponentι X.left u
  have hfin : ((ι ≫ f.left) ⁻¹' {z}).Finite := by
    apply Set.Finite.of_finite_image (f := ι) _ ι.isClosedEmbedding.injective.injOn
    apply (a3sv_finite_source_prime_fiber f u v z hp hd hz).subset
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, hq⟩
    have h := ((genericPoint_spec (cycleComponent X.left u)).specializes
      (Set.mem_univ q)).map ι.continuous
    simpa only [ι, a3m_cycleComponentι_genericPoint] using h
  exact exists_isFinite_morphismRestrict_of_finite_preimage_singleton (ι ≫ f.left) z hfin

/-- IntersectionProductSV: every nonzero degree-weighted source intersection
coefficient maps to a component of the target intersection. -/
theorem a3sv_weighted_pullback_intersect_support {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] [IsProper f.left] (u : X.left) (v : Y.left) (w t : X.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hw : ccm3_flatPullbackPrime f.left v w ≠ 0)
    (hi : a3i_intersectPrime X.left u w t ≠ 0) (hd : 0 < a1p_degree f.left t) :
    f.left t ∈ a3y_comps (f.left u) v := by
  have hcomp := a3z_intersectPrime_ne_zero X.left u w t hi
  obtain ⟨hut, hwt, _⟩ := a3y_comps_spec u w hcomp
  have hvt := (a3sv_flatPullback_specializes f v w hw).trans (hwt.map f.left.continuous)
  have ht : Order.coheight t = Order.coheight u + Order.coheight v := by
    rw [a3y_coheight_comps u w (hp w hw) hcomp]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top Y.left v)
    rw [ccm3_flatPullbackPrime_codimension_aux f n v hn.symm w hw, hn]
  have hdu := a3sv_degree_pos_of_proper_pullback_point f u v t hp hut hvt ht hd
  obtain ⟨s, hs, hsf⟩ := a3y_exists_comp (f.left u) v (hut.map f.left.continuous) hvt
  have hcs := a3y_coheight_comps (f.left u) v (a3sv_image_meetProperly f u v hp hdu) hs
  have hheight : Order.height s ≤ Order.height (f.left t) := by
    apply (ENat.add_le_add_iff_right (a3c_coheight_ne_top Y.left v)).mp
    rw [a3sv_height_add_of_coheight_add Y (f.left u) s _ hcs,
      (a1d_degree_pos_iff f t).mp hd, a3sv_height_add_of_coheight_add X u t _ ht,
      (a1d_degree_pos_iff f u).mp hdu]
  have hco : Order.coheight (f.left t) ≤ Order.coheight s := by
    simpa only [add_zero] using a3sv_coheight_add_le_of_height_add_le Y (f.left t) s 0
      (by simpa only [add_zero] using hheight)
  exact (a3y_eq_of_specializes hsf hco) ▸ hs

/-- IntersectionProductSV: the prime projection coefficient identity away
from components of the target intersection. -/
theorem a3sv_proper_pushforward_mult_of_not_component {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
    (u : X.left) (v z : Y.left)
    (hp : ∀ w, ccm3_flatPullbackPrime f.left v w ≠ 0 → a3i_MeetProperly X.left u w)
    (hz : z ∉ a3y_comps (f.left u) v) :
    (∑ᶠ t : f.left ⁻¹' {z},
      (∑ᶠ w : X.left, ccm3_flatPullbackPrime f.left v w * a3i_intersectPrime X.left u w t) *
        (a1p_degree f.left t : ℚ)) =
      (a1p_degree f.left u : ℚ) * a3i_intersectPrime Y.left (f.left u) v z := by
  have hz0 : a3i_intersectPrime Y.left (f.left u) v z = 0 := by
    by_contra h
    exact hz (a3z_intersectPrime_ne_zero Y.left (f.left u) v z h)
  rw [hz0, mul_zero]
  apply finsum_eq_zero_of_forall_eq_zero
  intro t
  rw [finsum_mul]
  apply finsum_eq_zero_of_forall_eq_zero
  intro w
  by_contra h
  obtain ⟨hwi, hd⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hw, hi⟩ := mul_ne_zero_iff.mp hwi
  have hd' : 0 < a1p_degree f.left t := Nat.pos_of_ne_zero fun h0 => hd (by simp [h0])
  have hs := a3sv_weighted_pullback_intersect_support f u v w t hp hw hi hd'
  exact hz (by simpa only [show f.left t = z from t.property] using hs)


/-- IntersectionProductSV: extension of a resolution along an arbitrary ring
map retains the algebra action on Tor over the base ring. -/
def a3sv_baseTorComplex {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (N : ModuleCat.{u} A) : ChainComplex (ModuleCat.{u} B) ℕ :=
  ((ModuleCat.extendScalars f).mapHomologicalComplex _).obj (ProjectiveResolution.of N).complex


set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: homology of the extended resolution is base-ring
Tor after restriction of scalars, without a flatness requirement. -/
def a3sv_baseTorHomologyIso {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (N : ModuleCat.{u} A) (i : ℕ) :
    (ModuleCat.restrictScalars f).obj ((a3sv_baseTorComplex f N).homology i) ≅
      ((Tor (ModuleCat.{u} A) i).obj
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B))).obj N :=
  (((a3sv_baseTorComplex f N).sc i).mapHomologyIso (ModuleCat.restrictScalars f)).symm ≪≫
    (a3c_torIso ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) N
      (ProjectiveResolution.of N) i).symm

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a finite algebra over a Noetherian base gives
finite homology modules in the base Tor complex. -/
theorem a3sv_baseTor_homology_finite {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (f : A →+* B) (hf : f.Finite)
    (N : ModuleCat.{u} A) [Module.Finite A N] (i : ℕ) :
    Module.Finite B ((a3sv_baseTorComplex f N).homology i) := by
  letI := f.toAlgebra
  haveI : Module.Finite A B := hf
  haveI : Module.Finite A ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) :=
    inferInstanceAs (Module.Finite A B)
  haveI := a3e_tor_finite i ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) N
  let H := (a3sv_baseTorComplex f N).homology i
  letI : Module A H := Module.compHom H f
  haveI : IsScalarTower A B H := ⟨fun a b x => mul_smul (f a) b x⟩
  haveI : Module.Finite A H := Module.Finite.of_surjective
    (a3sv_baseTorHomologyIso f N i).inv.hom
    ((a3sv_baseTorHomologyIso f N i).symm.toLinearEquiv.surjective)
  exact Module.Finite.of_restrictScalars_finite A B H

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the Euler characteristic of the base Tor complex
after restriction is the Tor pairing of the algebra with the base module. -/
theorem a3sv_baseTorEuler_eq_chi {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (N : ModuleCat.{u} A) (m : ℕ) :
    a3i_complexEuler m (((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj
      (a3sv_baseTorComplex f N)) =
      a3s_chi m ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) N := by
  unfold a3i_complexEuler a3s_chi
  apply Finset.sum_congr rfl
  intro i hi
  rw [(a3c_torIso ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) N
    (ProjectiveResolution.of N) i).toLinearEquiv.length_eq]
  rfl

/-- IntersectionProductSV: further extension of the base Tor complex agrees
with extension along the composite ring map. -/
def a3sv_baseTorComplexMapIso {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* B) (g : B →+* D) (N : ModuleCat.{u} A) :
    ((ModuleCat.extendScalars g).mapHomologicalComplex _).obj (a3sv_baseTorComplex f N) ≅
      a3sv_baseTorComplex (g.comp f) N :=
  (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm
    (ComplexShape.down ℕ)).app (ProjectiveResolution.of N).complex

/-- IntersectionProductSV: flat extension commutes with the algebra-valued
homology of the base Tor complex. -/
def a3sv_baseTorMapHomologyIso {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* B) (g : B →+* D) (hg : g.Flat) (N : ModuleCat.{u} A) (i : ℕ) :
    (ModuleCat.extendScalars g).obj ((a3sv_baseTorComplex f N).homology i) ≅
      (a3sv_baseTorComplex (g.comp f) N).homology i := by
  haveI := a3q_extendScalars_preservesHomology g hg
  exact (((a3sv_baseTorComplex f N).sc i).mapHomologyIso (ModuleCat.extendScalars g)).symm ≪≫
    HomologicalComplex.homologyMapIso (a3sv_baseTorComplexMapIso f g N) i

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: proper common support over the local base confines
base Tor homology to the fiber over its maximal ideal. -/
theorem a3sv_baseTor_support_over_closedPoint {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsNoetherianRing A] (f : A →+* B) (hf : f.Finite)
    (N : ModuleCat.{u} A) [Module.Finite A N]
    (hproper : ∀ Q : PrimeSpectrum A,
      Module.annihilator A ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) ≤ Q.asIdeal →
      Module.annihilator A N ≤ Q.asIdeal → Q = IsLocalRing.closedPoint A)
    (i : ℕ) (P : PrimeSpectrum B)
    (hP : P ∈ Module.support B ((a3sv_baseTorComplex f N).homology i)) :
    PrimeSpectrum.comap f P = IsLocalRing.closedPoint A := by
  haveI : Module.Finite A ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) := hf
  haveI := a3e_tor_finite i ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) N
  let H := (a3sv_baseTorComplex f N).homology i
  let e := a3sv_baseTorHomologyIso f N i
  haveI : Module.Finite A ((ModuleCat.restrictScalars f).obj H) :=
    Module.Finite.of_surjective e.inv.hom e.symm.toLinearEquiv.surjective
  haveI : Module.Finite B H := a3sv_baseTor_homology_finite f hf N i
  have hA : PrimeSpectrum.comap f P ∈
      Module.support A ((ModuleCat.restrictScalars f).obj H) := by
    apply Module.mem_support_iff_of_finite.mpr
    intro a ha
    apply (Module.mem_support_iff_of_finite.mp hP)
    rw [Module.mem_annihilator] at ha ⊢
    exact ha
  rw [e.toLinearEquiv.support_eq] at hA
  have hAnn := a3s_annihilator_le_of_mem_support_tor
    ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) N i _ hA
  exact hproper _ hAnn.1 hAnn.2

/-- IntersectionProductSV: the finite set of primes in a fiber of a finite
ring map. -/
def a3sv_finiteAlgebraFiber {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Finite) (P : PrimeSpectrum A) : Finset (PrimeSpectrum B) := by
  classical
  letI := f.toAlgebra
  haveI : Module.Finite A B := hf
  exact (Algebra.QuasiFinite.finite_comap_preimage_singleton (R := A) (S := B) P).toFinset


set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: localized homology lengths of a base Tor complex
are lengths of the same construction over the localized algebra. -/
theorem a3sv_baseTor_locLen_model {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    [Algebra B D]
    (f : A →+* B) (N : ModuleCat.{u} A) (P : PrimeSpectrum B)
    [IsLocalization.AtPrime D P.asIdeal] (i : ℕ) :
    a3e_locLen P ((a3sv_baseTorComplex f N).homology i) =
      Module.length (D)
        ((a3sv_baseTorComplex ((algebraMap B (D)).comp f) N).homology i) := by
  haveI : Module.Flat B D := IsLocalization.flat D P.asIdeal.primeCompl
  let g := algebraMap B D
  let H := (a3sv_baseTorComplex f N).homology i
  have he := a3q_locLen_eq_length (B := D) P H (D ⊗[B] H) (TensorProduct.mk B D H 1)
  rw [he]
  have hmod : Module.compHom D g = (inferInstance : Module B D) := by
    apply Module.ext
    funext b d
    exact (Algebra.smul_def b d).symm
  have hl := (a3sv_baseTorMapHomologyIso f g
    (RingHom.flat_algebraMap_iff.mpr inferInstance) N i).toLinearEquiv.length_eq
  dsimp +instances only [ModuleCat.extendScalars, ModuleCat.ExtendScalars.obj',
    ModuleCat.restrictScalars, ModuleCat.RestrictScalars.obj', ModuleCat.of] at hl
  convert hl using 1 <;> congr! 3 <;> exact hmod.symm


/-- IntersectionProductSV: membership in the finite algebra fiber is equality
of the contracted prime with the chosen base prime. -/
theorem a3sv_mem_finiteAlgebraFiber {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Finite) (P : PrimeSpectrum A) (Q : PrimeSpectrum B) :
    Q ∈ a3sv_finiteAlgebraFiber f hf P ↔ PrimeSpectrum.comap f Q = P := by
  classical
  simp only [a3sv_finiteAlgebraFiber, Set.Finite.mem_toFinset, Set.mem_preimage,
    Set.mem_singleton_iff]
  rfl

/-- IntersectionProductSV: primes in the closed fiber of a finite algebra
are maximal. -/
theorem a3sv_finiteAlgebraFiber_isMaximal {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] (f : A →+* B) (hf : f.Finite) (P : PrimeSpectrum B)
    (hP : PrimeSpectrum.comap f P = IsLocalRing.closedPoint A) : P.asIdeal.IsMaximal := by
  letI := f.toAlgebra
  haveI : Module.Finite A B := hf
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A)
  have he : P.asIdeal.under A = IsLocalRing.maximalIdeal A := congrArg PrimeSpectrum.asIdeal hP
  rw [he]
  infer_instance


/-- IntersectionProductSV: primes in any fiber of a finite algebra are
pairwise incomparable. -/
theorem a3sv_finiteAlgebraFiber_antichain {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Finite) (P : PrimeSpectrum A) :
    ∀ Q ∈ a3sv_finiteAlgebraFiber f hf P, ∀ R ∈ a3sv_finiteAlgebraFiber f hf P,
      Q ≤ R → Q = R := by
  letI := f.toAlgebra
  haveI : Module.Finite A B := hf
  intro Q hQ R hR hQR
  apply PrimeSpectrum.ext
  apply Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) Q.asIdeal R.asIdeal hQR
  exact congrArg PrimeSpectrum.asIdeal
    ((a3sv_mem_finiteAlgebraFiber f hf P Q).mp hQ |>.trans
      ((a3sv_mem_finiteAlgebraFiber f hf P R).mp hR).symm)


end HodgeLean.Adapters
