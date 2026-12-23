module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationAdapters
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_coe_nsmul_eq_comp_schemeNsmul
import HodgeLean.Foundations.Library.AlgebraicGeometry.RelativeGroupLawKernelFiniteEtale
import HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerSquareZero
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerComparison
import Mathlib.AlgebraicGeometry.Noetherian
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerRank
import HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerFibres
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Finite étale comparison with the multiplication kernel

Infinitesimal cancellation and geometric torsion imply that the closed stabilizer
agrees with its intersection with the multiplication kernel when the degree is a unit.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open GoodReductionJacobian NeronModelInfra CerednikDrinfeld.QM

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerComparison

/-- A quotient of a formally smooth algebra is formally smooth when every square-zero lift
of a map through the quotient again kills the kernel. -/
private theorem formallySmooth_comp_of_lift_ker {R A A' : Type} [CommRing R] [CommRing A]
    [CommRing A'] (φ : R →+* A) (r : A →+* A') (hφ : φ.FormallySmooth)
    (hr : Function.Surjective r)
    (H : ∀ (C : Type) [CommRing C] (I : Ideal C), I ^ 2 = ⊥ →
      ∀ (g : A →+* C) (f₀ : A' →+* C ⧸ I),
        (Ideal.Quotient.mk I).comp g = f₀.comp r → RingHom.ker r ≤ RingHom.ker g) :
    (r.comp φ).FormallySmooth := by
  let := φ.toAlgebra
  let : Algebra R A' := (r.comp φ).toAlgebra
  have : Algebra.FormallySmooth R A := hφ
  change Algebra.FormallySmooth R A'
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI f₀ => ?_
  let rA : A →ₐ[R] A' := ⟨r, fun _ => rfl⟩
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective R A I hI (f₀.comp rA)
  have hker := H C I hI g.toRingHom f₀.toRingHom
    (RingHom.ext fun a => (DFunLike.congr_fun hg a : _))
  let g' : A' →+* C := r.liftOfSurjective hr ⟨g.toRingHom, hker⟩
  have hg' (a : A) : g' (r a) = g a := r.liftOfSurjective_comp_apply hr ⟨g.toRingHom, hker⟩ a
  refine ⟨⟨g', fun x => ?_⟩, ?_⟩
  · change g' (r (φ x)) = algebraMap R C x
    rw [hg']
    exact g.commutes x
  · ext a'
    obtain ⟨a, rfl⟩ := hr a'
    change Ideal.Quotient.mk I (g' (r a)) = f₀ (r a)
    rw [hg']
    exact DFunLike.congr_fun hg a

private theorem locallyIsoOver_tensor_of_locallyIsoOver {Y T : Scheme} {q : Y ⟶ T}
    {M M' N N' : Y.Modules}
    (hM : Scheme.Modules.LocallyIsoOver q M M') (hN : Scheme.Modules.LocallyIsoOver q N N') :
    Scheme.Modules.LocallyIsoOver q (M ⊗ N) (M' ⊗ N') := by
  intro t
  obtain ⟨U, htU, ⟨eU⟩⟩ := hM t
  obtain ⟨V, htV, ⟨eV⟩⟩ := hN t
  exact ⟨U ⊓ V, ⟨htU, htV⟩, ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
    tensorIso (Scheme.Modules.LocallyIsoOver.restrict (q := q) inf_le_left eU)
      (Scheme.Modules.LocallyIsoOver.restrict (q := q) inf_le_right eV) ≪≫
    (Scheme.Modules.pullbackTensorObjIso _ _ _).symm⟩⟩

/-- The local theorem of the square along the multiples of one point gives the tensor-power
stabilizer of a torsion point. The induction follows snapshot `0eb5a2f47d`. -/
private theorem isInStabilizer_tensorPow_of_nsmul_square {B : Type} [CommRing B] {A T : Scheme}
    {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (M : A.Modules) (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f)
    (hSquare : ∀ j : ℕ, Scheme.Modules.LocallyIsoOver (pullback.snd f t)
      (((Scheme.Modules.pullback (L.mulRight t (nsmulPt L t (j + 2) x))).obj M) ⊗
        (Scheme.Modules.pullback (pullback.fst f t)).obj M)
      (((Scheme.Modules.pullback (L.mulRight t (nsmulPt L t (j + 1) x))).obj M) ⊗
        (Scheme.Modules.pullback (L.mulRight t x)).obj M))
    (m : ℕ) (hx : nsmulPt L t m x = L.one t) : L.IsInStabilizer (M.tensorPow m) t x := by
  let P := (Scheme.Modules.pullback (pullback.fst f t)).obj M
  let E (z : SchemeHomOver t f) := (Scheme.Modules.pullback (L.mulRight t z)).obj M
  let q := pullback.snd f t
  have hpower (j : ℕ) : Scheme.Modules.LocallyIsoOver q
      (E (nsmulPt L t (j + 1) x) ⊗ P.tensorPow j) ((E x).tensorPow (j + 1)) := by
    induction j with
    | zero =>
      have hfirst : nsmulPt L t 1 x = x := L.one_mul t x
      rw [hfirst]
      exact Scheme.Modules.LocallyIsoOver.of_iso q
        (ρ_ (E x) ≪≫ (Scheme.Modules.tensorPowOneIso (E x)).symm)
    | succ j ih =>
      let F := E (nsmulPt L t (j + 1) x)
      let G := E (nsmulPt L t (j + 2) x)
      let Q := P.tensorPow j
      change Scheme.Modules.LocallyIsoOver q (G ⊗ (Q ⊗ P))
        (((E x).tensorPow (j + 1)) ⊗ E x)
      have reorderFirst : G ⊗ (Q ⊗ P) ≅ (G ⊗ P) ⊗ Q :=
        whiskerLeftIso G (β_ Q P) ≪≫ (α_ G P Q).symm
      have reorderSecond : (F ⊗ E x) ⊗ Q ≅ (F ⊗ Q) ⊗ E x :=
        α_ F (E x) Q ≪≫ whiskerLeftIso F (β_ (E x) Q) ≪≫ (α_ F Q (E x)).symm
      have hstep := locallyIsoOver_tensor_of_locallyIsoOver (hSquare j)
        (Scheme.Modules.LocallyIsoOver.rfl (q := q) (M := Q))
      have hprev := locallyIsoOver_tensor_of_locallyIsoOver ih
        (Scheme.Modules.LocallyIsoOver.rfl (q := q) (M := E x))
      exact (Scheme.Modules.LocallyIsoOver.of_iso q reorderFirst).trans
        (hstep.trans ((Scheme.Modules.LocallyIsoOver.of_iso q reorderSecond).trans hprev))
  cases m with
  | zero => exact L.isInStabilizer_unit t x
  | succ j =>
    have h := hpower j
    rw [hx] at h
    have hid : E (L.one t) = P := by
      change (Scheme.Modules.pullback (L.mulRight t (L.one t))).obj M = P
      rw [L.mulRight_one]
    rw [hid] at h
    change Scheme.Modules.LocallyIsoOver q
      ((Scheme.Modules.pullback (L.mulRight t x)).obj (M.tensorPow (j + 1)))
      ((Scheme.Modules.pullback (pullback.fst f t)).obj (M.tensorPow (j + 1)))
    exact (Scheme.Modules.LocallyIsoOver.of_iso q
      (Scheme.Modules.pullbackTensorPowIso (L.mulRight t x) M _)).trans
      (h.symm.trans (Scheme.Modules.LocallyIsoOver.of_iso q
        (β_ P (P.tensorPow j) ≪≫
          (Scheme.Modules.pullbackTensorPowIso (pullback.fst f t) M (j + 1)).symm)))

open scoped TensorProduct in
/-- A surjection of finite algebras over a Noetherian ring onto a flat algebra is injective
when its kernel dies after base change to the algebraic closure of every residue field. -/
private theorem injective_of_ker_vanishes_geometric {B R S : Type} [CommRing B]
    [IsNoetherianRing B] [CommRing R] [CommRing S] [Algebra B R] [Algebra B S]
    [Module.Finite B R] [Module.Flat B S] (r : R →ₐ[B] S) (hr : Function.Surjective r)
    (H : ∀ (p : PrimeSpectrum B), ∀ a ∈ RingHom.ker r,
      (Algebra.TensorProduct.includeRight :
        R →ₐ[B] AlgebraicClosure p.asIdeal.ResidueField ⊗[B] R) a = 0) :
    Function.Injective r := by
  have : Module.Finite B S := Module.Finite.of_surjective r.toLinearMap hr
  have : Module.FinitePresentation B S := Module.finitePresentation_of_finite B S
  have : Module.Projective B S := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := Module.projective_lifting_property r.toLinearMap LinearMap.id hr
  let N := LinearMap.ker r.toLinearMap
  have hsr (a : R) : r.toLinearMap (s (r.toLinearMap a)) = r.toLinearMap a :=
    LinearMap.congr_fun hs (r.toLinearMap a)
  let ρ : R →ₗ[B] N := LinearMap.codRestrict N (LinearMap.id - s ∘ₗ r.toLinearMap) fun a => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
      LinearMap.comp_apply, hsr, sub_self]
  have hρ : ρ ∘ₗ N.subtype = LinearMap.id := by
    refine LinearMap.ext fun n => Subtype.ext ?_
    have hn : r.toLinearMap n.1 = 0 := LinearMap.mem_ker.mp n.2
    change n.1 - s (r.toLinearMap n.1) = n.1
    rw [hn, map_zero, sub_zero]
  have hsub : Subsingleton N := by
    rw [← Module.support_eq_empty_iff (R := B), Set.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
    let κ := p.asIdeal.ResidueField
    let k := AlgebraicClosure κ
    have hk : Nontrivial (k ⊗[B] N) := by
      have h1 : Nontrivial (k ⊗[κ] (κ ⊗[B] N)) :=
        (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right κ k).mpr hp
      exact (TensorProduct.AlgebraTensorModule.cancelBaseChange B κ k k N).toEquiv.nontrivial_congr.mp h1
    have hzero (x : k ⊗[B] N) : N.subtype.lTensor k x = 0 := by
      induction x using TensorProduct.inductionOn with
      | tmul c n =>
        have h := H p n.1 (RingHom.mem_ker.mpr (LinearMap.mem_ker.mp n.2))
        rw [Algebra.TensorProduct.includeRight_apply] at h
        rw [LinearMap.lTensor_tmul, Submodule.subtype_apply,
          show c ⊗ₜ[B] n.1 = c • ((1 : k) ⊗ₜ[B] n.1) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          h, smul_zero]
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    have hall (x : k ⊗[B] N) : x = 0 := by
      have h := LinearMap.congr_fun (congrArg (LinearMap.lTensor k) hρ) x
      rw [LinearMap.lTensor_comp, LinearMap.lTensor_id, LinearMap.comp_apply, hzero, map_zero,
        LinearMap.id_apply] at h
      exact h.symm
    obtain ⟨x, y, hxy⟩ := hk.exists_pair_ne
    exact hxy ((hall x).trans (hall y).symm)
  have hbot : N = ⊥ := Submodule.eq_bot_of_subsingleton
  exact LinearMap.ker_eq_bot.mp hbot

public theorem isFinite_etale_stabilizer_inter_torsion_aux
    {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    (hd : IsUnit (d : B)) {K : Scheme.{0}} (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    let e := (X.L.one (𝟙 (Spec (CommRingCat.of B)))).1
    let j := pullback.fst (X.L.schemeNsmul (d ^ 2)) e
    let p := pullback.fst i j ≫ i ≫ X.f
    IsFinite p ∧ Etale p := by
  intro e j p
  have hunit : IsUnit ((d ^ 2 : ℕ) : B) := by
    rw [Nat.cast_pow]
    exact hd.pow 2
  obtain ⟨hDfin, hDet⟩ := RelativeGroupLawKernelFiniteEtale.isFinite_etale_schemeKerStr
    X.L X.comm X.bundle (d ^ 2) hunit
  have := hi
  have := hDfin
  have := hDet
  have hjc : j ≫ X.L.schemeNsmul (d ^ 2) = X.L.schemeKerStr (d ^ 2) ≫ e :=
    pullback.condition (f := X.L.schemeNsmul (d ^ 2)) (g := e)
  have he : e ≫ X.f = 𝟙 _ := (X.L.one (𝟙 (Spec (CommRingCat.of B)))).2
  have hjf : j ≫ X.f = X.L.schemeKerStr (d ^ 2) := calc
    j ≫ X.f = (j ≫ X.L.schemeNsmul (d ^ 2)) ≫ X.f := by
      rw [Category.assoc, X.L.schemeNsmul_over]
    _ = X.L.schemeKerStr (d ^ 2) := by rw [hjc, Category.assoc, he, Category.comp_id]
  have hp : p = pullback.snd i j ≫ X.L.schemeKerStr (d ^ 2) := by
    change pullback.fst i j ≫ i ≫ X.f = _
    rw [← Category.assoc, pullback.condition, Category.assoc, hjf]
  rw [hp]
  have : IsAffine (pullback i j) :=
    isAffine_of_isAffineHom (pullback.snd i j ≫ X.L.schemeKerStr (d ^ 2))
  have : IsAffine (X.L.schemeKer (d ^ 2)) := isAffine_of_isAffineHom (X.L.schemeKerStr (d ^ 2))
  have : FormallyUnramified (pullback.snd i j ≫ X.L.schemeKerStr (d ^ 2)) :=
    MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance
  refine ⟨inferInstance, ?_⟩
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale),
    RingHom.etale_iff_formallyUnramified_and_smooth, RingHom.smooth_def]
  refine ⟨HasRingHomProperty.appTop (P := @FormallyUnramified) _ inferInstance, ?_,
    HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) _ inferInstance⟩
  have hcomp : (pullback.snd i j ≫ X.L.schemeKerStr (d ^ 2)).appTop.hom =
      (pullback.snd i j).appTop.hom.comp (X.L.schemeKerStr (d ^ 2)).appTop.hom := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  rw [hcomp]
  have hDsmooth : (X.L.schemeKerStr (d ^ 2)).appTop.hom.FormallySmooth :=
    (RingHom.smooth_def.mp ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp
      (HasRingHomProperty.appTop (P := @Etale) _ hDet)).2).1
  refine formallySmooth_comp_of_lift_ker _ _ hDsmooth
    ((pullback.snd i j).app_surjective ⊤ (isAffineOpen_top _)) ?_
  intro C _ I hI g f₀ hgf a ha
  let gC : Γ(X.L.schemeKer (d ^ 2), ⊤) ⟶ CommRingCat.of C := CommRingCat.ofHom g
  let f₀C : Γ(pullback i j, ⊤) ⟶ CommRingCat.of (C ⧸ I) := CommRingCat.ofHom f₀
  let y : Spec (CommRingCat.of C) ⟶ X.L.schemeKer (d ^ 2) :=
    Spec.map gC ≫ (X.L.schemeKer (d ^ 2)).isoSpec.inv
  let t : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B) := y ≫ X.L.schemeKerStr (d ^ 2)
  let x : SchemeHomOver t X.f := ⟨y ≫ j, by rw [Category.assoc, hjf]⟩
  have hnsmul (m : ℕ) : X.L.nsmul t m x = nsmulPt X.L t m x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change X.L.mul t (X.L.nsmul t m x) x = X.L.mul t (nsmulPt X.L t m x) x
      rw [ih]
  have htors : nsmulPt X.L t (d ^ 2) x = X.L.one t := by
    rw [← hnsmul]
    refine Subtype.ext ?_
    rw [X.L.coe_nsmul_eq_comp_schemeNsmul]
    change (y ≫ j) ≫ X.L.schemeNsmul (d ^ 2) = (X.L.one t).1
    rw [Category.assoc, hjc, ← Category.assoc]
    exact congrArg Subtype.val (X.L.one_natural (𝟙 _) t t (Category.comp_id _))
  have hxpow : X.L.IsInStabilizer (X.pol.tensorPow (d ^ 2)) t x :=
    isInStabilizer_tensorPow_of_nsmul_square X.L X.pol t x
      (fun m => RelativeAbelianPolarizationAdapters.affine_square_of_relative_square
        X.L X.comm X.bundle X.pol X.pol_isInvertible t (nsmulPt X.L t (m + 1) x) x)
      (d ^ 2) htors
  let z₀ : Spec (CommRingCat.of (C ⧸ I)) ⟶ pullback i j :=
    Spec.map f₀C ≫ (pullback i j).isoSpec.inv
  have hres : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y = z₀ ≫ pullback.snd i j := by
    have h1 : gC ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) =
        (pullback.snd i j).appTop ≫ f₀C := CommRingCat.hom_ext hgf
    calc Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y
        = Spec.map (gC ≫ CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
            (X.L.schemeKer (d ^ 2)).isoSpec.inv := by
          rw [Spec.map_comp, Category.assoc]
      _ = Spec.map f₀C ≫ Spec.map (pullback.snd i j).appTop ≫
            (X.L.schemeKer (d ^ 2)).isoSpec.inv := by
          rw [h1, Spec.map_comp, Category.assoc]
      _ = z₀ ≫ pullback.snd i j := by
          rw [Scheme.isoSpec_inv_naturality, ← Category.assoc]
  have hx₀ : X.L.IsInStabilizer X.pol (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ t)
      ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ x.1, by rw [Category.assoc, x.2]⟩ :=
    (hrep _ _).mp ⟨z₀ ≫ pullback.fst i j, by
      change (z₀ ≫ pullback.fst i j) ≫ i = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ y ≫ j
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← hres, Category.assoc]⟩
  have hm : IsUnit ((d ^ 2 : ℕ) : C) := by
    have h := hunit.map (Spec.preimage t).hom
    rwa [map_natCast] at h
  have hxstab : X.L.IsInStabilizer X.pol t x :=
    RelativeAbelianStabilizerSquareZero.isInStabilizer_of_tensorPow_of_squareZero X.L X.bundle
      X.pol X.pol_isInvertible (d ^ 2) hm (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hI) t x hxpow hx₀
  obtain ⟨k, hk⟩ := (hrep t x).mpr hxstab
  let z : Spec (CommRingCat.of C) ⟶ pullback i j := pullback.lift k y hk
  have hzy : z ≫ pullback.snd i j = y := pullback.lift_snd _ _ _
  have hSpec : Spec.map gC =
      Spec.map ((pullback.snd i j).appTop ≫ Spec.preimage (z ≫ (pullback i j).isoSpec.hom)) := by
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc, Scheme.isoSpec_hom_naturality,
      ← Category.assoc, hzy]
    change _ = (Spec.map gC ≫ (X.L.schemeKer (d ^ 2)).isoSpec.inv) ≫
      (X.L.schemeKer (d ^ 2)).isoSpec.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Spec.map_inj] at hSpec
  rw [RingHom.mem_ker]
  have hga : g a = (Spec.preimage (z ≫ (pullback i j).isoSpec.hom)).hom
      ((pullback.snd i j).appTop.hom a) := congrArg (fun φ => φ.hom a) hSpec
  rw [hga, show (pullback.snd i j).appTop.hom a = 0 from RingHom.mem_ker.mp ha, map_zero]

open scoped TensorProduct in
public theorem isIso_stabilizer_inter_torsion_inclusion_aux
    {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    (hd : IsUnit (d : B)) {K : Scheme.{0}} (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    let e := (X.L.one (𝟙 (Spec (CommRingCat.of B)))).1
    let j := pullback.fst (X.L.schemeNsmul (d ^ 2)) e
    IsIso (pullback.fst i j) := by
  intro e j
  have hfe : IsFinite (pullback.fst i j ≫ i ≫ X.f) ∧ Etale (pullback.fst i j ≫ i ≫ X.f) :=
    isFinite_etale_stabilizer_inter_torsion_aux X hd i hi hrep
  have := hfe.1
  have := hfe.2
  have := hi
  have : IsFinite (i ≫ X.f) :=
    (WeilModuliSmallLiftStabilizerRank.isFinite_finrank_of_flat_stabilizer X i hi hrep).1
  have : IsAffine K := isAffine_of_isAffineHom (i ≫ X.f)
  have : IsAffine (pullback i j) := isAffine_of_isAffineHom (pullback.fst i j ≫ i ≫ X.f)
  have he : e ≫ X.f = 𝟙 _ := (X.L.one (𝟙 (Spec (CommRingCat.of B)))).2
  have : IsSplitMono e := IsSplitMono.mk' { retraction := X.f, id := he }
  have : IsFinite (pullback.fst i j) := IsFinite.of_comp (pullback.fst i j) (i ≫ X.f)
  have : IsClosedImmersion (pullback.fst i j) :=
    (IsClosedImmersion.iff_isFinite_and_mono (pullback.fst i j)).mpr ⟨inferInstance, inferInstance⟩
  let ψC : CommRingCat.of B ⟶ Γ(K, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ (i ≫ X.f).appTop
  let : Algebra B Γ(K, ⊤) := ψC.hom.toAlgebra
  let rC : Γ(K, ⊤) ⟶ Γ(pullback i j, ⊤) := (pullback.fst i j).appTop
  let : Algebra B Γ(pullback i j, ⊤) := (rC.hom.comp ψC.hom).toAlgebra
  let rA : Γ(K, ⊤) →ₐ[B] Γ(pullback i j, ⊤) := ⟨rC.hom, fun _ => rfl⟩
  have hΓbij : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hψfin : ψC.hom.Finite := by
    change ((i ≫ X.f).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom).Finite
    exact (i ≫ X.f).finite_appTop.comp (RingHom.Finite.of_surjective _ hΓbij.2)
  have : Module.Finite B Γ(K, ⊤) := hψfin
  have hflat : (rC.hom.comp ψC.hom).Flat := by
    have h1 := (pullback.fst i j ≫ i ≫ X.f).flat_appTop
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at h1
    change ((rC.hom.comp (i ≫ X.f).appTop.hom).comp
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom).Flat
    exact (RingHom.Flat.of_bijective hΓbij).comp h1
  have : Module.Flat B Γ(pullback i j, ⊤) := hflat
  have hsurj : Function.Surjective rA :=
    (pullback.fst i j).app_surjective ⊤ (isAffineOpen_top _)
  have hK : i ≫ X.f = K.isoSpec.hom ≫ Spec.map ψC := by
    have h1 := Scheme.isoSpec_hom_naturality (i ≫ X.f)
    rw [Scheme.isoSpec_Spec_hom] at h1
    rw [Spec.map_comp, ← Category.assoc, h1, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id, Category.comp_id]
  have hinj : Function.Injective rA := by
    refine injective_of_ker_vanishes_geometric rA hsurj fun p a ha => ?_
    let k := AlgebraicClosure p.asIdeal.ResidueField
    let s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of B) :=
      Spec.map (CommRingCat.ofHom (algebraMap B k))
    obtain ⟨js, hjs⟩ :=
      RelativeAbelianStabilizerFibres.geometric_stabilizer_factors_through_d_sq_torsion
        X i hi hrep s
    let lf : pullback (i ≫ X.f) s ⟶ pullback i j :=
      pullback.lift (pullback.fst (i ≫ X.f) s) js hjs.symm
    let incR : Γ(K, ⊤) ⟶ CommRingCat.of (k ⊗[B] Γ(K, ⊤)) :=
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight : Γ(K, ⊤) →ₐ[B] k ⊗[B] Γ(K, ⊤))
    let incL : CommRingCat.of k ⟶ CommRingCat.of (k ⊗[B] Γ(K, ⊤)) :=
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : k →ₐ[B] k ⊗[B] Γ(K, ⊤))
    let u : Spec (CommRingCat.of (k ⊗[B] Γ(K, ⊤))) ⟶ K := Spec.map incR ≫ K.isoSpec.inv
    have hring : ψC ≫ incR = CommRingCat.ofHom (algebraMap B k) ≫ incL := by
      refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
      change (Algebra.TensorProduct.includeRight : Γ(K, ⊤) →ₐ[B] k ⊗[B] Γ(K, ⊤))
          (algebraMap B Γ(K, ⊤) b) =
        (Algebra.TensorProduct.includeLeft : k →ₐ[B] k ⊗[B] Γ(K, ⊤)) (algebraMap B k b)
      rw [AlgHom.commutes, AlgHom.commutes]
    have hw : u ≫ i ≫ X.f = Spec.map incL ≫ s := by
      rw [hK]
      change (Spec.map incR ≫ K.isoSpec.inv) ≫ K.isoSpec.hom ≫ Spec.map ψC = _
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, hring, Spec.map_comp]
    let z := pullback.lift u (Spec.map incL) hw
    have hSpec : Spec.map incR =
        Spec.map (rC ≫ Spec.preimage (z ≫ lf ≫ (pullback i j).isoSpec.hom)) := by
      rw [Spec.map_comp, Spec.map_preimage, Category.assoc, Category.assoc,
        Scheme.isoSpec_hom_naturality]
      change _ = z ≫ (pullback.lift (pullback.fst (i ≫ X.f) s) js hjs.symm ≫
        pullback.fst i j) ≫ K.isoSpec.hom
      rw [pullback.lift_fst, pullback.lift_fst_assoc]
      change _ = (Spec.map incR ≫ K.isoSpec.inv) ≫ K.isoSpec.hom
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Spec.map_inj] at hSpec
    have hga : incR.hom a = (Spec.preimage (z ≫ lf ≫ (pullback i j).isoSpec.hom)).hom
        (rC.hom a) := congrArg (fun φ => φ.hom a) hSpec
    change incR.hom a = 0
    rw [hga, show rC.hom a = 0 from RingHom.mem_ker.mp ha, map_zero]
  have : IsIso rC := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩
  have hf : pullback.fst i j =
      (pullback i j).isoSpec.hom ≫ Spec.map rC ≫ K.isoSpec.inv := by
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hf]
  infer_instance

public theorem stabilizer_torsion_and_formal_lifting_aux
    {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    (hd : IsUnit (d : B)) {K : Scheme.{0}} (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t X.f),
      X.L.IsInStabilizer X.pol t x → nsmulPt X.L t (d ^ 2) x = X.L.one t) ∧
    FormallyUnramified (i ≫ X.f) ∧ (i ≫ X.f).appTop.hom.FormallySmooth := by
  let e := (X.L.one (𝟙 (Spec (CommRingCat.of B)))).1
  let j := pullback.fst (X.L.schemeNsmul (d ^ 2)) e
  have hfe : IsFinite (pullback.fst i j ≫ i ≫ X.f) ∧ Etale (pullback.fst i j ≫ i ≫ X.f) :=
    isFinite_etale_stabilizer_inter_torsion_aux X hd i hi hrep
  have : IsIso (pullback.fst i j) := isIso_stabilizer_inter_torsion_inclusion_aux X hd i hi hrep
  have := hfe.1
  have := hfe.2
  have : Etale (i ≫ X.f) := by
    have h : Etale (inv (pullback.fst i j) ≫ pullback.fst i j ≫ i ≫ X.f) := inferInstance
    rwa [IsIso.inv_hom_id_assoc] at h
  have : IsFinite (i ≫ X.f) := by
    have h : IsFinite (inv (pullback.fst i j) ≫ pullback.fst i j ≫ i ≫ X.f) := inferInstance
    rwa [IsIso.inv_hom_id_assoc] at h
  have : IsAffine K := isAffine_of_isAffineHom (i ≫ X.f)
  have hetale : (i ≫ X.f).appTop.hom.Etale :=
    HasRingHomProperty.appTop (P := @Etale) (i ≫ X.f) inferInstance
  refine ⟨fun {T} t x hx => ?_, inferInstance,
    (RingHom.smooth_def.mp ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp hetale).2).1⟩
  obtain ⟨k, hk⟩ := (hrep t x).mpr hx
  have hnsmul (m : ℕ) : X.L.nsmul t m x = nsmulPt X.L t m x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change X.L.mul t (X.L.nsmul t m x) x = X.L.mul t (nsmulPt X.L t m x) x
      rw [ih]
  let q := k ≫ inv (pullback.fst i j) ≫ pullback.snd i j ≫
    pullback.snd (X.L.schemeNsmul (d ^ 2)) e
  have hxq : x.1 ≫ X.L.schemeNsmul (d ^ 2) = q ≫ e := by
    have hki : k ≫ i = k ≫ inv (pullback.fst i j) ≫ pullback.snd i j ≫ j := by
      rw [← pullback.condition, IsIso.inv_hom_id_assoc]
    rw [← hk, hki]
    simp only [q, j, Category.assoc, pullback.condition]
  have hqt : q = t := by
    have h1 : (X.L.nsmul t (d ^ 2) x).1 ≫ X.f = t := (X.L.nsmul t (d ^ 2) x).2
    rw [X.L.coe_nsmul_eq_comp_schemeNsmul, hxq, Category.assoc,
      show e ≫ X.f = 𝟙 _ from (X.L.one (𝟙 (Spec (CommRingCat.of B)))).2, Category.comp_id] at h1
    exact h1
  rw [← hnsmul]
  refine Subtype.ext ?_
  rw [X.L.coe_nsmul_eq_comp_schemeNsmul, hxq, hqt]
  exact congrArg Subtype.val (X.L.one_natural (𝟙 _) t t (Category.comp_id _))

end HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerComparison
