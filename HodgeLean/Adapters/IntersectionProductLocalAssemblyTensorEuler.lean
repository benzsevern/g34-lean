module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyExtensionHomology

@[expose] public section

/-! # Local intersection assembly: TensorEuler

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: for a bounded complex of finite-length modules, the
Euler sum of homology equals the Euler sum of the terms. -/
theorem a3sv_complexEuler_eq_terms {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (n : ℕ)
    (hfinite : ∀ i ≤ n, Module.length B (C.X i) ≠ ⊤)
    (hbounded : IsZero (C.X (n + 1))) :
    a3i_complexEuler n C = ∑ i ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ i * ((Module.length B (C.X i)).toNat : ℤ) := by
  let b : ℕ → ℤ := fun i => ((Module.length B (C.d (i + 1) i).hom.range).toNat : ℤ)
  have hlen (i : ℕ) (hi : i ≤ n) :
      ((Module.length B (C.X i)).toNat : ℤ) =
        ((Module.length B (C.homology i)).toNat : ℤ) +
        ((Module.length B (C.sc i).f.hom.range).toNat : ℤ) +
        ((Module.length B (C.sc i).g.hom.range).toNat : ℤ) := by
    have he := a3sv_length_shortComplex (C.sc i)
    have hpair : Module.length B (C.sc i).homology +
        Module.length B (C.sc i).f.hom.range ≠ ⊤ := by
      intro h
      apply hfinite i hi
      exact he.trans (by rw [h, top_add])
    have hp := WithTop.add_ne_top.mp hpair
    have hn := a3s_toNat_add he (hfinite i hi)
    rw [ENat.toNat_add hp.1 hp.2] at hn
    push_cast at hn
    exact hn
  have he := a3sv_alternating_sum_terms
    (fun i => ((Module.length B (C.X i)).toNat : ℤ))
    (fun i => ((Module.length B (C.homology i)).toNat : ℤ)) b n ?_ ?_
  · have hz : C.d (n + 1) n = 0 := hbounded.eq_of_src _ _
    have hb : b n = 0 := by
      dsimp only [b]
      rw [hz]
      rw [ModuleCat.hom_zero, LinearMap.range_zero, Module.length_bot]
      rfl
    rw [hb, mul_zero, add_zero] at he
    exact he.symm
  · have h := hlen 0 (Nat.zero_le n)
    have hz : C.d 0 0 = 0 := C.shape _ _ (by simp)
    change ((Module.length B (C.X 0)).toNat : ℤ) =
      ((Module.length B (C.homology 0)).toNat : ℤ) +
      ((Module.length B (C.d ((ComplexShape.down ℕ).prev 0) 0).hom.range).toNat : ℤ) +
      ((Module.length B (C.d 0 ((ComplexShape.down ℕ).next 0)).hom.range).toNat : ℤ) at h
    rw [ChainComplex.prev, ChainComplex.next_nat_zero, hz] at h
    rw [ModuleCat.hom_zero, LinearMap.range_zero, Module.length_bot] at h
    simpa only [ENat.toNat_zero, Nat.cast_zero, add_zero, b] using h
  · intro i hi
    have h := hlen (i + 1) hi
    change ((Module.length B (C.X (i + 1))).toNat : ℤ) =
      ((Module.length B (C.homology (i + 1))).toNat : ℤ) +
      ((Module.length B (C.d ((ComplexShape.down ℕ).prev (i + 1)) (i + 1)).hom.range).toNat : ℤ) +
      ((Module.length B (C.d (i + 1) ((ComplexShape.down ℕ).next (i + 1))).hom.range).toNat : ℤ) at h
    rw [ChainComplex.prev, ChainComplex.next_nat_succ] at h
    exact h

/-- IntersectionProductSV: the homology pairing identity for a projective
resolution, with the Tor sum truncated above the regular local dimension. -/
theorem a3sv_tensor_euler_homology_resolution {B : Type} [CommRing B]
    [IsRegularLocalRing B] (M N : ModuleCat.{0} B) [Module.Finite B N]
    (Q : ProjectiveResolution M) (n m : ℕ) (hm : ringKrullDim B ≤ m) :
    a3i_complexEuler (n + m) (a3c_tensC N Q.complex) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * a3s_chi m (Q.complex.homology i) N := by
  rw [← a3i_tor_eq_euler N M Q (n + m), a3s_chi_symm (n + m) N M,
    ← a3w_chi_eq_of_le M N hm (show m ≤ n + m by omega)]
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul]
    exact (a3s_chi_congr (isoOfQuasiIsoAt Q.π 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 M) N m).symm
  · intro i hi hi0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have : Subsingleton (Q.complex.homology (j + 1)) :=
      ModuleCat.isZero_iff_subsingleton.mp (Q.complex_exactAt_succ j).isZero_homology
    have hz : a3s_chi m (Q.complex.homology (j + 1)) N = 0 := by
      unfold a3s_chi
      apply Finset.sum_eq_zero
      intro k hk
      rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp
        (a3c_isZero_tor_of_subsingleton _ N k))]
      simp
    rw [hz, mul_zero]
  · intro h
    exact (h (by simp)).elim

/-- IntersectionProductSV: additivity of the Tor pairing for finite modules when
the second factor is supported at the maximal ideal. -/
theorem a3sv_chi_ses_supported {B : Type} [CommRing B] [IsRegularLocalRing B]
    (S : ShortComplex (ModuleCat.{0} B)) (hS : S.ShortExact)
    [Module.Finite B S.X₁] [Module.Finite B S.X₂] [Module.Finite B S.X₃]
    (N : ModuleCat.{0} B) [Module.Finite B N] (m : ℕ) (hm : ringKrullDim B ≤ m)
    (hN : ∀ P : PrimeSpectrum B, Module.annihilator B N ≤ P.asIdeal →
      P = IsLocalRing.closedPoint B) :
    a3s_chi m S.X₂ N = a3s_chi m S.X₁ N + a3s_chi m S.X₃ N := by
  exact a3s_chi_ses S hS N m
    (fun i _ => a3s_length_tor_ne_top _ _ i fun P _ h => hN P h)
    (fun i _ => a3s_length_tor_ne_top _ _ i fun P _ h => hN P h)
    (fun i _ => a3s_length_tor_ne_top _ _ i fun P _ h => hN P h)
    (a3e_isZero_tor_regular _ _ (m + 1)
      (lt_of_le_of_lt hm (by exact_mod_cast Nat.lt_succ_self m)))

/-- IntersectionProductSV: kernel and image decomposition of the Tor pairing. -/
theorem a3sv_chi_ker_range {B : Type} [CommRing B] [IsRegularLocalRing B]
    {M L : ModuleCat.{0} B} [Module.Finite B M] (f : M →ₗ[B] L)
    (N : ModuleCat.{0} B) [Module.Finite B N] (m : ℕ) (hm : ringKrullDim B ≤ m)
    (hN : ∀ P : PrimeSpectrum B, Module.annihilator B N ≤ P.asIdeal →
      P = IsLocalRing.closedPoint B) :
    a3s_chi m M N = a3s_chi m (ModuleCat.of B f.ker) N +
      a3s_chi m (ModuleCat.of B f.range) N := by
  let : Module.Finite B (a3e_kerSES f.rangeRestrict).X₁ :=
    Module.Finite.of_injective f.rangeRestrict.ker.subtype (Submodule.injective_subtype _)
  let : Module.Finite B (a3e_kerSES f.rangeRestrict).X₂ := ‹Module.Finite B M›
  let : Module.Finite B (a3e_kerSES f.rangeRestrict).X₃ :=
    Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have h := a3sv_chi_ses_supported (a3e_kerSES f.rangeRestrict)
    (a3e_kerSES_shortExact _ f.surjective_rangeRestrict) N m hm hN
  change a3s_chi m M N = a3s_chi m (ModuleCat.of B f.rangeRestrict.ker) N +
    a3s_chi m (ModuleCat.of B f.range) N at h
  rw [LinearMap.ker_rangeRestrict] at h
  exact h

/-- IntersectionProductSV: decomposition of the Tor pairing into homology and
adjacent images for finite modules. -/
theorem a3sv_chi_shortComplex {B : Type} [CommRing B] [IsRegularLocalRing B]
    (S : ShortComplex (ModuleCat.{0} B)) [Module.Finite B S.X₂]
    (N : ModuleCat.{0} B) [Module.Finite B N] (m : ℕ) (hm : ringKrullDim B ≤ m)
    (hN : ∀ P : PrimeSpectrum B, Module.annihilator B N ≤ P.asIdeal →
      P = IsLocalRing.closedPoint B) :
    a3s_chi m S.X₂ N = a3s_chi m S.homology N +
      a3s_chi m (ModuleCat.of B S.f.hom.range) N +
      a3s_chi m (ModuleCat.of B S.g.hom.range) N := by
  let : Module.Finite B S.g.hom.ker := Module.Finite.of_injective
    S.g.hom.ker.subtype (Submodule.injective_subtype _)
  let D := S.moduleCatToCycles.range
  let T := ModuleCat.shortComplexOfCompEqZero D.subtype D.mkQ
    (LinearMap.exact_subtype_mkQ D).linearMap_comp_eq_zero
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T
    (LinearMap.exact_subtype_mkQ D) D.injective_subtype D.mkQ_surjective
  let : Module.Finite B T.X₁ := Module.Finite.of_injective
    D.subtype D.injective_subtype
  let : Module.Finite B T.X₂ := ‹Module.Finite B S.g.hom.ker›
  let : Module.Finite B T.X₃ := Module.Finite.of_surjective D.mkQ D.mkQ_surjective
  have he := a3sv_chi_ses_supported T hT N m hm hN
  change a3s_chi m (ModuleCat.of B S.g.hom.ker) N =
    a3s_chi m (ModuleCat.of B S.moduleCatToCycles.range) N +
    a3s_chi m (ModuleCat.of B (S.g.hom.ker ⧸ S.moduleCatToCycles.range)) N at he
  have hr : a3s_chi m (ModuleCat.of B S.moduleCatToCycles.range) N =
      a3s_chi m (ModuleCat.of B S.f.hom.range) N := by
    have hk : S.moduleCatToCycles.ker = S.f.hom.ker := by
      ext x
      change S.moduleCatToCycles x = 0 ↔ S.f.hom x = 0
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have h₁ := a3s_chi_congr S.moduleCatToCycles.quotKerEquivRange.toModuleIso N m
    have h₂ := a3s_chi_congr S.f.hom.quotKerEquivRange.toModuleIso N m
    rw [hk] at h₁
    exact h₁.symm.trans h₂
  have hh := a3s_chi_congr S.moduleCatHomologyIso N m
  change a3s_chi m S.homology N =
    a3s_chi m (ModuleCat.of B (S.g.hom.ker ⧸ S.moduleCatToCycles.range)) N at hh
  rw [a3sv_chi_ker_range S.g.hom N m hm hN, he, hr, ← hh]
  ring


/-- IntersectionProductSV: a zero module has zero Tor Euler pairing. -/
theorem a3sv_chi_isZero {B : Type} [CommRing B]
    (M N : ModuleCat.{0} B) (hM : IsZero M) (m : ℕ) : a3s_chi m M N = 0 := by
  let : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp hM
  unfold a3s_chi
  apply Finset.sum_eq_zero
  intro i hi
  rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp
    (a3c_isZero_tor_of_subsingleton M N i))]
  simp


/-- IntersectionProductSV: the alternating Tor pairing of a bounded finite complex
is unchanged on passing to homology when the second module has maximal support. -/
theorem a3sv_chi_homology_eq_terms {B : Type} [CommRing B] [IsRegularLocalRing B]
    (C : ChainComplex (ModuleCat.{0} B) ℕ) (N : ModuleCat.{0} B) [Module.Finite B N]
    (n m : ℕ) (hm : ringKrullDim B ≤ m)
    (hfinite : ∀ i, Module.Finite B (C.X i)) (hbounded : IsZero (C.X (n + 1)))
    (hN : ∀ P : PrimeSpectrum B, Module.annihilator B N ≤ P.asIdeal →
      P = IsLocalRing.closedPoint B) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * a3s_chi m (C.homology i) N) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * a3s_chi m (C.X i) N := by
  let b : ℕ → ℤ := fun i => a3s_chi m (ModuleCat.of B (C.d (i + 1) i).hom.range) N
  have hterm (i : ℕ) := by
    let : Module.Finite B (C.sc i).X₂ := hfinite i
    exact a3sv_chi_shortComplex (C.sc i) N m hm hN
  have he := a3sv_alternating_sum_terms
    (fun i => a3s_chi m (C.X i) N) (fun i => a3s_chi m (C.homology i) N) b n ?_ ?_
  · have hz : C.d (n + 1) n = 0 := hbounded.eq_of_src _ _
    have hb : b n = 0 := by
      dsimp only [b]
      rw [hz, ModuleCat.hom_zero, LinearMap.range_zero]
      exact a3sv_chi_isZero _ N (ModuleCat.isZero_iff_subsingleton.mpr inferInstance) m
    rw [hb, mul_zero, add_zero] at he
    exact he.symm
  · have h := hterm 0
    have hz : C.d 0 0 = 0 := C.shape _ _ (by simp)
    change a3s_chi m (C.X 0) N = a3s_chi m (C.homology 0) N +
      a3s_chi m (ModuleCat.of B (C.d ((ComplexShape.down ℕ).prev 0) 0).hom.range) N +
      a3s_chi m (ModuleCat.of B (C.d 0 ((ComplexShape.down ℕ).next 0)).hom.range) N at h
    rw [ChainComplex.prev, ChainComplex.next_nat_zero, hz,
      ModuleCat.hom_zero, LinearMap.range_zero,
      a3sv_chi_isZero (ModuleCat.of B (⊥ : Submodule B (C.X 0))) N
        (ModuleCat.isZero_iff_subsingleton.mpr inferInstance) m,
      add_zero] at h
    exact h
  · intro i hi
    have h := hterm (i + 1)
    change a3s_chi m (C.X (i + 1)) N = a3s_chi m (C.homology (i + 1)) N +
      a3s_chi m (ModuleCat.of B
        (C.d ((ComplexShape.down ℕ).prev (i + 1)) (i + 1)).hom.range) N +
      a3s_chi m (ModuleCat.of B
        (C.d (i + 1) ((ComplexShape.down ℕ).next (i + 1))).hom.range) N at h
    rw [ChainComplex.prev, ChainComplex.next_nat_succ] at h
    exact h


/-- IntersectionProductSV: the tensor homology pairing for a bounded finite
projective complex and a module supported at the maximal ideal. -/
theorem a3sv_tensor_euler_homology_supported {B : Type} [CommRing B] [IsRegularLocalRing B]
    (C : ChainComplex (ModuleCat.{0} B) ℕ) (N : ModuleCat.{0} B) [Module.Finite B N]
    (n m : ℕ) (hm : ringKrullDim B ≤ m)
    (hproj : ∀ i, Projective (C.X i)) (hfinite : ∀ i, Module.Finite B (C.X i))
    (hbounded : ∀ i, n < i → IsZero (C.X i))
    (hN : ∀ P : PrimeSpectrum B, Module.annihilator B N ≤ P.asIdeal →
      P = IsLocalRing.closedPoint B) :
    a3i_complexEuler (n + m) (a3c_tensC N C) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * a3s_chi m (C.homology i) N := by
  rw [a3sv_complexEuler_eq_of_le (a3c_tensC N C) n (n + m) (by omega)
    (fun i hi => (MonoidalCategory.tensorLeft N).map_isZero (hbounded i hi)),
    a3sv_chi_homology_eq_terms C N n m hm hfinite (hbounded _ (by omega)) hN]
  rw [a3sv_complexEuler_eq_terms (a3c_tensC N C) n ?_
    ((MonoidalCategory.tensorLeft N).map_isZero (hbounded _ (by omega)))]
  · apply Finset.sum_congr rfl
    intro i hi
    let : Projective (C.X i) := hproj i
    let : Module.Projective B (C.X i) :=
      (IsProjective.iff_projective (R := B) (C.X i)).2 (hproj i)
    let : Module.Flat B (C.X i) := inferInstance
    rw [a3s_chi_symm, a3sv_chi_flat_right]
    congr 2
    exact congrArg ENat.toNat (TensorProduct.comm B N (C.X i)).length_eq
  · intro i hi
    let : Module.Finite B (C.X i) := hfinite i
    change Module.length B (MonoidalCategory.tensorObj N (C.X i) : ModuleCat B) ≠ ⊤
    rw [← (a3c_tor0Iso N (C.X i)).toLinearEquiv.length_eq]
    exact a3s_length_tor_ne_top N (C.X i) 0 fun P h _ => hN P h


open scoped ZeroObject in
/-- IntersectionProductSV: tensoring an acyclic complex of projective modules
with an arbitrary module preserves acyclicity. -/
theorem a3sv_tensor_exact_of_projective {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (N : ModuleCat.{u} B)
    (hproj : ∀ i, Projective (C.X i)) (hex : ∀ i, C.ExactAt i) (i : ℕ) :
    (a3c_tensC N C).ExactAt i := by
  let Q : ProjectiveResolution (0 : ModuleCat.{u} B) := {
    complex := C
    projective := hproj
    π := 0
    quasiIso := by
      rw [quasiIso_iff]
      intro j
      apply (quasiIsoAt_iff_exactAt _ j (hex j)).mpr
      exact HomologicalComplex.acyclic_of_isZero _
        ((ChainComplex.single₀ (ModuleCat.{u} B)).map_isZero (isZero_zero _)) j }
  have : Subsingleton (0 : ModuleCat.{u} B) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
  have hz : IsZero (((Tor (ModuleCat.{u} B) i).obj N).obj (0 : ModuleCat.{u} B)) :=
    a3e_isZero_tor_symm _ _ i (a3c_isZero_tor_of_subsingleton _ N i)
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    (IsZero.of_iso hz (a3c_torIso N 0 Q i).symm)

/-- IntersectionProductSV: after a flat scalar extension, vanishing of the
homology of a projective complex implies vanishing of its tensor homology. -/
theorem a3sv_tensor_homology_baseChange_isZero {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) (C : ChainComplex (ModuleCat.{u} A) ℕ)
    (N : ModuleCat.{u} A) (hproj : ∀ i, Projective (C.X i))
    (hvan : ∀ i, IsZero ((ModuleCat.extendScalars.{u, u, u} f).obj (C.homology i)))
    (i : ℕ) :
    IsZero ((ModuleCat.extendScalars.{u, u, u} f).obj ((a3c_tensC N C).homology i)) := by
  let F := ModuleCat.extendScalars.{u, u, u} f
  have : F.PreservesHomology := a3q_extendScalars_preservesHomology f hf
  let D := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj C
  have hp (j : ℕ) : Projective (D.X j) := by
    have := hproj j
    change Projective (F.obj (C.X j))
    infer_instance
  have he (j : ℕ) : D.ExactAt j := by
    apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    exact IsZero.of_iso (hvan j) ((C.sc j).mapHomologyIso F)
  have ht := (a3sv_tensor_exact_of_projective D (F.obj N) hp he i).isZero_homology
  exact IsZero.of_iso ht
    (((HomologicalComplex.homologyMapIso (a3q_tensCIso f N C) i) ≪≫
      ((a3c_tensC N C).sc i).mapHomologyIso F).symm)

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: localization by extension of scalars detects absence
from the support of a module. -/
theorem a3sv_notMem_support_iff_extendScalars_isZero {B : Type u} [CommRing B]
    (M : ModuleCat.{u} B) (P : PrimeSpectrum B) :
    P ∉ Module.support B M ↔
      IsZero ((ModuleCat.extendScalars.{u, u, u}
        (algebraMap B (Localization.AtPrime P.asIdeal))).obj M) := by
  rw [Module.notMem_support_iff, ModuleCat.isZero_iff_subsingleton]
  change Subsingleton (LocalizedModule P.asIdeal.primeCompl M) ↔
    Subsingleton (@TensorProduct B _ (Localization.AtPrime P.asIdeal) M _ _
      (Module.compHom (Localization.AtPrime P.asIdeal)
        (algebraMap B (Localization.AtPrime P.asIdeal))) _)
  have hm : Module.compHom (Localization.AtPrime P.asIdeal)
      (algebraMap B (Localization.AtPrime P.asIdeal)) =
      (inferInstance : Module B (Localization.AtPrime P.asIdeal)) := by
    apply Module.ext
    funext r x
    exact algebraMap_smul (Localization.AtPrime P.asIdeal) r x
  rw [hm]
  let e := IsLocalizedModule.iso P.asIdeal.primeCompl
    (TensorProduct.mk B (Localization.AtPrime P.asIdeal) M 1)
  constructor
  · intro h
    exact e.symm.injective.subsingleton
  · intro h
    exact e.injective.subsingleton

/-- IntersectionProductSV: a prime supporting tensor homology supports some
homology module of the original projective complex. -/
theorem a3sv_mem_support_tensor_homology {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (N : ModuleCat.{u} B)
    (hproj : ∀ i, Projective (C.X i)) (i : ℕ) (P : PrimeSpectrum B)
    (hP : P ∈ Module.support B ((a3c_tensC N C).homology i)) :
    ∃ j, P ∈ Module.support B (C.homology j) := by
  classical
  by_contra h
  have hvan (j : ℕ) : IsZero ((ModuleCat.extendScalars.{u, u, u}
      (algebraMap B (Localization.AtPrime P.asIdeal))).obj (C.homology j)) :=
    (a3sv_notMem_support_iff_extendScalars_isZero _ P).mp (fun hj => h ⟨j, hj⟩)
  have hz := a3sv_tensor_homology_baseChange_isZero
    (algebraMap B (Localization.AtPrime P.asIdeal))
    (RingHom.flat_algebraMap_iff.mpr inferInstance) C N hproj hvan i
  exact (a3sv_notMem_support_iff_extendScalars_isZero _ P).mpr hz hP

/-- IntersectionProductSV: a prime supporting tensor homology contains the
annihilator of the tensor factor. -/
theorem a3sv_annihilator_le_of_mem_support_tensor_homology {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (N : ModuleCat.{u} B)
    (i : ℕ) (P : PrimeSpectrum B)
    (hP : P ∈ Module.support B ((a3c_tensC N C).homology i)) :
    Module.annihilator B N ≤ P.asIdeal := by
  let D := a3c_tensC N C
  have hs : Module.support B (D.homology i) ⊆ Module.support B (D.X i) :=
    (Module.support_subset_of_surjective (D.homologyπ i).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)).trans
    (Module.support_subset_of_injective (D.iCycles i).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance))
  have ht : P ∈ Module.support B (((Tor (ModuleCat.{u} B) 0).obj N).obj (C.X i)) := by
    rw [(a3c_tor0Iso N (C.X i)).toLinearEquiv.support_eq]
    exact hs hP
  exact (a3s_annihilator_le_of_mem_support_tor N (C.X i) 0 P ht).1

/-- IntersectionProductSV: proper homology support gives finite length for each
homology module after tensoring a finite projective complex. -/
theorem a3sv_tensor_homology_length_ne_top {B : Type} [CommRing B]
    [IsNoetherianRing B] [IsLocalRing B]
    (C : ChainComplex (ModuleCat.{0} B) ℕ) (N : ModuleCat.{0} B) [Module.Finite B N]
    (hproj : ∀ i, Projective (C.X i)) (hfinite : ∀ i, Module.Finite B (C.X i))
    (hproper : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      Module.annihilator B N ≤ P.asIdeal → P = IsLocalRing.closedPoint B)
    (i : ℕ) : Module.length B ((a3c_tensC N C).homology i) ≠ ⊤ := by
  have : Module.Finite B (C.X i) := hfinite i
  have : Module.Finite B ((a3c_tensC N C).X i) := by
    change Module.Finite B (TensorProduct B N (C.X i))
    infer_instance
  have := a3sv_finite_homology (a3c_tensC N C) i
  apply a3e_length_ne_top_of_support
  intro P hP
  obtain ⟨j, hj⟩ := a3sv_mem_support_tensor_homology C N hproj i P hP
  exact hproper j P hj (a3sv_annihilator_le_of_mem_support_tensor_homology C N i P hP)

/-- IntersectionProductSV: tensor Euler characteristics are additive on a short
exact sequence of finite modules meeting the homology support properly. -/
theorem a3sv_tensor_euler_ses {B : Type} [CommRing B]
    [IsNoetherianRing B] [IsLocalRing B]
    (C : ChainComplex (ModuleCat.{0} B) ℕ)
    (S : ShortComplex (ModuleCat.{0} B)) (hS : S.ShortExact)
    [Module.Finite B S.X₁] [Module.Finite B S.X₂] [Module.Finite B S.X₃]
    (n : ℕ) (hproj : ∀ i, Projective (C.X i))
    (hfinite : ∀ i, Module.Finite B (C.X i))
    (hbounded : IsZero (C.X (n + 1)))
    (hproper : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      Module.annihilator B S.X₂ ≤ P.asIdeal → P = IsLocalRing.closedPoint B) :
    a3i_complexEuler n (a3c_tensC S.X₂ C) =
      a3i_complexEuler n (a3c_tensC S.X₁ C) +
        a3i_complexEuler n (a3c_tensC S.X₃ C) := by
  have hproper₁ : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      Module.annihilator B S.X₁ ≤ P.asIdeal → P = IsLocalRing.closedPoint B := by
    intro i P hP hN
    apply hproper i P hP
    exact Module.annihilator_le_of_mem_support
      (Module.support_subset_of_injective S.f.hom
        ((ModuleCat.mono_iff_injective _).mp hS.mono_f)
          ((Module.mem_support_iff_of_finite).mpr hN))
  have hproper₃ : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      Module.annihilator B S.X₃ ≤ P.asIdeal → P = IsLocalRing.closedPoint B := by
    intro i P hP hN
    apply hproper i P hP
    exact Module.annihilator_le_of_mem_support
      (Module.support_subset_of_surjective S.g.hom
        ((ModuleCat.epi_iff_surjective _).mp hS.epi_g)
          ((Module.mem_support_iff_of_finite).mpr hN))
  apply a3i_complex_euler (a3c_sesC S C) (a3c_sesC_shortExact S hS C hproj) n
  · exact fun i _ => a3sv_tensor_homology_length_ne_top C S.X₁ hproj hfinite hproper₁ i
  · exact fun i _ => a3sv_tensor_homology_length_ne_top C S.X₂ hproj hfinite hproper i
  · exact fun i _ => a3sv_tensor_homology_length_ne_top C S.X₃ hproj hfinite hproper₃ i
  · exact ((a3c_tensC S.X₃ C).sc (n + 1)).isZero_homology_of_isZero_X₂
      ((MonoidalCategory.tensorLeft S.X₃).map_isZero hbounded)

/-- IntersectionProductSV: an isomorphism of tensor factors preserves the tensor
Euler characteristic in every degree range. -/
theorem a3sv_tensor_euler_congr {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) {M N : ModuleCat.{u} B}
    (e : M ≅ N) (n : ℕ) :
    a3i_complexEuler n (a3c_tensC M C) = a3i_complexEuler n (a3c_tensC N C) := by
  let eC := (NatIso.mapHomologicalComplex
    ((MonoidalCategory.tensoringLeft (ModuleCat.{u} B)).mapIso e)
      (ComplexShape.down ℕ)).app C
  unfold a3i_complexEuler
  apply Finset.sum_congr rfl
  intro i hi
  rw [(HomologicalComplex.homologyMapIso eC i).toLinearEquiv.length_eq]

/-- IntersectionProductSV: prime filtration expresses a tensor Euler
characteristic as a finite sum of its values on prime quotients. -/
theorem a3sv_tensor_euler_prime_filtration {B : Type} [CommRing B]
    [IsNoetherianRing B] [IsLocalRing B]
    (C : ChainComplex (ModuleCat.{0} B) ℕ) (n : ℕ)
    (hproj : ∀ i, Projective (C.X i))
    (hfinite : ∀ i, Module.Finite B (C.X i))
    (hbounded : IsZero (C.X (n + 1)))
    (Z : Set (PrimeSpectrum B))
    (hfin : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      P ∈ Z → P = IsLocalRing.closedPoint B)
    (N : Type) [AddCommGroup N] [Module B N] [Module.Finite B N]
    (hN : Module.support B N ⊆ Z) :
    ∃ L : List (PrimeSpectrum B), (∀ P ∈ L, P ∈ Z) ∧
      a3i_complexEuler n (a3c_tensC (ModuleCat.of B N) C) =
        (L.map (fun P => a3i_complexEuler n
          (a3c_tensC (ModuleCat.of B (B ⧸ P.asIdeal)) C))).sum := by
  revert hN
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime B
    (inferInstance : Module.Finite B N)
    (motive := fun X _ _ _ => Module.support B X ⊆ Z →
      ∃ L : List (PrimeSpectrum B), (∀ P ∈ L, P ∈ Z) ∧
        a3i_complexEuler n (a3c_tensC (ModuleCat.of B X) C) =
          (L.map (fun P => a3i_complexEuler n
            (a3c_tensC (ModuleCat.of B (B ⧸ P.asIdeal)) C))).sum) ?_ ?_ ?_
  · intro X _ _ _ _ hX
    refine ⟨[], by simp, ?_⟩
    simp only [List.map_nil, List.sum_nil]
    unfold a3i_complexEuler
    apply Finset.sum_eq_zero
    intro i hi
    have hzero : IsZero ((a3c_tensC (ModuleCat.of B X) C).X i) :=
      (MonoidalCategory.tensorRight (C.X i)).map_isZero
        (ModuleCat.isZero_iff_subsingleton.mpr inferInstance)
    have hhom := ((a3c_tensC (ModuleCat.of B X) C).sc i).isZero_homology_of_isZero_X₂ hzero
    have hlen : Module.length B ((a3c_tensC (ModuleCat.of B X) C).homology i) = 0 :=
      Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hhom)
    rw [hlen]
    simp
  · intro X _ _ _ P e hX
    have hP : P ∈ Module.support B X := by
      rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    refine ⟨[P], ?_, ?_⟩
    · simpa only [List.mem_singleton, forall_eq] using hX hP
    · simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
        a3sv_tensor_euler_congr C e.toModuleIso n
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃ hX
    obtain ⟨L₁, hL₁, e₁⟩ := h₁ ((Module.support_subset_of_injective f hf).trans hX)
    obtain ⟨L₃, hL₃, e₃⟩ := h₃ ((Module.support_subset_of_surjective g hg).trans hX)
    let S : ShortComplex (ModuleCat.{0} B) :=
      ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
        (by ext x; exact hfg.apply_apply_eq_zero x)
    have hS : S.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2 hfg
        mono_f := (ModuleCat.mono_iff_injective _).2 hf
        epi_g := (ModuleCat.epi_iff_surjective _).2 hg }
    refine ⟨L₁ ++ L₃, ?_, ?_⟩
    · intro P hP
      exact (List.mem_append.mp hP).elim (hL₁ P) (hL₃ P)
    · rw [List.map_append, List.sum_append, ← e₁, ← e₃]
      exact a3sv_tensor_euler_ses C S hS n hproj hfinite hbounded
        (fun i P hi hP => hfin i P hi (hX ((Module.mem_support_iff_of_finite).mpr hP)))

/-- IntersectionProductSV: the homology Tor pairing is additive in a short exact
sequence whose middle module meets the homology support properly. -/
theorem a3sv_homology_chi_ses {B : Type} [CommRing B] [IsRegularLocalRing B]
    (C : ChainComplex (ModuleCat.{0} B) ℕ)
    (S : ShortComplex (ModuleCat.{0} B)) (hS : S.ShortExact)
    [Module.Finite B S.X₁] [Module.Finite B S.X₂] [Module.Finite B S.X₃]
    (m : ℕ) (hm : ringKrullDim B ≤ m)
    (hfinite : ∀ i, Module.Finite B (C.X i))
    (hproper : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      Module.annihilator B S.X₂ ≤ P.asIdeal → P = IsLocalRing.closedPoint B)
    (i : ℕ) :
    a3s_chi m (C.homology i) S.X₂ =
      a3s_chi m (C.homology i) S.X₁ + a3s_chi m (C.homology i) S.X₃ := by
  let : Module.Finite B (C.X i) := hfinite i
  let : Module.Finite B (C.homology i) := a3sv_finite_homology C i
  have hlen (M : ModuleCat.{0} B) [Module.Finite B M]
      (hM : Module.support B M ⊆ Module.support B S.X₂) (j : ℕ) :
      Module.length B (((Tor (ModuleCat.{0} B) j).obj M).obj (C.homology i)) ≠ ⊤ := by
    apply a3s_length_tor_ne_top M (C.homology i) j
    intro P hP hH
    exact hproper i P ((Module.mem_support_iff_of_finite).mpr hH)
      (Module.annihilator_le_of_mem_support (hM ((Module.mem_support_iff_of_finite).mpr hP)))
  rw [a3s_chi_symm m (C.homology i) S.X₂,
    a3s_chi_symm m (C.homology i) S.X₁,
    a3s_chi_symm m (C.homology i) S.X₃]
  exact a3s_chi_ses S hS (C.homology i) m
    (fun j _ => hlen S.X₁ (Module.support_subset_of_injective S.f.hom
      ((ModuleCat.mono_iff_injective _).mp hS.mono_f)) j)
    (fun j _ => hlen S.X₂ subset_rfl j)
    (fun j _ => hlen S.X₃ (Module.support_subset_of_surjective S.g.hom
      ((ModuleCat.epi_iff_surjective _).mp hS.epi_g)) j)
    (a3e_isZero_tor_regular _ _ (m + 1)
      (lt_of_le_of_lt hm (by exact_mod_cast Nat.lt_succ_self m)))

/-- IntersectionProductSV: one prime filtration simultaneously expands the tensor
Euler characteristic and every homology Tor pairing. -/
theorem a3sv_tensor_and_tor_prime_filtration {B : Type} [CommRing B]
    [IsRegularLocalRing B]
    (C : ChainComplex (ModuleCat.{0} B) ℕ) (n m : ℕ)
    (hm : ringKrullDim B ≤ m)
    (hproj : ∀ i, Projective (C.X i))
    (hfinite : ∀ i, Module.Finite B (C.X i))
    (hbounded : IsZero (C.X (n + 1)))
    (Z : Set (PrimeSpectrum B))
    (hfin : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      P ∈ Z → P = IsLocalRing.closedPoint B)
    (N : Type) [AddCommGroup N] [Module B N] [Module.Finite B N]
    (hN : Module.support B N ⊆ Z) :
    ∃ L : List (PrimeSpectrum B), (∀ P ∈ L, P ∈ Z) ∧
      a3i_complexEuler n (a3c_tensC (ModuleCat.of B N) C) =
        (L.map (fun P => a3i_complexEuler n
          (a3c_tensC (ModuleCat.of B (B ⧸ P.asIdeal)) C))).sum ∧
      ∀ i, a3s_chi m (C.homology i) (ModuleCat.of B N) =
        (L.map (fun P => a3s_chi m (C.homology i)
          (ModuleCat.of B (B ⧸ P.asIdeal)))).sum := by
  revert hN
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime B
    (inferInstance : Module.Finite B N)
    (motive := fun X _ _ _ => Module.support B X ⊆ Z →
      ∃ L : List (PrimeSpectrum B), (∀ P ∈ L, P ∈ Z) ∧
        a3i_complexEuler n (a3c_tensC (ModuleCat.of B X) C) =
          (L.map (fun P => a3i_complexEuler n
            (a3c_tensC (ModuleCat.of B (B ⧸ P.asIdeal)) C))).sum ∧
        ∀ i, a3s_chi m (C.homology i) (ModuleCat.of B X) =
          (L.map (fun P => a3s_chi m (C.homology i)
            (ModuleCat.of B (B ⧸ P.asIdeal)))).sum) ?_ ?_ ?_
  · intro X _ _ _ _ hX
    refine ⟨[], by simp, ?_, ?_⟩
    · simp only [List.map_nil, List.sum_nil]
      unfold a3i_complexEuler
      apply Finset.sum_eq_zero
      intro i hi
      have hzero : IsZero ((a3c_tensC (ModuleCat.of B X) C).X i) :=
        (MonoidalCategory.tensorRight (C.X i)).map_isZero
          (ModuleCat.isZero_iff_subsingleton.mpr inferInstance)
      have hhom := ((a3c_tensC (ModuleCat.of B X) C).sc i).isZero_homology_of_isZero_X₂ hzero
      have hlen : Module.length B ((a3c_tensC (ModuleCat.of B X) C).homology i) = 0 :=
        Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hhom)
      rw [hlen]
      simp
    · intro i
      simp only [List.map_nil, List.sum_nil]
      rw [a3s_chi_symm]
      exact a3sv_chi_isZero _ _ (ModuleCat.isZero_iff_subsingleton.mpr inferInstance) m
  · intro X _ _ _ P e hX
    have hP : P ∈ Module.support B X := by
      rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    refine ⟨[P], ?_, ?_, ?_⟩
    · simpa only [List.mem_singleton, forall_eq] using hX hP
    · simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
        a3sv_tensor_euler_congr C e.toModuleIso n
    · intro i
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [a3s_chi_symm m (C.homology i) (ModuleCat.of B X),
        a3s_chi_symm m (C.homology i) (ModuleCat.of B (B ⧸ P.asIdeal))]
      exact a3s_chi_congr e.toModuleIso (C.homology i) m
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃ hX
    obtain ⟨L₁, hL₁, e₁, t₁⟩ := h₁ ((Module.support_subset_of_injective f hf).trans hX)
    obtain ⟨L₃, hL₃, e₃, t₃⟩ := h₃ ((Module.support_subset_of_surjective g hg).trans hX)
    let S : ShortComplex (ModuleCat.{0} B) :=
      ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
        (by ext x; exact hfg.apply_apply_eq_zero x)
    have hS : S.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2 hfg
        mono_f := (ModuleCat.mono_iff_injective _).2 hf
        epi_g := (ModuleCat.epi_iff_surjective _).2 hg }
    refine ⟨L₁ ++ L₃, ?_, ?_, ?_⟩
    · intro P hP
      exact (List.mem_append.mp hP).elim (hL₁ P) (hL₃ P)
    · rw [List.map_append, List.sum_append, ← e₁, ← e₃]
      exact a3sv_tensor_euler_ses C S hS n hproj hfinite hbounded
        (fun i P hi hP => hfin i P hi (hX ((Module.mem_support_iff_of_finite).mpr hP)))

    · intro i
      rw [List.map_append, List.sum_append, ← t₁ i, ← t₃ i]
      exact a3sv_homology_chi_ses C S hS m hm hfinite
        (fun j P hj hP => hfin j P hj (hX ((Module.mem_support_iff_of_finite).mpr hP))) i

/-- IntersectionProductSV: the bicomplex obtained by tensoring two module complexes. -/
def a3sv_tensorBicomplex {B : Type u} [CommRing B]
    (Q C : ChainComplex (ModuleCat.{u} B) ℕ) :
    HomologicalComplex₂ (ModuleCat.{u} B) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (((MonoidalCategory.curriedTensor (ModuleCat.{u} B)).mapBifunctorHomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).obj Q).obj C

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: taking vertical homology of a tensor bicomplex
with flat horizontal terms gives the tensor complex of the homology module. -/
def a3sv_tensorBicomplexHomologyIso {B : Type u} [CommRing B]
    (Q C : ChainComplex (ModuleCat.{u} B) ℕ)
    (hflat : ∀ j, Module.Flat B (Q.X j)) (i : ℕ) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (ComplexShape.down ℕ) i).mapHomologicalComplex (ComplexShape.down ℕ)).obj (a3sv_tensorBicomplex Q C) ≅
      ((MonoidalCategory.tensorRight (C.homology i)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj Q := by
  letI (j : ℕ) : Module.Flat B (Q.X j) := hflat j
  refine HomologicalComplex.Hom.isoOfComponents
    (fun j => a3sv_tensorHomologyIso C (Q.X j) i) ?_
  intro j k hjk
  have h := NatTrans.app_homology
    ((MonoidalCategory.curriedTensor (ModuleCat.{u} B)).map (Q.d j k)) (C.sc i)
  change (a3sv_tensorHomologyIso C (Q.X j) i).hom ≫
    ((MonoidalCategory.curriedTensor (ModuleCat.{u} B)).map (Q.d j k)).app (C.sc i).homology = _
  rw [h]
  exact Iso.hom_inv_id_assoc _ _

/-- IntersectionProductSV: the iterated homology of a resolution tensor
bicomplex is the Tor module of the vertical homology. -/
def a3sv_tensorBicomplexIteratedHomologyIso {B : Type u} [CommRing B]
    (N : ModuleCat.{u} B) (Q : ProjectiveResolution N)
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (i j : ℕ) :
    (((HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (ComplexShape.down ℕ) i).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (a3sv_tensorBicomplex Q.complex C)).homology j ≅
      ((Tor (ModuleCat.{u} B) j).obj (C.homology i)).obj N := by
  have hflat (k : ℕ) : Module.Flat B (Q.complex.X k) := by
    let : Module.Projective B (Q.complex.X k) :=
      (IsProjective.iff_projective (R := B) (Q.complex.X k)).2 (Q.projective k)
    infer_instance
  exact HomologicalComplex.homologyMapIso
    (a3sv_tensorBicomplexHomologyIso Q.complex C hflat i ≪≫
      (NatIso.mapHomologicalComplex
        (BraidedCategory.tensorLeftIsoTensorRight (C.homology i)).symm
        (ComplexShape.down ℕ)).app Q.complex) j ≪≫
    (a3c_torIso (C.homology i) N Q j).symm

/-- IntersectionProductSV: proper support bounds the lengths on the iterated
homology of the resolution tensor bicomplex. -/
theorem a3sv_tensorBicomplexIteratedHomology_length_ne_top {B : Type} [CommRing B]
    [IsRegularLocalRing B] (N : ModuleCat.{0} B) [Module.Finite B N]
    (Q : ProjectiveResolution N) (C : ChainComplex (ModuleCat.{0} B) ℕ)
    (hfinite : ∀ i, Module.Finite B (C.X i))
    (hproper : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      Module.annihilator B N ≤ P.asIdeal → P = IsLocalRing.closedPoint B)
    (i j : ℕ) :
    Module.length B
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} B) (ComplexShape.down ℕ) i).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (a3sv_tensorBicomplex Q.complex C)).homology j) ≠ ⊤ := by
  rw [(a3sv_tensorBicomplexIteratedHomologyIso N Q C i j).toLinearEquiv.length_eq]
  exact a3sv_homology_tor_length_ne_top C N hfinite hproper i j

/-- IntersectionProductSV: the iterated homology is supported in the rectangle
bounded by the original complex and the regular local dimension. -/
theorem a3sv_tensorBicomplexIteratedHomology_isZero {B : Type} [CommRing B]
    [IsRegularLocalRing B] (N : ModuleCat.{0} B) [Module.Finite B N]
    (Q : ProjectiveResolution N) (C : ChainComplex (ModuleCat.{0} B) ℕ)
    (n m : ℕ) (hm : ringKrullDim B ≤ m)
    (hbounded : ∀ i, n < i → IsZero (C.X i))
    (i j : ℕ) (hij : n < i ∨ m < j) :
    IsZero ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.down ℕ) i).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (a3sv_tensorBicomplex Q.complex C)).homology j) := by
  apply IsZero.of_iso _ (a3sv_tensorBicomplexIteratedHomologyIso N Q C i j)
  rcases hij with hi | hj
  · let : Subsingleton (C.homology i) := ModuleCat.isZero_iff_subsingleton.mp
      ((C.sc i).isZero_homology_of_isZero_X₂ (hbounded i hi))
    exact a3c_isZero_tor_of_subsingleton (C.homology i) N j
  · exact a3e_isZero_tor_regular (C.homology i) N j
      (lt_of_le_of_lt hm (by exact_mod_cast hj))

/-- IntersectionProductSV: the signed length sum of the iterated tensor
bicomplex homology is the alternating Tor pairing of the original homology. -/
theorem a3sv_tensorBicomplexIteratedHomology_euler {B : Type u} [CommRing B]
    (N : ModuleCat.{u} B) (Q : ProjectiveResolution N)
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (n m : ℕ) :
    (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (i + j) * ((Module.length B
        ((((HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
          (ComplexShape.down ℕ) i).mapHomologicalComplex (ComplexShape.down ℕ)).obj
            (a3sv_tensorBicomplex Q.complex C)).homology j)).toNat : ℤ)) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * a3s_chi m (C.homology i) N := by
  apply Finset.sum_congr rfl
  intro i hi
  simp only [a3s_chi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(a3sv_tensorBicomplexIteratedHomologyIso N Q C i j).toLinearEquiv.length_eq,
    pow_add, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: horizontal homology of a tensor bicomplex with flat
vertical terms is the tensor complex of the horizontal homology. -/
def a3sv_tensorBicomplexHorizontalHomologyIso {B : Type u} [CommRing B]
    (Q C : ChainComplex (ModuleCat.{u} B) ℕ)
    (hflat : ∀ j, Module.Flat B (C.X j)) (i : ℕ) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (ComplexShape.down ℕ) i).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (a3sv_tensorBicomplex Q C).flip ≅
      a3c_tensC (Q.homology i) C := by
  letI (j : ℕ) : Module.Flat B (C.X j) := hflat j
  refine HomologicalComplex.Hom.isoOfComponents
    (fun j => (Q.sc i).mapHomologyIso (MonoidalCategory.tensorRight (C.X j))) ?_
  intro j k hjk
  have h := NatTrans.app_homology
    ((MonoidalCategory.curriedTensor (ModuleCat.{u} B)).flip.map (C.d j k)) (Q.sc i)
  change ((Q.sc i).mapHomologyIso (MonoidalCategory.tensorRight (C.X j))).hom ≫
    ((MonoidalCategory.curriedTensor (ModuleCat.{u} B)).flip.map (C.d j k)).app
      (Q.sc i).homology = _
  rw [h]
  exact Iso.hom_inv_id_assoc _ _

/-- IntersectionProductSV: degree-zero horizontal homology of a resolution
tensor bicomplex identifies with the original tensor complex. -/
def a3sv_tensorBicomplexHorizontalHomologyZeroIso {B : Type u} [CommRing B]
    (N : ModuleCat.{u} B) (Q : ProjectiveResolution N)
    (C : ChainComplex (ModuleCat.{u} B) ℕ)
    (hproj : ∀ j, Projective (C.X j)) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (ComplexShape.down ℕ) 0).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (a3sv_tensorBicomplex Q.complex C).flip ≅
      a3c_tensC N C := by
  have hflat (j : ℕ) : Module.Flat B (C.X j) := by
    let : Module.Projective B (C.X j) :=
      (IsProjective.iff_projective (R := B) (C.X j)).2 (hproj j)
    infer_instance
  let e : Q.complex.homology 0 ≅ N :=
    isoOfQuasiIsoAt Q.π 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 N
  exact a3sv_tensorBicomplexHorizontalHomologyIso Q.complex C hflat 0 ≪≫
    (NatIso.mapHomologicalComplex
      ((MonoidalCategory.curriedTensor (ModuleCat.{u} B)).mapIso e)
      (ComplexShape.down ℕ)).app C

/-- IntersectionProductSV: positive horizontal homology of a resolution tensor
bicomplex vanishes when the vertical terms are projective. -/
theorem a3sv_tensorBicomplexHorizontalHomology_isZero {B : Type u} [CommRing B]
    (N : ModuleCat.{u} B) (Q : ProjectiveResolution N)
    (C : ChainComplex (ModuleCat.{u} B) ℕ)
    (hproj : ∀ j, Projective (C.X j)) (i j : ℕ) :
    IsZero
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (ComplexShape.down ℕ)
        (i + 1)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (a3sv_tensorBicomplex Q.complex C).flip).X j) := by
  have hflat (k : ℕ) : Module.Flat B (C.X k) := by
    let : Module.Projective B (C.X k) :=
      (IsProjective.iff_projective (R := B) (C.X k)).2 (hproj k)
    infer_instance
  apply IsZero.of_iso _
    ((HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) j).mapIso
      (a3sv_tensorBicomplexHorizontalHomologyIso Q.complex C hflat (i + 1)))
  exact (MonoidalCategory.tensorRight (C.X j)).map_isZero
    (Q.complex_exactAt_succ i).isZero_homology

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the Euler sum after horizontal then vertical homology
of a resolution tensor bicomplex is the tensor complex Euler characteristic. -/
theorem a3sv_tensorBicomplexHorizontalIteratedHomology_euler {B : Type u} [CommRing B]
    (N : ModuleCat.{u} B) (Q : ProjectiveResolution N)
    (C : ChainComplex (ModuleCat.{u} B) ℕ)
    (hproj : ∀ j, Projective (C.X j)) (m n : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (i + j) * ((Module.length B
        ((((HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
          (ComplexShape.down ℕ) i).mapHomologicalComplex (ComplexShape.down ℕ)).obj
            (a3sv_tensorBicomplex Q.complex C).flip).homology j)).toNat : ℤ)) =
      a3i_complexEuler n (a3c_tensC N C) := by
  rw [Finset.sum_eq_single 0]
  · unfold a3i_complexEuler
    apply Finset.sum_congr rfl
    intro j hj
    rw [(HomologicalComplex.homologyMapIso
      (a3sv_tensorBicomplexHorizontalHomologyZeroIso N Q C hproj) j).toLinearEquiv.length_eq]
    simp only [zero_add]
  · intro i hi hi0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    apply Finset.sum_eq_zero
    intro j hj
    have hz :=
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
        (ComplexShape.down ℕ) (k + 1)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (a3sv_tensorBicomplex Q.complex C).flip).sc j).isZero_homology_of_isZero_X₂
        (a3sv_tensorBicomplexHorizontalHomology_isZero N Q C hproj k j)
    have hlen : Module.length B
        ((((HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
          (ComplexShape.down ℕ) k.succ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
            (a3sv_tensorBicomplex Q.complex C).flip).homology j) = 0 :=
      Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)
    rw [hlen]
    simp only [ENat.toNat_zero, Nat.cast_zero, mul_zero]
  · intro h
    exact (h (by simp)).elim

/-- IntersectionProductSV: every column spectral differential reverses the
sign determined by total degree. -/
theorem a3sv_columnPage_sign (r : ℤ) (i j : ℤ × ℤ)
    (h : (ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)).Rel i j) :
    (Int.negOnePow (i.1 + i.2) : ℤ) = -(Int.negOnePow (j.1 + j.2) : ℤ) := by
  change i + (-r, r - 1) = j at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp at h1 h2
  have ht : i.1 + i.2 = j.1 + j.2 + 1 := by omega
  rw [ht, Int.negOnePow_succ, Units.val_neg]


end HodgeLean.Adapters
