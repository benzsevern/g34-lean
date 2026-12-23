module

public import HodgeLean.Foundations.Library.Hilbert.FittingRankLocusDefs

@[expose] public section

/-! # Proof obligations for the Fitting rank strata of a quasi-coherent module

The universal property splits into an open condition (the image avoids the support of
`Fit_r F`, which on affine opens says that `Fit_r F` generates the unit ideal) and a closed
condition (the ideal sheaf `fittingRankIdeal F r` lies in the kernel, which on affine opens says
that `Fit_k F`, `k < r`, maps to zero). -/

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Fitting

/-- A point of an affine open, given by a prime `q` of its sections, lies in the basic open of `s`
iff `s ∉ q`. -/
theorem fromSpec_mem_basicOpen_iff {T : Scheme.{u}} {V : T.Opens} (hV : IsAffineOpen V)
    (q : PrimeSpectrum Γ(T, V)) (s : Γ(T, V)) :
    hV.fromSpec q ∈ T.basicOpen s ↔ s ∉ q.asIdeal := by
  change q ∈ hV.fromSpec ⁻¹ᵁ T.basicOpen s ↔ _
  rw [hV.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen s q

/-- A morphism avoids the support of an ideal sheaf iff the ideal sheaf generates the unit ideal
on every pair of affine opens `V ⊆ g⁻¹ U`. -/
theorem forall_notMem_support_iff_map_appLE_eq_top {X T : Scheme.{u}} (I : X.IdealSheafData)
    (g : T ⟶ X) :
    (∀ y : T, g y ∉ I.support) ↔ ∀ (U : X.affineOpens) (V : T.affineOpens)
      (hVU : V.1 ≤ g ⁻¹ᵁ U.1), (I.ideal U).map (g.appLE U.1 V.1 hVU).hom = ⊤ := by
  constructor
  · intro h U V hVU
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hzV : V.2.fromSpec (⟨m, hm.isPrime⟩ : PrimeSpectrum Γ(T, V.1)) ∈ V.1 := by
      rw [← SetLike.mem_coe, ← V.2.range_fromSpec]
      exact ⟨_, rfl⟩
    apply h (V.2.fromSpec (⟨m, hm.isPrime⟩ : PrimeSpectrum Γ(T, V.1)))
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) (hVU hzV), Scheme.mem_zeroLocus_iff]
    intro a ha hga
    have hmem : V.2.fromSpec (⟨m, hm.isPrime⟩ : PrimeSpectrum Γ(T, V.1)) ∈
        T.basicOpen (g.appLE U.1 V.1 hVU a) := by
      rw [Scheme.basicOpen_appLE]
      exact ⟨hzV, hga⟩
    exact (fromSpec_mem_basicOpen_iff (V := V.1) V.2 _ _).1 hmem
      (hle (Ideal.mem_map_of_mem _ ha))
  · intro h y hy
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (g y)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU : V ≤ g ⁻¹ᵁ U⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open hxU (g ⁻¹ᵁ U).2
    have htop := h ⟨U, hU⟩ ⟨V, hV⟩ hVU
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU, Scheme.mem_zeroLocus_iff] at hy
    have hle : (I.ideal ⟨U, hU⟩).map (g.appLE U V hVU).hom ≤
        (hV.primeIdealOf ⟨y, hyV⟩).asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      by_contra hq
      rw [Ideal.mem_comap, ← fromSpec_mem_basicOpen_iff hV, hV.fromSpec_primeIdealOf,
        Scheme.basicOpen_appLE] at hq
      exact hy a ha hq.2
    exact (hV.primeIdealOf ⟨y, hyV⟩).isPrime.ne_top (top_le_iff.mp (htop ▸ hle))

/-- An ideal sheaf lies in the kernel of a morphism iff it maps to zero on every pair of affine
opens `V ⊆ g⁻¹ U`. -/
theorem le_ker_iff_map_appLE_eq_bot {X T : Scheme.{u}} (I : X.IdealSheafData) (g : T ⟶ X) :
    I ≤ g.ker ↔ ∀ (U : X.affineOpens) (V : T.affineOpens) (hVU : V.1 ≤ g ⁻¹ᵁ U.1),
      (I.ideal U).map (g.appLE U.1 V.1 hVU).hom = ⊥ := by
  rw [Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
  constructor
  · intro h U V hVU
    rw [Ideal.map_eq_bot_iff_le_ker]
    intro a ha
    have h0 : (g.app U.1).hom a = 0 := h U ha
    rw [RingHom.mem_ker, Scheme.Hom.appLE, CommRingCat.comp_apply, h0, map_zero]
  · intro h U a ha
    rw [RingHom.mem_ker]
    apply TopCat.Presheaf.section_ext T.sheaf
    intro y hy
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU : V ≤ g ⁻¹ᵁ U.1⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open hy (g ⁻¹ᵁ U.1).2
    have h0 : (g.appLE U.1 V hVU).hom a = 0 :=
      (Ideal.map_eq_bot_iff_le_ker _).1 (h U ⟨V, hV⟩ hVU) ha
    have hg : T.presheaf.germ _ y hy ((g.app U.1).hom a) =
        T.presheaf.germ V y hyV ((g.appLE U.1 V hVU).hom a) := by
      rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
    change T.presheaf.germ _ y hy ((g.app U.1).hom a) = T.presheaf.germ _ y hy 0
    rw [hg, h0, map_zero, map_zero]

/-- A morphism factors through the closed subscheme of an ideal sheaf iff the ideal sheaf lies in
its kernel. -/
theorem exists_lift_subschemeι_iff {Y T : Scheme.{u}} (J : Y.IdealSheafData) (f : T ⟶ Y) :
    (∃ h : T ⟶ J.subscheme, h ≫ J.subschemeι = f) ↔ J ≤ f.ker := by
  constructor
  · rintro ⟨h, rfl⟩
    calc J = J.subschemeι.ker := J.ker_subschemeι.symm
      _ ≤ (h ≫ J.subschemeι).ker := Scheme.Hom.le_ker_comp h J.subschemeι
  · intro hJ
    exact ⟨f.toImage ≫ Scheme.IdealSheafData.inclusion hJ, by
      rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]⟩

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]

theorem mem_fittingRankOpen_iff (r : ℕ) (x : X) :
    x ∈ fittingRankOpen F r ↔ x ∉ (fittingIdealSheaf F r).support := Iff.rfl

theorem fittingRankIdeal_le_iff (r : ℕ) (K : X.IdealSheafData) :
    fittingRankIdeal F r ≤ K ↔ ∀ k < r, fittingIdealSheaf F k ≤ K := by
  rw [fittingRankIdeal, iSup_le_iff]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩

/-- A morphism factors through the Fitting rank stratum iff its image lies in the open
`fittingRankOpen F r` and `fittingRankIdeal F r` lies in its kernel. -/
theorem exists_lift_fittingRankLocusι_iff {T : Scheme.{u}} (g : T ⟶ X) (r : ℕ) :
    (∃ h : T ⟶ fittingRankLocus F r, h ≫ fittingRankLocusι F r = g) ↔
      (∀ y : T, g y ∉ (fittingIdealSheaf F r).support) ∧ fittingRankIdeal F r ≤ g.ker := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun y => ?_, ?_⟩
    · have hy : (h ≫ fittingRankLocusι F r) y ∈ Set.range (fittingRankOpen F r).ι := by
        rw [fittingRankLocusι, ← Category.assoc, Scheme.Hom.comp_apply]
        exact ⟨_, rfl⟩
      rw [Scheme.Opens.range_ι] at hy
      exact hy
    · have hJ := (exists_lift_subschemeι_iff _ (h ≫ Scheme.IdealSheafData.subschemeι _)).1 ⟨h, rfl⟩
      have h2 := Scheme.IdealSheafData.le_map_iff_comap_le.2 hJ
      rw [Scheme.IdealSheafData.map_ker, Category.assoc] at h2
      exact h2
  · rintro ⟨hopen, hker⟩
    have hrange : Set.range g ⊆ Set.range (fittingRankOpen F r).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact hopen y
    have hfac := IsOpenImmersion.lift_fac (fittingRankOpen F r).ι g hrange
    have hJ : (fittingRankIdeal F r).comap (fittingRankOpen F r).ι ≤
        (IsOpenImmersion.lift (fittingRankOpen F r).ι g hrange).ker := by
      apply Scheme.IdealSheafData.le_map_iff_comap_le.1
      rw [Scheme.IdealSheafData.map_ker, hfac]
      exact hker
    obtain ⟨h, hh⟩ := (exists_lift_subschemeι_iff _ _).2 hJ
    exact ⟨h, by rw [fittingRankLocusι, ← Category.assoc, hh, hfac]⟩

theorem fittingRankLocus_iff_local_aux {T : Scheme.{u}} (g : T ⟶ X) (r : ℕ) :
    (∃ h : T ⟶ fittingRankLocus F r, h ≫ fittingRankLocusι F r = g) ↔
      IsPullbackLocallyFreeOfRank F g r := by
  rw [isPullbackLocallyFreeOfRank_iff_map, exists_lift_fittingRankLocusι_iff,
    forall_notMem_support_iff_map_appLE_eq_top, fittingRankIdeal_le_iff]
  constructor
  · rintro ⟨htop, hbot⟩ U V hVU
    exact ⟨fun k hk => (le_ker_iff_map_appLE_eq_bot _ g).1 (hbot k hk) U V hVU, htop U V hVU⟩
  · intro h
    exact ⟨fun U V hVU => (h U V hVU).2,
      fun k hk => (le_ker_iff_map_appLE_eq_bot _ g).2 fun U V hVU => (h U V hVU).1 k hk⟩

end HodgeLean.Foundations.Library.Fitting
