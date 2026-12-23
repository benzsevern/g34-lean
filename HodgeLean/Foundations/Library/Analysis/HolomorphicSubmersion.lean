module
-- shake: keep-all

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The holomorphic submersion theorem

A holomorphic map between finite-dimensional complex manifolds whose differential at a point `x` is
surjective is a holomorphic submersion at `x`: around `x` and `f x` there are holomorphic charts in
which `f` reads `(u, v) ↦ u`. Mathlib's `Submersion.lean` lists this as a TODO; this file builds it
over `ℂ` from Mathlib's inverse function theorem.
- `exists_prod_equiv_of_surjective`: a surjective `L : E →L[ℂ] E''` extends to a linear equivalence
  `E ≃ E'' × F` whose first coordinate is `L`, when `dim F = dim E - dim E''` (a projection onto
  `ker L` followed by `ker L ≃ F`).
- `exists_mem_contDiffGroupoid_of_hasFDerivAt`: the inverse function theorem in groupoid form: a map
  `G : E → E`, analytic at `a` with invertible derivative there, restricts to an element of the
  holomorphic groupoid `contDiffGroupoid ω 𝓘(ℂ, E)` around `a` (Mathlib
  `ContDiffAt.toOpenPartialHomeomorph`, `OpenPartialHomeomorph.contDiffAt_symm`).
- `exists_straightening_of_surjective`: the chart-level statement: for `g : E → E''` analytic at `a`
  with surjective derivative, a holomorphic coordinate change `χ` near `a` and `T : E ≃ E'' × F` with
  `g ∘ χ⁻¹ = Prod.fst ∘ T` on the target of `χ`.
- `isSubmersionAtOfComplement_of_surjective_mfderiv`: the manifold statement, and
  `isSubmersionAtOfComplement_fin_of_surjective_mfderiv` its form on `Fin m → ℂ`, `Fin n → ℂ` with
  complement `Fin (m - n) → ℂ`. -/

@[expose] public section

noncomputable section

open scoped Topology ContDiff Manifold

namespace HodgeLean.Foundations.Library.Analysis.HolomorphicSubmersion

/-- A surjective continuous linear map `L : E →L[ℂ] E''` between finite-dimensional spaces is the first
coordinate of a linear equivalence `E ≃L[ℂ] E'' × F` whenever `dim F = dim E - dim E''`. Source: Axler, Linear
Algebra Done Right, 3rd edition (2015), §3.B (fundamental theorem of linear maps; citation not checked against
the text); Mathlib `LinearMap.finrank_range_add_finrank_ker`, `ContinuousLinearEquiv.ofBijective`. -/
theorem exists_prod_equiv_of_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [FiniteDimensional ℂ E'']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hdim : Module.finrank ℂ F = Module.finrank ℂ E - Module.finrank ℂ E'')
    {L : E →L[ℂ] E''} (hL : Function.Surjective L) :
    ∃ (P : E →L[ℂ] F) (Ψ : E ≃L[ℂ] E'' × F), (Ψ : E →L[ℂ] E'' × F) = L.prod P := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : CompleteSpace E'' := FiniteDimensional.completeSpace ℂ E''
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hrank := LinearMap.finrank_range_add_finrank_ker (L : E →ₗ[ℂ] E'')
  rw [(LinearMap.range_eq_top (f := (L : E →ₗ[ℂ] E''))).mpr hL, finrank_top] at hrank
  have hker : Module.finrank ℂ (LinearMap.ker (L : E →ₗ[ℂ] E'')) = Module.finrank ℂ F := by
    omega
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.ker (L : E →ₗ[ℂ] E'')).subtype (by simp)
  let e := LinearEquiv.ofFinrankEq _ _ hker
  obtain ⟨P, hP⟩ : ∃ P : E →L[ℂ] F, ∀ v, P v = e (r v) :=
    ⟨LinearMap.toContinuousLinearMap ((e : _ →ₗ[ℂ] F) ∘ₗ r), fun _ ↦ rfl⟩
  have hinj : Function.Injective (L.prod P) := by
    refine (injective_iff_map_eq_zero (L.prod P)).2 fun v hv ↦ ?_
    have h1 : L v = 0 := by simpa using congrArg Prod.fst hv
    have h2 : P v = 0 := by simpa using congrArg Prod.snd hv
    have hvk : v ∈ LinearMap.ker (L : E →ₗ[ℂ] E'') := LinearMap.mem_ker.mpr h1
    have h3 : r v = ⟨v, hvk⟩ := LinearMap.congr_fun hr ⟨v, hvk⟩
    rw [hP, h3, LinearEquiv.map_eq_zero_iff] at h2
    simpa using congrArg Subtype.val h2
  have hdim' : Module.finrank ℂ E = Module.finrank ℂ (E'' × F) := by
    rw [Module.finrank_prod]
    omega
  have hsurj : Function.Surjective (L.prod P) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim'
      (f := (L.prod P : E →ₗ[ℂ] E'' × F))).1 hinj
  exact ⟨P, ContinuousLinearEquiv.ofBijective (L.prod P) (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- **Inverse function theorem, groupoid form.** A map `G : E → E` on a Banach space over `ℂ` that
is analytic at `a` with invertible derivative at `a` agrees with an open partial homeomorphism `χ`
containing `a` in its source and lying in the holomorphic groupoid `contDiffGroupoid ω 𝓘(ℂ, E)`. The
source of `χ` is cut down to an open set on which `G` is analytic with invertible derivative, so
that the inverse is analytic on the whole target. Source: Huybrechts, Complex Geometry: An
Introduction (2005), §1.1 (holomorphic inverse function theorem; citation not checked against the
text, numbering not checked); Mathlib `ContDiffAt.toOpenPartialHomeomorph`,
`OpenPartialHomeomorph.contDiffAt_symm`, `ContinuousLinearEquiv.nhds`. -/
theorem exists_mem_contDiffGroupoid_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {G : E → E} {a : E} {e₀ : E ≃L[ℂ] E}
    (hG : ContDiffAt ℂ ω G a) (hG' : HasFDerivAt G (e₀ : E →L[ℂ] E) a) :
    ∃ χ : OpenPartialHomeomorph E E,
      χ ∈ contDiffGroupoid ω 𝓘(ℂ, E) ∧ a ∈ χ.source ∧ ⇑χ = G := by
  have hev : ∀ᶠ v in 𝓝 a, ContDiffAt ℂ ω G v := hG.eventually (by simp)
  have hinv : ∀ᶠ v in 𝓝 a, ∃ e : E ≃L[ℂ] E, (e : E →L[ℂ] E) = fderiv ℂ G v := by
    have hcont : ContinuousAt (fderiv ℂ G) a :=
      (hG.fderiv_right (m := 0) le_top).continuousAt
    have hnhds := e₀.nhds
    rw [← hG'.fderiv] at hnhds
    exact hcont.preimage_mem_nhds hnhds
  obtain ⟨t, hts, ht, hat⟩ := mem_nhds_iff.mp (hev.and hinv)
  obtain ⟨χ, hχ⟩ : ∃ χ : OpenPartialHomeomorph E E,
      χ = (hG.toOpenPartialHomeomorph G hG' (by simp)).restrOpen t ht := ⟨_, rfl⟩
  have hcoe : ⇑χ = G := by
    rw [hχ]
    rfl
  have hsrc : χ.source ⊆ t := by
    rw [hχ, OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_subset_right
  have ha : a ∈ χ.source := by
    rw [hχ, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hG.mem_toOpenPartialHomeomorph_source hG' (by simp), hat⟩
  refine ⟨χ, ?_, ha, hcoe⟩
  constructor
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    intro z hz
    obtain ⟨hzc, -⟩ := hts (hsrc hz)
    rw [hcoe]
    exact hzc.contDiffWithinAt
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    intro z hz
    obtain ⟨hzc, e, he⟩ := hts (hsrc (χ.map_target hz))
    rw [← hcoe] at hzc he
    have hd : HasFDerivAt χ (e : E →L[ℂ] E) (χ.symm z) := by
      rw [he]
      exact (hzc.differentiableAt (by simp)).hasFDerivAt
    exact (χ.contDiffAt_symm hz hd hzc).contDiffWithinAt

/-- **Holomorphic straightening of a map with surjective derivative.** For `g : E → E''` analytic at
`a` with surjective derivative there, and `F` of dimension `dim E - dim E''`, there are a holomorphic
coordinate change `χ` of `E` defined near `a` and a linear equivalence `T : E ≃L[ℂ] E'' × F` with
`g (χ⁻¹ z) = (T z).1` for every `z` in the target of `χ`. Take `χ = T⁻¹ ∘ (g, P)` for a linear
`P : E → F` completing the derivative of `g` to an equivalence `T`.
Source: Huybrechts, Complex Geometry: An Introduction (2005), §1.1 (holomorphic implicit function
theorem; citation not checked against the text, numbering not checked). -/
theorem exists_straightening_of_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [FiniteDimensional ℂ E'']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hdim : Module.finrank ℂ F = Module.finrank ℂ E - Module.finrank ℂ E'')
    {g : E → E''} {a : E} (hg : ContDiffAt ℂ ω g a) (hL : Function.Surjective (fderiv ℂ g a)) :
    ∃ (χ : OpenPartialHomeomorph E E) (T : E ≃L[ℂ] E'' × F),
      χ ∈ contDiffGroupoid ω 𝓘(ℂ, E) ∧ a ∈ χ.source ∧
        ∀ z ∈ χ.target, g (χ.symm z) = (T z).1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨P, Ψ, hΨ⟩ := exists_prod_equiv_of_surjective hdim hL
  have hGc : ContDiffAt ℂ ω (fun v ↦ Ψ.symm (g v, P v)) a :=
    Ψ.symm.contDiff.contDiffAt.comp a (hg.prodMk P.contDiff.contDiffAt)
  have h1 : HasFDerivAt (fun v ↦ (g v, P v)) (Ψ : E →L[ℂ] E'' × F) a := by
    rw [hΨ]
    exact (hg.differentiableAt (by simp)).hasFDerivAt.prodMk P.hasFDerivAt
  have hGd : HasFDerivAt (fun v ↦ Ψ.symm (g v, P v))
      ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) a := by
    have h2 := Ψ.symm.hasFDerivAt.comp a h1
    rw [ContinuousLinearEquiv.coe_symm_comp_coe] at h2
    rw [ContinuousLinearEquiv.coe_refl]
    exact h2
  obtain ⟨χ, hχ, ha, hcoe⟩ := exists_mem_contDiffGroupoid_of_hasFDerivAt hGc hGd
  refine ⟨χ, Ψ, hχ, ha, fun z hz ↦ ?_⟩
  have h3 : Ψ.symm (g (χ.symm z), P (χ.symm z)) = z := by
    have h := χ.right_inv hz
    rw [hcoe] at h
    exact h
  have h4 := congrArg Ψ h3
  rw [ContinuousLinearEquiv.apply_symm_apply] at h4
  exact congrArg Prod.fst h4

/-- Composing a chart in the maximal holomorphic atlas of `M` with an element of the holomorphic
groupoid of the model space gives a chart in the maximal holomorphic atlas.
Source: Mathlib `StructureGroupoid.maximalAtlas`, `OpenPartialHomeomorph.trans_assoc`. -/
theorem trans_mem_maximalAtlas_of_mem_contDiffGroupoid {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω M)
    {χ : OpenPartialHomeomorph E E} (hχ : χ ∈ contDiffGroupoid ω 𝓘(ℂ, E)) :
    e.trans χ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω M := by
  intro e' he'
  obtain ⟨h1, h2⟩ := he e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ, E)).trans ((contDiffGroupoid ω 𝓘(ℂ, E)).symm hχ) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ, E)).trans h2 hχ

/-- **The holomorphic submersion theorem.** Let `M` and `N` be complex manifolds modelled on
finite-dimensional spaces `E` and `E''`, and `F` a space of dimension `dim E - dim E''`. A map
`f : M → N` that is holomorphic at `x` and whose differential `mfderiv f x` is surjective is a
holomorphic submersion at `x` with complement `F`: in a chart of the maximal holomorphic atlas of `M`
around `x` and the chart of `N` at `f x`, `f` reads `(u, v) ↦ u` through a linear equivalence
`E ≃L[ℂ] E'' × F`.
Source: Huybrechts, Complex Geometry: An Introduction (2005), §1.1 (holomorphic implicit function
theorem; citation not checked against the text, numbering not checked); Mathlib
`Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt`. -/
theorem isSubmersionAtOfComplement_of_surjective_mfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [FiniteDimensional ℂ E'']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hdim : Module.finrank ℂ F = Module.finrank ℂ E - Module.finrank ℂ E'')
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E'' N] [IsManifold 𝓘(ℂ, E'') ω N]
    {f : M → N} {x : M} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E'') ω f x)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E'') f x)) :
    Manifold.IsSubmersionAtOfComplement F 𝓘(ℂ, E) 𝓘(ℂ, E'') ω f x := by
  have hg : ContDiffAt ℂ ω (chartAt E'' (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) := by
    have h := (contMDiffAt_iff.mp hf).2
    simp only [extChartAt_coe_symm, extChartAt_coe, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, Set.range_id,
      contDiffWithinAt_univ] at h
    exact h
  have hL : Function.Surjective
      (fderiv ℂ (chartAt E'' (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x)) := by
    have hm : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E'') f x := hf.mdifferentiableAt (by simp)
    rw [hm.mfderiv] at hsurj
    simp only [writtenInExtChartAt, extChartAt_coe_symm, extChartAt_coe,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Set.range_id, fderivWithin_univ] at hsurj
    intro y
    obtain ⟨v, hv⟩ := hsurj ((tangentSpaceCastModel 𝓘(ℂ, E'') (f x)).symm y)
    refine ⟨(tangentSpaceCastModel 𝓘(ℂ, E) x) v, ?_⟩
    have h := congrArg (tangentSpaceCastModel 𝓘(ℂ, E'') (f x)) hv
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply] at h
    exact h
  obtain ⟨χ, T, hχ, ha, hT⟩ := exists_straightening_of_surjective (F := F) hdim hg hL
  refine Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt hf.continuousAt T
    ((chartAt E x).trans χ) (chartAt E'' (f x)) ?_ (mem_chart_source E'' (f x))
    (trans_mem_maximalAtlas_of_mem_contDiffGroupoid (IsManifold.chart_mem_maximalAtlas x) hχ)
    (IsManifold.chart_mem_maximalAtlas (f x)) ?_
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source E x, ha⟩
  · intro z hz
    rw [OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.trans_target] at hz
    simp only [modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, Set.preimage_id,
      Set.range_id, Set.inter_univ] at hz
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.coe_trans_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
    exact hT z hz.1

/-- **The holomorphic submersion theorem on `ℂ^m` and `ℂ^n` models.** For complex manifolds modelled
on `Fin m → ℂ` and `Fin n → ℂ`, a map holomorphic at `x` with surjective differential at `x` is a
holomorphic submersion at `x` with complement `Fin (m - n) → ℂ`. Source: Huybrechts, Complex
Geometry: An Introduction (2005), §1.1 (holomorphic implicit function theorem; citation not checked
against the text); `isSubmersionAtOfComplement_of_surjective_mfderiv`. -/
theorem isSubmersionAtOfComplement_fin_of_surjective_mfderiv {m n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin m → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin m → ℂ) ω M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Fin n → ℂ) N] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω N]
    {f : M → N} {x : M} (hf : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ω f x)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) f x)) :
    Manifold.IsSubmersionAtOfComplement (Fin (m - n) → ℂ) 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      f x :=
  isSubmersionAtOfComplement_of_surjective_mfderiv (by simp only [Module.finrank_fin_fun]) hf
    hsurj

end HodgeLean.Foundations.Library.Analysis.HolomorphicSubmersion

#print axioms HodgeLean.Foundations.Library.Analysis.HolomorphicSubmersion.exists_prod_equiv_of_surjective
#print axioms HodgeLean.Foundations.Library.Analysis.HolomorphicSubmersion.exists_mem_contDiffGroupoid_of_hasFDerivAt
#print axioms HodgeLean.Foundations.Library.Analysis.HolomorphicSubmersion.exists_straightening_of_surjective
#print axioms HodgeLean.Foundations.Library.Analysis.HolomorphicSubmersion.trans_mem_maximalAtlas_of_mem_contDiffGroupoid
#print axioms HodgeLean.Foundations.Library.Analysis.HolomorphicSubmersion.isSubmersionAtOfComplement_of_surjective_mfderiv
#print axioms HodgeLean.Foundations.Library.Analysis.HolomorphicSubmersion.isSubmersionAtOfComplement_fin_of_surjective_mfderiv
