module

public import HodgeLean.Foundations.Library.BaseChange.KoszulComplexStepsDefs
public import HodgeLean.Foundations.Library.BaseChange.KoszulPullbackTensorExact
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.Refinements

/-! # Splitting of locally contractible complexes of modules

`locallyContractibleComplexSplits_holds`: a complex `K 0 → K 1 → ⋯` of quasi-coherent modules on
a scheme that is contractible on the terms `0, …, n + 1` after pullback to an open neighbourhood of
every point breaks into the short exact sequences
`0 → ker δ (i + 1) → K (i + 1) → ker δ (i + 2) → 0`. Exactness of a short complex of modules is local (`exact_of_forall_exists_exact_map`: pullback to
an open is exact, so it commutes with homology, and vanishing of a module is local); near every
point the contracting homotopy gives exactness at `K 1, …, K n`, the monomorphism `δ 0` and the
epimorphism `δ n`, hence `δ (n + 1) = 0`, `ker δ 1 ≅ K 0` and `ker δ (n + 1) = K (n + 1)`. The
kernels are quasi-coherent (`Scheme.Modules.isQuasicoherent_kernel`), and near every point the
homotopy gives a retraction of `ker δ (i + 1) → K (i + 1)`, hence a splitting.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Library.BaseChange.KoszulComplexSteps (LocallyContractibleComplexSplits)

namespace HodgeLean.Foundations.Library.BaseChange.LocallyContractibleSplitting

universe u

/-- Pullback of modules along the inclusion of an open subscheme preserves finite limits: it is
isomorphic to restriction to the open. -/
theorem pullback_ι_preservesFiniteLimits {X : Scheme.{u}} (U : X.Opens) :
    PreservesFiniteLimits (Scheme.Modules.pullback U.ι) :=
  have := Scheme.Modules.preservesFiniteLimits_restrictFunctor U.ι
  preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback U.ι)

/-- A short complex of modules whose pullback to an open neighbourhood of every point is exact is
exact. Source: Stacks Project (2026), §17.3 (exactness of a sequence of sheaves of modules is
local), citation not checked against the text. -/
theorem exact_of_forall_exists_exact_map {X : Scheme.{u}} (S : ShortComplex X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ (S.map (Scheme.Modules.pullback U.ι)).Exact) :
    S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Scheme.Modules.isZero_of_forall_exists_isZero_pullback_obj _ fun x => ?_
  obtain ⟨U, hxU, hU⟩ := h x
  have := pullback_ι_preservesFiniteLimits U
  have hZ : IsZero (S.map (Scheme.Modules.pullback U.ι)).homology :=
    (ShortComplex.exact_iff_isZero_homology _).1 hU
  exact ⟨U, hxU, hZ.of_iso (S.mapHomologyIso (Scheme.Modules.pullback U.ι)).symm⟩

/-- A complex of quasi-coherent modules on a scheme that is contractible near every point breaks,
through the kernels of its differentials, into short exact sequences of quasi-coherent modules that
split near every point. Source: Weibel, An Introduction to Homological Algebra (1994), §1.4 (a
contractible complex is split exact), and Stacks Project (2026), §17.3 (exactness of a sequence of
modules is local), citation not checked against the text. -/
theorem locallyContractibleComplexSplits_holds : LocallyContractibleComplexSplits.{u} := by
  intro X n K δ hδ hK hloc
  have hmono : Mono (δ 0) := by
    refine KoszulPullbackTensorExact.mono_of_forall_exists_mono_pullback_map _ fun x => ?_
    obtain ⟨U, hxU, h, h0, -, -⟩ := hloc x
    exact ⟨U, hxU, SplitMono.mono ⟨h 0, h0⟩⟩
  have hepi : Epi (δ n) := by
    let S := ShortComplex.mk (δ n) (0 : K (n + 1) ⟶ K (n + 1)) comp_zero
    refine (S.exact_iff_epi rfl).1 (exact_of_forall_exists_exact_map S fun x => ?_)
    obtain ⟨U, hxU, h, -, -, hn⟩ := hloc x
    exact ⟨U, hxU, ((S.map (Scheme.Modules.pullback U.ι)).exact_iff_epi
      ((Scheme.Modules.pullback U.ι).map_zero _ _)).2 (SplitEpi.epi ⟨h n, hn⟩)⟩
  have hzero : δ (n + 1) = 0 :=
    (cancel_epi (δ n)).1 ((hδ n).trans comp_zero.symm)
  have hex : ∀ j ≤ n, (ShortComplex.mk (δ j) (δ (j + 1)) (hδ j)).Exact := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj | hj
    · refine exact_of_forall_exists_exact_map _ fun x => ?_
      obtain ⟨U, hxU, h, -, hmid, -⟩ := hloc x
      refine ⟨U, hxU, ?_⟩
      rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro A x₂ hx₂
      refine ⟨A, 𝟙 A, inferInstance, x₂ ≫ h j, ?_⟩
      have hx₂' : x₂ ≫ (Scheme.Modules.pullback U.ι).map (δ (j + 1)) = 0 := hx₂
      have e := congrArg (x₂ ≫ ·) (hmid j hj)
      simp only [Preadditive.comp_add] at e
      rw [reassoc_of% hx₂', zero_comp, add_zero] at e
      rw [Category.id_comp, Category.assoc]
      exact e.symm
    · subst hj
      exact ((ShortComplex.mk (δ j) (δ (j + 1)) (hδ j)).exact_iff_epi hzero).2 hepi
  have hq : ∀ j, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (kernel (δ j)) := by
    intro j
    have := hK j
    have := hK (j + 1)
    exact Scheme.Modules.isQuasicoherent_kernel (δ j)
  refine ⟨fun i => kernel (δ (i + 1)), ?_, ?_, fun i hi => ?_⟩
  · have hm : Mono (kernel.lift (δ (0 + 1)) (δ 0) (hδ 0)) :=
      mono_of_mono_fac (kernel.lift_ι _ _ _)
    have he : Epi (kernel.lift (δ (0 + 1)) (δ 0) (hδ 0)) :=
      (ShortComplex.exact_iff_epi_kernel_lift
        (ShortComplex.mk (δ 0) (δ (0 + 1)) (hδ 0))).1 (hex 0 (Nat.zero_le n))
    have := isIso_of_mono_of_epi (kernel.lift (δ (0 + 1)) (δ 0) (hδ 0))
    exact ⟨(asIso (kernel.lift (δ (0 + 1)) (δ 0) (hδ 0))).symm⟩
  · exact ⟨{ hom := kernel.ι (δ (n + 1))
             inv := kernel.lift (δ (n + 1)) (𝟙 _) (by rw [hzero, comp_zero])
             hom_inv_id := (cancel_mono (kernel.ι (δ (n + 1)))).1 (by simp)
             inv_hom_id := by simp }⟩
  · let T : ShortComplex X.Modules := ShortComplex.mk (kernel.ι (δ (i + 1)))
      (kernel.lift (δ (i + 1 + 1)) (δ (i + 1)) (hδ (i + 1)))
      ((cancel_mono (kernel.ι (δ (i + 1 + 1)))).1 (by simp))
    have hTex : T.Exact := by
      rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro A x₂ hx₂
      have hx : x₂ ≫ δ (i + 1) = 0 := by
        have h3 := hx₂ =≫ kernel.ι (δ (i + 1 + 1))
        simpa [T] using h3
      exact ⟨A, 𝟙 A, inferInstance, kernel.lift _ x₂ hx, by simp [T]⟩
    have hTepi : Epi T.g :=
      (ShortComplex.exact_iff_epi_kernel_lift
        (ShortComplex.mk (δ (i + 1)) (δ (i + 1 + 1)) (hδ (i + 1)))).1
        (hex (i + 1) (Nat.succ_le_of_lt hi))
    have hTmono : Mono T.f := inferInstanceAs (Mono (kernel.ι (δ (i + 1))))
    have hT : T.ShortExact := ShortComplex.ShortExact.mk' hTex hTmono hTepi
    refine ⟨T, hT, hq (i + 1), hK (i + 1), hq (i + 1 + 1), ⟨Iso.refl _⟩, ⟨Iso.refl _⟩,
      ⟨Iso.refl _⟩, fun y => ?_⟩
    obtain ⟨U, hyU, h, -, hmid, -⟩ := hloc y
    have := pullback_ι_preservesFiniteLimits U
    have hTF := hT.map_of_exact (Scheme.Modules.pullback U.ι)
    refine ⟨U, hyU, ⟨ShortComplex.Splitting.ofExactOfRetraction _ hTF.exact
      (h i ≫ (Scheme.Modules.pullback U.ι).map (kernel.lift (δ (i + 1)) (δ i) (hδ i))) ?_
      hTF.epi_g⟩⟩
    have hm : Mono (T.map (Scheme.Modules.pullback U.ι)).f := hTF.mono_f
    refine (cancel_mono (T.map (Scheme.Modules.pullback U.ι)).f).1 ?_
    have key := congrArg ((Scheme.Modules.pullback U.ι).map (kernel.ι (δ (i + 1))) ≫ ·)
      (hmid i hi)
    simp only [Preadditive.comp_add, Category.comp_id, ← Functor.map_comp_assoc,
      kernel.condition, Functor.map_zero, zero_comp, add_zero] at key
    change ((Scheme.Modules.pullback U.ι).map (kernel.ι (δ (i + 1))) ≫ h i ≫
        (Scheme.Modules.pullback U.ι).map (kernel.lift (δ (i + 1)) (δ i) (hδ i))) ≫
        (Scheme.Modules.pullback U.ι).map (kernel.ι (δ (i + 1))) =
      𝟙 _ ≫ (Scheme.Modules.pullback U.ι).map (kernel.ι (δ (i + 1)))
    rw [Category.id_comp, Category.assoc, Category.assoc, ← Functor.map_comp, kernel.lift_ι]
    exact key

#print axioms exact_of_forall_exists_exact_map
#print axioms locallyContractibleComplexSplits_holds

end HodgeLean.Foundations.Library.BaseChange.LocallyContractibleSplitting
