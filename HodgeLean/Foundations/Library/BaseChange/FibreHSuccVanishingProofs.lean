module

public import HodgeLean.Foundations.Library.BaseChange.FlatKernel
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Statement: positive-degree vanishing from fibre vanishing

Four statements for `FibreHSuccVanishing`.

* `fibre_HSucc_zero_step_aux`, one step of the descending induction. Let `d : P → Q` and `e : Q → T`
  with `e ∘ d = 0`, `P` finite projective, the cycle module `Z = ker e` finite projective with
  bijective canonical comparison `κ(𝔭) ⊗ Z → ker (e ⊗ κ(𝔭))` at every prime, and fibre cohomology at
  `Q` zero at every prime. Route: the corestriction `d' : P → Z` becomes surjective after every
  `⊗ κ(𝔭)` (the comparison is injective), so its finite cokernel vanishes
  (`TwoChartCech.surjective_of_residueField_coker_zero`, `ChartKernel.lean:52`), hence
  `range d = ker e`; `ker d = ker d'` is the kernel of a surjection onto a projective module, so a
  direct summand of `P` (finite projective), and the split sequence stays exact after `⊗ κ(𝔭)`
  (`TwoChartCech.flat_kernel_of_surjective`, `FlatKernel.lean:23`;
  `TwoChartCech.kerBaseChangeHom_bijective_of_surjective`, `ChartKernel.lean:38`). The two-term
  top-degree case is `TwoChartCech.finite_projective_kernel_and_baseChange_of_fibre_coker_zero`
  (`FibreChartKernel.lean:37`).
* `finite_projective_complex_cycles_of_fibre_HSucc_zero_aux`, the descending
  induction itself: every cycle module of the complex is finite projective with
  bijective fibre comparison. Base: `P j` is trivial for `j ≥ N`. Step: the first
  target at `(e j, e (j + 1))`.
* `finite_projective_complex_HSucc_zero_of_fibre_HSucc_zero_aux`, the unit-3
  statement: the first target at `(e q, e (q + 1))`, fed by the second at `q + 1`.
* `finite_projective_complex_HSucc_baseChange_zero_of_fibre_HSucc_zero_aux`, the form
  unit 4 consumes (at `A = R`): the same vanishing after every scalar extension `A`.
  Route: by the second and third targets, `e q` corestricts to a surjection
  `P q → ker (e (q + 1))`, so `range (e q ⊗ A)` is the image of `A ⊗ ker (e (q + 1))`
  in `A ⊗ P (q + 1)`. The corestriction `P (q + 1) → ker (e (q + 2))` is onto a finite
  projective (so flat) module and has kernel `ker (e (q + 1))`, so its comparison is
  bijective (`TwoChartCech.kerBaseChangeHom_bijective_of_surjective`,
  `ChartKernel.lean:38`); as `ker (e (q + 2))` is projective it is a direct summand of
  `P (q + 2)`, so the inclusion stays injective after `A ⊗`, and the kernel of the
  corestriction after `A ⊗` is `ker (e (q + 1) ⊗ A)`. Hence every element of
  `ker (e (q + 1) ⊗ A)` comes from `A ⊗ ker (e (q + 1))`, that is from `range (e q ⊗ A)`.

No Noetherian hypothesis appears: the cokernels involved are quotients of finite
modules, and Nakayama holds over any commutative ring. -/

@[expose] public section

noncomputable section
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange
universe u v w

/-- One descending step: fibre vanishing at `Q` and a finite projective cycle module
`ker e` with bijective fibre comparison give vanishing at `Q`, a finite projective
cycle module `ker d`, and bijective fibre comparison for `d`. -/
theorem fibre_HSucc_zero_step_aux
    {R : Type u} [CommRing R]
    {P Q T : Type v} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]
    [Module.Finite R P] [Module.Projective R P]
    (d : P →ₗ[R] Q) (e : Q →ₗ[R] T) (hde : e.comp d = 0)
    (hZ : Module.Finite R (LinearMap.ker e) ∧ Module.Projective R (LinearMap.ker e))
    (hZκ : ∀ 𝔭 : PrimeSpectrum R,
      Function.Bijective (TwoChartCech.kerBaseChangeHom e 𝔭.asIdeal.ResidueField))
    (hfib : ∀ 𝔭 : PrimeSpectrum R, Subsingleton
      (LinearMap.ker (e.baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range (d.baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker (e.baseChange 𝔭.asIdeal.ResidueField)).subtype)) :
    Subsingleton (LinearMap.ker e ⧸ (LinearMap.range d).comap (LinearMap.ker e).subtype) ∧
      Module.Finite R (LinearMap.ker d) ∧ Module.Projective R (LinearMap.ker d) ∧
      ∀ 𝔭 : PrimeSpectrum R,
        Function.Bijective (TwoChartCech.kerBaseChangeHom d 𝔭.asIdeal.ResidueField) := by
  -- The corestriction of `d` to the cycle module `ker e`.
  let d' : P →ₗ[R] LinearMap.ker e := d.codRestrict (LinearMap.ker e) (fun x => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hde, LinearMap.zero_apply])
  haveI : Module.Finite R (LinearMap.ker e) := hZ.1
  haveI : Module.Projective R (LinearMap.ker e) := hZ.2
  have hd'κ : ∀ 𝔭 : PrimeSpectrum R,
      Function.Surjective (d'.lTensor 𝔭.asIdeal.ResidueField) := by
    intro 𝔭 z
    have hle := (Submodule.comap_subtype_eq_top.mp
      (Submodule.Quotient.subsingleton_iff.mp (hfib 𝔭)))
    obtain ⟨w, hw⟩ := hle (TwoChartCech.kerBaseChangeHom e 𝔭.asIdeal.ResidueField z).property
    refine ⟨w, (hZκ 𝔭).1 (Subtype.ext ?_)⟩
    rw [TwoChartCech.kerBaseChangeHom_apply_coe, TwoChartCech.kerBaseChangeHom_apply_coe]
    refine Eq.trans ?_ hw
    change ((LinearMap.ker e).subtype.lTensor _) (d'.lTensor _ w) = d.lTensor _ w
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  have hd' : Function.Surjective d' := by
    apply TwoChartCech.surjective_of_residueField_coker_zero d'
    intro 𝔭
    exact (HodgeLean.Foundations.Curves.Picard.Families.linear_lTensor_surjective_iff_coker_subsingleton
      d' 𝔭.asIdeal.ResidueField).mp (hd'κ 𝔭)
  -- A section of `d'`, from projectivity of the cycle module.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d' LinearMap.id hd'
  have hsd : ∀ x : P, d (x - s (d' x)) = 0 := by
    intro x
    have h1 : d' (s (d' x)) = d' x := LinearMap.congr_fun hs (d' x)
    have h2 : d' (x - s (d' x)) = 0 := by rw [map_sub, h1, sub_self]
    exact congrArg Subtype.val h2
  let r : P →ₗ[R] LinearMap.ker d :=
    (LinearMap.id - s ∘ₗ d').codRestrict (LinearMap.ker d) (fun x => hsd x)
  have hr : r ∘ₗ (LinearMap.ker d).subtype = LinearMap.id := by
    ext ⟨x, hx⟩
    have h0 : d' x = 0 := Subtype.ext hx
    change x - s (d' x) = x
    rw [h0, map_zero, sub_zero]
  have hrs : Function.Surjective r := fun y => ⟨y, LinearMap.congr_fun hr y⟩
  have hexact : Function.Exact (LinearMap.ker d).subtype d' := by
    apply LinearMap.exact_iff.mpr
    rw [Submodule.range_subtype]
    exact LinearMap.ker_codRestrict _ _ _
  refine ⟨?_, Module.Finite.of_surjective r hrs,
    Module.Projective.of_split (LinearMap.ker d).subtype r hr, ?_⟩
  · apply Submodule.Quotient.subsingleton_iff.mpr
    apply Submodule.comap_subtype_eq_top.mpr
    intro x hx
    obtain ⟨y, hy⟩ := hd' ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · intro 𝔭
    have hinj : Function.Injective
        ((LinearMap.ker e).subtype.lTensor 𝔭.asIdeal.ResidueField) := by
      intro x y hxy
      exact (hZκ 𝔭).1 (Subtype.ext hxy)
    have hret : Function.Injective
        ((LinearMap.ker d).subtype.lTensor 𝔭.asIdeal.ResidueField) := by
      intro x y hxy
      have h := congrArg (r.lTensor 𝔭.asIdeal.ResidueField) hxy
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr,
        LinearMap.lTensor_id] at h
      exact h
    have hex := lTensor_exact 𝔭.asIdeal.ResidueField hexact hd'
    constructor
    · intro x y h
      exact hret (congrArg Subtype.val h)
    · intro y
      have hy : d'.lTensor 𝔭.asIdeal.ResidueField y.val = 0 := by
        apply hinj
        rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        exact y.property
      obtain ⟨x, hx⟩ := (hex y.val).mp hy
      exact ⟨x, Subtype.ext hx⟩

/-- Descending induction: in a bounded complex of finite projective modules with
fibre `H^{q+1} = 0` at every prime and every `q`, every cycle module is finite
projective and has bijective fibre comparison at every prime. -/
theorem finite_projective_complex_cycles_of_fibre_HSucc_zero_aux
    {R : Type u} [CommRing R]
    (P : ℕ → ModuleCat.{u} R) (e : ∀ i, P i →ₗ[R] P (i + 1))
    (he : ∀ i, (e (i + 1)).comp (e i) = 0)
    (hP : ∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i))
    (hbd : ∃ N, ∀ i, N ≤ i → Subsingleton (P i))
    (hfib : ∀ (𝔭 : PrimeSpectrum R) (q : ℕ), Subsingleton
      (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((e q).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField)).subtype)) :
    ∀ j, Module.Finite R (LinearMap.ker (e j)) ∧ Module.Projective R (LinearMap.ker (e j)) ∧
      ∀ 𝔭 : PrimeSpectrum R,
        Function.Bijective (TwoChartCech.kerBaseChangeHom (e j) 𝔭.asIdeal.ResidueField) := by
  obtain ⟨N, hN⟩ := hbd
  have key : ∀ m j, N ≤ j + m → Module.Finite R (LinearMap.ker (e j)) ∧
      Module.Projective R (LinearMap.ker (e j)) ∧ ∀ 𝔭 : PrimeSpectrum R,
        Function.Bijective (TwoChartCech.kerBaseChangeHom (e j) 𝔭.asIdeal.ResidueField) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      haveI : Subsingleton (P j) := hN j hj
      haveI : Module.Free R (LinearMap.ker (e j)) := Module.Free.of_subsingleton R _
      refine ⟨Module.Finite.of_finite, Module.Projective.of_free, fun 𝔭 => ?_⟩
      haveI : Subsingleton (𝔭.asIdeal.ResidueField ⊗[R] (P j)) := inferInstance
      exact ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun y => ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩⟩
    | succ m ih =>
      intro j hj
      have h1 := ih (j + 1) (by omega)
      haveI := (hP j).1
      haveI := (hP j).2
      exact (fibre_HSucc_zero_step_aux (e j) (e (j + 1)) (he j) ⟨h1.1, h1.2.1⟩ h1.2.2
        (fun 𝔭 => hfib 𝔭 j)).2
  intro j
  exact key N j (Nat.le_add_left N j)

/-- Positive-degree cohomology of a bounded finite projective complex vanishes when
every fibre cohomology in positive degree vanishes. -/
theorem finite_projective_complex_HSucc_zero_of_fibre_HSucc_zero_aux
    {R : Type u} [CommRing R]
    (P : ℕ → ModuleCat.{u} R) (e : ∀ i, P i →ₗ[R] P (i + 1))
    (he : ∀ i, (e (i + 1)).comp (e i) = 0)
    (hP : ∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i))
    (hbd : ∃ N, ∀ i, N ≤ i → Subsingleton (P i))
    (hfib : ∀ (𝔭 : PrimeSpectrum R) (q : ℕ), Subsingleton
      (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((e q).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField)).subtype)) :
    ∀ q, Subsingleton (LinearMap.ker (e (q + 1)) ⧸
      (LinearMap.range (e q)).comap (LinearMap.ker (e (q + 1))).subtype) := by
  intro q
  have h1 := finite_projective_complex_cycles_of_fibre_HSucc_zero_aux P e he hP hbd hfib (q + 1)
  haveI := (hP q).1
  haveI := (hP q).2
  exact (fibre_HSucc_zero_step_aux (e q) (e (q + 1)) (he q) ⟨h1.1, h1.2.1⟩ h1.2.2
    (fun 𝔭 => hfib 𝔭 q)).1

/-- Positive-degree cohomology of a bounded finite projective complex vanishes after every
scalar extension `A` when every fibre cohomology in positive degree vanishes. -/
theorem finite_projective_complex_HSucc_baseChange_zero_of_fibre_HSucc_zero_aux
    {R : Type u} [CommRing R]
    (P : ℕ → ModuleCat.{u} R) (e : ∀ i, P i →ₗ[R] P (i + 1))
    (he : ∀ i, (e (i + 1)).comp (e i) = 0)
    (hP : ∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i))
    (hbd : ∃ N, ∀ i, N ≤ i → Subsingleton (P i))
    (hfib : ∀ (𝔭 : PrimeSpectrum R) (q : ℕ), Subsingleton
      (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((e q).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField)).subtype)) :
    ∀ (A : Type w) [CommRing A] [Algebra R A] (q : ℕ), Subsingleton
      (LinearMap.ker ((e (q + 1)).baseChange A) ⧸
        (LinearMap.range ((e q).baseChange A)).comap
          (LinearMap.ker ((e (q + 1)).baseChange A)).subtype) := by
  intro A _ _ i
  have hcyc := finite_projective_complex_cycles_of_fibre_HSucc_zero_aux P e he hP hbd hfib
  have hH := finite_projective_complex_HSucc_zero_of_fibre_HSucc_zero_aux P e he hP hbd hfib
  -- The complex is exact in every positive degree.
  have hex : ∀ i, LinearMap.range (e i) = LinearMap.ker (e (i + 1)) := by
    intro i
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, he i, LinearMap.zero_apply]
    · exact Submodule.comap_subtype_eq_top.mp
        (Submodule.Quotient.subsingleton_iff.mp (hH i))
  have hcycles : ∀ i, Module.Flat R (LinearMap.ker (e i)) := by
    intro i
    haveI := (hcyc i).2.1
    infer_instance
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply Submodule.comap_subtype_eq_top.mpr
  let q := (e (i + 1)).codRestrict (LinearMap.ker (e (i + 2))) (by
    intro x
    rw [← hex (i + 1)]
    exact LinearMap.mem_range_self _ x)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := (show y.val ∈ LinearMap.range (e (i + 1)) by
      rw [hex (i + 1)]; exact y.property)
    exact ⟨x, Subtype.ext hx⟩
  have hk : LinearMap.ker q = LinearMap.ker (e (i + 1)) :=
    LinearMap.ker_codRestrict _ _ _
  have hexq : Function.Exact (e i) q := by
    apply LinearMap.exact_iff.mpr
    exact hk.trans (hex i).symm
  have ht := lTensor_exact A hexq hq
  -- The next cycle inclusion stays injective after `A ⊗`, its cokernel being flat.
  let qnext := (e (i + 2)).codRestrict (LinearMap.ker (e (i + 3))) (by
    intro x
    rw [← hex (i + 2)]
    exact LinearMap.mem_range_self _ x)
  have hqn : Function.Surjective qnext := by
    intro y
    obtain ⟨x, hx⟩ := (show y.val ∈ LinearMap.range (e (i + 2)) by
      rw [hex (i + 2)]; exact y.property)
    exact ⟨x, Subtype.ext hx⟩
  letI := hcycles (i + 3)
  have hn := LinearMap.lTensor_injective_of_exact_of_flat qnext hqn
    (LinearMap.ker (e (i + 2))).subtype
    (LinearMap.ker (e (i + 2))).subtype_injective
    (by
      have hkn : LinearMap.ker qnext = LinearMap.ker (e (i + 2)) :=
        LinearMap.ker_codRestrict _ _ _
      rw [← hkn]
      exact qnext.exact_subtype_ker_map) A
  have hd : (e (i + 1)).lTensor A =
      ((LinearMap.ker (e (i + 2))).subtype.lTensor A).comp (q.lTensor A) := by
    ext a x
    rfl
  have hall : Function.Exact ((e i).lTensor A) ((e (i + 1)).lTensor A) := by
    rw [hd]
    exact ht.comp_injective _ hn (map_zero _)
  intro x hx
  exact (hall x).mp hx

end HodgeLean.Foundations.Library.BaseChange
