module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveFibreHSuccVanishing
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveH1BaseChange
public import HodgeLean.Foundations.Library.BaseChange.ExactTailKernelBaseChange
public import HodgeLean.Foundations.Library.BaseChange.AffinePullbackQuasicoherent

/-! # Proof targets: flat high-twist universal base change (H-hilb unit U1c, statement 1)

A flat coherent family over a Noetherian ring whose positive Čech cohomology vanishes on the
total space keeps that vanishing on every fibre, and its degree-zero sections commute with
every scalar extension. Route: the finite projective model of
`projective_flat_finite_model_on_pullback_cover` read at `A = R` is exact in positive degrees;
an exact bounded flat tail stays exact after any scalar extension
(`exact_tail_kernel_baseChange_bijective`), so the model read at a residue field is exact in
positive degrees, which is fibre vanishing; then `projective_flat_H1_baseChange_aux` gives the
degree-zero comparison.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange.FlatHighTwistBaseChangeProofs
universe u

attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

/-- Positive cohomology read after the trivial scalar extension `R ⊗[R] -` vanishes only when
it vanishes before: `ker g ≤ range f`. -/
theorem ker_le_range_of_baseChange_self {R : Type u} [CommRing R]
    {M N L : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup L] [Module R L] (f : M →ₗ[R] N) (g : N →ₗ[R] L)
    (h : Subsingleton (LinearMap.ker (g.baseChange R) ⧸
      (LinearMap.range (f.baseChange R)).comap (LinearMap.ker (g.baseChange R)).subtype)) :
    LinearMap.ker g ≤ LinearMap.range f := by
  intro x hx
  have hy : (1 : R) ⊗ₜ[R] x ∈ LinearMap.ker (g.baseChange R) := by
    rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.mem_ker.mp hx,
      TensorProduct.tmul_zero]
  let y : LinearMap.ker (g.baseChange R) := ⟨(1 : R) ⊗ₜ[R] x, hy⟩
  have hy0 : Submodule.Quotient.mk (p := (LinearMap.range (f.baseChange R)).comap
      (LinearMap.ker (g.baseChange R)).subtype) y = 0 := Subsingleton.elim _ _
  have hmem := (Submodule.Quotient.mk_eq_zero _).mp hy0
  obtain ⟨w, hw⟩ := hmem
  have hlid : ∀ z : R ⊗[R] M,
      TensorProduct.lid R N (f.baseChange R z) = f (TensorProduct.lid R M z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r m =>
      rw [LinearMap.baseChange_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, LinearMap.map_smul]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  refine ⟨TensorProduct.lid R M w, ?_⟩
  rw [← hlid w]
  change TensorProduct.lid R N (f.baseChange R w) = x
  rw [hw]
  change TensorProduct.lid R N ((1 : R) ⊗ₜ[R] x) = x
  rw [TensorProduct.lid_tmul, one_smul]

/-- A bounded complex of flat modules that is exact in positive degrees stays exact in
positive degrees after every scalar extension. -/
theorem baseChange_HSucc_subsingleton_of_exact {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (P : ℕ → ModuleCat.{u} R) (e : ∀ i, P i →ₗ[R] P (i + 1))
    (he : ∀ i, (e (i + 1)).comp (e i) = 0)
    (hflat : ∀ i, Module.Flat R (P i))
    (hbd : ∃ N, ∀ i, N ≤ i → Subsingleton (P i))
    (hex : ∀ q, LinearMap.ker (e (q + 1)) ≤ LinearMap.range (e q)) (q : ℕ) :
    Subsingleton (LinearMap.ker ((e (q + 1)).baseChange A) ⧸
      (LinearMap.range ((e q).baseChange A)).comap
        (LinearMap.ker ((e (q + 1)).baseChange A)).subtype) := by
  have hrange : ∀ i, LinearMap.range (e i) = LinearMap.ker (e (i + 1)) := by
    intro i
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, he i, LinearMap.zero_apply]
    · exact hex i
  have hbij := exact_tail_kernel_baseChange_bijective (A := A) P e hflat hbd hrange (q + 1)
  let c : P q →ₗ[R] LinearMap.ker (e (q + 1)) :=
    (e q).codRestrict (LinearMap.ker (e (q + 1))) (fun x => by
      rw [← hrange q]; exact LinearMap.mem_range_self _ x)
  have hc : Function.Surjective c := by
    rintro ⟨y, hy⟩
    rw [← hrange q] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  have hcA : Function.Surjective (c.baseChange A) := LinearMap.lTensor_surjective A hc
  have hcomp : (LinearMap.ker (e (q + 1))).subtype.comp c = e q := by
    ext x
    rfl
  refine subsingleton_of_forall_eq 0 (fun z => ?_)
  induction z using Submodule.Quotient.induction_on with
  | H y =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    obtain ⟨t, ht⟩ := hbij.2 y
    obtain ⟨w, rfl⟩ := hcA t
    refine ⟨w, ?_⟩
    have hy := congrArg Subtype.val ht
    change ((LinearMap.ker (e (q + 1))).subtype.baseChange A) (c.baseChange A w) = y.val at hy
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomp] at hy
    exact hy

/-- Positive Čech vanishing of a flat coherent family on the total space gives positive Čech
vanishing on every fibre over a prime, on every ordered affine cover of the fibre. -/
theorem projective_flat_fibre_HSucc_zero_of_total_aux
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (hvan : ∃ L : X.OrderedAffineCover, ∀ q : ℕ,
      Subsingleton ((toOModulePresheaf f M).HSucc L q)) :
    ∀ (𝔭 : PrimeSpectrum R)
      (K : (Limits.pullback f
        (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
      (q : ℕ), Subsingleton ((toOModulePresheaf
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback (Limits.pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M)).HSucc K q) := by
  obtain ⟨L, hL⟩ := hvan
  obtain ⟨K₀, P, e, he, hP, hbd, hA⟩ := projective_flat_finite_model_on_pullback_cover f M hflat
  have hpflat (i : ℕ) : Module.Flat R (P i) := by
    letI := (hP i).2
    exact Module.Flat.of_projective
  have hid : Scheme.TwoAffineOpenCover.specMap R R = 𝟙 _ := by
    rw [Scheme.TwoAffineOpenCover.specMap, Algebra.algebraMap_self, CommRingCat.ofHom_id,
      Spec.map_id]
  haveI : IsIso (Scheme.TwoAffineOpenCover.specMap R R) := by
    rw [hid]
    infer_instance
  let j := Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R R)
  haveI : IsIso j := inferInstanceAs
    (IsIso (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R R)))
  let φ : (Scheme.Modules.pullback (asIso j).symm.hom).obj ((Scheme.Modules.pullback j).obj M) ≅ M :=
    (Scheme.Modules.pullbackComp (asIso j).symm.hom j).app M ≪≫
      (Scheme.Modules.pullbackCongr (show (asIso j).symm.hom ≫ j = 𝟙 X from (asIso j).inv_hom_id)).app M ≪≫
      (Scheme.Modules.pullbackId X).app M
  have hR : ∀ q : ℕ, Subsingleton (LinearMap.ker ((e (q + 1)).baseChange R) ⧸
      (LinearMap.range ((e q).baseChange R)).comap
        (LinearMap.ker ((e (q + 1)).baseChange R)).subtype) := by
    intro q
    obtain ⟨ψ⟩ := (hA R).2 q
    have hX : Subsingleton ((toOModulePresheaf f M).HSucc
        ((K₀.affinePullback j).affinePullback (asIso j).symm.hom) q) := by
      obtain ⟨χ⟩ := orderedAffineCover_positive_cohomology_equiv f M L
        ((K₀.affinePullback j).affinePullback (asIso j).symm.hom) q
      haveI := hL q
      exact χ.symm.toEquiv.subsingleton
    have hP' := cech_HSucc_subsingleton_of_pullback_iso
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R R)) f (asIso j).symm
      ((Scheme.Modules.pullback j).obj M) M φ (K₀.affinePullback j) q hX
    exact ψ.toEquiv.subsingleton
  have hex : ∀ q, LinearMap.ker (e (q + 1)) ≤ LinearMap.range (e q) := fun q =>
    ker_le_range_of_baseChange_self (e q) (e (q + 1)) (hR q)
  intro 𝔭 K q
  let κ := 𝔭.asIdeal.ResidueField
  let jκ := Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R κ)
  haveI : ((Scheme.Modules.pullback jκ).obj M).IsQuasicoherent := affinePullback_isQuasicoherent jκ M K₀
  obtain ⟨ψ⟩ := (hA κ).2 q
  haveI := baseChange_HSucc_subsingleton_of_exact (A := κ) P e he hpflat hbd hex q
  have h₀ : Subsingleton ((toOModulePresheaf
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R κ))
      ((Scheme.Modules.pullback jκ).obj M)).HSucc (K₀.affinePullback jκ) q) :=
    ψ.symm.toEquiv.subsingleton
  obtain ⟨χ⟩ := orderedAffineCover_positive_cohomology_equiv
    (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R κ))
    ((Scheme.Modules.pullback jκ).obj M) (K₀.affinePullback jκ) K q
  exact χ.symm.toEquiv.subsingleton

#print axioms projective_flat_fibre_HSucc_zero_of_total_aux

/-- Statement 1 of U1c: a family of flat coherent sheaves (the twists) with eventually vanishing
positive total Čech cohomology has, from one degree on, vanishing positive fibre cohomology and
degree-zero sections commuting with every scalar extension. -/
theorem projective_flat_highTwist_universalBaseChange_aux
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : ℕ → X.Modules)
    [∀ d, (M d).IsQuasicoherent] [∀ d, (M d).IsFiniteType]
    (hflat : ∀ d (U : X.Opens), IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase f (M d) U))
    (hserre : ∃ D : ℕ, ∀ d ≥ D, ∃ L : X.OrderedAffineCover, ∀ q : ℕ,
      Subsingleton ((toOModulePresheaf f (M d)).HSucc L q)) :
    ∃ m₀ : ℕ, ∀ d ≥ m₀,
      (∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (geometricSectionComparison f
          (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))
          Limits.pullback.condition (M d) ⊤)) ∧
      ∀ (𝔭 : PrimeSpectrum R)
        (K : (Limits.pullback f
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
        (q : ℕ), Subsingleton ((toOModulePresheaf
          (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
          ((Scheme.Modules.pullback (Limits.pullback.fst f
            (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj (M d))).HSucc
              K q) := by
  obtain ⟨D, hD⟩ := hserre
  refine ⟨D, fun d hd => ?_⟩
  have hfib := projective_flat_fibre_HSucc_zero_of_total_aux f (M d) (hflat d) (hD d hd)
  obtain ⟨K₀, -⟩ := projective_flat_finite_model_on_pullback_cover f (M d) (hflat d)
  refine ⟨?_, hfib⟩
  have hbc := projective_flat_H1_baseChange_aux f (M d) (hflat d)
    (fun 𝔭 => K₀.affinePullback (Limits.pullback.fst f
      (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)))
    (fun 𝔭 => hfib 𝔭 _ 0)
  exact hbc.2.2

#print axioms projective_flat_highTwist_universalBaseChange_aux

end HodgeLean.Foundations.Library.BaseChange.FlatHighTwistBaseChangeProofs
