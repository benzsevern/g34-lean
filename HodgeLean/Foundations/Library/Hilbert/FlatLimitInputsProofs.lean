module
-- shake: keep-all

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Flat.Basic

/-! # Body of the homogeneous case of Stacks 053E (H-hilb U5, body V1)

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94).
Paper silent; standard source Stacks Project Tag 053C (More on Algebra, Lemma 15.26.3:
a finite graded module over a graded polynomial ring over a local ring, flat over the base, is
finitely presented), checked against source.

Filled here: a homogeneous ideal of `A[x₁, …, xₙ]` over a local ring `A` with `A`-flat quotient is
finitely generated (Stacks 053C for the cyclic module `A[x]/H`), through two public steps:
* `degreeSlice_fg_and_inf_smul`: each degree slice `H_d` is a direct summand of `P_d` (the slice of
  `P/H` is a retract of `P/H`, finite flat over a local ring, hence free; Stacks 00NZ through
  Mathlib's `Module.free_of_flat_of_isLocalRing`);
* `mem_smul_homogeneousSubmodule_of_coeff_mem`: coefficientwise membership in `I • P_d`.
With `homogenization_of_saturated` it gives Stacks 053E (`valuationRing_finitePresentation_of_flat`).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace HodgeLean.Foundations.Library.Hilbert

namespace FlatLimitInputsProofs

/-- Degree slices of a homogeneous ideal with flat quotient over a local ring: the degree-`d` part
`H_d` of `H` is a finitely generated `A`-submodule of the degree-`d` polynomials `P_d`, and
`I • P_d ∩ H_d ≤ I • H_d` for every ideal `I`. `P_d / H_d` is a retract of `P / H`, so it is finite
and flat over the local ring `A`, hence free, and `H_d` is a direct summand of `P_d`. -/
theorem degreeSlice_fg_and_inf_smul (A : Type u) [CommRing A] [IsLocalRing A] (n : ℕ)
    (H : Ideal (MvPolynomial (Fin n) A))
    (hH : ∀ p ∈ H, ∀ d, MvPolynomial.homogeneousComponent d p ∈ H)
    [Module.Flat A (MvPolynomial (Fin n) A ⧸ H)] (d : ℕ) :
    ((H.restrictScalars A).comap (MvPolynomial.homogeneousSubmodule (Fin n) A d).subtype).FG ∧
      ∀ I : Ideal A,
        I • (⊤ : Submodule A (MvPolynomial.homogeneousSubmodule (Fin n) A d)) ⊓
            (H.restrictScalars A).comap (MvPolynomial.homogeneousSubmodule (Fin n) A d).subtype ≤
          I • (H.restrictScalars A).comap
            (MvPolynomial.homogeneousSubmodule (Fin n) A d).subtype := by
  set Pd := MvPolynomial.homogeneousSubmodule (Fin n) A d with hPd
  set Hd := (H.restrictScalars A).comap Pd.subtype with hHd
  haveI : Module.Finite A Pd :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) A d)
  let comp : MvPolynomial (Fin n) A →ₗ[A] Pd :=
    (MvPolynomial.homogeneousComponent d).codRestrict Pd
      (MvPolynomial.homogeneousComponent_mem d)
  let i : (Pd ⧸ Hd) →ₗ[A] MvPolynomial (Fin n) A ⧸ H :=
    Hd.liftQ ((Ideal.Quotient.mkₐ A H).toLinearMap ∘ₗ Pd.subtype) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hx)
  let r : (MvPolynomial (Fin n) A ⧸ H) →ₗ[A] Pd ⧸ Hd :=
    ((H.restrictScalars A).liftQ (Hd.mkQ ∘ₗ comp) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hH x hx d)) ∘ₗ (Submodule.Quotient.restrictScalarsEquiv A H).symm.toLinearMap
  have hri : r ∘ₗ i = LinearMap.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    have hx : comp x = x := Subtype.ext (by
      change MvPolynomial.homogeneousComponent d (x : MvPolynomial (Fin n) A) = x
      rw [MvPolynomial.homogeneousComponent_of_mem x.2, if_pos rfl])
    change Hd.mkQ (comp x) = Hd.mkQ x
    rw [hx]
  haveI : Module.Flat A (Pd ⧸ Hd) := Module.Flat.of_retract i r hri
  haveI : Module.Free A (Pd ⧸ Hd) := Module.free_of_flat_of_isLocalRing
  obtain ⟨s, hs⟩ := Module.projective_lifting_property Hd.mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  let e : Pd →ₗ[A] Pd := LinearMap.id - s ∘ₗ Hd.mkQ
  have hs' : ∀ y, Hd.mkQ (s y) = y := fun y => LinearMap.congr_fun hs y
  have he_mem : ∀ x, e x ∈ Hd := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero]
    change Hd.mkQ (x - s (Hd.mkQ x)) = 0
    rw [map_sub, hs', sub_self]
  have he_fix : ∀ x ∈ Hd, e x = x := by
    intro x hx
    change x - s (Hd.mkQ x) = x
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Hd).mpr hx, map_zero, sub_zero]
  have hmap : (⊤ : Submodule A Pd).map e = Hd := by
    refine le_antisymm ?_ fun x hx => ⟨x, trivial, he_fix x hx⟩
    rintro _ ⟨x, -, rfl⟩
    exact he_mem x
  refine ⟨hmap ▸ (Module.Finite.fg_top).map e, fun I x hx => ?_⟩
  rw [← he_fix x hx.2, ← hmap, ← Submodule.map_smul'']
  exact Submodule.mem_map_of_mem hx.1

/-- A degree-`d` polynomial with every coefficient in `I` lies in `I • P_d`. -/
theorem mem_smul_homogeneousSubmodule_of_coeff_mem {A : Type u} [CommRing A] {n : ℕ}
    (I : Ideal A) {d : ℕ} {p : MvPolynomial (Fin n) A}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin n) A d) (hc : ∀ v, p.coeff v ∈ I) :
    p ∈ I • MvPolynomial.homogeneousSubmodule (Fin n) A d := by
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  have hmon : MvPolynomial.monomial v (p.coeff v) = p.coeff v • MvPolynomial.monomial v 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon]
  refine Submodule.smul_mem_smul (hc v) ?_
  have hdeg : v.degree = d := by
    have h := ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp)
      (MvPolynomial.mem_support_iff.mp hv)
    rw [Finsupp.degree_eq_weight_one]
    exact h
  exact (MvPolynomial.mem_homogeneousSubmodule d _).mpr
    (MvPolynomial.isHomogeneous_monomial 1 hdeg)

/-- Body of `homogeneous_ideal_fg_of_flat`: lift generators of the image of `H` in `k[x]`
(`k` the residue field, `k[x]` Noetherian) to `H`, take their homogeneous components, and compare
the spanned ideal `H'` with `H` degree by degree: `H_d ≤ H'_d + m • H_d` by flatness
(`degreeSlice_fg_and_inf_smul`), so `H_d = H'_d` by Nakayama. -/
theorem homogeneous_ideal_fg_of_flat_aux (A : Type u) [CommRing A] [IsLocalRing A] (n : ℕ)
    (H : Ideal (MvPolynomial (Fin n) A))
    (hH : ∀ p ∈ H, ∀ d, MvPolynomial.homogeneousComponent d p ∈ H)
    [Module.Flat A (MvPolynomial (Fin n) A ⧸ H)] : H.FG := by
  classical
  let φ : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) (IsLocalRing.ResidueField A) :=
    MvPolynomial.map (IsLocalRing.residue A)
  have hφ : Function.Surjective φ :=
    MvPolynomial.map_surjective _ IsLocalRing.residue_surjective
  obtain ⟨S, hSfin, hS⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (H.map φ))
  have hlift : ∀ g : S, ∃ t ∈ H, φ t = g := fun g =>
    (Ideal.mem_map_iff_of_surjective φ hφ).mp (hS ▸ Submodule.subset_span g.2)
  choose t ht hφt using hlift
  haveI : Finite S := hSfin.to_subtype
  let G : Set (MvPolynomial (Fin n) A) := ⋃ g : S,
    (((Finset.range ((t g).totalDegree + 1)).image
      fun e => MvPolynomial.homogeneousComponent e (t g) : Finset _) : Set _)
  have hGfin : G.Finite := Set.finite_iUnion fun g => Finset.finite_toSet _
  have hGmem : ∀ p ∈ G, ∃ g : S, ∃ e, MvPolynomial.homogeneousComponent e (t g) = p := by
    intro p hp
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hp
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    exact ⟨g, e, he⟩
  have hH'H : Ideal.span G ≤ H := by
    rw [Ideal.span_le]
    intro p hp
    obtain ⟨g, e, rfl⟩ := hGmem p hp
    exact hH _ (ht g) e
  have hhom : (Ideal.span G).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) A) :=
    Ideal.homogeneous_span _ G (fun p hp => by
      obtain ⟨g, e, rfl⟩ := hGmem p hp
      exact ⟨e, MvPolynomial.homogeneousComponent_mem e _⟩)
  have htH' : ∀ g : S, t g ∈ Ideal.span G := by
    intro g
    rw [← MvPolynomial.sum_homogeneousComponent (t g)]
    refine Ideal.sum_mem _ fun e he => Ideal.subset_span (Set.mem_iUnion.mpr ⟨g, ?_⟩)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  have hmapH : H.map φ ≤ (Ideal.span G).map φ := by
    rw [← hS, Submodule.span_le]
    intro g hg
    have hgt : φ (t ⟨g, hg⟩) = g := hφt ⟨g, hg⟩
    rw [← hgt]
    exact Ideal.mem_map_of_mem φ (htH' _)
  have hslice : ∀ d,
      (H.restrictScalars A).comap (MvPolynomial.homogeneousSubmodule (Fin n) A d).subtype ≤
        ((Ideal.span G).restrictScalars A).comap
          (MvPolynomial.homogeneousSubmodule (Fin n) A d).subtype := by
    intro d
    obtain ⟨hfg, hinf⟩ := degreeSlice_fg_and_inf_smul A n H hH d
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
    intro x hx
    have hxH : (x : MvPolynomial (Fin n) A) ∈ H := hx
    obtain ⟨x', hx'G, hφx'⟩ :=
      (Ideal.mem_map_iff_of_surjective φ hφ).mp (hmapH (Ideal.mem_map_of_mem φ hxH))
    have hker : (x : MvPolynomial (Fin n) A) - x' ∈
        Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin n) A)
          (IsLocalRing.maximalIdeal A) := by
      rw [← IsLocalRing.ker_residue, ← MvPolynomial.ker_map, RingHom.mem_ker, map_sub]
      change φ x - φ x' = 0
      rw [hφx', sub_self]
    let y : MvPolynomial.homogeneousSubmodule (Fin n) A d :=
      ⟨MvPolynomial.homogeneousComponent d x', MvPolynomial.homogeneousComponent_mem d x'⟩
    have hyG : MvPolynomial.homogeneousComponent d x' ∈ Ideal.span G :=
      homogeneousComponent_mem_of_mem hhom hx'G d
    have hxy : x = y + (x - y) := by abel
    rw [hxy]
    refine Submodule.add_mem_sup hyG (hinf _ ⟨?_, ?_⟩)
    · rw [SetLike.mem_coe, Submodule.mem_smul_top_iff]
      refine mem_smul_homogeneousSubmodule_of_coeff_mem _ (x - y).2 fun v => ?_
      have hcomp : ((x - y : MvPolynomial.homogeneousSubmodule (Fin n) A d) :
          MvPolynomial (Fin n) A) =
          MvPolynomial.homogeneousComponent d ((x : MvPolynomial (Fin n) A) - x') := by
        rw [map_sub, MvPolynomial.homogeneousComponent_of_mem x.2, if_pos rfl]
        rfl
      rw [hcomp, MvPolynomial.coeff_homogeneousComponent]
      split_ifs
      · exact MvPolynomial.mem_map_C_iff.mp hker v
      · exact zero_mem _
    · exact H.sub_mem hxH (hH'H hyG)
  have hHH' : H ≤ Ideal.span G := by
    intro p hp
    rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Ideal.sum_mem _ fun e _ => ?_
    exact hslice e (x := ⟨MvPolynomial.homogeneousComponent e p,
      MvPolynomial.homogeneousComponent_mem e p⟩) (hH p hp e)
  rw [le_antisymm hHH' hH'H]
  exact ⟨hGfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩

#print axioms degreeSlice_fg_and_inf_smul
#print axioms mem_smul_homogeneousSubmodule_of_coeff_mem
#print axioms homogeneous_ideal_fg_of_flat_aux

end FlatLimitInputsProofs

end HodgeLean.Foundations.Library.Hilbert
