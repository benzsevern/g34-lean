module

public import HodgeLean.Foundations.Library.Families.SmoothLift
public import HodgeLean.Foundations.Library.Families.SmoothLiftLocal
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

/-! # Unit S1-C1ab, C1a: the bodies of α and of the existence of a smooth lift

The body of `map_inf_sq_le_mul_of_smooth_aux` (α, the Tor vanishing `I P ∩ K² ⊆ I K` for a presentation
`π : P = T'[x₁, …, xₙ] → B₀` with kernel `K`) and of `exists_smooth_lift_of_smooth_aux` (W4-C1a), behind the public
wrappers in `SmoothLiftOpen.lean`.
- α, local route: Mathlib's `Algebra.Smooth.exists_span_eq_top_isStandardSmooth` covers `Spec B₀` by basic opens
  `D(s)` with `B₀[1/s]` standard smooth over `T' ⧸ I`; each `B₀[1/s]` is the reduction of a flat `T'`-algebra
  (`SmoothLiftLocal.exists_flat_lift_of_isStandardSmooth`), which gives `gᵐ u ∈ I K` for `u ∈ I P ∩ K²` and
  `π g = s` (`SmoothLiftLocal.pow_mul_mem_of_flat_lift`); together with `D(k)`, `k ∈ K`, these basic opens cover
  `Spec P`, and the inclusion of ideals glues (`Submodule.mem_of_span_eq_top_of_smul_pow_mem`).
- W4-C1a, the conormal construction: α gives, by step β (with body in `SmoothLiftProofs.lean`), a finitely generated
  `K' ⊆ K` with `K' + I P = K` and `K' ∩ I P ⊆ I K'`; then `B = P ⧸ K'` reduces to `B₀` (step c2), the map
  `I ⊗ B → B` is injective (step c3), `B` is flat by the local flatness criterion (step T1), and smooth by
  `smooth_of_flat_lift` (all with bodies in `SmoothLiftProofs.lean`).
-/

noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.SmoothLift

/-- Body of `map_inf_sq_le_mul_of_smooth` (α), by the local route of the module docstring.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(checked against source); Illusie, *Complexe cotangent et déformations I*, LNM 239 (1971),
III.2.1 (transitivity triangle; citation not checked against the text). -/
theorem map_inf_sq_le_mul_of_smooth_aux {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    {n : ℕ} (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀] [Algebra.Smooth (T' ⧸ I) B₀]
    (π : MvPolynomial (Fin n) T' →+* B₀) (hπ : Function.Surjective π)
    (hπT : ∀ t : T', π (algebraMap T' (MvPolynomial (Fin n) T') t) =
      algebraMap (T' ⧸ I) B₀ (Ideal.Quotient.mk I t)) :
    I.map (algebraMap T' (MvPolynomial (Fin n) T')) ⊓ RingHom.ker π ^ 2 ≤
      I.map (algebraMap T' (MvPolynomial (Fin n) T')) * RingHom.ker π := by
  intro u hu
  -- a cover of `Spec B₀` by standard smooth basic opens `D(s)`, `s ∈ S₀`
  obtain ⟨S₀, hS₀, hsm⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth (T' ⧸ I) B₀
  -- the inclusion is checked on the basic opens `D(g)`, `π g ∈ S₀`, and `D(k)`, `k ∈ ker π`, of `Spec P`
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _
    ({g | π g ∈ S₀} ∪ (RingHom.ker π : Set (MvPolynomial (Fin n) T'))) ?_ u ?_
  · have hle : RingHom.ker π ≤
        Ideal.span ({g | π g ∈ S₀} ∪ (RingHom.ker π : Set (MvPolynomial (Fin n) T'))) :=
      fun k hk => Ideal.subset_span (Set.mem_union_right _ hk)
    have hmap : (Ideal.span ({g | π g ∈ S₀} ∪
        (RingHom.ker π : Set (MvPolynomial (Fin n) T')))).map π = ⊤ := by
      rw [eq_top_iff, ← hS₀, Ideal.span_le]
      intro b hb
      obtain ⟨g, rfl⟩ := hπ b
      exact Ideal.mem_map_of_mem π (Ideal.subset_span (Set.mem_union_left _ hb))
    have h := Ideal.comap_map_of_surjective' π hπ
      (Ideal.span ({g | π g ∈ S₀} ∪ (RingHom.ker π : Set (MvPolynomial (Fin n) T'))))
    rw [hmap, Ideal.comap_top, sup_eq_left.mpr hle] at h
    exact h.symm
  · rintro ⟨r, hr | hr⟩
    · have : Algebra.IsStandardSmooth (T' ⧸ I) (Localization.Away (π r)) := hsm _ hr
      obtain ⟨B, _, _, q, _, hqs, hqT, hqk⟩ :=
        HodgeLean.Foundations.Library.Families.SmoothLiftLocal.exists_flat_lift_of_isStandardSmooth
          I hI (Localization.Away (π r))
      obtain ⟨m, hm⟩ :=
        HodgeLean.Foundations.Library.Families.SmoothLiftLocal.pow_mul_mem_of_flat_lift
          I hI π hπ hπT r B q hqs hqT hqk hu
      exact ⟨m, hm⟩
    · refine ⟨1, ?_⟩
      show r ^ 1 * u ∈ _
      rw [pow_one, mul_comm r u]
      exact Ideal.mul_mem_mul (Submodule.mem_inf.mp hu).1 hr

/-- Body of `exists_smooth_lift_of_smooth` (W4-C1a), assembled from α and the steps β, c2, c3, T1 and
`smooth_of_flat_lift`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(lifts of smooth schemes, affine case; checked against source). -/
theorem exists_smooth_lift_of_smooth_aux {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀] [Algebra.Smooth (T' ⧸ I) B₀] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra T' B), Algebra.Smooth T' B ∧
      Nonempty ((T' ⧸ I) ⊗[T'] B ≃ₐ[T' ⧸ I] B₀) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType (T' ⧸ I) B₀)
  let π : MvPolynomial (Fin n) T' →+* B₀ :=
    f.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk I))
  have hπ : Function.Surjective π :=
    hf.comp (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)
  have hπT : ∀ t : T', π (algebraMap T' (MvPolynomial (Fin n) T') t) =
      algebraMap (T' ⧸ I) B₀ (Ideal.Quotient.mk I t) := fun t => by
    show f (MvPolynomial.map (Ideal.Quotient.mk I) (algebraMap T' (MvPolynomial (Fin n) T') t)) = _
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
  obtain ⟨K', hfg, hsup, hinf⟩ := exists_fg_ideal_lift_of_smooth_aux I hI B₀ π hπ hπT
    (map_inf_sq_le_mul_of_smooth_aux I hI B₀ π hπ hπT)
  have : Algebra.FinitePresentation T' (MvPolynomial (Fin n) T' ⧸ K') :=
    Algebra.FinitePresentation.quotient hfg
  obtain ⟨e, -⟩ := quotient_reduction_algEquiv_aux I B₀ π hπ hπT K' hsup
  have : Module.Flat (T' ⧸ I) ((T' ⧸ I) ⊗[T'] (MvPolynomial (Fin n) T' ⧸ K')) :=
    Module.Flat.of_linearEquiv e.toLinearEquiv
  have : Module.Flat T' (MvPolynomial (Fin n) T' ⧸ K') :=
    flat_of_flat_reduction_of_injective_aux I hI _ (injective_lid_rTensor_quotient_aux I K' hinf)
  have : Algebra.Smooth (T' ⧸ I) ((T' ⧸ I) ⊗[T'] (MvPolynomial (Fin n) T' ⧸ K')) :=
    Algebra.Smooth.of_equiv e.symm
  exact ⟨MvPolynomial (Fin n) T' ⧸ K', inferInstance, inferInstance,
    smooth_of_flat_lift I hI _, ⟨e⟩⟩

end HodgeLean.Foundations.Library.Families.SmoothLift

end
