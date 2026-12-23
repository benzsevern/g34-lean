module

public import HodgeLean.Foundations.Library.Families.SmoothLiftSteps
public import Mathlib.RingTheory.Smooth.Quotient
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-! # S1-C1ab: bodies of the C1b statement and of the smoothness step of C1a

Bodies of `smoothLift_nonempty_algEquiv`, `smooth_of_flat_lift`, and of the steps c2
(`quotient_reduction_algEquiv`), c3 (`injective_lid_rTensor_quotient`), T1
(`flat_of_flat_reduction_of_injective`) and β (`exists_fg_ideal_lift_of_smooth`) of C1a, and of the converse of α
(`map_inf_sq_le_mul_of_ideal_lift`) (`SmoothLift.lean`). Every body
here is written out; this module has no open target.
-/

noncomputable section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.SmoothLift

/-- Body of `smoothLift_nonempty_algEquiv`: lift `e` and `e.symm` by formal smoothness along the reductions
(onto, with square-zero kernel); both composites are the identity modulo the square-zero ideal, hence bijective.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(uniqueness of local lifts; checked against source); Mathlib
`Algebra.FormallySmooth.liftOfSurjective`. -/
theorem smoothLift_nonempty_algEquiv_aux {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra T' B] [Algebra T' B']
    [Algebra.Smooth T' B] [Algebra.Smooth T' B']
    (e : (T' ⧸ I) ⊗[T'] B ≃ₐ[T' ⧸ I] (T' ⧸ I) ⊗[T'] B') :
    ∃ f : B ≃ₐ[T'] B', ∀ x : B, e (1 ⊗ₜ x) = 1 ⊗ₜ f x := by
  let rB : B →ₐ[T'] (T' ⧸ I) ⊗[T'] B := Algebra.TensorProduct.includeRight
  let rB' : B' →ₐ[T'] (T' ⧸ I) ⊗[T'] B' := Algebra.TensorProduct.includeRight
  let φ : B →ₐ[T'] B' := Algebra.FormallySmooth.liftOfSurjective
    ((e.restrictScalars T').toAlgHom.comp rB) rB'
    (SmoothLiftSteps.includeRight_surjective I B') (SmoothLiftSteps.isNilpotent_ker_includeRight I hI B')
  let ψ : B' →ₐ[T'] B := Algebra.FormallySmooth.liftOfSurjective
    ((e.symm.restrictScalars T').toAlgHom.comp rB') rB
    (SmoothLiftSteps.includeRight_surjective I B) (SmoothLiftSteps.isNilpotent_ker_includeRight I hI B)
  have hφ : ∀ x, (1 : T' ⧸ I) ⊗ₜ[T'] φ x = e (1 ⊗ₜ x) := fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply ((e.restrictScalars T').toAlgHom.comp rB) rB'
      (SmoothLiftSteps.includeRight_surjective I B')
      (SmoothLiftSteps.isNilpotent_ker_includeRight I hI B') x
  have hψ : ∀ y, (1 : T' ⧸ I) ⊗ₜ[T'] ψ y = e.symm (1 ⊗ₜ y) := fun y =>
    Algebra.FormallySmooth.liftOfSurjective_apply ((e.symm.restrictScalars T').toAlgHom.comp rB') rB
      (SmoothLiftSteps.includeRight_surjective I B)
      (SmoothLiftSteps.isNilpotent_ker_includeRight I hI B) y
  have hψφ : ∀ x, (ψ.comp φ) x - x ∈ I.map (algebraMap T' B) := fun x =>
    (SmoothLiftSteps.one_tmul_eq_one_tmul_iff I B _ _).mp (by
      rw [AlgHom.comp_apply, hψ, hφ, AlgEquiv.symm_apply_apply])
  have hφψ : ∀ y, (φ.comp ψ) y - y ∈ I.map (algebraMap T' B') := fun y =>
    (SmoothLiftSteps.one_tmul_eq_one_tmul_iff I B' _ _).mp (by
      rw [AlgHom.comp_apply, hφ, hψ, AlgEquiv.apply_symm_apply])
  have bij₁ := SmoothLiftSteps.bijective_of_sub_mem I hI (ψ.comp φ) hψφ
  have bij₂ := SmoothLiftSteps.bijective_of_sub_mem I hI (φ.comp ψ) hφψ
  have hinj : Function.Injective φ := fun a b hab =>
    bij₁.1 (by rw [AlgHom.comp_apply, AlgHom.comp_apply, hab])
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨z, hz⟩ := bij₂.2 y
    exact ⟨ψ z, hz⟩
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun x => (hφ x).symm⟩

/-- Body of `smooth_of_flat_lift`: Stacks 031L (Mathlib
`Algebra.FormallySmooth.of_surjective_of_ker_eq_map_of_flat`) gives formal smoothness, with the reduction
`B ⧸ I B ≃ (T' ⧸ I) ⊗[T'] B`.
Source: Stacks Project, Tag 031L (Mathlib `Algebra.FormallySmooth.of_surjective_of_ker_eq_map_of_flat`). -/
theorem smooth_of_flat_lift_aux {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    (B : Type) [CommRing B] [Algebra T' B] [Module.Flat T' B] [Algebra.FinitePresentation T' B]
    [Algebra.Smooth (T' ⧸ I) ((T' ⧸ I) ⊗[T'] B)] : Algebra.Smooth T' B := by
  have hq : Algebra.FormallySmooth (T' ⧸ I) (B ⧸ I.map (algebraMap T' B)) :=
    Algebra.FormallySmooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm
  have hker : RingHom.ker (algebraMap T' (T' ⧸ I)) = I := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  have hfs : Algebra.FormallySmooth T' B :=
    Algebra.FormallySmooth.of_surjective_of_ker_eq_map_of_flat (R' := T' ⧸ I)
      (S' := B ⧸ I.map (algebraMap T' B)) Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
      (by rw [hker, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]) (by rw [hker]; exact hI) hq
  exact ⟨hfs, inferInstance⟩

/-- Body of `quotient_reduction_algEquiv` (c2): `(T' ⧸ I) ⊗[T'] (P ⧸ K') ≃ (P ⧸ K') ⧸ I (P ⧸ K')
≃ P ⧸ (K' + I P) = P ⧸ ker π ≃ B₀`, linear over `T' ⧸ I` by the structure-map identity `hπT`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(checked against source); Mathlib `Algebra.TensorProduct.quotIdealMapEquivQuotTensor`,
`DoubleQuot.quotQuotEquivQuotSup`, `RingHom.quotientKerEquivOfSurjective`. -/
theorem quotient_reduction_algEquiv_aux {T' : Type} [CommRing T'] (I : Ideal T')
    {P : Type} [CommRing P] [Algebra T' P] (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀]
    (π : P →+* B₀) (hπ : Function.Surjective π)
    (hπT : ∀ t : T', π (algebraMap T' P t) = algebraMap (T' ⧸ I) B₀ (Ideal.Quotient.mk I t))
    (K' : Ideal P) (hK' : K' ⊔ I.map (algebraMap T' P) = RingHom.ker π) :
    ∃ e : (T' ⧸ I) ⊗[T'] (P ⧸ K') ≃ₐ[T' ⧸ I] B₀,
      ∀ p : P, e (1 ⊗ₜ Ideal.Quotient.mk K' p) = π p := by
  have hmap : I.map (algebraMap T' (P ⧸ K')) =
      (I.map (algebraMap T' P)).map (Ideal.Quotient.mk K') := by
    rw [Ideal.map_map]
    rfl
  let ψ : (P ⧸ K') ⧸ I.map (algebraMap T' (P ⧸ K')) ≃+* B₀ :=
    (Ideal.quotEquivOfEq hmap).trans
      ((DoubleQuot.quotQuotEquivQuotSup K' (I.map (algebraMap T' P))).trans
        ((Ideal.quotEquivOfEq hK').trans (RingHom.quotientKerEquivOfSurjective hπ)))
  let φ : (T' ⧸ I) ⊗[T'] (P ⧸ K') ≃+* B₀ :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (P ⧸ K') I).symm.toRingEquiv.trans ψ
  have hφ : ∀ p : P, φ (1 ⊗ₜ Ideal.Quotient.mk K' p) = π p := by
    intro p
    show ψ ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor (P ⧸ K') I).symm
      (1 ⊗ₜ Ideal.Quotient.mk K' p)) = π p
    rw [← Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk (P ⧸ K') I
      (Ideal.Quotient.mk K' p), AlgEquiv.symm_apply_apply]
    rfl
  have hcomm : ∀ x : T' ⧸ I,
      φ (algebraMap (T' ⧸ I) ((T' ⧸ I) ⊗[T'] (P ⧸ K')) x) = algebraMap (T' ⧸ I) B₀ x := by
    intro x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : algebraMap (T' ⧸ I) ((T' ⧸ I) ⊗[T'] (P ⧸ K')) (Ideal.Quotient.mk I t) =
        1 ⊗ₜ Ideal.Quotient.mk K' (algebraMap T' P t) :=
      Algebra.TensorProduct.tmul_one_eq_one_tmul t
    rw [h1, hφ, hπT]
  exact ⟨AlgEquiv.ofRingEquiv (f := φ) hcomm, hφ⟩

/-- Body of `injective_lid_rTensor_quotient` (c3): tensor `0 → K' → P → P ⧸ K' → 0` with `I`; `I ⊗ P → P` is
injective (`P` flat) with image `I P`, the image of `I ⊗ K'` is `I K'`, so an element of `I ⊗ (P ⧸ K')` killed in
`P ⧸ K'` comes from `K' ∩ I P ⊆ I K'`, that is from `I ⊗ K'`, and is zero. Source: Stacks Project, Tag 051C (the
condition `Tor₁(R ⧸ I, M) = 0` as injectivity of `I ⊗ M → M`; citation not checked against the text); Mathlib
`lTensor_exact`, `Ideal.subtype_rTensor_range`. -/
theorem injective_lid_rTensor_quotient_aux {T' : Type} [CommRing T'] (I : Ideal T')
    {P : Type} [CommRing P] [Algebra T' P] [Module.Flat T' P] (K' : Ideal P)
    (hK' : K' ⊓ I.map (algebraMap T' P) ≤ I.map (algebraMap T' P) * K') :
    Function.Injective ((TensorProduct.lid T' (P ⧸ K')).comp (I.subtype.rTensor (P ⧸ K'))) := by
  let gP : I ⊗[T'] P →ₗ[T'] P := (TensorProduct.lid T' P).comp (I.subtype.rTensor P)
  have hgP_inj : Function.Injective gP :=
    (TensorProduct.lid T' P).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective)
  let q : P →ₗ[T'] P ⧸ K' := (Ideal.Quotient.mkₐ T' K').toLinearMap
  let ι : K'.restrictScalars T' →ₗ[T'] P := (K'.restrictScalars T').subtype
  have hexact : Function.Exact ι q := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    ext x
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective T' K'
  have hex2 : Function.Exact (ι.lTensor I) (q.lTensor I) := lTensor_exact (↥I) hexact hq
  have hsurj : Function.Surjective (q.lTensor I) := LinearMap.lTensor_surjective (↥I) hq
  have hcomm : ∀ w : I ⊗[T'] P,
      ((TensorProduct.lid T' (P ⧸ K')).comp (I.subtype.rTensor (P ⧸ K'))) (q.lTensor I w) =
        q (gP w) := by
    intro w
    induction w with
    | tmul i p =>
      simp only [gP, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, Submodule.subtype_apply, map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hrange : ∀ x ∈ I.map (algebraMap T' P) * K', x ∈ LinearMap.range (gP ∘ₗ ι.lTensor I) := by
    intro x hx
    refine Submodule.mul_induction_on (C := fun x => x ∈ LinearMap.range (gP ∘ₗ ι.lTensor I)) hx
      ?_ ?_
    · intro m hm n hn
      have hm' : m ∈ I • (⊤ : Submodule T' P) := by
        rw [Ideal.smul_top_eq_map]
        exact hm
      refine Submodule.smul_induction_on
        (p := fun m => m * n ∈ LinearMap.range (gP ∘ₗ ι.lTensor I)) hm' ?_ ?_
      · intro r hr p _
        refine ⟨(⟨r, hr⟩ : I) ⊗ₜ (⟨p * n, K'.mul_mem_left p hn⟩ : K'.restrictScalars T'), ?_⟩
        simp only [gP, ι, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          LinearEquiv.coe_coe, TensorProduct.lid_tmul, Submodule.subtype_apply, smul_mul_assoc]
      · intro a b ha hb
        rw [add_mul]
        exact add_mem ha hb
    · intro a b ha hb
      exact add_mem ha hb
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨w, rfl⟩ := hsurj z
  have h1 : q (gP w) = 0 := by
    rw [← hcomm]
    exact hz
  have h2 : gP w ∈ K' := Ideal.Quotient.eq_zero_iff_mem.mp h1
  have h3 : gP w ∈ I.map (algebraMap T' P) := by
    have h4 : gP w ∈ LinearMap.range ((TensorProduct.lid T' P).comp (I.subtype.rTensor P)) :=
      ⟨w, rfl⟩
    rw [Ideal.subtype_rTensor_range, Ideal.smul_top_eq_map] at h4
    exact h4
  obtain ⟨v, hv⟩ := hrange _ (hK' ⟨h2, h3⟩)
  have hw : w = ι.lTensor I v := hgP_inj hv.symm
  rw [hw]
  exact (hex2 _).mpr ⟨v, rfl⟩

/-- Body of `flat_of_flat_reduction_of_injective` (T1). By the ideal criterion it is enough that `J ⊗ M → T' ⊗ M`
is injective for every ideal `J`. Let `J̄ = J (T' ⧸ I)` and `K₀ = J ∩ I`, the kernel of `J → J̄`. An element of
`J ⊗ M` killed in `T' ⊗ M` is killed in `J̄ ⊗ M` (`J̄ ⊆ T' ⧸ I` stays injective after `⊗ M`, both being killed by
`I`), so it comes from `K₀ ⊗ M` (right exactness); its image in `I ⊗ M` is killed in `T' ⊗ M`, hence zero by
`hinj`, and `K₀ ⊗ M → I ⊗ M` is injective (`K₀ ⊆ I`, both killed by `I` as `I² = 0`). Source: Stacks Project, Tag
051C (local flatness criterion for a nilpotent ideal; citation not checked against the text); Mathlib
`Module.Flat.iff_rTensor_injective'`, `rTensor_exact`. -/
theorem flat_of_flat_reduction_of_injective_aux {T' : Type} [CommRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) (M : Type) [AddCommGroup M] [Module T' M]
    [Module.Flat (T' ⧸ I) ((T' ⧸ I) ⊗[T'] M)]
    (hinj : Function.Injective ((TensorProduct.lid T' M).comp (I.subtype.rTensor M))) :
    Module.Flat T' M := by
  have hinjI : Function.Injective (I.subtype.rTensor M) := fun a b h =>
    hinj (congrArg (TensorProduct.lid T' M) h)
  have hII : ∀ a ∈ I, ∀ b ∈ I, a * b = 0 := fun a ha b hb => by
    have h : a * b ∈ I ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul ha hb
    rw [hI] at h
    exact (Submodule.mem_bot T').mp h
  rw [Module.Flat.iff_rTensor_injective']
  intro J
  let mkL : T' →ₗ[T'] T' ⧸ I := (Ideal.Quotient.mkₐ T' I).toLinearMap
  let Jbar : Submodule T' (T' ⧸ I) := (J.map (Ideal.Quotient.mk I)).restrictScalars T'
  let p : J →ₗ[T'] Jbar := (mkL.comp J.subtype).codRestrict Jbar
    (fun j => Ideal.mem_map_of_mem (Ideal.Quotient.mk I) j.2)
  have hp : Function.Surjective p := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let K₀ : Submodule T' J := LinearMap.ker p
  have hK₀I : ∀ k : K₀, ((k : J) : T') ∈ I := fun k => by
    have h : p (k : J) = 0 := LinearMap.mem_ker.mp k.2
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h)
  let κ : K₀ →ₗ[T'] I := (J.subtype.comp K₀.subtype).codRestrict I hK₀I
  have hexact : Function.Exact (K₀.subtype.rTensor M) (p.rTensor M) :=
    rTensor_exact M (LinearMap.exact_subtype_ker_map p) hp
  have hcommA : (Jbar.subtype.rTensor M).comp (p.rTensor M) =
      (mkL.rTensor M).comp (J.subtype.rTensor M) := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
    rfl
  have hcommB : (I.subtype.rTensor M).comp (κ.rTensor M) =
      (J.subtype.rTensor M).comp (K₀.subtype.rTensor M) := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
    rfl
  have htorQ : Module.IsTorsionBySet T' (T' ⧸ I) I := fun y a => by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr a.2, zero_mul]
  have htorJ : Module.IsTorsionBySet T' Jbar I := fun y a => by
    apply Subtype.ext
    exact htorQ (x := (y : T' ⧸ I)) (a := a)
  have htorK : Module.IsTorsionBySet T' K₀ I := fun k a => by
    apply Subtype.ext
    apply Subtype.ext
    exact hII a a.2 _ (hK₀I k)
  have htorI : Module.IsTorsionBySet T' I I := fun k a => by
    apply Subtype.ext
    exact hII a a.2 _ k.2
  have hA : Function.Injective (Jbar.subtype.rTensor M) :=
    SmoothLiftSteps.rTensor_injective_of_isTorsionBySet I M htorJ htorQ Jbar.subtype
      Subtype.val_injective
  have hB : Function.Injective (κ.rTensor M) :=
    SmoothLiftSteps.rTensor_injective_of_isTorsionBySet I M htorK htorI κ
      (fun a b h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h'))
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hz1 : (p.rTensor M) z = 0 := by
    apply hA
    have h := LinearMap.congr_fun hcommA z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero] at h
    rw [h, map_zero]
  obtain ⟨w, rfl⟩ := (hexact z).mp hz1
  have hw1 : (κ.rTensor M) w = 0 := by
    apply hinjI
    have h := LinearMap.congr_fun hcommB w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz] at h
    rw [h, map_zero]
  have hw : w = 0 := hB (hw1.trans (map_zero _).symm)
  rw [hw, map_zero]

/-- Body of `exists_fg_ideal_lift_of_smooth` (β). Write `P = T'[x₁, …, xₙ]`, `K = ker π`, `J` the kernel of the
reduced presentation `(T' ⧸ I)[x₁, …, xₙ] → B₀`. Formal smoothness gives a section `σ` of
`(T' ⧸ I)[x] ⧸ J² → B₀`; lift `σ ∘ π` on the variables to `φ : P → P ⧸ K²`. Then `φ` agrees with the quotient map
on `I P`, so `N = ker φ` has `N + I P = K` and, by `hα`, `N ∩ I P ⊆ I N`; lifting finitely many generators of `J`
into `N` gives `K'`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(checked against source); Mathlib `Algebra.FormallySmooth.liftOfSurjective`,
`Algebra.FinitePresentation.ker_fg_of_mvPolynomial`. -/
theorem exists_fg_ideal_lift_of_smooth_aux {T' : Type} [CommRing T'] (I : Ideal T') (hI : I ^ 2 = ⊥)
    {n : ℕ} (B₀ : Type) [CommRing B₀] [Algebra (T' ⧸ I) B₀] [Algebra.Smooth (T' ⧸ I) B₀]
    (π : MvPolynomial (Fin n) T' →+* B₀) (hπ : Function.Surjective π)
    (hπT : ∀ t : T', π (algebraMap T' (MvPolynomial (Fin n) T') t) =
      algebraMap (T' ⧸ I) B₀ (Ideal.Quotient.mk I t))
    (hα : I.map (algebraMap T' (MvPolynomial (Fin n) T')) ⊓ RingHom.ker π ^ 2 ≤
      I.map (algebraMap T' (MvPolynomial (Fin n) T')) * RingHom.ker π) :
    ∃ K' : Ideal (MvPolynomial (Fin n) T'), K'.FG ∧
      K' ⊔ I.map (algebraMap T' (MvPolynomial (Fin n) T')) = RingHom.ker π ∧
      K' ⊓ I.map (algebraMap T' (MvPolynomial (Fin n) T')) ≤
        I.map (algebraMap T' (MvPolynomial (Fin n) T')) * K' := by
  set IP := I.map (algebraMap T' (MvPolynomial (Fin n) T')) with hIP
  set K := RingHom.ker π with hK
  have hIPK : IP ≤ K := by
    rw [hIP, Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap, hK, RingHom.mem_ker, hπT, Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
  have hIPsq : IP * IP = ⊥ := by
    rw [hIP, ← Ideal.map_mul, ← pow_two, hI, Ideal.map_bot]
  -- the reduction `μ : T'[x] → (T' ⧸ I)[x]` and the presentation `f : (T' ⧸ I)[x] → B₀`
  let μ : MvPolynomial (Fin n) T' →+* MvPolynomial (Fin n) (T' ⧸ I) :=
    MvPolynomial.map (Ideal.Quotient.mk I)
  have hμ : Function.Surjective μ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hkerμ : RingHom.ker μ = IP := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, hIP, MvPolynomial.algebraMap_eq]
  let f : MvPolynomial (Fin n) (T' ⧸ I) →ₐ[T' ⧸ I] B₀ :=
    MvPolynomial.aeval fun i => π (MvPolynomial.X i)
  have hfμ : (f.toRingHom).comp μ = π := by
    refine MvPolynomial.ringHom_ext (fun t => ?_) (fun i => ?_)
    · show MvPolynomial.aeval _ (MvPolynomial.map (Ideal.Quotient.mk I) (MvPolynomial.C t)) = _
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, ← hπT, MvPolynomial.algebraMap_eq]
    · show MvPolynomial.aeval _ (MvPolynomial.map (Ideal.Quotient.mk I) (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
  have hfμ' : ∀ p, f (μ p) = π p := fun p => RingHom.congr_fun hfμ p
  have hf : Function.Surjective f := fun b => by
    obtain ⟨p, rfl⟩ := hπ b
    exact ⟨μ p, hfμ' p⟩
  set J := RingHom.ker f.toRingHom with hJdef
  have hKJ : K = J.comap μ := by
    rw [hK, hJdef, RingHom.comap_ker, hfμ]
  have hJ : J = K.map μ := by
    rw [hKJ, Ideal.map_comap_of_surjective μ hμ]
  -- a section `σ : B₀ → (T' ⧸ I)[x] ⧸ J ^ 2`, by formal smoothness
  let g : (MvPolynomial (Fin n) (T' ⧸ I) ⧸ J ^ 2) →ₐ[T' ⧸ I] B₀ :=
    Ideal.Quotient.liftₐ (J ^ 2) f fun a ha =>
      RingHom.mem_ker.mp (Ideal.pow_le_self two_ne_zero ha)
  have hgmk : ∀ p, g (Ideal.Quotient.mk (J ^ 2) p) = f p := fun p => rfl
  have hg : Function.Surjective g := fun b => by
    obtain ⟨p, rfl⟩ := hf b
    exact ⟨Ideal.Quotient.mk _ p, hgmk p⟩
  have hgker : RingHom.ker (g : (MvPolynomial (Fin n) (T' ⧸ I) ⧸ J ^ 2) →+* B₀) ≤
      J.map (Ideal.Quotient.mk (J ^ 2)) := by
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hp : f p = 0 := (hgmk p).symm.trans (RingHom.mem_ker.mp hx)
    exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hp)
  have hnil : IsNilpotent (RingHom.ker (g : (MvPolynomial (Fin n) (T' ⧸ I) ⧸ J ^ 2) →+* B₀)) := by
    refine ⟨2, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    refine (Ideal.pow_right_mono hgker 2).trans ?_
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  let σ : B₀ →ₐ[T' ⧸ I] (MvPolynomial (Fin n) (T' ⧸ I) ⧸ J ^ 2) :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (T' ⧸ I) B₀) g hg hnil
  have hσ : ∀ b, g (σ b) = b := fun b =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (T' ⧸ I) B₀) g hg hnil b
  -- the comparison `ρ : T'[x] ⧸ K ^ 2 → (T' ⧸ I)[x] ⧸ J ^ 2`
  have hKJ2 : K ^ 2 ≤ (J ^ 2).comap μ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, ← hJ]
  let ρ : (MvPolynomial (Fin n) T' ⧸ K ^ 2) →+* (MvPolynomial (Fin n) (T' ⧸ I) ⧸ J ^ 2) :=
    Ideal.quotientMap (J ^ 2) μ hKJ2
  have hρ : ∀ p, ρ (Ideal.Quotient.mk (K ^ 2) p) = Ideal.Quotient.mk (J ^ 2) (μ p) :=
    fun p => Ideal.quotientMap_mk
  have hρs : Function.Surjective ρ := fun y => by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, rfl⟩ := hμ q
    exact ⟨Ideal.Quotient.mk _ p, hρ p⟩
  -- the lift `φ : T'[x] → T'[x] ⧸ K ^ 2`, `x i ↦` a lift of `σ (π (x i))`
  choose e he using fun i : Fin n => hρs (σ (π (MvPolynomial.X i)))
  let φ : MvPolynomial (Fin n) T' →ₐ[T'] (MvPolynomial (Fin n) T' ⧸ K ^ 2) := MvPolynomial.aeval e
  have hφ : ∀ p, ρ (φ p) = σ (π p) := by
    have h : ρ.comp φ.toRingHom = (σ.toRingHom).comp π := by
      refine MvPolynomial.ringHom_ext (fun t => ?_) (fun i => ?_)
      · show ρ (MvPolynomial.aeval e (MvPolynomial.C t)) = σ (π (MvPolynomial.C t))
        rw [MvPolynomial.aeval_C, ← Ideal.Quotient.mk_algebraMap, hρ, ← MvPolynomial.algebraMap_eq,
          hπT, AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap]
        congr 1
        show MvPolynomial.map (Ideal.Quotient.mk I) (MvPolynomial.C t) = _
        rw [MvPolynomial.map_C, MvPolynomial.algebraMap_eq]
      · show ρ (MvPolynomial.aeval e (MvPolynomial.X i)) = σ (π (MvPolynomial.X i))
        rw [MvPolynomial.aeval_X, he]
    exact fun p => RingHom.congr_fun h p
  have hgφ : ∀ p, g (ρ (φ p)) = π p := fun p => by rw [hφ, hσ]
  have hgρ : ∀ p, g (ρ (Ideal.Quotient.mk (K ^ 2) p)) = π p := fun p => by
    rw [hρ, hgmk, hfμ']
  -- the ideal `N = ker φ`
  set N := RingHom.ker φ with hN
  have hNK : N ≤ K := fun p hp => by
    rw [hK, RingHom.mem_ker, ← hgφ p, RingHom.mem_ker.mp hp, map_zero, map_zero]
  have hdiff : ∀ r, ∃ k ∈ K, φ r = Ideal.Quotient.mk (K ^ 2) r + Ideal.Quotient.mk (K ^ 2) k :=
    fun r => by
      obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective (I := K ^ 2) (φ r)
      refine ⟨r' - r, ?_, ?_⟩
      · rw [hK, RingHom.mem_ker, map_sub, ← hgρ r', hr', hgφ, sub_self]
      · rw [map_sub, hr', add_sub_cancel]
  have hKL : ∀ q ∈ IP, φ q = Ideal.Quotient.mk (K ^ 2) q := by
    let ψ : MvPolynomial (Fin n) T' →ₗ[T'] (MvPolynomial (Fin n) T' ⧸ K ^ 2) :=
      φ.toLinearMap - (Ideal.Quotient.mkₐ T' (K ^ 2)).toLinearMap
    have hψ : ∀ r, ψ r = φ r - Ideal.Quotient.mk (K ^ 2) r := fun r => rfl
    have hle : (I • ⊤ : Submodule T' (MvPolynomial (Fin n) T')) ≤ LinearMap.ker ψ := by
      refine Submodule.smul_le.mpr fun t ht r _ => ?_
      obtain ⟨k, hk, hr⟩ := hdiff r
      rw [LinearMap.mem_ker, LinearMap.map_smul, hψ, hr, add_sub_cancel_left, Algebra.smul_def,
        ← Ideal.Quotient.mk_algebraMap, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
      exact Ideal.mul_mem_mul (hIPK (Ideal.mem_map_of_mem _ ht)) hk
    intro q hq
    have hq' : q ∈ (I • ⊤ : Submodule T' (MvPolynomial (Fin n) T')) := by
      rw [Ideal.smul_top_eq_map]; exact hq
    exact sub_eq_zero.mp ((hψ q).symm.trans (LinearMap.mem_ker.mp (hle hq')))
  have hsup : N ⊔ IP = K := by
    refine le_antisymm (sup_le hNK hIPK) fun k hk => ?_
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := K ^ 2) (φ k)
    have h1 : Ideal.Quotient.mk (J ^ 2) (μ r) = 0 := by
      rw [← hρ, hr, hφ, RingHom.mem_ker.mp hk, map_zero]
    have h2 : μ r ∈ (K ^ 2).map μ := by
      rw [Ideal.map_pow, ← hJ]; exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    obtain ⟨s, hs, hsr⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).mp h2
    have hq : r - s ∈ IP := by rw [← hkerμ, RingHom.mem_ker, map_sub, hsr, sub_self]
    have hφq : φ (r - s) = φ k := by
      rw [hKL _ hq, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hs, sub_zero, hr]
    have hn : k - (r - s) ∈ N := by rw [hN, RingHom.mem_ker, map_sub, hφq, sub_self]
    exact Submodule.mem_sup.mpr ⟨_, hn, _, hq, sub_add_cancel _ _⟩
  have hinf : N ⊓ IP ≤ IP * N := fun p hp => by
    obtain ⟨hpN, hpIP⟩ := Submodule.mem_inf.mp hp
    have h2 : p ∈ K ^ 2 := Ideal.Quotient.eq_zero_iff_mem.mp
      ((hKL p hpIP).symm.trans (RingHom.mem_ker.mp hpN))
    have h3 := hα (Submodule.mem_inf.mpr ⟨hpIP, h2⟩)
    have hIPK2 : IP * K = IP * N := by rw [← hsup, Ideal.mul_sup, hIPsq, sup_bot_eq]
    rw [hIPK2] at h3
    exact h3
  -- finitely many generators: lift generators of `J` into `N`
  obtain ⟨s, hs⟩ := Algebra.FinitePresentation.ker_fg_of_mvPolynomial f hf
  have hlift : ∀ j, ∃ m, j ∈ J → m ∈ N ∧ μ m = j := fun j => by
    by_cases hj : j ∈ J
    · rw [hJ] at hj
      obtain ⟨k, hk, rfl⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).mp hj
      rw [← hsup] at hk
      obtain ⟨m, hm, q, hq, rfl⟩ := Submodule.mem_sup.mp hk
      have hq0 : μ q = 0 := by rw [← RingHom.mem_ker, hkerμ]; exact hq
      exact ⟨m, fun _ => ⟨hm, by rw [map_add, hq0, add_zero]⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose L hL using hlift
  have hsJ : ∀ j ∈ (s : Set (MvPolynomial (Fin n) (T' ⧸ I))), j ∈ J := fun j hj => by
    rw [hJdef, ← hs]; exact Submodule.subset_span hj
  have hK'N : Ideal.span (L '' s) ≤ N :=
    Ideal.span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact (hL j (hsJ j hj)).1)
  have hmapK' : (Ideal.span (L '' s)).map μ = J := by
    rw [Ideal.map_span, ← Set.image_comp,
      Set.image_congr (f := ⇑μ ∘ L) (g := id) (fun j hj => (hL j (hsJ j hj)).2),
      Set.image_id, hJdef, ← hs]
  have hsup' : Ideal.span (L '' s) ⊔ IP = K := by
    refine le_antisymm (sup_le (hK'N.trans hNK) hIPK) fun k hk => ?_
    have h1 : μ k ∈ (Ideal.span (L '' s)).map μ := by
      rw [hmapK', hJ]; exact Ideal.mem_map_of_mem μ hk
    obtain ⟨k', hk', hkk⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).mp h1
    have hq : k - k' ∈ IP := by rw [← hkerμ, RingHom.mem_ker, map_sub, hkk, sub_self]
    exact Submodule.mem_sup.mpr ⟨k', hk', k - k', hq, add_sub_cancel _ _⟩
  have hIPK' : IP * K = IP * Ideal.span (L '' s) := by
    rw [← hsup', Ideal.mul_sup, hIPsq, sup_bot_eq]
  have hfg : (Ideal.span (L '' s)).FG := by
    classical
    exact ⟨s.image L, by rw [Finset.coe_image]⟩
  refine ⟨Ideal.span (L '' s), hfg, hsup', ?_⟩
  calc Ideal.span (L '' s) ⊓ IP ≤ N ⊓ IP := inf_le_inf_right _ hK'N
    _ ≤ IP * N := hinf
    _ ≤ IP * K := Ideal.mul_mono_right hNK
    _ = IP * Ideal.span (L '' s) := hIPK'

/-- Body of `map_inf_sq_le_mul_of_ideal_lift`: `(ker π)² = (K' + I P)² ⊆ K'` since `(I P)² = 0`, so
`I P ∩ (ker π)² ⊆ K' ∩ I P ⊆ I K' ⊆ I ker π`.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision (2021), Prop. 2.1.2.2
(checked against source). -/
theorem map_inf_sq_le_mul_of_ideal_lift_aux {T' : Type} [CommRing T'] (I : Ideal T')
    (hI : I ^ 2 = ⊥) {n : ℕ} {B₀ : Type} [CommRing B₀] (π : MvPolynomial (Fin n) T' →+* B₀)
    (K' : Ideal (MvPolynomial (Fin n) T'))
    (hsup : K' ⊔ I.map (algebraMap T' (MvPolynomial (Fin n) T')) = RingHom.ker π)
    (hinf : K' ⊓ I.map (algebraMap T' (MvPolynomial (Fin n) T')) ≤
      I.map (algebraMap T' (MvPolynomial (Fin n) T')) * K') :
    I.map (algebraMap T' (MvPolynomial (Fin n) T')) ⊓ RingHom.ker π ^ 2 ≤
      I.map (algebraMap T' (MvPolynomial (Fin n) T')) * RingHom.ker π := by
  have hIPsq : I.map (algebraMap T' (MvPolynomial (Fin n) T')) *
      I.map (algebraMap T' (MvPolynomial (Fin n) T')) = ⊥ := by
    rw [← Ideal.map_mul, ← pow_two, hI, Ideal.map_bot]
  have hK2 : RingHom.ker π ^ 2 ≤ K' := by
    rw [← hsup, pow_two, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, hIPsq]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right bot_le)
  calc I.map (algebraMap T' (MvPolynomial (Fin n) T')) ⊓ RingHom.ker π ^ 2
      ≤ K' ⊓ I.map (algebraMap T' (MvPolynomial (Fin n) T')) :=
        le_inf (inf_le_right.trans hK2) inf_le_left
    _ ≤ I.map (algebraMap T' (MvPolynomial (Fin n) T')) * K' := hinf
    _ ≤ I.map (algebraMap T' (MvPolynomial (Fin n) T')) * RingHom.ker π :=
        Ideal.mul_mono_right (hsup ▸ le_sup_left)

end HodgeLean.Foundations.Library.Families.SmoothLift

end
