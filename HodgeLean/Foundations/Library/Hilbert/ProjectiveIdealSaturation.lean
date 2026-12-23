module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedDefs

/-! # Ideal sheaves on `ℙᴺ × Spec A` and saturations of homogeneous ideals

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94).
Paper silent; standard source Hartshorne, Algebraic Geometry (GTM 52, 1977), Ch. II,
Prop. 5.9 and Ex. 5.10 (closed subschemes of `Proj S` and saturated homogeneous ideals), Stacks
Project Tag 01ZC; citation not checked against the text.

The bridge from `IdealSheafData` on `ℙᴺ × S` (`S` affine) to homogeneous ideals of
`Γ(S, ⊤)[x₀, …, x_N]`, through main's chart presentation `ProjectiveGradedPresents`. Write
`Sat_i(I)` for the homogeneous elements `f` with `xᵢ^k f ∈ I` for some `k`.

* `projectiveGradedPresents_saturation_iff_of_eq`: two homogeneous ideals presenting the same
  ideal sheaf have the same `Sat_i` for every `i` (the two presenting isomorphisms agree, since
  both have the same projections);
* `projectiveGradedPresents_eq_of_saturation_iff`: conversely, ideal sheaves presented by ideals
  with the same `Sat_i` for every `i` are equal (every section on a standard chart is a ratio
  `f / xᵢ^d`, and the standard charts cover);
* `exists_pow_mul_mem_of_saturation_imp`: for a finitely generated homogeneous `I` over any
  commutative ring, `Sat_i(I) ⊆ Sat_i(I')` for every `i` gives one `m` with `xᵢ^m I ⊆ I'` for all `i`;
* `saturation_iff_of_exists_pow_mul_mem`: the converse, without finiteness;
* `projectiveGradedPresents_eq_iff_exists_pow_mul_mem`: for finitely generated presenting ideals,
  equal ideal sheaves iff `xᵢ^m I ⊆ I'` and `xᵢ^m I' ⊆ I` for one `m` and every `i`.

Scope: no existence of presentations beyond main's
`projectiveFlattening_existsGradedPresentation` (Noetherian `S`), and no base change of a
presentation along `Spec A' ⟶ S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveIdealSaturation

/-- Membership `x^k f ∈ I` persists to larger powers of `x`. -/
theorem pow_mul_mem_of_le {A : Type*} [CommRing A] {I : Ideal A} {x f : A} {k m : ℕ}
    (hkm : k ≤ m) (h : x ^ k * f ∈ I) : x ^ m * f ∈ I := by
  have e : x ^ m * f = x ^ (m - k) * (x ^ k * f) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkm]
  rw [e]
  exact I.mul_mem_left _ h

/-- Every section of `𝒪` on the standard chart `D₊(xᵢ)` of `Proj A[x₀, …, x_N]` is a ratio
`f / xᵢ^d` of a homogeneous `f` of degree `d`. -/
theorem exists_homogeneousRatioSection_eq (R : Type) [CommRing R] (n : ℕ) (i : Fin (n + 1))
    (s : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R),
      ProjSpace.standardOpen R n i)) :
    ∃ (d : ℕ) (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d),
      ProjSpace.homogeneousRatioSection R n d f i = s := by
  let E := Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
    (MvPolynomial.X i) (ProjSpace.X_mem_one R n i) Nat.one_pos
  obtain ⟨d, a, ha, hx⟩ := HomogeneousLocalization.Away.mk_surjective
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i) (E.inv s)
  refine ⟨d, ⟨a, by simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using ha⟩, ?_⟩
  have h1 : E.hom (E.inv s) = s := E.inv_hom_id_apply s
  rw [← hx] at h1
  exact h1

end ProjectiveIdealSaturation

/-- Two homogeneous ideals presenting the same ideal sheaf on `ℙᴺ × S` (`S` affine) have the same
`xᵢ`-saturation on homogeneous elements, for every coordinate `xᵢ`.
Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Ch. II, Prop. 5.9 and Ex. 5.10 (a closed
subscheme of `Proj S` determines the saturation of its homogeneous ideal); Stacks Project,
Tag 01ZC; citation not checked against the text. -/
theorem projectiveGradedPresents_saturation_iff_of_eq (n : ℕ) {S : Over (Spec ↧ℂ)}
    [IsAffine S.left] {I I' : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤))}
    {J : (Product (degreeProjectiveSpace n) S).IdealSheafData}
    (hI : ProjectiveGradedPresents n I J) (hI' : ProjectiveGradedPresents n I' J)
    (i : Fin (n + 1)) (d : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d) :
    (∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I) ↔
      ∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I' := by
  letI : Algebra ℂ Γ(S.left, ⊤) := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  obtain ⟨-, e, hfst, hsnd, hmem⟩ := hI
  obtain ⟨-, e', hfst', hsnd', hmem'⟩ := hI'
  have he : e.hom = e'.hom := pullback.hom_ext (hfst.trans hfst'.symm) (hsnd.trans hsnd'.symm)
  have h' := hmem' i d f
  rw [← he] at h'
  exact (hmem i d f).symm.trans h'

/-- Ideal sheaves on `ℙᴺ × S` (`S` affine) presented by homogeneous ideals with the same
`xᵢ`-saturations on homogeneous elements, for every coordinate `xᵢ`, are equal. Source: Hartshorne,
Algebraic Geometry (GTM 52, 1977), Ch. II, Prop. 5.9 and Ex. 5.10 (the ideal sheaf of a homogeneous
ideal depends only on its saturation); Stacks Project, Tag 01ZC; citation not checked against the
text. -/
theorem projectiveGradedPresents_eq_of_saturation_iff (n : ℕ) {S : Over (Spec ↧ℂ)}
    [IsAffine S.left] {I I' : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤))}
    {J J' : (Product (degreeProjectiveSpace n) S).IdealSheafData}
    (hI : ProjectiveGradedPresents n I J) (hI' : ProjectiveGradedPresents n I' J')
    (h : ∀ (i : Fin (n + 1)) (d : ℕ)
      (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d),
      (∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I) ↔
        ∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I') :
    J = J' := by
  letI : Algebra ℂ Γ(S.left, ⊤) := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  obtain ⟨-, e, hfst, hsnd, hmem⟩ := hI
  obtain ⟨-, e', hfst', hsnd', hmem'⟩ := hI'
  have he : e.hom = e'.hom := pullback.hom_ext (hfst.trans hfst'.symm) (hsnd.trans hsnd'.symm)
  let R := Γ(S.left, ⊤)
  let U : Fin (n + 1) → (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).affineOpens :=
    fun i => ⟨ProjSpace.standardOpen R n i,
      Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R n i) Nat.one_pos⟩
  have hU : ⨆ i, (U i).1 = ⊤ := by
    apply top_unique
    rw [← ProjSpace.iSup_twistingCover R n]
    exact iSup_le (fun i => le_iSup (fun j => (U j).1) i.down)
  have hcomap : J.comap e.hom = J'.comap e.hom := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top U hU (fun i => ?_)
    ext s
    obtain ⟨d, f, rfl⟩ := ProjectiveIdealSaturation.exists_homogeneousRatioSection_eq R n i s
    have h' := hmem' i d f
    rw [← he] at h'
    exact (hmem i d f).trans ((h i d f).trans h'.symm)
  calc J = (J.comap e.hom).comap e.inv := by
        rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
    _ = (J'.comap e.hom).comap e.inv := by rw [hcomap]
    _ = J' := by
        rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

/-- For a finitely generated homogeneous ideal `I` of `A[x₀, …, x_N]` (any commutative ring `A`),
if every homogeneous element of the `xᵢ`-saturation of `I` lies in the `xᵢ`-saturation of `I'`
for every `i`, then one power `m` gives `xᵢ^m I ⊆ I'` for every `i`.
Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Ch. II, Ex. 5.10 (saturations of
finitely generated homogeneous ideals; agreement in high degree); Stacks Project, Tag 0BXE
(saturation and Proj); citation not checked against the text. -/
theorem exists_pow_mul_mem_of_saturation_imp {A : Type*} [CommRing A] (n : ℕ)
    {I I' : Ideal (MvPolynomial (Fin (n + 1)) A)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) (hfg : I.FG)
    (h : ∀ (i : Fin (n + 1)) (d : ℕ)
      (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d),
      (∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I) →
        ∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I') :
    ∃ m : ℕ, ∀ (i : Fin (n + 1)), ∀ f ∈ I, MvPolynomial.X i ^ m * f ∈ I' := by
  classical
  have hel : ∀ (i : Fin (n + 1)), ∀ f ∈ I, ∃ k : ℕ, MvPolynomial.X i ^ k * f ∈ I' := by
    intro i f hf
    have hcomp : ∀ d : ℕ, ∃ k : ℕ, MvPolynomial.X i ^ k *
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) f d :
          MvPolynomial (Fin (n + 1)) A) ∈ I' := fun d =>
      h i d (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) f d)
        ⟨0, by rw [pow_zero, one_mul]; exact hI d hf⟩
    choose k hk using hcomp
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ d ∈ DFinsupp.support
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) f), k d ≤ K :=
      ⟨_, fun d hd => Finset.le_sup hd⟩
    refine ⟨K, ?_⟩
    rw [← DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) f,
      Finset.mul_sum]
    exact Ideal.sum_mem _ fun d hd =>
      ProjectiveIdealSaturation.pow_mul_mem_of_le (hK d hd) (hk d)
  have hunif : ∀ (i : Fin (n + 1)), ∃ m : ℕ, ∀ f ∈ I, MvPolynomial.X i ^ m * f ∈ I' := by
    intro i
    obtain ⟨s, hs⟩ := hfg
    have hg : ∀ g : s, ∃ k : ℕ, MvPolynomial.X i ^ k * g.1 ∈ I' := fun g =>
      hel i g.1 (by rw [← hs]; exact Ideal.subset_span g.2)
    choose k hk using hg
    refine ⟨Finset.univ.sup k, fun f hf => ?_⟩
    rw [← hs] at hf
    induction hf using Submodule.span_induction with
    | mem g hgs =>
      exact ProjectiveIdealSaturation.pow_mul_mem_of_le
        (Finset.le_sup (Finset.mem_univ ⟨g, hgs⟩)) (hk ⟨g, hgs⟩)
    | zero => rw [mul_zero]; exact I'.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact I'.add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact I'.mul_mem_left a hx
  choose m hm using hunif
  exact ⟨Finset.univ.sup m, fun i f hf =>
    ProjectiveIdealSaturation.pow_mul_mem_of_le (Finset.le_sup (Finset.mem_univ i)) (hm i f hf)⟩

/-- If one power `m` gives `xᵢ^m I ⊆ I'` and `xᵢ^m I' ⊆ I` for every `i`, then `I` and `I'` have the
same `xᵢ`-saturation on homogeneous elements for every `i` (no finiteness needed).
Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Ch. II, Ex. 5.10 (ideals agreeing in high
degree have the same saturation); citation not checked against the text. -/
theorem saturation_iff_of_exists_pow_mul_mem {A : Type*} [CommRing A] (n : ℕ)
    {I I' : Ideal (MvPolynomial (Fin (n + 1)) A)}
    (h : ∃ m : ℕ, ∀ (i : Fin (n + 1)), (∀ f ∈ I, MvPolynomial.X i ^ m * f ∈ I') ∧
      ∀ f ∈ I', MvPolynomial.X i ^ m * f ∈ I)
    (i : Fin (n + 1)) (d : ℕ) (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) :
    (∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I) ↔
      ∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I' := by
  obtain ⟨m, hm⟩ := h
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨m + k, by rw [pow_add, mul_assoc]; exact (hm i).1 _ hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨m + k, by rw [pow_add, mul_assoc]; exact (hm i).2 _ hk⟩

/-- For finitely generated homogeneous ideals presenting ideal sheaves `J`, `J'` on `ℙᴺ × S`
(`S` affine): `J = J'` iff one power `m` gives `xᵢ^m I ⊆ I'` and `xᵢ^m I' ⊆ I` for every `i`.
Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Ch. II, Prop. 5.9 and Ex. 5.10; Stacks
Project, Tags 01ZC and 0BXE; citation not checked against the text. -/
theorem projectiveGradedPresents_eq_iff_exists_pow_mul_mem (n : ℕ) {S : Over (Spec ↧ℂ)}
    [IsAffine S.left] {I I' : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤))}
    {J J' : (Product (degreeProjectiveSpace n) S).IdealSheafData}
    (hI : ProjectiveGradedPresents n I J) (hI' : ProjectiveGradedPresents n I' J')
    (hfg : I.FG) (hfg' : I'.FG) :
    J = J' ↔ ∃ m : ℕ, ∀ (i : Fin (n + 1)), (∀ f ∈ I, MvPolynomial.X i ^ m * f ∈ I') ∧
      ∀ f ∈ I', MvPolynomial.X i ^ m * f ∈ I := by
  constructor
  · rintro rfl
    obtain ⟨m₁, hm₁⟩ := exists_pow_mul_mem_of_saturation_imp n hI.1 hfg
      (fun i d f => (projectiveGradedPresents_saturation_iff_of_eq n hI hI' i d f).1)
    obtain ⟨m₂, hm₂⟩ := exists_pow_mul_mem_of_saturation_imp n hI'.1 hfg'
      (fun i d f => (projectiveGradedPresents_saturation_iff_of_eq n hI hI' i d f).2)
    exact ⟨max m₁ m₂, fun i =>
      ⟨fun f hf => ProjectiveIdealSaturation.pow_mul_mem_of_le (le_max_left _ _) (hm₁ i f hf),
        fun f hf => ProjectiveIdealSaturation.pow_mul_mem_of_le (le_max_right _ _) (hm₂ i f hf)⟩⟩
  · intro h
    exact projectiveGradedPresents_eq_of_saturation_iff n hI hI'
      (saturation_iff_of_exists_pow_mul_mem n h)

#print axioms ProjectiveIdealSaturation.pow_mul_mem_of_le
#print axioms ProjectiveIdealSaturation.exists_homogeneousRatioSection_eq
#print axioms projectiveGradedPresents_saturation_iff_of_eq
#print axioms projectiveGradedPresents_eq_of_saturation_iff
#print axioms exists_pow_mul_mem_of_saturation_imp
#print axioms saturation_iff_of_exists_pow_mul_mem
#print axioms projectiveGradedPresents_eq_iff_exists_pow_mul_mem

end HodgeLean.Foundations.Library.Hilbert
