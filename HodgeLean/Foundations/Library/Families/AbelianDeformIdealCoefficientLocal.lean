module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.AlgebraicGeometry.AffineScheme

/-! Locality and gluing of the tensor coefficients `Γ(X, W) ⊗[S] I` on affine opens,
for an arbitrary scheme over `Spec S` and an arbitrary `S`-module `I`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformIdealCoefficientLocal

open AbelianDeformGluing (restrictIdealCoefficient)

universe u

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

variable {S : Type u} [CommRing S] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S))
  (I : Type u) [AddCommGroup I] [Module S I]

/-- Restriction of sections along two inclusions is restriction along the composite. Source:
Hartshorne, Algebraic Geometry (1977), §II.1, presheaf axiom (2) (citation not checked against the
text). -/
private theorem res_res {U V O : X.Opens} (h : V ≤ U) (k : O ≤ V) (c : Γ(X, U)) :
    (X.presheaf.map (homOfLE k).op).hom ((X.presheaf.map (homOfLE h).op).hom c) =
      (X.presheaf.map (homOfLE (k.trans h)).op).hom c :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE h).op (homOfLE k).op) c).symm

/-- Restricting the tensor coefficient twice is restricting once. Source: Hartshorne, Algebraic
Geometry (1977), §II.1, presheaf axiom (2) (citation not checked against the text). -/
private theorem restrictIdealCoefficient_trans {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) :
    letI := sectionAlg p U
    ∀ x : Γ(X, U) ⊗[S] I, restrictIdealCoefficient p I k (restrictIdealCoefficient p I h x) =
      restrictIdealCoefficient p I (k.trans h) x := by
  letI := sectionAlg p U
  letI := sectionAlg p V
  letI := sectionAlg p W
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a i =>
    simp only [restrictIdealCoefficient, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply]
    exact congrArg (· ⊗ₜ[S] i) (res_res h k a)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Restriction of the tensor coefficient is semilinear over the restriction of sections.
Source: Hartshorne, Algebraic Geometry (1977), §II.5, module structure on sections
(citation not checked against the text). -/
private theorem restrictIdealCoefficient_smul {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) :
    letI := sectionAlg p U
    letI := sectionAlg p V
    ∀ x : Γ(X, U) ⊗[S] I, restrictIdealCoefficient p I h (a • x) =
      (X.presheaf.map (homOfLE h).op).hom a • restrictIdealCoefficient p I h x := by
  letI := sectionAlg p U
  letI := sectionAlg p V
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul b i =>
    simp only [restrictIdealCoefficient, TensorProduct.smul_tmul', TensorProduct.map_tmul,
      LinearMap.id_apply, smul_eq_mul, AlgHom.toLinearMap_apply, map_mul]
    rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- On an affine open, restriction of the tensor coefficient to a basic open is the
localization at the defining section: every coefficient there is a restriction up to a
power of the section, and two restrictions agree only up to such a power.
Source: Stacks Project (2026), Tag 01HR (sections of a quasi-coherent module over a
standard open of an affine scheme are a localization) (citation not checked against the text). -/
private theorem basicOpen_idealCoefficient_localization {W : X.Opens} (hW : IsAffineOpen W)
    (a : Γ(X, W)) :
    letI := sectionAlg p W
    letI := sectionAlg p (X.basicOpen a)
    (∀ x : Γ(X, X.basicOpen a) ⊗[S] I, ∃ (y : Γ(X, W) ⊗[S] I) (n : ℕ),
      (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom (a ^ n) • x =
        restrictIdealCoefficient p I (X.basicOpen_le a) y) ∧
    ∀ y y' : Γ(X, W) ⊗[S] I, restrictIdealCoefficient p I (X.basicOpen_le a) y =
        restrictIdealCoefficient p I (X.basicOpen_le a) y' → ∃ n : ℕ, a ^ n • y = a ^ n • y' := by
  letI := sectionAlg p W
  letI := sectionAlg p (X.basicOpen a)
  let φ := X.presheaf.map (homOfLE (X.basicOpen_le a)).op
  letI : Algebra Γ(X, W) Γ(X, X.basicOpen a) := φ.hom.toAlgebra
  haveI : IsScalarTower S Γ(X, W) Γ(X, X.basicOpen a) :=
    IsScalarTower.of_algebraMap_eq fun r => ((sectionRes p (X.basicOpen_le a)).commutes r).symm
  haveI : IsLocalization.Away a Γ(X, X.basicOpen a) := hW.isLocalization_basicOpen a
  let g := TensorProduct.AlgebraTensorModule.rTensor S I
    (Algebra.linearMap Γ(X, W) Γ(X, X.basicOpen a))
  have hg (y : Γ(X, W) ⊗[S] I) : g y = restrictIdealCoefficient p I (X.basicOpen_le a) y := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b i => rfl
    | add y y' hy hy' => rw [map_add, map_add, hy, hy']
  refine ⟨fun x => ?_, fun y y' h => ?_⟩
  · obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalizedModule.surj (Submonoid.powers a) g x
    refine ⟨y, n, ?_⟩
    rw [← hg, ← hy, Submonoid.smul_def]
    exact algebraMap_smul Γ(X, X.basicOpen a) (a ^ n) x
  · rw [← hg, ← hg] at h
    obtain ⟨⟨_, n, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) h
    exact ⟨n, hc⟩

/-- Tensor coefficients on an affine open are determined by their restrictions near
each point.
Source: Stacks Project (2026), Tag 00EJ (a module injects into the product of its
localizations at elements generating the unit ideal) (citation not checked against the text). -/
theorem idealCoefficient_eq_of_locally_eq {W : X.Opens} (hW : IsAffineOpen W) :
    letI := sectionAlg p W
    ∀ v w : Γ(X, W) ⊗[S] I,
      (∀ x ∈ W, ∃ (U : X.Opens) (hU : U ≤ W), x ∈ U ∧ IsAffineOpen U ∧
        restrictIdealCoefficient p I hU v = restrictIdealCoefficient p I hU w) → v = w := by
  letI := sectionAlg p W
  intro v w h
  let s : Set Γ(X, W) := {a | restrictIdealCoefficient p I (X.basicOpen_le a) v =
    restrictIdealCoefficient p I (X.basicOpen_le a) w}
  have hs : Ideal.span s = ⊤ := by
    rw [← hW.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨U, hU, hxU, _, he⟩ := h x hx
    obtain ⟨a, haU, hxa⟩ := hW.exists_basicOpen_le ⟨x, hxU⟩ hx
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, ?_⟩, hxa⟩
    exact (restrictIdealCoefficient_trans p I hU haU v).symm.trans
      ((congrArg _ he).trans (restrictIdealCoefficient_trans p I hU haU w))
  suffices Module.eqIdeal Γ(X, W) v w = ⊤ by
    simpa [Module.eqIdeal] using (Ideal.eq_top_iff_one _).mp this
  by_contra ne
  obtain ⟨a, has, disj⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs _ ne
  obtain ⟨n, hn⟩ := (basicOpen_idealCoefficient_localization p I hW a).2 v w has
  exact Set.disjoint_left.mp disj hn ⟨n, rfl⟩

/-- Coefficients that agree near every point of an affine open below two members agree
on that open.
Source: Stacks Project (2026), Tag 00EJ (citation not checked against the text). -/
private theorem idealCoefficient_agree_of_near {J : Type u} (U : J → X.Opens)
    (v : ∀ b, letI := sectionAlg p (U b); Γ(X, U b) ⊗[S] I)
    (hnear : ∀ b c x, x ∈ U b → x ∈ U c →
      ∃ (V : X.Opens) (s : V ≤ U b) (t : V ≤ U c), x ∈ V ∧ IsAffineOpen V ∧
        restrictIdealCoefficient p I s (v b) = restrictIdealCoefficient p I t (v c))
    (b c : J) {O : X.Opens} (hb : O ≤ U b) (hc : O ≤ U c) (hO : IsAffineOpen O) :
    restrictIdealCoefficient p I hb (v b) = restrictIdealCoefficient p I hc (v c) := by
  letI := sectionAlg p O
  apply idealCoefficient_eq_of_locally_eq p I hO
  intro x hx
  obtain ⟨V, s, t, hxV, _, he⟩ := hnear b c x (hb hx) (hc hx)
  obtain ⟨V', hV'a, hxV', hV'⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ V ⊓ O from ⟨hxV, hx⟩)
  have hV'' : V' ≤ V ⊓ O := hV'
  refine ⟨V', hV''.trans inf_le_right, hxV', hV'a, ?_⟩
  rw [restrictIdealCoefficient_trans, restrictIdealCoefficient_trans]
  exact (restrictIdealCoefficient_trans p I s (hV''.trans inf_le_left) (v b)).symm.trans
    ((congrArg _ he).trans (restrictIdealCoefficient_trans p I t (hV''.trans inf_le_left) (v c)))

/-- Two representatives over basic opens whose restrictions agree on the overlap agree in the module
up to a power of the product. Source: Stacks Project (2026), Tag 00EJ, proof of exactness in the
middle (citation not checked against the text). -/
private theorem exists_pow_smul_eq_of_restrict_eq {W : X.Opens} (hW : IsAffineOpen W)
    (a a' : Γ(X, W)) (N : ℕ) (y y' : letI := sectionAlg p W; Γ(X, W) ⊗[S] I)
    (x : letI := sectionAlg p (X.basicOpen a); Γ(X, X.basicOpen a) ⊗[S] I)
    (x' : letI := sectionAlg p (X.basicOpen a'); Γ(X, X.basicOpen a') ⊗[S] I)
    (hx : letI := sectionAlg p (X.basicOpen a)
      (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom (a ^ N) • x =
        restrictIdealCoefficient p I (X.basicOpen_le a) y)
    (hx' : letI := sectionAlg p (X.basicOpen a')
      (X.presheaf.map (homOfLE (X.basicOpen_le a')).op).hom (a' ^ N) • x' =
        restrictIdealCoefficient p I (X.basicOpen_le a') y')
    (hO : X.basicOpen (a * a') ≤ X.basicOpen a) (hO' : X.basicOpen (a * a') ≤ X.basicOpen a')
    (heq : restrictIdealCoefficient p I hO x = restrictIdealCoefficient p I hO' x') :
    letI := sectionAlg p W
    ∃ k : ℕ, (a * a') ^ k • a' ^ N • y = (a * a') ^ k • a ^ N • y' := by
  letI := sectionAlg p W
  letI := sectionAlg p (X.basicOpen a)
  letI := sectionAlg p (X.basicOpen a')
  letI := sectionAlg p (X.basicOpen (a * a'))
  let O := X.basicOpen (a * a')
  have hOW : O ≤ W := X.basicOpen_le (a * a')
  let φ := (X.presheaf.map (homOfLE hOW).op).hom
  have hleft : restrictIdealCoefficient p I hOW (a' ^ N • y) =
      φ (a' ^ N) • φ (a ^ N) • restrictIdealCoefficient p I hO x := by
    rw [restrictIdealCoefficient_smul, ← restrictIdealCoefficient_trans p I (X.basicOpen_le a) hO,
      ← hx, restrictIdealCoefficient_smul, res_res]
  have hright : restrictIdealCoefficient p I hOW (a ^ N • y') =
      φ (a ^ N) • φ (a' ^ N) • restrictIdealCoefficient p I hO' x' := by
    rw [restrictIdealCoefficient_smul, ← restrictIdealCoefficient_trans p I (X.basicOpen_le a') hO',
      ← hx', restrictIdealCoefficient_smul, res_res]
  have h : restrictIdealCoefficient p I (X.basicOpen_le (a * a')) (a' ^ N • y) =
      restrictIdealCoefficient p I (X.basicOpen_le (a * a')) (a ^ N • y') := by
    refine hleft.trans (Eq.trans ?_ hright.symm)
    rw [heq, smul_comm]
  exact (basicOpen_idealCoefficient_localization p I hW (a * a')).2 _ _ h

set_option maxHeartbeats 400000 in
/-- Coefficients on affine opens covering an affine open that agree near every point glue
to a coefficient on the open.
Source: Stacks Project (2026), Tag 00EJ (exactness of the sequence of localizations at
elements generating the unit ideal) (citation not checked against the text). -/
theorem idealCoefficient_exists_of_local_data {W : X.Opens} (hW : IsAffineOpen W)
    {J : Type u} (U : J → X.Opens) (hU : ∀ b, U b ≤ W) (ha : ∀ b, IsAffineOpen (U b))
    (hcover : ∀ x ∈ W, ∃ b, x ∈ U b)
    (v : ∀ b, letI := sectionAlg p (U b); Γ(X, U b) ⊗[S] I)
    (hnear : ∀ b c x, x ∈ U b → x ∈ U c →
      ∃ (V : X.Opens) (s : V ≤ U b) (t : V ≤ U c), x ∈ V ∧ IsAffineOpen V ∧
        restrictIdealCoefficient p I s (v b) = restrictIdealCoefficient p I t (v c)) :
    letI := sectionAlg p W
    ∃ w : Γ(X, W) ⊗[S] I, ∀ b, restrictIdealCoefficient p I (hU b) w = v b := by
  letI := sectionAlg p W
  let s : Set Γ(X, W) := {a | ∃ b, X.basicOpen a ≤ U b}
  have hs : Ideal.span s = ⊤ := by
    rw [← hW.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨b, hxb⟩ := hcover x hx
    obtain ⟨a, hab, hxa⟩ := hW.exists_basicOpen_le ⟨x, hxb⟩ hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, b, hab⟩, hxa⟩
  obtain ⟨t, hts, ht⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).mp hs)
  have htop : Ideal.span (t : Set Γ(X, W)) = ⊤ := (Ideal.eq_top_iff_one _).mpr ht
  choose β hβ using fun a : t => hts a.2
  let x (a : t) : (letI := sectionAlg p (X.basicOpen a.1); Γ(X, X.basicOpen a.1) ⊗[S] I) :=
    restrictIdealCoefficient p I (hβ a) (v (β a))
  choose y n hy using fun a : t =>
    (basicOpen_idealCoefficient_localization p I hW a.1).1 (x a)
  let N := Finset.univ.sup n
  let y' (a : t) := a.1 ^ (N - n a) • y a
  have hy' (a : t) : (letI := sectionAlg p (X.basicOpen a.1)
      (X.presheaf.map (homOfLE (X.basicOpen_le a.1)).op).hom (a.1 ^ N) • x a =
        restrictIdealCoefficient p I (X.basicOpen_le a.1) (y' a)) := by
    letI := sectionAlg p (X.basicOpen a.1)
    let φ := (X.presheaf.map (homOfLE (X.basicOpen_le a.1)).op).hom
    have hN : N - n a + n a = N := Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ a))
    have hφ : φ (a.1 ^ (N - n a)) * φ (a.1 ^ n a) = φ (a.1 ^ N) :=
      (map_mul φ _ _).symm.trans (congrArg φ (by rw [← pow_add, hN]))
    calc φ (a.1 ^ N) • x a = (φ (a.1 ^ (N - n a)) * φ (a.1 ^ n a)) • x a := by rw [hφ]
      _ = φ (a.1 ^ (N - n a)) • φ (a.1 ^ n a) • x a := mul_smul _ _ _
      _ = φ (a.1 ^ (N - n a)) • restrictIdealCoefficient p I (X.basicOpen_le a.1) (y a) := by
          rw [hy a]
      _ = _ := (restrictIdealCoefficient_smul p I _ _ _).symm
  have hcompat (a a' : t) :
      ∃ k : ℕ, (a.1 * a'.1) ^ k • a'.1 ^ N • y' a = (a.1 * a'.1) ^ k • a.1 ^ N • y' a' := by
    have hO : X.basicOpen (a.1 * a'.1) ≤ X.basicOpen a.1 := by
      rw [Scheme.basicOpen_mul]; exact inf_le_left
    have hO' : X.basicOpen (a.1 * a'.1) ≤ X.basicOpen a'.1 := by
      rw [Scheme.basicOpen_mul]; exact inf_le_right
    refine exists_pow_smul_eq_of_restrict_eq p I hW a.1 a'.1 N (y' a) (y' a') (x a) (x a')
      (hy' a) (hy' a') hO hO' ?_
    letI := sectionAlg p (X.basicOpen (a.1 * a'.1))
    exact (restrictIdealCoefficient_trans p I (hβ a) hO (v (β a))).trans
      ((idealCoefficient_agree_of_near p I U v hnear (β a) (β a') (hO.trans (hβ a))
        (hO'.trans (hβ a')) (hW.basicOpen _)).trans
        (restrictIdealCoefficient_trans p I (hβ a') hO' (v (β a'))).symm)
  choose k hk using hcompat
  let K := Finset.univ.sup fun q : t × t => k q.1 q.2
  have hK (a a' : t) :
      (a.1 * a'.1) ^ K • a'.1 ^ N • y' a = (a.1 * a'.1) ^ K • a.1 ^ N • y' a' := by
    have hle : k a a' ≤ K :=
      Finset.le_sup (f := fun q : t × t => k q.1 q.2) (Finset.mem_univ (a, a'))
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, mul_smul, hk a a']
  let z (a : t) := a.1 ^ K • y' a
  have hz (a a' : t) : a'.1 ^ (N + K) • z a = a.1 ^ (N + K) • z a' := by
    calc a'.1 ^ (N + K) • z a = (a.1 * a'.1) ^ K • a'.1 ^ N • y' a := by
          simp only [z, smul_smul]
          congr 1
          ring
      _ = (a.1 * a'.1) ^ K • a.1 ^ N • y' a' := hK a a'
      _ = a.1 ^ (N + K) • z a' := by
          simp only [z, smul_smul]
          congr 1
          ring
  have hpow : Ideal.span (Set.range fun a : t => a.1 ^ (N + K)) = ⊤ := by
    have hr : (Set.range fun a : t => a.1 ^ (N + K)) =
        (fun r => r ^ (N + K)) '' (t : Set Γ(X, W)) := by
      ext r
      simp
    rw [hr]
    exact Ideal.span_pow_eq_top _ htop _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Γ(X, W)).mp
    ((Ideal.eq_top_iff_one _).mp hpow)
  let m : Γ(X, W) ⊗[S] I := ∑ a, c a • z a
  have hm (a' : t) : a'.1 ^ (N + K) • m = z a' := by
    calc a'.1 ^ (N + K) • m = ∑ a, c a • a'.1 ^ (N + K) • z a := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
      _ = ∑ a, (c a • a.1 ^ (N + K)) • z a' :=
          Finset.sum_congr rfl fun a _ => by rw [hz a a', smul_smul, smul_eq_mul]
      _ = z a' := by rw [← Finset.sum_smul, hc, one_smul]
  have hres (a : t) : restrictIdealCoefficient p I (X.basicOpen_le a.1) m = x a := by
    letI := sectionAlg p (X.basicOpen a.1)
    let φ := (X.presheaf.map (homOfLE (X.basicOpen_le a.1)).op).hom
    have hu : IsUnit (φ (a.1 ^ (N + K))) := by
      rw [map_pow]
      exact (X.toRingedSpace.isUnit_res_basicOpen a.1).pow _
    apply hu.smul_left_cancel.mp
    have hφ : φ (a.1 ^ K) * φ (a.1 ^ N) = φ (a.1 ^ (N + K)) :=
      (map_mul φ _ _).symm.trans (congrArg φ (by rw [← pow_add, add_comm K N]))
    calc φ (a.1 ^ (N + K)) • restrictIdealCoefficient p I (X.basicOpen_le a.1) m
        = restrictIdealCoefficient p I (X.basicOpen_le a.1) (a.1 ^ (N + K) • m) :=
          (restrictIdealCoefficient_smul p I _ _ _).symm
      _ = restrictIdealCoefficient p I (X.basicOpen_le a.1) (a.1 ^ K • y' a) := by rw [hm a]
      _ = φ (a.1 ^ K) • φ (a.1 ^ N) • x a := by rw [restrictIdealCoefficient_smul, ← hy' a]
      _ = φ (a.1 ^ (N + K)) • x a := by rw [smul_smul, hφ]
  refine ⟨m, fun b => ?_⟩
  letI := sectionAlg p (U b)
  apply idealCoefficient_eq_of_locally_eq p I (ha b)
  intro x₀ hx₀
  have hcov : W ≤ ⨆ a : (t : Set Γ(X, W)), X.basicOpen a.1 :=
    hW.self_le_iSup_basicOpen_iff.mpr htop
  obtain ⟨a₀, hxa⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov (hU b hx₀))
  let a : t := ⟨a₀.1, a₀.2⟩
  obtain ⟨V, hVa, hxV, hV⟩ := exists_isAffineOpen_mem_and_subset
    (show x₀ ∈ U b ⊓ X.basicOpen a.1 from ⟨hx₀, hxa⟩)
  have hV' : V ≤ U b ⊓ X.basicOpen a.1 := hV
  refine ⟨V, hV'.trans inf_le_left, hxV, hVa, ?_⟩
  rw [restrictIdealCoefficient_trans]
  have h1 := restrictIdealCoefficient_trans p I (X.basicOpen_le a.1) (hV'.trans inf_le_right) m
  rw [hres a] at h1
  have h2 := restrictIdealCoefficient_trans p I (hβ a) (hV'.trans inf_le_right) (v (β a))
  have h3 := idealCoefficient_agree_of_near p I U v hnear (β a) b
    ((hV'.trans inf_le_right).trans (hβ a)) (hV'.trans inf_le_left) hVa
  exact h1.symm.trans (h2.trans h3)

end HodgeLean.Foundations.Library.Families.AbelianDeformIdealCoefficientLocal
