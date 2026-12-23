module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46WeightsDefs
public import HodgeLean.Papers.G34.Assembly.Prop46TailEigen
public import HodgeLean.Papers.G34.Assembly.Prop46MilneForm
public import HodgeLean.Papers.G34.Assembly.Prop46ThetaDeck
public import HodgeLean.Papers.G34.Assembly.Prop46FrameBasis
public import HodgeLean.Papers.G34.G34DeterminantWeights
public import HodgeLean.Foundations.RepFoundationsSymplectic
public import HodgeLean.Foundations.Library.LinearAlgebra.EigenspacePowerSum
public import HodgeLean.Foundations.Library.Abelian.OrderedProductNormalization

/-! # Proof of the tail weights (h46 unit HF-4.8)

The body of `Prop46.tailWeight` (in `Prop46TailWeights`), through three generic steps:

* `eigen_orthogonal`: for a form invariant under `ρ`, the `χ₁`- and `χ₂`-eigenspaces of a subgroup
  are orthogonal as soon as `χ₁ χ₂ ≠ 1` at one element;
* `eigen_pairing_left`: if `χ₁ χ₂ = 1` and the form separates points, a `χ₁`-eigenvector orthogonal
  to the whole `χ₂`-eigenspace is `0` (average over the subgroup);
* `tailWeight_generic`: on a space `M` that a pullback `p` carries injectively onto the sum of the
  eigenspaces `E_{χ^t}`, `t ∈ (ℤ/m)ˣ`, the pulled-back form is alternating and nondegenerate, so an
  endomorphism intertwined with `u` has determinant `1` (`rfd_det_eq_one_of_alt`), and the
  complementary wedge has weight `det(u | E_{χ^{t_j}})⁻¹` (`complement_eigenwedge_weight_of_eq`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46TailWeightsProofs

open Prop46

set_option maxHeartbeats 400000 in
/-- Eigenspaces of a subgroup for characters whose product is not `1` at some element are orthogonal
for an invariant form. Source: Serre, *Linear Representations of Finite Groups* (1977), §1.3
(invariant forms), citation not checked against the text. -/
public theorem eigen_orthogonal {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hinv : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (H : Subgroup G) (χ₁ χ₂ : H →* ℂˣ)
    {x y : V} (hx : x ∈ rfd_eigen ρ H χ₁) (hy : y ∈ rfd_eigen ρ H χ₂) (h : H)
    (hh : ((χ₁ h : ℂˣ) : ℂ) * ((χ₂ h : ℂˣ) : ℂ) ≠ 1) : ω x y = 0 := by
  have hx' : ∀ k : H, ρ k x = ((χ₁ k : ℂˣ) : ℂ) • x := hx
  have hy' : ∀ k : H, ρ k y = ((χ₂ k : ℂˣ) : ℂ) • y := hy
  have e := hinv h x y
  rw [hx' h, hy' h, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul] at e
  have e' : (((χ₁ h : ℂˣ) : ℂ) * ((χ₂ h : ℂˣ) : ℂ) - 1) * ω x y = 0 := by
    linear_combination e
  exact (mul_eq_zero.1 e').resolve_left (sub_ne_zero.2 hh)

set_option maxHeartbeats 400000 in
/-- If `χ₁ χ₂ = 1` and the invariant form separates points on the left, a `χ₁`-eigenvector of
the subgroup orthogonal to the whole `χ₂`-eigenspace is `0`: pair it with the average
`∑_h χ₂(h)⁻¹ ρ(h) y`, which lies in the `χ₂`-eigenspace.
Source: Serre, *Linear Representations of Finite Groups* (1977), §2.6 (projection onto an
isotypic component), citation not checked against the text. -/
public theorem eigen_pairing_left {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hl : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (hinv : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (H : Subgroup G) [Fintype H]
    (χ₁ χ₂ : H →* ℂˣ) (hχ : ∀ h, ((χ₁ h : ℂˣ) : ℂ) * ((χ₂ h : ℂˣ) : ℂ) = 1)
    {x : V} (hx : x ∈ rfd_eigen ρ H χ₁) (h0 : ∀ y ∈ rfd_eigen ρ H χ₂, ω x y = 0) : x = 0 := by
  have hx' : ∀ k : H, ρ k x = ((χ₁ k : ℂˣ) : ℂ) • x := hx
  refine hl x fun y => ?_
  have hPmem : (∑ h : H, ((χ₂ h : ℂˣ) : ℂ)⁻¹ • ρ h y) ∈ rfd_eigen ρ H χ₂ := by
    show ∀ k : H, ρ k (∑ h : H, ((χ₂ h : ℂˣ) : ℂ)⁻¹ • ρ h y) =
      ((χ₂ k : ℂˣ) : ℂ) • ∑ h : H, ((χ₂ h : ℂˣ) : ℂ)⁻¹ • ρ h y
    intro k
    have hterm : ∀ h : H, ρ k (((χ₂ h : ℂˣ) : ℂ)⁻¹ • ρ h y) =
        ((χ₂ k : ℂˣ) : ℂ) • (((χ₂ (k * h) : ℂˣ) : ℂ)⁻¹ • ρ ((k * h : H) : G) y) := by
      intro h
      have hc : ((χ₂ h : ℂˣ) : ℂ)⁻¹ = ((χ₂ k : ℂˣ) : ℂ) * ((χ₂ (k * h) : ℂˣ) : ℂ)⁻¹ := by
        rw [map_mul, Units.val_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _),
          one_mul]
      rw [map_smul, smul_smul, ← hc, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
    rw [map_sum, Finset.sum_congr rfl fun h _ => hterm h, ← Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun h => rfl
  have hterm : ∀ h : H, ω x (((χ₂ h : ℂˣ) : ℂ)⁻¹ • ρ h y) = ω x y := by
    intro h
    have hρ : ρ h (ρ ((h⁻¹ : H) : G) x) = x := by
      rw [← Module.End.mul_apply, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one,
        Module.End.one_apply]
    have e := hinv h (ρ ((h⁻¹ : H) : G) x) y
    rw [hρ, hx' h⁻¹, LinearMap.map_smul₂, smul_eq_mul, map_inv, Units.val_inv_eq_inv_val] at e
    rw [map_smul, e, smul_eq_mul, ← mul_assoc, ← mul_inv, mul_comm ((χ₂ h : ℂˣ) : ℂ), hχ h,
      inv_one, one_mul]
  have hz := h0 _ hPmem
  rw [map_sum, Finset.sum_congr rfl fun h _ => hterm h, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hz
  exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Generic tail weight. `M` carries an action `T` whose eigenspaces `E_t` at the powers
`r^t`, `t ∈ (ℤ/m)ˣ`, of a primitive `m`-th root span `M`, and an injective `p : M → V` carrying
`E_t` onto the `χ^t`-eigenspace of a subgroup `H` of `G` acting on `V`. If `ω` is a separating
alternating `G`-invariant form on `V`, `u` preserves `ω` and commutes with `G`, and `a` commutes
with `T` and is intertwined with `u` by `p`, then `a` scales the wedge of a basis of
`⨆_{t ≠ t_j} E_t` by `det(u | E_{χ^{t_j}})⁻¹`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1, TeX line 298 (checked
against source); template `g32rep_det_restrict` (G32 v0.16, Subsection 4.2). -/
public theorem tailWeight_generic {G V M : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hl : ∀ x, (∀ y, ω x y = 0) → x = 0) (halt : ∀ x, ω x x = 0)
    (hinv : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (H : Subgroup G) [Fintype H] (χ : H →* ℂˣ) {m : ℕ} [NeZero m]
    (hχm : ∀ h, ((χ h : ℂˣ) : ℂ) ^ m = 1) (g₀ : H) {r : ℂ} (hr : IsPrimitiveRoot r m)
    (hg₀ : ((χ g₀ : ℂˣ) : ℂ) = r)
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (huω : ∀ x y, ω (u x) (u y) = ω x y)
    (T a : Module.End ℂ M) (hTa : a ∘ₗ T = T ∘ₗ a)
    (p : M →ₗ[ℂ] V) (hp : Function.Injective p) (hpa : p ∘ₗ a = u ∘ₗ p)
    (hmap : ∀ t : (ZMod m)ˣ, (T.eigenspace (r ^ (t : ZMod m).val)).map p =
      rfd_eigen ρ H (χ ^ (t : ZMod m).val))
    (hspan : ⨆ t : (ZMod m)ˣ, T.eigenspace (r ^ (t : ZMod m).val) = ⊤)
    (c : ZMod m) (tj : (ZMod m)ˣ) (htj : (tj : ZMod m) = c) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ ↥(⨆ t : {t : (ZMod m)ˣ // (t : ZMod m) ≠ c},
      T.eigenspace (r ^ ((t.val : ZMod m)).val))) :
    ExteriorAlgebra.map a
        (exteriorPower.ιMulti ℂ n (fun i => (b i : M)) : ExteriorAlgebra ℂ M) =
      (LinearMap.det (rfd_eigenAct ρ H (χ ^ (tj : ZMod m).val) u hu))⁻¹ •
        (exteriorPower.ιMulti ℂ n (fun i => (b i : M)) : ExteriorAlgebra ℂ M) := by
  classical
  let E : (ZMod m)ˣ → Submodule ℂ M := fun t => T.eigenspace (r ^ (t : ZMod m).val)
  have hEa : ∀ t, ∀ x ∈ E t, a x ∈ E t := by
    intro t x hx
    have hx' : T x = (r ^ (t : ZMod m).val) • x := Module.End.mem_eigenspace_iff.1 hx
    refine Module.End.mem_eigenspace_iff.2 ?_
    rw [← LinearMap.comp_apply T a, ← hTa, LinearMap.comp_apply, hx', map_smul]
  have hind : iSupIndep E :=
    (Module.End.eigenspaces_iSupIndep T).comp (EigenspacePowerSum.pow_unit_val_injective hr)
  have hpE : ∀ t, ∀ x ∈ E t, p x ∈ rfd_eigen ρ H (χ ^ (t : ZMod m).val) := by
    intro t x hx
    rw [← hmap t]
    exact Submodule.mem_map_of_mem hx
  have hpow : ∀ (k : ℕ) (h : H), (((χ ^ k) h : ℂˣ) : ℂ) = ((χ h : ℂˣ) : ℂ) ^ k := by
    intro k h
    rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  have hneg : ∀ t : (ZMod m)ˣ, ∀ h : H, (((χ ^ (t : ZMod m).val) h : ℂˣ) : ℂ) *
      (((χ ^ ((-t : (ZMod m)ˣ) : ZMod m).val) h : ℂˣ) : ℂ) = 1 := by
    intro t h
    rw [hpow, hpow, ← pow_add]
    have hdvd : m ∣ (t : ZMod m).val + ((-t : (ZMod m)ˣ) : ZMod m).val := by
      refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_neg,
        add_neg_cancel]
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul, hχm, one_pow]
  have hne : ∀ t t' : (ZMod m)ˣ, t ≠ t' →
      (((χ ^ (t : ZMod m).val) g₀ : ℂˣ) : ℂ) *
        (((χ ^ ((-t' : (ZMod m)ˣ) : ZMod m).val) g₀ : ℂˣ) : ℂ) ≠ 1 := by
    intro t t' htt h
    rw [hpow, hpow, ← pow_add, hg₀, hr.pow_eq_one_iff_dvd] at h
    have h2 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_neg,
      ← sub_eq_add_neg, sub_eq_zero] at h2
    exact htt (Units.ext h2)
  -- the pulled-back form is nondegenerate on `M`
  have hnd : ∀ x : M, (∀ y : M, ω (p x) (p y) = 0) → x = 0 := by
    intro x hx
    have hxs : x ∈ ⨆ t ∈ (Finset.univ : Finset (ZMod m)ˣ), E t := by
      have htop : (⨆ t ∈ (Finset.univ : Finset (ZMod m)ˣ), E t) = ⊤ := by
        rw [← hspan]
        exact iSup_congr fun t => iSup_pos (Finset.mem_univ t)
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨w, hw⟩ := (Submodule.mem_iSup_finset_iff_exists_sum E x).1 hxs
    have hw0 : ∀ t0, (w t0 : M) = 0 := by
      intro t0
      apply hp
      rw [map_zero]
      refine eigen_pairing_left ρ ω hl hinv H (χ ^ (t0 : ZMod m).val)
        (χ ^ ((-t0 : (ZMod m)ˣ) : ZMod m).val) (hneg t0) (hpE t0 _ (w t0).2) fun z hz => ?_
      rw [← hmap (-t0)] at hz
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
      have hsum := hx y
      rw [← hw, map_sum, map_sum, LinearMap.sum_apply,
        Finset.sum_eq_single t0] at hsum
      · exact hsum
      · intro t _ htt
        exact eigen_orthogonal ρ ω hinv H _ _ (hpE t _ (w t).2) (hpE (-t0) y hy) g₀
          (hne t t0 htt)
      · intro h
        exact absurd (Finset.mem_univ t0) h
    rw [← hw]
    exact Finset.sum_eq_zero fun t _ => hw0 t
  have hdet : LinearMap.det a = 1 := by
    refine rfd_det_eq_one_of_alt (ω.compl₁₂ p p) (fun x => halt (p x))
      (fun x hx => hnd x fun y => hx y) a fun x y => ?_
    change ω (p (a x)) (p (a y)) = ω (p x) (p y)
    rw [← LinearMap.comp_apply p a, ← LinearMap.comp_apply p a, hpa, LinearMap.comp_apply,
      LinearMap.comp_apply, huω]
  -- the splitting `M = E_{t_j} ⊕ ⨆_{t ≠ t_j} E_t`
  let Ts : Submodule ℂ M := ⨆ t : {t : (ZMod m)ˣ // (t : ZMod m) ≠ c}, E t.val
  have hTs : ∀ x ∈ Ts, a x ∈ Ts := by
    have hle : Ts ≤ Ts.comap a :=
      iSup_le fun t y hy => Submodule.mem_iSup_of_mem t (hEa t.val y hy)
    exact fun x hx => hle hx
  have hcompl : IsCompl (E tj) Ts := by
    constructor
    · refine (hind tj).mono_right (iSup_le fun t => le_iSup₂_of_le t.val (fun h => t.2 ?_) le_rfl)
      rw [h, htj]
    · rw [codisjoint_iff, eq_top_iff, ← hspan]
      refine iSup_le fun t => ?_
      by_cases ht : (t : ZMod m) = c
      · rw [show t = tj from Units.ext (ht.trans htj.symm)]
        exact le_sup_left
      · exact le_sup_of_le_right
          (le_iSup (fun t' : {t : (ZMod m)ˣ // (t : ZMod m) ≠ c} => E t'.val) ⟨t, ht⟩)
  let e := Submodule.prodEquivOfIsCompl (E tj) Ts hcompl
  let f := a.restrict (hEa tj)
  let g := a.restrict hTs
  have hconj : a = e.conj (LinearMap.prodMap f g) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨yz, rfl⟩ := e.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    change a ((yz.1 : M) + (yz.2 : M)) = (f yz.1 : M) + (g yz.2 : M)
    rw [map_add]
    rfl
  have hfg : LinearMap.det f * LinearMap.det g = 1 := by
    have h1 := hdet
    rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
      LinearMap.det_prodMap] at h1
    exact h1
  have hdf0 : LinearMap.det f ≠ 0 := left_ne_zero_of_mul_eq_one hfg
  -- `det f` is the determinant of `u` on the `χ^{t_j}`-eigenspace
  let eJ : E tj ≃ₗ[ℂ] rfd_eigen ρ H (χ ^ (tj : ZMod m).val) :=
    (Submodule.equivMapOfInjective p hp (E tj)).trans (LinearEquiv.ofEq _ _ (hmap tj))
  have hdf : LinearMap.det f = LinearMap.det (rfd_eigenAct ρ H (χ ^ (tj : ZMod m).val) u hu) := by
    rw [← LinearMap.det_conj f eJ]
    congr 1
    refine LinearMap.ext fun z => Subtype.ext ?_
    obtain ⟨y, rfl⟩ := eJ.surjective z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    change p (a y) = u (p y)
    rw [← LinearMap.comp_apply p a, hpa, LinearMap.comp_apply]
  have key := G34DeterminantWeights.complement_eigenwedge_weight_of_eq e f g a hconj hdet b
    (Units.mk0 _ hdf0) rfl _ rfl
  have hZ : (exteriorPower.ιMulti ℂ n (fun i => (b i : M)) : ExteriorAlgebra ℂ M) =
      ExteriorAlgebra.map (e.toLinearMap ∘ₗ LinearMap.inr ℂ (E tj) Ts)
        (exteriorPower.ιMulti ℂ n b) := by
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext i
    simp [e]
  rw [hZ, key, Units.val_mk0, hdf]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
public theorem tailWeight_aux (s : PrintedCoverIndex) (j : Fin markedOrderedComplementCount)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (Prop46.markedMilneData s).pol) :
    ExteriorAlgebra.map (Prop46.MilneTailStability.tailAct s u j)
        (MarkedCoupledTail.complementWedge (Prop46.canonicalSignedFrame.vectors s j)) =
      (LinearMap.det (rfd_eigenAct (Prop46.markedJacobianRep s) (expansion.subgroup (row(j)))
          (expansion.character (row(j)) ^
            ((if 0 ≤ expansion.weight (row(j)).val then -1 else 1 : (ZMod (order(j)))ˣ) :
              ZMod (order(j))).val)
          u ((Prop46.milneForm_spec s).2.2 u hu).1))⁻¹ •
        MarkedCoupledTail.complementWedge (Prop46.canonicalSignedFrame.vectors s j) := by
  classical
  haveI : NeZero (order(j)) := ⟨by
    have := (OrderedSupplierRank.chart (row(j))).three_le
    omega⟩
  haveI := (torusCohomology_cupProductOf (markedComplementQuotient s j).Q.X).finite
  letI : Fintype (expansion.subgroup (row(j))) := Fintype.ofFinite _
  have hspec := Prop46.milneForm_spec s
  have hinj : Function.Injective
      ((homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (markedComplementQuotient_h1 s j).1
  have hpa : (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ ∘ₗ
        MilneTailStability.tailAct s u j =
      u ∘ₗ (homPullback (markedComplementQuotient s j).map.hom 1).baseChange ℂ := by
    have h := MarkedCoupledTail.factorAction_intertwines (markedMilneData s).pol
      (MilneAction.factorInc s j.succ) (MilneAction.factorProjHom s j.succ) (milneScale s)
      (milneScale_pos s) (MilneAction.factor_retract s j.succ) u hu
    change u ∘ₗ (homPullback (milneTailProjScaled s j) 1).baseChange ℂ =
      (homPullback (milneTailProjScaled s j) 1).baseChange ℂ ∘ₗ
        MilneTailStability.tailAct s u j at h
    have hn := normalizedProjection_one (MarkedOccurrenceData.jac s)
      (markedComplementQuotient s j).Q (markedComplementQuotient s j).map.hom
      (milneScale s / milneTailDegree s j)
    unfold milneTailProjScaled at h
    rw [hn, LinearMap.comp_smul, LinearMap.smul_comp] at h
    have hdvd : milneTailDegree s j ∣ milneScale s :=
      Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
    have hk : ((milneScale s / milneTailDegree s j : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.div_pos (Nat.le_of_dvd (milneScale_pos s) hdvd)
        (milneTail_spec s j).1).ne'
    exact (smul_right_injective _ hk h).symm
  have hχm : ∀ h : expansion.subgroup (row(j)),
      ((expansion.character (row(j)) h : ℂˣ) : ℂ) ^ order(j) = 1 := by
    intro h
    show ((expansion.character (row(j)) h : ℂˣ) : ℂ) ^
      orderOf (expansion.character (row(j))) = 1
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one,
      MonoidHom.one_apply, Units.val_one]
  exact tailWeight_generic (markedJacobianRep s) (milneForm s) hspec.1.1 hspec.2.1
    (fun g x y => milneForm_deck_invariant s g x y) (expansion.subgroup (row(j)))
    (expansion.character (row(j))) hχm (canonicalGenerator j) (canonicalGenerator_primitive j)
    rfl u (hspec.2.2 u hu).1 (hspec.2.2 u hu).2 (canonicalSignedFrame.action s j)
    (MilneTailStability.tailAct s u j) (MilneTailStability.canonical_tail_stable s j hu).1
    _ hinj hpa (fun t => tailEigenspace_map_pullback s j (markedJacobianRep s) (fun _ => rfl) t)
    (canonicalEigenspaces_span canonicalEigenspaceDimensions_supplied s j) _ _
    (by split_ifs <;> simp) (canonicalSignedFrame.basis s j)

end Prop46TailWeightsProofs

#print axioms Prop46TailWeightsProofs.eigen_orthogonal
#print axioms Prop46TailWeightsProofs.eigen_pairing_left
#print axioms Prop46TailWeightsProofs.tailWeight_generic
#print axioms Prop46TailWeightsProofs.tailWeight_aux

end HodgeLean.Foundations.Program.G34Native
