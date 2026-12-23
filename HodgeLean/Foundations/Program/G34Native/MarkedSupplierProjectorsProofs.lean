module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectorsDefs

import HodgeLean.Foundations.Library.Representation.RestrictionMultiplicity
import HodgeLean.Foundations.Library.Representation.SupplierPositiveCertificate
import HodgeLean.Foundations.Program.G34Native.CoverChevalleyWeil
import HodgeLean.Foundations.Program.PrymSelectedRealizationCharactersInterfaces

@[expose] public section

noncomputable section
open CategoryTheory HodgeLean.Foundations HodgeLean.Papers
open scoped BigOperators TensorProduct Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors

attribute [local instance] Classical.decEq Fintype.ofFinite b4cov_sphChartedSpace
  b4cov_sph_isManifold

private theorem trivial_formMultiplicity {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : GaloisCurveCover PrintedReflectionGroup 20)
    (ρ : Representation ℂ PrintedReflectionGroup V) (hρ : ∀ g v, ρ g v = v) :
    Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_formAct ℂ (C := D.C) g)
      (b3_HolForm ℂ D.C)) = 0 := by
  suffices h : b4_HomG ρ (fun g ↦ b4_formAct ℂ (C := D.C) g) (b3_HolForm ℂ D.C) = ⊥ by
    rw [h, finrank_bot]
  apply le_antisymm ?_ bot_le
  intro f hf
  apply (Submodule.mem_bot ℂ).mpr
  apply LinearMap.ext
  intro v
  change f v = 0
  have hmem : f v ∈ b4_invariantForms ℂ D.C PrintedReflectionGroup := by
    refine ⟨hf.1 v, (Submodule.mem_iInf _).mpr fun g ↦ ?_⟩
    have hg := hf.2 g v
    rw [hρ g v] at hg
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      using hg.symm
  rw [galoisCW_invariantForms_eq_bot D.C D.holomorphic_action D.map
    D.holomorphic_map D.surjective D.galois] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

private theorem markedMultiplicity_finrank (t : PrintedCoverIndex)
    (τ : FDRep ℂ PrintedReflectionGroup) :
      Module.finrank ℂ (rfd_mult τ (markedPeriodFDRep t).ρ) =
        Module.finrank ℂ (b4_HomG τ.ρ
          (fun g ↦ b4_cplxAct ℂ (C := (markedPrintedCover t).C) g) ⊤) := by
  apply LinearEquiv.finrank_eq
  exact
      { toFun := fun f ↦ ⟨f.val, fun _ ↦ Submodule.mem_top, fun g v ↦ LinearMap.congr_fun (f.property g) v⟩
        invFun := fun f ↦ ⟨f.val, fun g ↦ LinearMap.ext (f.property.2 g)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

private theorem trivial_topMultiplicity {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (D : GaloisCurveCover PrintedReflectionGroup 20)
    (ρ : Representation ℂ PrintedReflectionGroup V) (hρ : ∀ g v, ρ g v = v) :
    Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := D.C) g) ⊤) = 0 := by
  have hbar (g : PrintedReflectionGroup) (v : HurwitzPrymRex_Bar V) :
      HurwitzPrymRex_barRep ρ g v = v := by
    apply HurwitzPrymRex_Bar.ext
    exact hρ g v.val
  have h : Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := D.C) g)
        (b2_conjSubmodule _ (b3_periodF ℂ D.C))) =
      Module.finrank ℂ (b4_HomG (HurwitzPrymRex_barRep ρ)
        (fun g ↦ b4_cplxAct ℂ (C := D.C) g) (b3_periodF ℂ D.C)) :=
    HurwitzPrymRex_finrank_homG_bar
      (fun g ↦ b4_latticeAct ℂ (C := D.C) g) (b3_periodF ℂ D.C) ρ
  have hF : Module.finrank ℂ (b4_HomG ρ (fun g ↦ b4_cplxAct ℂ (C := D.C) g)
      (b3_periodF ℂ D.C)) = 0 :=
    (b4_hodge_eq_holo (Module.finrank_self ℂ) D.holomorphic_action ρ).trans
      (trivial_formMultiplicity D ρ hρ)
  have hbarF : Module.finrank ℂ (b4_HomG (HurwitzPrymRex_barRep ρ)
      (fun g ↦ b4_cplxAct ℂ (C := D.C) g) (b3_periodF ℂ D.C)) = 0 :=
    (b4_hodge_eq_holo (Module.finrank_self ℂ) D.holomorphic_action
      (HurwitzPrymRex_barRep ρ)).trans (trivial_formMultiplicity D _ hbar)
  exact (b4_homG_split (Module.finrank_self ℂ) D.holomorphic_action ρ).trans
    (congrArg₂ Nat.add hF (h.trans hbarF))

private theorem markedRoot_rank (t : PrintedCoverIndex) (τ : FDRep ℂ PrintedReflectionGroup)
    (j : Fin 20) :
    Module.finrank ℂ (LinearMap.range (τ.ρ ((markedPrintedCover t).root j) - LinearMap.id)) =
      Module.finrank ℂ (LinearMap.range (τ.ρ (printedGenerator 0) - LinearMap.id)) := by
  have hroot := congrFun (markedPrintedCover_marking t).1 j
  obtain ⟨z, hz⟩ := isConj_iff.mp (printedComponent_conjugacy t.tuple t.component j)
  rw [hroot, ← hz]
  exact b63d_rep_rank_conjugate τ.ρ z _

set_option maxHeartbeats 400000 in
private theorem markedMultiplicity_nontrivial (t : PrintedCoverIndex)
    (τ : FDRep ℂ PrintedReflectionGroup) [Representation.IsIrreducible τ.ρ]
    (hn : ∃ g v, τ.ρ g v ≠ v) :
    (Module.finrank ℂ (rfd_mult τ (markedPeriodFDRep t).ρ) : ℝ) =
      (∑ _j : Fin 20, (Module.finrank ℂ
        (LinearMap.range (τ.ρ (printedGenerator 0) - LinearMap.id)) : ℝ)) -
      2 * Module.finrank ℂ τ := by
  refine (congrArg (fun n : ℕ ↦ (n : ℝ)) (markedMultiplicity_finrank t τ)).trans ?_
  refine ((markedPrintedCover t).top_multiplicity τ.ρ hn).trans ?_
  apply congrArg (fun x : ℝ ↦ x - 2 * Module.finrank ℂ τ)
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (fun n : ℕ ↦ (n : ℝ)) (markedRoot_rank t τ j)

private theorem markedMultiplicity_eq (s : PrintedCoverIndex) (τ : FDRep ℂ PrintedReflectionGroup)
    [Simple τ] :
    Module.finrank ℂ (rfd_mult τ (markedPeriodFDRep s).ρ) =
      Module.finrank ℂ (rfd_mult τ (markedPeriodFDRep printedCoverBase).ρ) := by
  by_cases hn : ∃ g v, τ.ρ g v ≠ v
  · letI := g32x_irreducible_of_simple τ inferInstance
    exact Nat.cast_injective (R := ℝ)
      ((markedMultiplicity_nontrivial s τ hn).trans
        (markedMultiplicity_nontrivial printedCoverBase τ hn).symm)
  · have ht (g : PrintedReflectionGroup) (v : τ) : τ.ρ g v = v :=
      not_ne_iff.mp fun h ↦ hn ⟨g, v, h⟩
    have hzero (t : PrintedCoverIndex) :
        Module.finrank ℂ (rfd_mult τ (markedPeriodFDRep t).ρ) = 0 :=
      (markedMultiplicity_finrank t τ).trans (trivial_topMultiplicity (markedPrintedCover t) τ.ρ ht)
    exact (hzero s).trans (hzero printedCoverBase).symm

set_option maxHeartbeats 400000 in
theorem rank_eq_reference_aux (s : PrintedCoverIndex) (b : Fin expansion.size) :
    rank s b = rank printedCoverBase b := by
  let H := expansion.subgroup b
  let χ := expansion.character b
  let τ := simpleCharacterRep PrintedReflectionGroup
  have he (t : PrintedCoverIndex) : rank t b =
      ∑ i, Module.finrank ℂ (rfd_eigen (τ i).ρ H χ) *
        Module.finrank ℂ (rfd_mult (τ i) (markedPeriodFDRep t).ρ) := by
    change papersMult H (markedPeriodFDRep t) χ = _
    rw [← rfd_finrank_eigen_eq_papersMult]
    let e := LinearEquiv.ofBijective (rfd_eigenEval τ (markedPeriodFDRep t).ρ H χ)
      (rfd_eigenEval_bijective τ (markedPeriodFDRep t).ρ (fun _ ↦ inferInstance)
        (fun i j ↦ (simpleCharacterRep_iso_iff _ i j).mp) (simpleCharacterRep_covers _) H χ)
    rw [← e.finrank_eq, Module.finrank_pi_fintype]
    simp only [Module.finrank_tensorProduct]
  rw [he, he]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·) (markedMultiplicity_eq s (τ i))

private theorem charSum {H : Type} [Group H] [Fintype H] (χ : H →* ℂˣ) :
    (∑ x : H, (χ x : ℂ)) = if χ = 1 then (Fintype.card H : ℂ) else 0 := by
  classical
  by_cases h : χ = 1
  · simp only [h, MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, if_true]
  · rw [if_neg h]
    obtain ⟨y, hy⟩ : ∃ y, χ y ≠ 1 := by
      by_contra hn
      apply h
      apply MonoidHom.ext
      intro y
      exact not_ne_iff.mp fun hy ↦ hn ⟨y, hy⟩
    have hy' : (χ y : ℂ) ≠ 1 := fun he ↦ hy (Units.ext he)
    have he : (χ y : ℂ) * (∑ x : H, (χ x : ℂ)) = ∑ x : H, (χ x : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x ↦ by
        simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul]
    apply (mul_eq_zero.mp (show ((χ y : ℂ) - 1) * (∑ x : H, (χ x : ℂ)) = 0 by
      rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hy')

private theorem mem_powerSubgroup_iff {A : Type} [CommGroup A] (c : A) {d : ℕ}
    (hd : d ∣ orderOf c) (hc : orderOf c ≠ 0) (x : Subgroup.zpowers c) :
    x.val ∈ Subgroup.zpowers (c ^ (orderOf c / d)) ↔ orderOf x.val ∣ d := by
  constructor
  · intro hx
    rw [← orderOf_pow_orderOf_div hc hd]
    exact orderOf_dvd_of_mem_zpowers hx
  · intro hx
    have hf := orderOf_pos_iff.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨k, hk⟩ := hf.mem_powers_iff_mem_zpowers.mpr x.property
    change c ^ k = x.val at hk
    have hpow : c ^ (k * d) = 1 :=
      (pow_mul c k d).trans
        ((congrArg (fun a : A ↦ a ^ d) hk).trans (orderOf_dvd_iff_pow_eq_one.mp hx))
    have hdiv : orderOf c / d ∣ k := by
      apply Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hc))
      rw [Nat.div_mul_cancel hd]
      exact orderOf_dvd_of_pow_eq_one hpow
    obtain ⟨j, rfl⟩ := hdiv
    rw [← hk, pow_mul]
    exact Subgroup.npow_mem_zpowers _ _

private instance finiteCharacterPowers {H : Type} [Group H] [Finite H] (χ : H →* ℂˣ) :
    Finite (Subgroup.zpowers χ) := by
  letI : Fintype H := Fintype.ofFinite H
  have hp : χ ^ Fintype.card H = 1 := by
    ext x
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one, map_one]
  have hf := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Fintype.card_pos, hp⟩
  exact Finite.of_equiv (Fin (orderOf χ)) (finEquivZPowers hf)

private theorem geometricCharSum {H : Type} [Group H] [Finite H] (χ : H →* ℂˣ)
    {d : ℕ} (hd : d ∣ orderOf χ) (hm : orderOf χ ≠ 0) (x : H) :
    (∑ ψ : Subgroup.zpowers (χ ^ (orderOf χ / d)), (ψ.val x : ℂ)) =
      if χ x ^ (orderOf χ / d) = 1 then (d : ℂ) else 0 := by
  classical
  let c := χ ^ (orderOf χ / d)
  have hc : orderOf c = d := orderOf_pow_orderOf_div hm hd
  have hfin : IsOfFinOrder c := orderOf_pos_iff.mp
    (hc.symm ▸ Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm))
  have hcx : c x = χ x ^ (orderOf χ / d) := by
    simp only [c, MonoidHom.pow_apply]
  have hsum : (∑ ψ : Subgroup.zpowers c, (ψ.val x : ℂ)) =
      ∑ i ∈ Finset.range (orderOf c), (c x : ℂ) ^ i := by
    refine (Fintype.sum_equiv (finEquivZPowers hfin)
      (fun i ↦ (c x : ℂ) ^ (i : ℕ)) (fun ψ ↦ (ψ.val x : ℂ)) ?_).symm.trans ?_
    · intro i
      change (c x : ℂ) ^ (i : ℕ) = ((c ^ (i : ℕ)) x : ℂ)
      simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    · exact Fin.sum_univ_eq_sum_range (fun i ↦ (c x : ℂ) ^ i) (orderOf c)
  change (∑ ψ : Subgroup.zpowers c, (ψ.val x : ℂ)) =
    (if χ x ^ (orderOf χ / d) = 1 then (d : ℂ) else 0)
  rw [hsum, hc, ← hcx]
  by_cases h : c x = 1
  · simp only [h, if_true, Units.val_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  · have h' : (c x : ℂ) ≠ 1 := fun he ↦ h (Units.ext he)
    have hp := congrArg (fun ψ : H →* ℂˣ ↦ (ψ x : ℂ)) (pow_orderOf_eq_one c)
    rw [hc] at hp
    simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, MonoidHom.one_apply, Units.val_one] at hp
    rw [if_neg h, geom_sum_eq h', hp, sub_self, zero_div]

private theorem primitiveCharSum {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (x : H) :
    (cyclotomicCoefficient H χ x.val : ℂ) =
      ∑ ψ ∈ (Finset.univ : Finset (Subgroup.zpowers χ)).filter
        (fun ψ ↦ orderOf ψ.val = orderOf χ), (ψ.val x : ℂ) := by
  classical
  let f (n : ℕ) := ∑ ψ ∈ (Finset.univ : Finset (Subgroup.zpowers χ)).filter
    (fun ψ ↦ orderOf ψ.val = n), (ψ.val x : ℂ)
  let g (n : ℕ) : ℂ := if χ x ^ (orderOf χ / n) = 1 then (n : ℂ) else 0
  have hm := (supplier_character_order H χ).1
  have hs : ∀ n > 0, n ∈ {n | n ∣ orderOf χ} → (∑ i ∈ n.divisors, f i) = g n := by
    intro n hn hd
    have hrewrite :
        (∑ i ∈ n.divisors, f i) =
          ∑ ψ ∈ (Finset.univ : Finset (Subgroup.zpowers χ)).filter
            (fun ψ ↦ orderOf ψ.val ∣ n), (ψ.val x : ℂ) := by
      simp only [f, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [Finset.sum_ite_eq]
      by_cases hdvd : orderOf ψ.val ∣ n
      · have hmem : orderOf ψ.val ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩
        rw [if_pos hmem, if_pos hdvd]
      · have hmem : orderOf ψ.val ∉ n.divisors := fun h ↦ hdvd (Nat.dvd_of_mem_divisors h)
        rw [if_neg hmem, if_neg hdvd]
    change (∑ i ∈ n.divisors, f i) =
      (if χ x ^ (orderOf χ / n) = 1 then (n : ℂ) else 0)
    rw [hrewrite, ← geometricCharSum χ hd (Nat.ne_of_gt hm)]
    let e : {ψ : Subgroup.zpowers χ // orderOf ψ.val ∣ n} ≃
        Subgroup.zpowers (χ ^ (orderOf χ / n)) :=
      { toFun := fun ψ ↦ ⟨ψ.val.val, (mem_powerSubgroup_iff χ hd (Nat.ne_of_gt hm) ψ.val).mpr ψ.property⟩
        invFun := fun ψ ↦
          let y : Subgroup.zpowers χ := ⟨ψ.val,
            Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers χ _) ψ.property⟩
          ⟨y, (mem_powerSubgroup_iff χ hd (Nat.ne_of_gt hm) y).mp ψ.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    letI : Fintype {ψ : Subgroup.zpowers χ // orderOf ψ.val ∣ n} := Fintype.ofFinite _
    refine (Finset.sum_subtype (p := fun ψ : Subgroup.zpowers χ ↦ orderOf ψ.val ∣ n)
      (F := inferInstance) (Finset.univ.filter (fun ψ : Subgroup.zpowers χ ↦ orderOf ψ.val ∣ n))
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun ψ ↦ (ψ.val x : ℂ))).trans ?_
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have h := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    (R := ℂ) (f := f) (g := g) {n | n ∣ orderOf χ}
    (fun _ _ hmn hn ↦ dvd_trans hmn hn)).mp hs (orderOf χ) hm (dvd_refl _)
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b ↦ ArithmeticFunction.moebius a • g b)] at h
  change (cyclotomicCoefficient H χ x.val : ℂ) = f (orderOf χ)
  refine Eq.trans ?_ h
  simp only [cyclotomicCoefficient, dif_pos x.property, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : χ x ^ (orderOf χ / d) = 1
  · simp only [g, hd, if_true, Int.cast_mul, Int.cast_natCast, zsmul_eq_mul, mul_comm]
  · simp only [g, hd, if_false, Int.cast_zero, smul_zero]

private theorem charBlock_convolution {H : Type} [Group H] [Fintype H]
    (S : Finset (H →* ℂˣ)) (x : H) :
    (∑ y : H, (∑ α ∈ S, (α y : ℂ)) * (∑ β ∈ S, (β (y⁻¹ * x) : ℂ))) =
      (Fintype.card H : ℂ) * ∑ β ∈ S, (β x : ℂ) := by
  classical
  have hexpand (y : H) :
      (∑ α ∈ S, (α y : ℂ)) * (∑ β ∈ S, (β (y⁻¹ * x) : ℂ)) =
        ∑ α ∈ S, ∑ β ∈ S, (α y : ℂ) * (β (y⁻¹ * x) : ℂ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.mul_sum _ _ _
  simp only [hexpand]
  rw [Finset.sum_comm]
  calc
    _ = ∑ α ∈ S, ∑ β ∈ S,
        (∑ y : H, ((α * β⁻¹) y : ℂ)) * (β x : ℂ) := by
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro β _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      change (α y : ℂ) * (β (y⁻¹ * x) : ℂ) =
        ((α y * (β y)⁻¹ : ℂˣ) : ℂ) * (β x : ℂ)
      simp only [map_mul, map_inv, Units.val_mul, mul_assoc]
    _ = _ := by
      simp only [charSum, mul_inv_eq_one, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      calc
        _ = ∑ α ∈ S, (Fintype.card H : ℂ) * (α x : ℂ) := by
          apply Finset.sum_congr rfl
          intro α ha
          simp only [ha, if_true]
        _ = _ := (Finset.mul_sum ..).symm

set_option maxHeartbeats 400000 in
theorem cyclotomicCoefficient_square_aux {G Λ : Type} [Group G] [Fintype G] [AddCommGroup Λ]
    (H : Subgroup G) (χ : H →* ℂˣ) (σ : G →* AddMonoid.End Λ) :
    integralAction σ (cyclotomicCoefficient H χ) *
      integralAction σ (cyclotomicCoefficient H χ) =
      Nat.card H • integralAction σ (cyclotomicCoefficient H χ) := by
  classical
  let a : H → ℤ := fun x ↦ cyclotomicCoefficient H χ x.val
  have he : integralAction σ (cyclotomicCoefficient H χ) = integralAction (σ.comp H.subtype) a := by
    unfold integralAction
    change (∑ g, cyclotomicCoefficient H χ g • σ g) =
      ∑ g : H, cyclotomicCoefficient H χ g.val • σ g.val
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ H))
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun g ↦ cyclotomicCoefficient H χ g • σ g)]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro g _ hg
    have hn : g ∉ H := fun h ↦ hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [cyclotomicCoefficient, dif_neg hn, zero_smul]
  rw [he]
  apply integralAction_square
  intro x
  let S := (Finset.univ : Finset (Subgroup.zpowers χ)).filter
    (fun ψ ↦ orderOf ψ.val = orderOf χ)
  let e : Subgroup.zpowers χ ↪ (H →* ℂˣ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hchar (y : H) : (a y : ℂ) = ∑ ψ ∈ S.map e, (ψ y : ℂ) := by
    rw [Finset.sum_map]
    exact primitiveCharSum H χ y
  have hs : (integralConvolution a a x : ℂ) = (Nat.card H : ℂ) * (a x : ℂ) := by
    simp only [integralConvolution, Int.cast_sum, Int.cast_mul, hchar, Nat.card_eq_fintype_card]
    exact charBlock_convolution (S.map e) x
  rw [nsmul_eq_mul]
  exact_mod_cast hs

private theorem markedPeriod_character_inverse (s : PrintedCoverIndex)
    (g : PrintedReflectionGroup) :
    (markedPeriodFDRep s).character g⁻¹ = (markedPeriodFDRep s).character g := by
  let D := markedPrintedGeometricPrymFamily.cover s
  letI : Module.Finite ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_finite (by simp)
  letI : Module.Free ℤ (b3_periodLattice ℂ D.C) := b3_periodLattice_free
  rw [← rfd_star_character]
  change star (LinearMap.trace ℂ _ ((b4_latticeAct ℂ (C := D.C) g).toIntLinearMap.baseChange ℂ)) =
    LinearMap.trace ℂ _ ((b4_latticeAct ℂ (C := D.C) g).toIntLinearMap.baseChange ℂ)
  rw [LinearMap.trace_baseChange]
  exact star_intCast _

private theorem occurrence_conjugate (s : PrintedCoverIndex)
    (i : OccurringCharacterIndex (markedPeriodFDRep s).ρ) :
    0 < Module.finrank ℂ (rfd_mult
      (simpleCharacterRep PrintedReflectionGroup (simpleCharacterConjugate PrintedReflectionGroup i.val))
      (markedPeriodFDRep s).ρ) := by
  let W := markedPeriodFDRep s
  let τ := simpleCharacterRep PrintedReflectionGroup i.val
  let τbar := simpleCharacterRep PrintedReflectionGroup
    (simpleCharacterConjugate PrintedReflectionGroup i.val)
  have hc (g : PrintedReflectionGroup) : τbar.character g = τ.character g⁻¹ := by
    change (simpleCharacterRep _ (simpleCharacterConjugate _ i.val)).character g =
      (simpleCharacterRep _ i.val).character g⁻¹
    rw [simpleCharacterRep_character]
    change star (i.val.val g) = _
    rw [← simpleCharacterRep_character PrintedReflectionGroup i.val]
    exact rfd_star_character _ g
  have he : (Module.finrank ℂ (rfd_mult τbar W.ρ) : ℂ) =
      Module.finrank ℂ (rfd_mult τ W.ρ) := by
    rw [(rfd_multEquiv τbar W.ρ).finrank_eq, (rfd_multEquiv τ W.ρ).finrank_eq]
    rw [rfd_finrank_intertwiningMap, rfd_finrank_intertwiningMap]
    apply congrArg ((Fintype.card PrintedReflectionGroup : ℂ)⁻¹ * ·)
    refine Fintype.sum_equiv (Equiv.inv PrintedReflectionGroup) _ _ fun g ↦ ?_
    change W.character g * τbar.character g⁻¹ = W.character g⁻¹ * τ.character g⁻¹⁻¹
    rw [hc, markedPeriod_character_inverse s]
  have he' : Module.finrank ℂ (rfd_mult τbar W.ρ) =
      Module.finrank ℂ (rfd_mult τ W.ρ) := by exact_mod_cast he
  rw [he']
  exact i.property

set_option maxHeartbeats 400000 in
theorem retained_identity_aux (s : PrintedCoverIndex) : RetainedIdentity s := by
  let W := markedPeriodFDRep s
  let τ (i : OccurringCharacterIndex W.ρ) := simpleCharacterRep PrintedReflectionGroup i.val
  let τbar (i : OccurringCharacterIndex W.ρ) := simpleCharacterRep PrintedReflectionGroup
    (simpleCharacterConjugate PrintedReflectionGroup i.val)
  let η (j : OccurringQuaternionicIndex W.ρ) := simpleCharacterRep PrintedReflectionGroup j.val.val
  letI : ∀ b : Fin expansion.size, Fintype (expansion.subgroup b) := fun _ ↦ Fintype.ofFinite _
  have hbar (i : OccurringCharacterIndex W.ρ) (g : PrintedReflectionGroup) :
      (τbar i).character g = (τ i).character g⁻¹ := by
    change (simpleCharacterRep _ (simpleCharacterConjugate _ i.val)).character g =
      (simpleCharacterRep _ i.val).character g⁻¹
    rw [simpleCharacterRep_character]
    change star (i.val.val g) = _
    rw [← simpleCharacterRep_character PrintedReflectionGroup i.val]
    exact rfd_star_character _ g
  change supplierIntegralCharacter τ τbar η (FDRep.of printedRepresentation) =
    ∑ b ∈ support, expansion.weight b • papersA τ τbar η
      (expansion.subgroup b) (expansion.character b)
  rw [supplier_integral_brauer τ τbar η _ expansion.subgroup expansion.character
    expansion.weight expansion.identity]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  by_cases hw : expansion.weight b = 0
  · rw [hw, zero_smul]
  by_cases ho : 3 ≤ orderOf (expansion.character b)
  · have hz : rank printedCoverBase b = 0 := by
      by_contra hne
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, ho, Nat.pos_of_ne_zero hne⟩)
    have hr : papersMult (expansion.subgroup b) W (expansion.character b) = 0 :=
      (rank_eq_reference_aux s b).trans hz
    rw [supplier_zero_rank_terms_zero τ τbar η _ _ W
      (fun i ↦ occurringCharacter_subgroup_retraction W.ρ i (expansion.subgroup b))
      (fun i ↦ occurringCharacter_subgroup_retraction W.ρ
        ⟨simpleCharacterConjugate _ i.val, occurrence_conjugate s i⟩ (expansion.subgroup b))
      (fun j ↦ occurringCharacter_subgroup_retraction W.ρ j.val (expansion.subgroup b)) hr,
      smul_zero]
  · have hp := (supplier_character_order (expansion.subgroup b) (expansion.character b)).1
    have hd : orderOf (expansion.character b) ∣ 2 := by
      rcases (show orderOf (expansion.character b) = 1 ∨
        orderOf (expansion.character b) = 2 by omega) with h | h <;>
        simp only [h, one_dvd, dvd_refl]
    rw [supplier_real_terms_zero τ τbar η hbar (occurringQuaternionic_form W.ρ) _ _
      (orderOf_dvd_iff_pow_eq_one.mp hd), smul_zero]

#print axioms rank_eq_reference_aux
#print axioms cyclotomicCoefficient_square_aux
#print axioms retained_identity_aux

end HodgeLean.Foundations.Program.G34Native.MarkedSupplierProjectors
