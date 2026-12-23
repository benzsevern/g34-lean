module

public import HodgeLean.Foundations.Representation.SupplierClassDataDefs
public import HodgeLean.Papers.PapersSupplyProofs

@[expose] public section

/-! # Conjugation transport for supplier orbits
-/

namespace HodgeLean.SupplierClassData
open HodgeLean.Papers

lemma conjugate_orbit_rel {G : Type*} [Group G] (H : Subgroup G)
    (g u w : G) (hw : w * g * w⁻¹ = u) (a b : G ⧸ H)
    (hab : MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H) a b) :
    MulAction.orbitRel (Subgroup.zpowers u) (G ⧸ H) (w • a) (w • b) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab ⊢
  obtain ⟨⟨k, hk⟩, hka⟩ := hab
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
  refine ⟨⟨u ^ j, Subgroup.zpow_mem _ (Subgroup.mem_zpowers u) j⟩, ?_⟩
  rw [Subgroup.mk_smul] at hka ⊢
  have he : w * g ^ j * w⁻¹ = u ^ j := by
    rw [← hw]
    exact map_zpow (MulAut.conj w) g j
  rw [← he, ← hka]
  simp only [mul_smul, inv_smul_smul]

noncomputable def conjugateOrbitEquiv {G : Type*} [Group G] (H : Subgroup G)
    (g u w : G) (hw : w * g * w⁻¹ = u) :
    Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)) ≃
      Quotient (MulAction.orbitRel (Subgroup.zpowers u) (G ⧸ H)) where
  toFun := Quotient.map' (w • ·) (conjugate_orbit_rel H g u w hw)
  invFun := Quotient.map' (w⁻¹ • ·) (conjugate_orbit_rel H u g w⁻¹ (by rw [← hw]; group))
  left_inv := by intro q; induction q using Quotient.inductionOn' with
                | h a => exact congrArg Quotient.mk'' (inv_smul_smul w a)
  right_inv := by intro q; induction q using Quotient.inductionOn' with
                 | h a => exact congrArg Quotient.mk'' (smul_inv_smul w a)

lemma conjugate_period {G : Type*} [Group G] (H : Subgroup G)
    (g u w : G) (hw : w * g * w⁻¹ = u) (a : G ⧸ H) :
    Function.minimalPeriod (u • ·) (w • a) = Function.minimalPeriod (g • ·) a := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, smul_iterate]
  have he : u ^ n * w = w * g ^ n := by
    rw [← hw, ← MulAut.conj_apply, ← map_pow, MulAut.conj_apply]
    group
  rw [← mul_smul, he, mul_smul]
  exact (MulAction.injective w).eq_iff

lemma conjugate_exp_val {G : Type*} [Group G] {m : ℕ} (H : Subgroup G)
    (χ : H →* Multiplicative (ZMod m)) (g u w x : G) (hw : w * g * w⁻¹ = u) :
    papersExpVal H χ u (w * x) = papersExpVal H χ g x := by
  unfold papersExpVal
  have hp := conjugate_period H g u w hw (x : G ⧸ H)
  simp only [MulAction.Quotient.smul_coe, smul_eq_mul] at hp
  congr 2
  apply Subtype.ext
  simp only [hp]
  have he : u ^ Function.minimalPeriod (g • ·) (x : G ⧸ H) =
      w * g ^ Function.minimalPeriod (g • ·) (x : G ⧸ H) * w⁻¹ := by
    rw [← hw]
    exact (map_pow (MulAut.conj w) g _).symm
  rw [he]
  group

lemma exps_conjugate {G : Type*} [Group G] [Finite G] {m : ℕ} (H : Subgroup G)
    (χ : H →* Multiplicative (ZMod m)) (g u w : G) (hw : w * g * w⁻¹ = u) :
    papersExps H χ g = papersExps H χ u := by
  classical
  let e := conjugateOrbitEquiv H g u w hw
  have hv : ∀ q, Multiplicative.toAdd (χ (papersLocalMonodromy H u (e q))) =
      Multiplicative.toAdd (χ (papersLocalMonodromy H g q)) := by
    intro q
    rw [papersExpVal_eq H χ g q q.out.out
      (by rw [QuotientGroup.out_eq', Quotient.out_eq']),
      papersExpVal_eq H χ u (e q) (w * q.out.out),
      conjugate_exp_val H χ g u w _ hw]
    change Quotient.mk'' ((w * q.out.out : G) : G ⧸ H) = _
    change Quotient.mk'' (w • (q.out.out : G ⧸ H)) = _
    rw [QuotientGroup.out_eq']
    change Quotient.mk'' (w • q.out) = Quotient.map' (w • ·) (conjugate_orbit_rel H g u w hw) q
    conv_rhs => rw [← Quotient.out_eq' q]
    rfl
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers u) (G ⧸ H))) := Fintype.ofFinite _
  unfold papersExps
  congr 1
  calc
    _ = Finset.univ.val.map (fun q => Multiplicative.toAdd (χ (papersLocalMonodromy H u (e q)))) := by
      congr 1; funext q; exact (hv q).symm
    _ = _ := by
      change Finset.univ.val.map ((fun q => Multiplicative.toAdd (χ (papersLocalMonodromy H u q))) ∘ e) = _
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

end HodgeLean.SupplierClassData
