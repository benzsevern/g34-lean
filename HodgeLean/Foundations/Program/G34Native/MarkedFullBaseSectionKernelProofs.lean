module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSectionKernelDefs

import HodgeLean.Foundations.Library.Hurwitz.SectionQuotient
import Mathlib.Tactic.Group

public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy

theorem sectionQuotient_ker_eq_normalClosure_sectionRelators_aux
    {A B C : Type*} [Group A] [Group B] [Group C]
    (i : A →* B) (p : B →* C) (s : C →* B)
    (hs : p.comp s = MonoidHom.id C) (hexact : i.range = p.ker) :
    ((QuotientGroup.mk' (Subgroup.normalClosure (s.range : Set B))).comp i).ker =
      Subgroup.normalClosure (sectionRelators i s) := by
  classical
  let N := Subgroup.normalClosure (sectionRelators i s)
  let q := QuotientGroup.mk' N
  let t := QuotientGroup.mk' (Subgroup.normalClosure (s.range : Set B))
  have ht (b : C) : t (s b) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨b, rfl⟩)
  have hkill (r : A) (hr : r ∈ sectionRelators i s) : t (i r) = 1 := by
    obtain ⟨a, b, hab⟩ := hr
    rw [hab, map_mul, map_mul, map_mul, map_inv, map_inv, ht, one_mul,
      inv_one, mul_one, mul_inv_cancel]
  have hsame {a a' : A} (h : i a = i a') : q a = q a' := by
    have hr : a * a'⁻¹ ∈ sectionRelators i s := by
      refine ⟨1, 1, ?_⟩
      rw [map_mul, map_inv, h, mul_inv_cancel, map_one, map_one]
      simp only [inv_one, mul_one]
    have hq := (QuotientGroup.eq_one_iff (a * a'⁻¹)).2 (Subgroup.subset_normalClosure hr)
    change q (a * a'⁻¹) = 1 at hq
    rw [map_mul, map_inv, mul_inv_eq_one] at hq
    exact hq
  have hconj (a : A) (b : C) :
      ∃ u : A, i u = s b * i a * (s b)⁻¹ ∧ q u = q a := by
    have ha : i a ∈ p.ker := hexact ▸ (show i a ∈ i.range from ⟨a, rfl⟩)
    have hm : s b * i a * (s b)⁻¹ ∈ p.ker :=
      (inferInstance : p.ker.Normal).conj_mem (i a) ha (s b)
    rw [← hexact] at hm
    obtain ⟨u, hu⟩ := hm
    refine ⟨u, hu, ?_⟩
    have hr : u * a⁻¹ ∈ sectionRelators i s := by
      exact ⟨a, b, by rw [map_mul, map_inv, hu]⟩
    have hq := (QuotientGroup.eq_one_iff (u * a⁻¹)).2 (Subgroup.subset_normalClosure hr)
    change q (u * a⁻¹) = 1 at hq
    rwa [map_mul, map_inv, mul_inv_eq_one] at hq
  let factor := Library.Hurwitz.factor_of_range_eq_ker i p s hs hexact
  let F := fun g : B ↦ q (Classical.choose (factor g))
  have hF (g : B) (a : A) (ha : g = i a * s (p g)) : F g = q a :=
    hsame (mul_right_cancel ((Classical.choose_spec (factor g)).symm.trans ha))
  have hi (a : A) : p (i a) = 1 :=
    MonoidHom.mem_ker.mp (hexact ▸ (show i a ∈ i.range from ⟨a, rfl⟩))
  let f : B →* A ⧸ N :=
    { toFun := F
      map_one' := by
        rw [hF 1 1 (by rw [map_one p, map_one s, map_one i, mul_one]), map_one]
      map_mul' := by
        intro g g'
        obtain ⟨a, ha⟩ := factor g
        obtain ⟨a', ha'⟩ := factor g'
        obtain ⟨u, hu, hqu⟩ := hconj a' (p g)
        have hprod : g * g' = i (a * u) * s (p (g * g')) := by
          rw [map_mul i, hu, map_mul p, map_mul s]
          conv_lhs => rw [ha, ha']
          group
        rw [hF _ _ hprod, hF _ _ ha, hF _ _ ha', map_mul, hqu] }
  have hf_section (b : C) : f (s b) = 1 := by
    change F (s b) = 1
    have hb : p (s b) = b := DFunLike.congr_fun hs b
    rw [hF (s b) 1 (by rw [hb, map_one, one_mul]), map_one]
  have hf_fibre (a : A) : f (i a) = q a := by
    change F (i a) = q a
    exact hF (i a) a (by rw [hi, map_one, mul_one])
  apply le_antisymm
  · intro a ha
    have ha' : i a ∈ Subgroup.normalClosure (s.range : Set B) :=
      (QuotientGroup.eq_one_iff (i a)).1 (MonoidHom.mem_ker.mp ha)
    have hle : Subgroup.normalClosure (s.range : Set B) ≤ f.ker :=
      Subgroup.normalClosure_le_normal (fun _ ⟨b, hb⟩ ↦
        MonoidHom.mem_ker.mpr (hb ▸ hf_section b))
    exact (QuotientGroup.eq_one_iff a).1 ((hf_fibre a).symm.trans
      (MonoidHom.mem_ker.mp (hle ha')))
  · exact Subgroup.normalClosure_le_normal (fun r hr ↦ MonoidHom.mem_ker.mpr (hkill r hr))

theorem sectionRelator_map_eq_one_aux
    {A B C G J : Type*} [Group A] [Group B] [Group C] [Group G]
    (i : A →* B) (s : C →* B) (m : A →* G)
    (γ : J → A)
    (hgen : Subgroup.closure (Set.range γ) = ⊤)
    (hker_i : i.ker ≤ m.ker)
    (hreturn : ∀ (b : C) (j : J), ∃ a : A,
      i a = s b * i (γ j) * (s b)⁻¹ ∧ m a = m (γ j))
    (r : A) (hr : r ∈ sectionRelators i s) :
    m r = 1 := by
  obtain ⟨a, b, hab⟩ := hr
  let K : Subgroup A :=
    { carrier := {v | ∃ u : A, i u = s b * i v * (s b)⁻¹ ∧ m u = m v}
      one_mem' := ⟨1, by rw [map_one i, mul_one, mul_inv_cancel], rfl⟩
      mul_mem' := by
        rintro v w ⟨u, hu, hmu⟩ ⟨t, ht, hmt⟩
        refine ⟨u * t, ?_, ?_⟩
        · rw [map_mul, map_mul, hu, ht]
          group
        · rw [map_mul, map_mul, hmu, hmt]
      inv_mem' := by
        rintro v ⟨u, hu, hmu⟩
        refine ⟨u⁻¹, ?_, ?_⟩
        · rw [map_inv, map_inv, hu]
          group
        · rw [map_inv, map_inv, hmu] }
  have hK : Subgroup.closure (Set.range γ) ≤ K :=
    (Subgroup.closure_le K).mpr (fun _ ⟨j, hj⟩ ↦ hj ▸ hreturn b j)
  have ha : a ∈ K := hK (hgen.symm ▸ Subgroup.mem_top a)
  obtain ⟨u, hu, hmu⟩ := ha
  have heq : i r = i (u * a⁻¹) := by rw [map_mul, map_inv, hu, hab]
  have hk : r * (u * a⁻¹)⁻¹ ∈ i.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_inv, heq, mul_inv_cancel]
  have hm := MonoidHom.mem_ker.mp (hker_i hk)
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_inv, hmu, mul_inv_cancel] at hm
  exact hm

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromy
