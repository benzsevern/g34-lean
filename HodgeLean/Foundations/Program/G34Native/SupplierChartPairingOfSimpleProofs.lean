module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryLabelEnumeration

/-! # Pairing of a simple chart exponent list (proofs)

Proof of unit G4 (a).
-/

@[expose] public section

noncomputable section

open HodgeLean.Papers
open scoped BigOperators

namespace HodgeLean.Foundations.Program

open HodgeLean.Foundations.Program.SupplierSchoenRoute

private theorem pairList_length (L : List (ℕ × ℕ)) :
    (L.flatMap fun p => [p.1, p.2]).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem pairList_get (L : List (ℕ × ℕ)) (i : Fin L.length) :
    (L.flatMap fun p => [p.1, p.2])[2 * i.val]'(by rw [pairList_length]; omega) = L[i].1 ∧
    (L.flatMap fun p => [p.1, p.2])[2 * i.val + 1]'(by rw [pairList_length]; omega) = L[i].2 := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons p L ih =>
    rcases i with ⟨n, hn⟩
    cases n with
    | zero => simp only [Fin.getElem_fin, List.flatMap_cons, List.cons_append, List.nil_append,
        Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ,
        and_self]
    | succ n =>
      have hn' : n < L.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hn
      have hh := ih ⟨n, hn'⟩
      simpa only [Fin.getElem_fin, Nat.mul_succ, Nat.add_assoc, List.flatMap_cons, List.cons_append,
        List.nil_append, List.getElem_cons_succ] using hh

/-- A simple list in the positive residue range has an occurrence-preserving pairing (the list
form of G4 (a); same argument as G32's `selectedPairIndices_of_simple`). -/
private theorem pairing_of_simple_list {m : ℕ} {α : List ℕ}
    (hs : IsSimpleExps m α) (hb : ∀ a ∈ α, 0 < a ∧ a < m) :
    ∃ (r : ℕ) (σ : Fin (2 * r) ≃ Fin α.length),
      ∀ i : Fin r, α[σ ⟨2 * i.val, by omega⟩] +
        α[σ ⟨2 * i.val + 1, by omega⟩] = m := by
  classical
  obtain ⟨L, hp, hmod⟩ := hs
  let l := L.flatMap fun p => [p.1, p.2]
  have hl : ∀ b ∈ l, b ≠ 0 := fun b h => ne_of_gt (hb b (hp.mem_iff.mp h)).1
  obtain ⟨e, he⟩ := s0_label_enumeration (fun i : Fin α.length => α[i]) l
    (fun i => ne_of_gt (hb _ (List.getElem_mem i.isLt)).1) hl (by
      intro w hw
      rw [← List.sum_ofFn]
      change (List.ofFn fun i : Fin α.length => w α[i.val]).sum = _
      rw [List.ofFn_getElem_eq_map]
      exact (hp.map w).sum_eq.symm)
  let d : Fin (2 * L.length) ≃ Fin l.length := finCongr (pairList_length L).symm
  refine ⟨L.length, d.trans e, fun i => ?_⟩
  have he0 := he (d ⟨2 * i.val, by omega⟩)
  have he1 := he (d ⟨2 * i.val + 1, by omega⟩)
  have hg := pairList_get L i
  change α[e (d ⟨2 * i.val, by omega⟩)] + α[e (d ⟨2 * i.val + 1, by omega⟩)] = m
  rw [he0, he1]
  change (L.flatMap fun p => [p.1, p.2])[2 * i.val]'
    (by rw [pairList_length]; omega) +
    (L.flatMap fun p => [p.1, p.2])[2 * i.val + 1]'
    (by rw [pairList_length]; omega) = m
  rw [hg.1, hg.2]
  have hm := hmod L[i] (List.getElem_mem i.isLt)
  have h0 := hb L[i].1 (hp.mem_iff.mp (by
    apply List.mem_flatMap.mpr
    exact ⟨L[i], List.getElem_mem i.isLt, by simp⟩))
  have h1 := hb L[i].2 (hp.mem_iff.mp (by
    apply List.mem_flatMap.mpr
    exact ⟨L[i], List.getElem_mem i.isLt, by simp⟩))
  have hsum : L[i].1 + L[i].2 < 2 * m := by omega
  have hdiv : m ∣ L[i].1 + L[i].2 := Nat.dvd_of_mod_eq_zero hm
  obtain ⟨q, hq⟩ := hdiv
  have hqpos : 0 < q := by nlinarith [h0.1]
  have hqlt : q < 2 := by nlinarith [h0.1, h0.2]
  have : q = 1 := by omega
  simpa only [this, Nat.mul_one] using hq

theorem supplierChartExponentBounds_holds_aux {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) : SupplierChartExponentBounds S := by
  intro t
  have ha := List.getElem_mem (l := supplier_chart_exponents S) t.isLt
  change (supplier_chart_exponents S)[t] ∈ papersExpsList S.H S.χ S.classList at ha
  rw [papersExpsList, Multiset.mem_toList, Multiset.mem_map] at ha
  obtain ⟨b, hb, he⟩ := ha
  rw [← he]
  exact ⟨ZMod.val_pos.mpr (papersExpsTuple_ne_zero S.H S.χ S.classList b hb), ZMod.val_lt b⟩

theorem supplierChartPairing_of_simple_aux {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (hs : IsSimpleExps S.m (supplier_chart_exponents S))
    (hexp : SupplierChartExponentBounds S) : Nonempty (SupplierChartPairing S) := by
  obtain ⟨r, σ, hp⟩ := pairing_of_simple_list hs (fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact hexp ⟨i, hi⟩)
  exact ⟨⟨r, σ, hp⟩⟩

theorem supplierChartPairing_of_real_aux {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (hreal : ∀ g ∈ S.classList, ∃ w : G, w * g * w⁻¹ = g⁻¹)
    (hprod : S.classList.prod = 1) : Nonempty (SupplierChartPairing S) :=
  supplierChartPairing_of_simple_aux S
    (papers_g34_exps_tuple_simple S.H S.χ S.classList hreal hprod)
    (supplierChartExponentBounds_holds_aux S)

theorem SupplierChartPairing.two_mul_r_aux {G : Type} [Group G] [Finite G]
    {S : SupplierChartData G} (P : SupplierChartPairing S) :
    2 * P.r = (supplier_chart_exponents S).length := by
  simpa only [Fintype.card_fin] using Fintype.card_congr P.σ

end HodgeLean.Foundations.Program
