module

public import HodgeLean.Foundations.Program.G34Native.PeripheralSpherePresentation
import HodgeLean.Foundations.Program.G34Native.RiemannExplicitMarking

@[expose] public section

/-! # Reordering a sphere presentation while retaining peripheral paths -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- An arbitrary enumeration retains geometric peripheral representatives through the
basis-conjugating reordering used in the B4 construction.
Source: `RiemannRochTop_presentation_reorder`; Hatcher §1.3;
Fried, Israel J. Math. 179 (2010), §§1.1–1.2. -/
theorem peripheral_sphere_enumerated (B : Set (OnePoint ℂ)) (hB : B.Finite)
    (hi : OnePoint.infty ∈ B) (hne : ∃ a : ℂ, (a : OnePoint ℂ) ∈ B)
    {r : ℕ} (b : Fin r ≃ B) (o : ↥Bᶜ) :
    ∃ γ : Fin r → FundamentalGroup ↥Bᶜ o,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup ↥Bᶜ o →* H, ∀ i, φ (γ i) = v i) ∧
      ∀ i, ∃ L : PeripheralLasso B o (b i), FundamentalGroup.fromPath ⟦L.loop⟧ = γ i := by
  obtain ⟨n, j, γ, hp, hu, hl⟩ := peripheral_sphere_ordered B hB hi hne o
  obtain ⟨e, he⟩ := RiemannRochTop_puncture_enumeration B hi j
  let g : B → FundamentalGroup ↥Bᶜ o := fun a ↦ γ (e.symm a)
  have hn : (List.ofFn e).Nodup := List.nodup_ofFn.mpr e.injective
  have hb : (List.ofFn b).Nodup := List.nodup_ofFn.mpr b.injective
  have hperm : (List.ofFn e).Perm (List.ofFn b) := by
    apply (List.perm_ext_iff_of_nodup hn hb).mpr
    intro a
    constructor
    · intro _
      exact List.mem_ofFn.mpr ⟨b.symm a, b.apply_symm_apply a⟩
    · intro _
      exact List.mem_ofFn.mpr ⟨e.symm a, e.apply_symm_apply a⟩
  have hp' : ((List.ofFn e).map g).prod = 1 := by
    simpa only [List.map_ofFn, Function.comp_def, g, e.symm_apply_apply] using hp
  have hu' : ∀ (H : Type) [Group H] (v : B → H), ((List.ofFn e).map v).prod = 1 →
      ∃! φ : FundamentalGroup ↥Bᶜ o →* H, ∀ a, φ (g a) = v a := by
    intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hu H (fun i ↦ v (e i))
      (by simpa only [List.map_ofFn, Function.comp_def] using hv)
    refine ⟨φ, ?_, ?_⟩
    · intro a
      simpa only [e.apply_symm_apply] using hφ (e.symm a)
    · intro ψ hψ
      apply huniq
      intro i
      simpa only [g, e.symm_apply_apply] using hψ (e i)
  have hreorder : ∃ δ : B → FundamentalGroup ↥Bᶜ o,
      ((List.ofFn b).map δ).prod = 1 ∧ (∀ a, IsConj (g a) (δ a)) ∧
      ∀ (H : Type) [Group H] (v : B → H), ((List.ofFn b).map v).prod = 1 →
        ∃! φ : FundamentalGroup ↥Bᶜ o →* H, ∀ a, φ (δ a) = v a := by
    classical
    by_cases heq : List.ofFn e = List.ofFn b
    · exact ⟨g, RiemannRochTop_presentation_reorder_of_eq heq g hp' hu'⟩
    · exact RiemannRochTop_presentation_reorder hperm hn g hp' hu'
  obtain ⟨δ, hδ, hc, hδu⟩ := hreorder
  refine ⟨fun i ↦ δ (b i), ?_, ?_, ?_⟩
  · simpa only [List.map_ofFn, Function.comp_def] using hδ
  · intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hδu H (fun a ↦ v (b.symm a))
      (by simpa only [List.map_ofFn, Function.comp_def, b.symm_apply_apply] using hv)
    refine ⟨φ, fun i ↦ by simpa only [b.symm_apply_apply] using hφ (b i), ?_⟩
    intro ψ hψ
    apply huniq
    intro a
    simpa only [b.apply_symm_apply] using hψ (b.symm a)
  · intro i
    have heq : (b i : OnePoint ℂ) =
        Fin.cases OnePoint.infty (fun k ↦ ((j k : ℂ) : OnePoint ℂ)) (e.symm (b i)) := by
      rw [← he, e.apply_symm_apply]
    have hl' : ∃ L : PeripheralLasso B o (b i),
        FundamentalGroup.fromPath ⟦L.loop⟧ = γ (e.symm (b i)) := by
      have transport (z z' : OnePoint ℂ) (hz : z = z')
          (h : ∃ L : PeripheralLasso B o z,
            FundamentalGroup.fromPath ⟦L.loop⟧ = γ (e.symm (b i))) :
          ∃ L : PeripheralLasso B o z',
            FundamentalGroup.fromPath ⟦L.loop⟧ = γ (e.symm (b i)) := by
        cases hz
        exact h
      exact transport _ _ heq.symm (hl (e.symm (b i)))
    obtain ⟨L, hL⟩ := hl'
    exact L.conjugate _ (by rw [hL]; exact hc (b i))

#print axioms peripheral_sphere_enumerated
end HodgeLean.Foundations.Program.G34Native
