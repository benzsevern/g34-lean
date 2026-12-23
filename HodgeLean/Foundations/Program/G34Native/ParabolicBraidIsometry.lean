module

public import HodgeLean.Foundations.Program.G34Native.ParabolicBraidCup

@[expose] public section

/-! # Transport of the descended pairing across an adjacent braid -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Foundations.Parabolic
namespace HodgeLean.Foundations.Program.G34Native

/-- The path action on parabolic cohomology preserves the descended cup pairing.
Source: Deligne–Mostow, Publ. Math. IHES 63 (1986), §§2–3;
Dettweiler–Wewers, Israel J. Math. 156 (2006), §2.
The tuple convention is the existing `b4_braid`; both coordinates and
all prefixes enter the descended pairing. -/
theorem parabolic_braid_isometry_aux {G K ι : Type*} [Group G]
    [Field K] [StarRing K] [Fintype ι] [DecidableEq ι] {r : ℕ}
    (σ : G →* Matrix ι ι K) (hu : ∀ x, (σ x)ᴴ * 1 * σ x = 1)
    (g : Fin r → G) (hg : b4_Nielsen g)
    (a b : Fin r) (hab : b.val = a.val + 1) :
    ∃ e : pc_Vpar (pc_tuple σ g) ≃ₗ[K] pc_Vpar (pc_tuple σ (b4_braid a b g)),
      ∀ x y, pc_SPar (pc_tuple σ (b4_braid a b g)) 1 (e x) (e y) =
        pc_SPar (pc_tuple σ g) 1 x y := by
  have hne : a ≠ b := by intro h; subst b; omega
  have hgn := (b4_nielsen_braid_iff a b hab g).mpr hg
  have hp : ∀ t : Fin r → G, (List.ofFn t).prod = 1 →
      (List.ofFn (pc_tuple σ t)).prod = 1 := by
    intro t ht
    have h := congrArg σ ht
    change (List.ofFn (fun i => σ (t i))).prod = 1
    simpa only [map_list_prod, List.map_ofFn, map_one, Function.comp_def] using h
  have hT := hp g hg.1
  have hU := hp (b4_braid a b g) hgn.1
  refine ⟨braidQuotient σ g a b hab hne, ?_⟩
  intro x y
  induction x using Submodule.Quotient.induction_on with | _ x =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
      rw [braidQuotient_mk, braidQuotient_mk,
        pc_SPar_mk _ 1 hU (by simp only [Matrix.conjTranspose_one])
          (fun i => hu (b4_braid a b g i)),
        pc_SPar_mk _ 1 hT (by simp only [Matrix.conjTranspose_one]) (fun i => hu (g i)),
        pc_S_eq_invFree _ 1 hU (fun i => hu (b4_braid a b g i)),
        pc_S_eq_invFree _ 1 hT (fun i => hu (g i))]
      exact braidParameters_cup σ hu g a b hab hne x.1 y.1

#print axioms parabolic_braid_isometry_aux
end HodgeLean.Foundations.Program.G34Native
