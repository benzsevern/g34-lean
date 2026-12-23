module

public import HodgeLean.Foundations.Program.PrymParabolicIntersectionIntegralCup

@[expose] public section

/-! # Scalar cup invariance for arbitrary finite Nielsen tuples -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}
  (g : Fin r → G) (hp : (List.ofFn g).prod = 1)
  (hg : Subgroup.closure (Set.range g) = ⊤)
include hp hg

/-- The scalar cellular cup calculation on the original tuple, retaining integral cycle evaluations.
Source: Hatcher, Algebraic Topology, §3.2; the Alexander–Whitney formula and its coboundary identity. -/
theorem cellularCup_boundary {K : Type} [Field K] (c : hg2_Edge G r → K) :
    hg2_orient.sum (fun τ n ↦ (n : K) * hg2_delta1 K K g c τ) = 0 := by
  let l : (hg2_Edge G r →₀ ℤ) →ₗ[ℤ] K := Finsupp.linearCombination ℤ c
  have he : l ∘ₗ hg2_bd2 ℤ g =
      Finsupp.linearCombination ℤ (hg2_delta1 K K g c) := by
    ext τ
    simp [l, hg2_bd2, hg2_delta1, LinearMap.funLeft]
  have h := LinearMap.congr_fun he hg2_orient
  have hbd : hg2_bd2 ℤ g hg2_orient = 0 := by
    change hg2_orient ∈ LinearMap.ker (hg2_bd2 ℤ g)
    rw [hg2_cycles2 g hp hg]
    exact Submodule.mem_span_singleton_self _
  rw [LinearMap.comp_apply, hbd, map_zero] at h
  simpa only [Finsupp.linearCombination_apply, zsmul_eq_mul] using h.symm

/-- The scalar cellular cup calculation on the original tuple, retaining integral cycle evaluations.
Source: Hatcher, Algebraic Topology, §3.2; the Alexander–Whitney formula and its coboundary identity. -/
theorem cellularCup_coboundary_left {K : Type} [Field K] (φ : hg2_Vert g → K)
    (β : hg2_Edge G r → K) (hβ : hg2_delta1 K K g β = 0) :
    hga_cupEval K g (hg2_delta0 K K g φ) β = 0 := by
  let c : hg2_Edge G r → K := fun ε ↦ φ (hg2_src g ε) * β ε
  have he (τ : hg2_Tri G r) :
      hg2_delta0 K K g φ (hg2_face2 τ) * β (hg2_face0 g τ) =
        hg2_delta1 K K g c τ := by
    have hs : hg2_src g (hg2_face0 g τ) =
        hg2_tgt g (hg2_face2 τ) := by
      rcases τ with ⟨i, x⟩ | ⟨i, x⟩
      · rfl
      · have hc : ((x * (g i)⁻¹ : G) :
            G ⧸ Subgroup.zpowers (g i)) = (x : G ⧸ _) := by
          rw [QuotientGroup.eq]
          simp
        simp only [hg2_face0, hg2_src, hg2_face2, hg2_tgt, hc]
    have hs' : hg2_src g (hg2_face1 τ) =
        hg2_src g (hg2_face2 τ) := by
      rcases τ with ⟨i, x⟩ | ⟨i, x⟩ <;> rfl
    have hb := congrFun hβ τ
    change β (hg2_face0 g τ) - β (hg2_face1 τ) + β (hg2_face2 τ) = 0 at hb
    change (φ (hg2_tgt g (hg2_face2 τ)) - φ (hg2_src g (hg2_face2 τ))) *
      β (hg2_face0 g τ) = c (hg2_face0 g τ) - c (hg2_face1 τ) + c (hg2_face2 τ)
    dsimp only [c]
    rw [hs, hs']
    linear_combination -φ (hg2_src g (hg2_face2 τ)) * hb
  unfold hga_cupEval
  simp_rw [he]
  exact cellularCup_boundary g hp hg c

/-- The scalar cellular cup calculation on the original tuple, retaining integral cycle evaluations.
Source: Hatcher, Algebraic Topology, §3.2; the Alexander–Whitney formula and its coboundary identity. -/
theorem cellularCup_coboundary_right {K : Type} [Field K] (α : hg2_Edge G r → K)
    (hα : hg2_delta1 K K g α = 0) (φ : hg2_Vert g → K) :
    hga_cupEval K g α (hg2_delta0 K K g φ) = 0 := by
  let c : hg2_Edge G r → K := fun ε ↦ α ε * φ (hg2_tgt g ε)
  have he (τ : hg2_Tri G r) :
      α (hg2_face2 τ) * hg2_delta0 K K g φ (hg2_face0 g τ) =
        -hg2_delta1 K K g c τ := by
    have hs : hg2_src g (hg2_face0 g τ) =
        hg2_tgt g (hg2_face2 τ) := by
      rcases τ with ⟨i, x⟩ | ⟨i, x⟩
      · rfl
      · have hc : ((x * (g i)⁻¹ : G) :
            G ⧸ Subgroup.zpowers (g i)) = (x : G ⧸ _) := by
          rw [QuotientGroup.eq]
          simp
        simp only [hg2_face0, hg2_src, hg2_face2, hg2_tgt, hc]
    have ht : hg2_tgt g (hg2_face0 g τ) =
        hg2_tgt g (hg2_face1 τ) := by
      rcases τ with ⟨i, x⟩ | ⟨i, x⟩
      · rfl
      · simp only [hg2_face0, hg2_face1, hg2_tgt, hg2_Q_rotate g hp,
          mul_inv_rev, mul_assoc]
    have ha := congrFun hα τ
    change α (hg2_face0 g τ) - α (hg2_face1 τ) + α (hg2_face2 τ) = 0 at ha
    change α (hg2_face2 τ) *
      (φ (hg2_tgt g (hg2_face0 g τ)) - φ (hg2_src g (hg2_face0 g τ))) =
        -(c (hg2_face0 g τ) - c (hg2_face1 τ) + c (hg2_face2 τ))
    dsimp only [c]
    rw [hs, ht]
    linear_combination φ (hg2_tgt g (hg2_face1 τ)) * ha
  unfold hga_cupEval
  simp_rw [he, mul_neg]
  rw [Finsupp.sum_neg]
  change -(hg2_orient.sum (fun τ n ↦ n * hg2_delta1 K K g c τ)) = 0
  rw [cellularCup_boundary g hp hg, neg_zero]

/-- The scalar cellular cup calculation on the original tuple, retaining integral cycle evaluations.
Source: Hatcher, Algebraic Topology, §3.2; the Alexander–Whitney formula and its coboundary identity. -/
theorem cellularCup_eq_of_cycle_evaluations {K : Type} [Field K]
    (α α' β β' : hg2_Edge G r → K)
    (hα : hg2_delta1 K K g α' = 0) (hβ : hg2_delta1 K K g β = 0)
    (ha : ∀ z : LinearMap.ker (hg2_bd1 ℤ g),
      z.1.sum (fun ε n ↦ (n : K) * α ε) = z.1.sum (fun ε n ↦ (n : K) * α' ε))
    (hb : ∀ z : LinearMap.ker (hg2_bd1 ℤ g),
      z.1.sum (fun ε n ↦ (n : K) * β ε) = z.1.sum (fun ε n ↦ (n : K) * β' ε)) :
    hga_cupEval K g α β = hga_cupEval K g α' β' := by
  have ha0 (z : LinearMap.ker (hg2_bd1 ℤ g)) :
      z.1.sum (fun ε n ↦ (n : K) * (α - α') ε) = 0 := by
    change (∑ ε ∈ z.1.support, (z.1 ε : K) * (α ε - α' ε)) = 0
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (ha z)
  have hb0 (z : LinearMap.ker (hg2_bd1 ℤ g)) :
      z.1.sum (fun ε n ↦ (n : K) * (β - β') ε) = 0 := by
    change (∑ ε ∈ z.1.support, (z.1 ε : K) * (β ε - β' ε)) = 0
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hb z)
  obtain ⟨φ, hφ⟩ := hga_field_coboundary_of_zero_cycles g (α - α') ha0
  obtain ⟨ψ, hψ⟩ := hga_field_coboundary_of_zero_cycles g (β - β') hb0
  have hl := cellularCup_coboundary_left g hp hg φ β hβ
  have hr := cellularCup_coboundary_right g hp hg α' hα ψ
  rw [hφ] at hl
  rw [hψ] at hr
  have hleft : hga_cupEval K g (α - α') β =
      hga_cupEval K g α β - hga_cupEval K g α' β := by
    simp only [hga_cupEval, Pi.sub_apply, sub_mul, mul_sub, Finsupp.sum_sub]
  have hright : hga_cupEval K g α' (β - β') =
      hga_cupEval K g α' β - hga_cupEval K g α' β' := by
    simp only [hga_cupEval, Pi.sub_apply, mul_sub, Finsupp.sum_sub]
  rw [hleft] at hl
  rw [hright] at hr
  exact (sub_eq_zero.mp hl).trans (sub_eq_zero.mp hr)

#print axioms cellularCup_boundary
#print axioms cellularCup_coboundary_left
#print axioms cellularCup_coboundary_right
#print axioms cellularCup_eq_of_cycle_evaluations
end HodgeLean.Foundations.Program.G34Native
