module

public import HodgeLean.Foundations.Program.G34Native.CellularCupRepresentatives

@[expose] public section

/-! # Bilinear scalar cup evaluation and characters on integral cycles -/
set_option maxHeartbeats 200000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ} (g : Fin r → G)

/-- Scalar cellular cup evaluation as a rational bilinear form, retaining the
specified oriented triangles.
Source: Hatcher, Algebraic Topology, §3.2, Alexander–Whitney cup product. -/
def scalarCellularCup : LinearMap.BilinForm ℚ (hg2_Edge G r → ℚ) where
  toFun α :=
    { toFun β := hga_cupEval ℚ g α β
      map_add' β γ := by
        simp only [hga_cupEval, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' q β := by
        simp only [hga_cupEval, Finsupp.sum, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro τ _
        ring }
  map_add' α β := by
    ext γ
    change hga_cupEval ℚ g (α + β) γ = hga_cupEval ℚ g α γ + hga_cupEval ℚ g β γ
    simp only [hga_cupEval, Finsupp.sum, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' q α := by
    ext β
    change hga_cupEval ℚ g (q • α) β = q * hga_cupEval ℚ g α β
    simp only [hga_cupEval, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    ring

/-- Evaluating scalar cochains on every integral cellular cycle is rational-linear.
Source: Hatcher, Algebraic Topology, §3.1, cycle evaluation. -/
def scalarCycleEvaluation :
    (hg2_Edge G r → ℚ) →ₗ[ℚ] (LinearMap.ker (hg2_bd1 ℤ g) → ℚ) where
  toFun α z := z.1.sum (fun e n => (n : ℚ) * α e)
  map_add' α β := by
    ext z
    simp only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' q α := by
    ext z
    change z.1.sum (fun e n => (n : ℚ) * (q • α) e) =
      q * z.1.sum (fun e n => (n : ℚ) * α e)
    simp only [Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

/-- The same rational character evaluated on the class of each integral cycle.
Source: Hatcher, Algebraic Topology, §3.1, homology characters. -/
def characterOnCycles : (hg2_H1 ℤ g →+ ℚ) →ₗ[ℚ] (LinearMap.ker (hg2_bd1 ℤ g) → ℚ) where
  toFun χ z := χ (Submodule.Quotient.mk z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end HodgeLean.Foundations.Program.G34Native
