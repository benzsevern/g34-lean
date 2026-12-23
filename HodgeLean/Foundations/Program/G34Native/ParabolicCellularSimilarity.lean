module

public import HodgeLean.Foundations.Program.PrymParabolicCup

@[expose] public section

/-! # The normalized similarity for the algebraic cellular comparison -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix
namespace HodgeLean.Foundations.Program.G34Native
variable {G K ι : Type*} [Group G] [Fintype G] [Field K] [StarRing K]
  [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- The explicit Shapiro map as a linear equivalence, retaining its representative map.
Source: Brown, Cohomology of Groups, Ch. III, §5; `hg4_shapiroH1_bijective`. -/
def parabolicCellularEquiv (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (hp : (List.ofFn g).prod = 1) :
    pc_Vpar (pc_tuple σ g) ≃ₗ[K] hg_eqH1 σ g :=
  LinearEquiv.ofBijective (hg4_shapiroH1 σ g) (hg4_shapiroH1_bijective σ g hp)

/-- On all cellular classes, not just selected cocycles, inverse Shapiro has the exact
normalization given by the group order. This comparison concerns the algebraic complex.
Source: Hatcher, Algebraic Topology, §3.2; `hg4_cupH1_shapiro`. -/
theorem parabolicCellularEquiv_cup (σ : G →* Matrix ι ι K) (g : Fin r → G)
    (hp : (List.ofFn g).prod = 1) (H : Matrix ι ι K) (hh : Hᴴ = H)
    (hi : ∀ s, (σ s)ᴴ * H * σ s = H) (x y : hg_eqH1 σ g) :
    hg4_cupH1 σ g H x y = (Fintype.card G : K) *
      pc_SPar (pc_tuple σ g) H ((parabolicCellularEquiv σ g hp).symm x)
        ((parabolicCellularEquiv σ g hp).symm y) := by
  have h := hg4_cupH1_shapiro σ g hp H hh hi
    ((parabolicCellularEquiv σ g hp).symm x) ((parabolicCellularEquiv σ g hp).symm y)
  change hg4_cupH1 σ g H
    ((parabolicCellularEquiv σ g hp) ((parabolicCellularEquiv σ g hp).symm x))
    ((parabolicCellularEquiv σ g hp) ((parabolicCellularEquiv σ g hp).symm y)) = _ at h
  simpa only [LinearEquiv.apply_symm_apply] using h

/-- A similarity with the cellular form converts to a similarity with the parameter cup
form, multiplying the scale by the actual group order. The input is an explicit map of spaces.
Source: Brown, Ch. III, §5; Hatcher, §3.2; `parabolicCellularEquiv_cup`. -/
theorem parabolicCellularSimilarity {V : Type*} [AddCommGroup V] [Module K V]
    (σ : G →* Matrix ι ι K) (g : Fin r → G) (hp : (List.ofFn g).prod = 1)
    (H : Matrix ι ι K) (hh : Hᴴ = H) (hi : ∀ s, (σ s)ᴴ * H * σ s = H)
    (F : V → V → K) (e : V ≃ₗ[K] hg_eqH1 σ g) (c θ : K)
    (he : ∀ x y, F x y = c * (θ * hg4_cupH1 σ g H (e x) (e y))) :
    ∃ f : V ≃ₗ[K] pc_Vpar (pc_tuple σ g),
      ∀ x y, F x y = (c * (Fintype.card G : K)) *
        (θ * pc_SPar (pc_tuple σ g) H (f x) (f y)) := by
  refine ⟨e.trans (parabolicCellularEquiv σ g hp).symm, ?_⟩
  intro x y
  simp only [LinearEquiv.trans_apply]
  rw [he, parabolicCellularEquiv_cup σ g hp H hh hi]
  ring

#print axioms parabolicCellularEquiv
#print axioms parabolicCellularEquiv_cup
#print axioms parabolicCellularSimilarity
end HodgeLean.Foundations.Program.G34Native
