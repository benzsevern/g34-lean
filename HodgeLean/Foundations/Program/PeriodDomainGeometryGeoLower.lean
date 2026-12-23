module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryGeoProj

@[expose] public section

/-!
# The strictly lower Hodge part of an operator

At a point `G` of the period domain let `E_p = π_{F^p} - π_{F^{p+1}}`, with `π_{F^p}` the
projection onto `F^p` along `σF^{n-p+1}`; on Hodge pieces `E_p` is the Hodge projection onto
`H^{p,n-p}`. The operator `π_G(A) = Σ_p (1 - π_{F^p}) A E_p` fixes the elements of the chart model
`𝔫(σG)`, which map `H^{p,n-p}` into `σF^{n-p+1}`, and kills the operators preserving every `F^p`.
-/

noncomputable section

open Module Set Filter Topology
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {n : ℤ} {Q : LinearMap.BilinForm ℚ V} {f : ℤ → ℕ}

local notation "EV" => EuclideanSpace ℂ (Fin (finrank ℂ (ℂ ⊗[ℚ] V)))

variable (Q) in
/-- The strictly lower Hodge part `Σ_p (1 - π_{F^p}) A (π_{F^p} - π_{F^{p+1}})` of an operator,
over the window `[a, c]`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3 (the decomposition `𝔤 = 𝔫⁻ ⊕ 𝔭`). -/
def PeriodDomainGeometryGeo_lowerE (a c : ℤ) (G : d1b_Flag V) (A : EV →L[ℂ] EV) : EV →L[ℂ] EV :=
  ∑ p ∈ Finset.Icc a c, (1 - PeriodDomainGeometryGeo_obl Q G p) * A *
    (PeriodDomainGeometryGeo_obl Q G p - PeriodDomainGeometryGeo_obl Q G (p + 1))

example (G : d1b_Flag V) : PeriodDomainGeometryGeo_lowerE Q 0 0 G 0 = 0 := by
  simp [PeriodDomainGeometryGeo_lowerE]

theorem PeriodDomainGeometryGeo_obl_of_mem {G : d1b_Flag V} (hD : G ∈ d1_PeriodDomain n Q f)
    {p : ℤ} {z : ℂ ⊗[ℚ] V} (hz : z ∈ G p) :
    PeriodDomainGeometryGeo_obl Q G p (d1b_euclid V z) = d1b_euclid V z := by
  rw [PeriodDomainGeometryGeo_obl_apply (PeriodDomainGeometryGeo_mem_compactDual hD)
    (PeriodDomainGeometryGeo_isUnit_hodgeOp hD p)]
  rw [Submodule.projection_apply_of_mem_left _ hz]

theorem PeriodDomainGeometryGeo_obl_of_mem_conj {G : d1b_Flag V}
    (hD : G ∈ d1_PeriodDomain n Q f) {p : ℤ} {z : ℂ ⊗[ℚ] V}
    (hz : z ∈ (G (n - p + 1)).map (sigmaQ V)) :
    PeriodDomainGeometryGeo_obl Q G p (d1b_euclid V z) = 0 := by
  have hG := PeriodDomainGeometryGeo_mem_compactDual hD
  rw [PeriodDomainGeometryGeo_obl_apply hG (PeriodDomainGeometryGeo_isUnit_hodgeOp hD p)]
  rw [Submodule.projection_apply_of_mem_right, map_zero]
  rw [PeriodDomainGeometryGeo_orth_eq hG p]
  exact hz

/-- On a Hodge piece `H^{r,n-r}`, `π_{F^p}` is the identity for `p ≤ r` and zero for `p > r`. -/
theorem PeriodDomainGeometryGeo_obl_piece {G : d1b_Flag V} (hD : G ∈ d1_PeriodDomain n Q f)
    {r : ℤ} {y : ℂ ⊗[ℚ] V} (hy : y ∈ d1_hodgePiece n G (r, n - r)) (p : ℤ) :
    PeriodDomainGeometryGeo_obl Q G p (d1b_euclid V y) = if p ≤ r then d1b_euclid V y else 0 := by
  have hG := PeriodDomainGeometryGeo_mem_compactDual hD
  have hy' : y ∈ G r ⊓ (G (n - r)).map (sigmaQ V) := by
    change y ∈ if r + (n - r) = n then G r ⊓ (G (n - r)).map (sigmaQ V) else ⊥ at hy
    rwa [if_pos (by omega)] at hy
  split_ifs with hpr
  · exact PeriodDomainGeometryGeo_obl_of_mem hD (hG.1.antitone hpr hy'.1)
  · exact PeriodDomainGeometryGeo_obl_of_mem_conj hD
      (Submodule.map_mono (hG.1.antitone (by omega)) hy'.2)

/-- On a Hodge piece `H^{r,n-r}` with `r` in the window, `π_G(A)` acts as `(1 - π_{F^r}) A`;
outside the window the piece vanishes. -/
theorem PeriodDomainGeometryGeo_lowerE_piece {G : d1b_Flag V} (hD : G ∈ d1_PeriodDomain n Q f)
    {a c : ℤ} (ha : G a = ⊤) (hc : G c = ⊥) (A : EV →L[ℂ] EV) {r : ℤ} {y : ℂ ⊗[ℚ] V}
    (hy : y ∈ d1_hodgePiece n G (r, n - r)) :
    PeriodDomainGeometryGeo_lowerE Q a c G A (d1b_euclid V y) =
      (1 - PeriodDomainGeometryGeo_obl Q G r) (A (d1b_euclid V y)) := by
  have hG := PeriodDomainGeometryGeo_mem_compactDual hD
  have hy' : y ∈ G r ⊓ (G (n - r)).map (sigmaQ V) := by
    change y ∈ if r + (n - r) = n then G r ⊓ (G (n - r)).map (sigmaQ V) else ⊥ at hy
    rwa [if_pos (by omega)] at hy
  have hE : ∀ p, (PeriodDomainGeometryGeo_obl Q G p - PeriodDomainGeometryGeo_obl Q G (p + 1))
      (d1b_euclid V y) = if p = r then d1b_euclid V y else 0 := by
    intro p
    rw [ContinuousLinearMap.sub_apply, PeriodDomainGeometryGeo_obl_piece hD hy,
      PeriodDomainGeometryGeo_obl_piece hD hy]
    split_ifs <;> first | omega | simp
  simp only [PeriodDomainGeometryGeo_lowerE, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.mul_apply, hE]
  by_cases hr : r ∈ Finset.Icc a c
  · rw [Finset.sum_eq_single r]
    · simp
    · intro p _ hpr; simp [hpr]
    · intro h; exact absurd hr h
  · have hy0 : y = 0 := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
      rcases hr with hr | hr
      · have hnd := PeriodDomainGeometryGeo_nondegenerate_of_mem hG.1
        have h1 : G (n - a + 1) = ⊥ := by
          rw [← PeriodDomainGeometryGeo_orth_eq hG a, ha]
          exact LinearMap.BilinForm.orthogonal_top_eq_bot hnd
        have h2 : G (n - r) = ⊥ := eq_bot_iff.mpr (h1 ▸ hG.1.antitone (by omega))
        have h3 : y ∈ (G (n - r)).map (sigmaQ V) := hy'.2
        rw [h2, Submodule.map_bot] at h3
        exact (Submodule.mem_bot ℂ).mp h3
      · have h2 : G r = ⊥ := eq_bot_iff.mpr (hc ▸ hG.1.antitone hr.le)
        have h3 : y ∈ G r := hy'.1
        rw [h2] at h3
        exact (Submodule.mem_bot ℂ).mp h3
    subst hy0
    simp

/-- Two operators agreeing on the Euclidean images of all Hodge pieces are equal. -/
theorem PeriodDomainGeometryGeo_ext_pieces {G : d1b_Flag V} (hD : G ∈ d1_PeriodDomain n Q f)
    {A B : EV →L[ℂ] EV}
    (h : ∀ r : ℤ, ∀ y ∈ d1_hodgePiece n G (r, n - r), A (d1b_euclid V y) = B (d1b_euclid V y)) :
    A = B := by
  classical
  have hint := d1_hodgePiece_isInternal hD.1.hodge
  ext1 v
  obtain ⟨x, rfl⟩ := (d1b_euclid V).surjective v
  have hx : x ∈ ⨆ i, d1_hodgePiece n G i := by rw [hint.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (d1_hodgePiece n G)
    (motive := fun y ↦ A (d1b_euclid V y) = B (d1b_euclid V y)) hx ?_ ?_ ?_
  · rintro ⟨r, s⟩ y hy
    by_cases hrs : r + s = n
    · have hs : s = n - r := by omega
      subst hs
      exact h r y hy
    · have : y = 0 := by
        rw [d1_hodgePiece_supported n G _ hrs] at hy
        exact (Submodule.mem_bot ℂ).mp hy
      subst this
      simp
  · simp
  · intro y z hy hz
    simp only [map_add, hy, hz]

/-- `π_G` fixes the chart model `𝔫(σG)`. -/
theorem PeriodDomainGeometryGeo_lowerE_nil {G : d1b_Flag V} (hD : G ∈ d1_PeriodDomain n Q f)
    {a c : ℤ} (ha : G a = ⊤) (hc : G c = ⊥) {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_nil Q (d1b_conj G)) :
    PeriodDomainGeometryGeo_lowerE Q a c G (PeriodDomainGeometryGeo_theta V X) =
      PeriodDomainGeometryGeo_theta V X := by
  refine PeriodDomainGeometryGeo_ext_pieces hD fun r y hy ↦ ?_
  rw [PeriodDomainGeometryGeo_lowerE_piece hD ha hc _ hy, PeriodDomainGeometryGeo_theta_apply,
    LinearEquiv.symm_apply_apply]
  have hy' : y ∈ G r ⊓ (G (n - r)).map (sigmaQ V) := by
    change y ∈ if r + (n - r) = n then G r ⊓ (G (n - r)).map (sigmaQ V) else ⊥ at hy
    rwa [if_pos (by omega)] at hy
  have hXy : X y ∈ (G (n - r + 1)).map (sigmaQ V) := by
    have := hX.2 (n - r) y hy'.2
    simpa [d1b_conj, sub_add_eq_add_sub] using this
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    PeriodDomainGeometryGeo_obl_of_mem_conj hD hXy, sub_zero]

/-- `π_G` kills the operators preserving every step of `G`. -/
theorem PeriodDomainGeometryGeo_lowerE_stab {G : d1b_Flag V} (hD : G ∈ d1_PeriodDomain n Q f)
    {a c : ℤ} (ha : G a = ⊤) (hc : G c = ⊥) {B : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hB : ∀ p, ∀ z ∈ G p, B z ∈ G p) :
    PeriodDomainGeometryGeo_lowerE Q a c G (PeriodDomainGeometryGeo_theta V B) = 0 := by
  refine PeriodDomainGeometryGeo_ext_pieces hD fun r y hy ↦ ?_
  rw [PeriodDomainGeometryGeo_lowerE_piece hD ha hc _ hy, PeriodDomainGeometryGeo_theta_apply,
    LinearEquiv.symm_apply_apply]
  have hy' : y ∈ G r ⊓ (G (n - r)).map (sigmaQ V) := by
    change y ∈ if r + (n - r) = n then G r ⊓ (G (n - r)).map (sigmaQ V) else ⊥ at hy
    rwa [if_pos (by omega)] at hy
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    PeriodDomainGeometryGeo_obl_of_mem hD (hB r y hy'.1), sub_self,
    ContinuousLinearMap.zero_apply]

end HodgeLean.Foundations.Program
