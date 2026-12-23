module

public import HodgeLean.Foundations.Program.G34Native.AffineCutBasepoint
public import HodgeLean.Foundations.Program.HurwitzPrymCovSphere

@[expose] public section

/-! # Embedded radial cuts based at infinity

Inverting segments based at zero constructs arms from infinity. Translating the
inversion pole off the secants makes the arms disjoint for any finite affine marks.
-/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- Inversion preserves noncollinearity of two vectors with the origin.
Source: the coordinate formulas for complex inversion. -/
theorem cutDet_inv_ne {u v : ℂ} (h : cutDet u v ≠ 0) :
    cutDet u⁻¹ v⁻¹ ≠ 0 := by
  have hu : u ≠ 0 := by intro he; apply h; simp [cutDet, he]
  have hv : v ≠ 0 := by intro he; apply h; simp [cutDet, he]
  have hnu := (Complex.normSq_pos.mpr hu).ne'
  have hnv := (Complex.normSq_pos.mpr hv).ne'
  have he : cutDet u⁻¹ v⁻¹ = -(cutDet u v) / (Complex.normSq u * Complex.normSq v) := by
    simp only [cutDet, Complex.inv_re, Complex.inv_im]
    field_simp
    ring
  rw [he]
  exact div_ne_zero (neg_ne_zero.mpr h) (mul_ne_zero hnu hnv)

/-- Inversion followed by translation takes zero to infinity and the inverse displacement
of a mark back to that same mark.
Source: complex inversion and translation on the one-point compactification. -/
def cutInversion (o : ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  b4cov_sphInvHomeo.trans (Homeomorph.addRight o).onePointCongr

@[simp] theorem cutInversion_zero (o : ℂ) :
    cutInversion o (0 : ℂ) = OnePoint.infty := by
  change OnePoint.map (Homeomorph.addRight o) (b4cov_sphInv (0 : ℂ)) = _
  rw [b4cov_sphInv_zero]
  rfl

@[simp] theorem cutInversion_displacement {o b : ℂ} (h : b ≠ o) :
    cutInversion o (((b - o)⁻¹ : ℂ) : OnePoint ℂ) = (b : OnePoint ℂ) := by
  change OnePoint.map (Homeomorph.addRight o)
    (b4cov_sphInv (((b - o)⁻¹ : ℂ) : OnePoint ℂ)) = (b : OnePoint ℂ)
  rw [b4cov_sphInv_coe (inv_ne_zero (sub_ne_zero.mpr h)), inv_inv]
  change ((b - o + o : ℂ) : OnePoint ℂ) = _
  rw [sub_add_cancel]

#print axioms cutDet_inv_ne
#print axioms cutInversion_zero
#print axioms cutInversion_displacement
end HodgeLean.Foundations.Program.G34Native
