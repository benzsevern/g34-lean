module

public import HodgeLean.Foundations.Library.Hilbert.CechRedundantHZero
public import HodgeLean.Foundations.Library.Hilbert.CoordinateLocalization

@[expose] public section

/-! # Invertibility of the deleted coordinate on the deletion kernel -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- The inserted increasing tuple avoids coordinate zero. -/
theorem insertFirstCoordinateIdx_zero_notMem {n i : ℕ} (s : Idx n i) :
    0 ∉ Idx.img (n + 1) (insertFirstCoordinateIdx s) := by
  rw [insertFirstCoordinateIdx_image]
  rintro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  exact Fin.succ_ne_zero j hj

/-- Vanishing on all intersections avoiding coordinate zero characterizes the
kernel of the original deletion map. -/
theorem dropFirstCoordinate_eq_zero_iff {n i : ℕ} (D : GradedModule ℂ (n + 1))
    (x : GradedModule.cochain D i) :
    dropFirstCoordinateCochain D i x = 0 ↔
      ∀ s : Idx (n + 1) i, 0 ∉ Idx.img (n + 1) s → x s = 0 := by
  constructor
  · exact dropFirstCoordinate_kernel_supported D x
  · intro hx
    funext s
    change (insertFirstCoordinateIdxSectionEquiv D s).symm (x (insertFirstCoordinateIdx s)) = 0
    rw [hx _ (insertFirstCoordinateIdx_zero_notMem s), map_zero]

/-- Multiplication by a coordinate power preserves the deletion kernel. -/
theorem dropFirstCoordinate_raise_zero {n i : ℕ} (D : GradedModule ℂ (n + 1))
    (N : ℕ) (j : Fin (n + 1 + 1)) (x : GradedModule.cochain D i)
    (hx : dropFirstCoordinateCochain D i x = 0) :
    dropFirstCoordinateCochain (D.shift N) i
      ((GradedModule.coordinateRaiseHom D N j).cochainMap i x) = 0 := by
  apply (dropFirstCoordinate_eq_zero_iff _ _).mpr
  intro s hs
  change (GradedModule.coordinateRaiseHom D N j).secMap _ (x s) = 0
  rw [dropFirstCoordinate_kernel_supported D x hx s hs, map_zero]

/-- The native differential preserves the deletion kernel. -/
theorem dropFirstCoordinate_d_zero {n i : ℕ} (D : GradedModule ℂ (n + 1))
    (x : GradedModule.cochain D i) (hx : dropFirstCoordinateCochain D i x = 0) :
    dropFirstCoordinateCochain D (i + 1) (GradedModule.d D i x) = 0 := by
  have h := LinearMap.congr_fun (dropFirstCoordinateCochain_comm D i) x
  change dropFirstCoordinateCochain D (i + 1) (GradedModule.d D i x) =
    GradedModule.d (dropFirstCoordinate D) i (dropFirstCoordinateCochain D i x) at h
  rw [h, hx, map_zero]

/-- Checked: every power of the deleted coordinate is injective on the
cochain deletion kernel. Its supported intersections all invert that coordinate.
Source: Hartshorne II.5 and III.4, localization on intersections containing the deleted chart. -/
theorem kernel_firstCoordinate_raise_injective {n i : ℕ}
    (D : GradedModule ℂ (n + 1)) (N : ℕ)
    (x y : GradedModule.cochain D i)
    (hx : dropFirstCoordinateCochain D i x = 0)
    (hy : dropFirstCoordinateCochain D i y = 0)
    (hxy : (GradedModule.coordinateRaiseHom D N 0).cochainMap i x =
      (GradedModule.coordinateRaiseHom D N 0).cochainMap i y) : x = y := by
  classical
  funext s
  by_cases hs : 0 ∈ Idx.img (n + 1) s
  · exact GradedModule.coordinateRaiseHom_secMap_injective D N 0 hs (congrFun hxy s)
  · rw [dropFirstCoordinate_kernel_supported D x hx s hs,
      dropFirstCoordinate_kernel_supported D y hy s hs]

/-- Divide a kernel cochain by a power of coordinate zero on its supported
intersections and set the other components equal to zero. -/
def kernelFirstCoordinateDivide {n : ℕ} (D : GradedModule ℂ (n + 1))
    (N i : ℕ) (x : GradedModule.cochain (D.shift N) i) : GradedModule.cochain D i :=
  fun s => if hs : 0 ∈ Idx.img (n + 1) s then
    GradedModule.coordinateShiftEquiv D N 0 hs (x s) else 0

theorem kernelFirstCoordinateDivide_drop {n : ℕ} (D : GradedModule ℂ (n + 1))
    (N i : ℕ) (x : GradedModule.cochain (D.shift N) i) :
    dropFirstCoordinateCochain D i (kernelFirstCoordinateDivide D N i x) = 0 := by
  classical
  apply (dropFirstCoordinate_eq_zero_iff _ _).mpr
  intro s hs
  exact dif_neg hs

theorem kernelFirstCoordinateDivide_spec {n : ℕ} (D : GradedModule ℂ (n + 1))
    (N i : ℕ) (x : GradedModule.cochain (D.shift N) i)
    (hx : dropFirstCoordinateCochain (D.shift N) i x = 0) :
    (GradedModule.coordinateRaiseHom D N 0).cochainMap i
      (kernelFirstCoordinateDivide D N i x) = x := by
  classical
  funext s
  change (GradedModule.coordinateRaiseHom D N 0).secMap _
    (kernelFirstCoordinateDivide D N i x s) = x s
  by_cases hs : 0 ∈ Idx.img (n + 1) s
  · rw [kernelFirstCoordinateDivide, dif_pos hs]
    exact (GradedModule.coordinateShiftEquiv D N 0 hs).symm_apply_apply (x s)
  · rw [kernelFirstCoordinateDivide, dif_neg hs, map_zero,
      dropFirstCoordinate_kernel_supported (D.shift N) x hx s hs]

/-- Checked: if a power of the first coordinate makes a kernel cocycle a
boundary inside the kernel, the original cocycle is already such a boundary.
The primitive is divided on the deleted chart, rather than lifted arbitrarily.
Source: Hartshorne II.5 and III.4, invertibility on the relative Čech complex. -/
theorem kernel_firstCoordinate_reflects_boundary {n i : ℕ}
    (D : GradedModule ℂ (n + 1)) (N : ℕ)
    (z : GradedModule.cochain D (i + 1))
    (hz : dropFirstCoordinateCochain D (i + 1) z = 0)
    (v : GradedModule.cochain (D.shift N) i)
    (hv : dropFirstCoordinateCochain (D.shift N) i v = 0)
    (hdv : GradedModule.d (D.shift N) i v =
      (GradedModule.coordinateRaiseHom D N 0).cochainMap (i + 1) z) :
    ∃ u, dropFirstCoordinateCochain D i u = 0 ∧ GradedModule.d D i u = z := by
  let u := kernelFirstCoordinateDivide D N i v
  have hu := kernelFirstCoordinateDivide_drop D N i v
  refine ⟨u, hu, ?_⟩
  apply kernel_firstCoordinate_raise_injective D N _ z (dropFirstCoordinate_d_zero D u hu) hz
  have hcomm := LinearMap.congr_fun
    (GradedModule.Hom.cochainMap_comm (GradedModule.coordinateRaiseHom D N 0) i).symm u
  change (GradedModule.coordinateRaiseHom D N 0).cochainMap (i + 1) (GradedModule.d D i u) =
    GradedModule.d (D.shift N) i
      ((GradedModule.coordinateRaiseHom D N 0).cochainMap i u) at hcomm
  rw [hcomm, kernelFirstCoordinateDivide_spec D N i v hv, hdv]

#print axioms insertFirstCoordinateIdx_zero_notMem
#print axioms dropFirstCoordinate_eq_zero_iff
#print axioms dropFirstCoordinate_raise_zero
#print axioms dropFirstCoordinate_d_zero
#print axioms kernel_firstCoordinate_raise_injective
#print axioms kernelFirstCoordinateDivide
#print axioms kernelFirstCoordinateDivide_drop
#print axioms kernelFirstCoordinateDivide_spec
#print axioms kernel_firstCoordinate_reflects_boundary
end HodgeLean.Foundations.Library.Hilbert
