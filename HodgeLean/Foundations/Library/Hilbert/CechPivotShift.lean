module

public import HodgeLean.Foundations.Library.Hilbert.CechPivotCochains
public import HodgeLean.Foundations.Library.Hilbert.CechKernelCoordinateShift

@[expose] public section

/-! # Inverting the pivot within the relative complex -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert.PivotDeletion
variable {n : ℕ} (k : Fin (n + 1 + 1))

/-- Multiplication by a coordinate power preserves the deletion kernel. -/
theorem raise_zero {i : ℕ} (D : GradedModule ℂ (n + 1))
    (N : ℕ) (j : Fin (n + 1 + 1)) (x : GradedModule.cochain D i)
    (hx : cochain k D i x = 0) :
    cochain k (D.shift N) i
      ((GradedModule.coordinateRaiseHom D N j).cochainMap i x) = 0 := by
  apply (cochain_zero_iff k _ _).mpr
  intro s hs
  change (GradedModule.coordinateRaiseHom D N j).secMap _ (x s) = 0
  rw [(cochain_zero_iff k D x).mp hx s hs, map_zero]

/-- The native differential preserves the deletion kernel. -/
theorem d_zero {i : ℕ} (D : GradedModule ℂ (n + 1))
    (x : GradedModule.cochain D i) (hx : cochain k D i x = 0) :
    cochain k D (i + 1) (GradedModule.d D i x) = 0 := by
  have h := LinearMap.congr_fun (cochain_comm k D i) x
  change cochain k D (i + 1) (GradedModule.d D i x) =
    GradedModule.d (dropCoordinate k D) i (cochain k D i x) at h
  rw [h, hx, map_zero]

/-- Checked: every power of the deleted coordinate is injective on the
cochain deletion kernel. Its supported intersections all invert that coordinate.
Source: Hartshorne II.5 and III.4, localization on intersections containing the deleted chart. -/
theorem raise_injective {i : ℕ}
    (D : GradedModule ℂ (n + 1)) (N : ℕ)
    (x y : GradedModule.cochain D i)
    (hx : cochain k D i x = 0)
    (hy : cochain k D i y = 0)
    (hxy : (GradedModule.coordinateRaiseHom D N k).cochainMap i x =
      (GradedModule.coordinateRaiseHom D N k).cochainMap i y) : x = y := by
  classical
  funext s
  by_cases hs : k ∈ Idx.img (n + 1) s
  · exact GradedModule.coordinateRaiseHom_secMap_injective D N k hs (congrFun hxy s)
  · rw [(cochain_zero_iff k D x).mp hx s hs,
      (cochain_zero_iff k D y).mp hy s hs]

/-- Divide a kernel cochain by a power of coordinate zero on its supported
intersections and set the other components equal to zero. -/
def divide  (D : GradedModule ℂ (n + 1))
    (N i : ℕ) (x : GradedModule.cochain (D.shift N) i) : GradedModule.cochain D i :=
  fun s => if hs : k ∈ Idx.img (n + 1) s then
    GradedModule.coordinateShiftEquiv D N k hs (x s) else 0

theorem divide_drop  (D : GradedModule ℂ (n + 1))
    (N i : ℕ) (x : GradedModule.cochain (D.shift N) i) :
    cochain k D i (divide k D N i x) = 0 := by
  classical
  apply (cochain_zero_iff k _ _).mpr
  intro s hs
  exact dif_neg hs

theorem divide_spec  (D : GradedModule ℂ (n + 1))
    (N i : ℕ) (x : GradedModule.cochain (D.shift N) i)
    (hx : cochain k (D.shift N) i x = 0) :
    (GradedModule.coordinateRaiseHom D N k).cochainMap i
      (divide k D N i x) = x := by
  classical
  funext s
  change (GradedModule.coordinateRaiseHom D N k).secMap _
    (divide k D N i x s) = x s
  by_cases hs : k ∈ Idx.img (n + 1) s
  · rw [divide, dif_pos hs]
    exact (GradedModule.coordinateShiftEquiv D N k hs).symm_apply_apply (x s)
  · rw [divide, dif_neg hs, map_zero,
      (cochain_zero_iff k (D.shift N) x).mp hx s hs]

/-- Checked: if a power of the first coordinate makes a kernel cocycle a
boundary inside the kernel, the original cocycle is already such a boundary.
The primitive is divided on the deleted chart, rather than lifted arbitrarily.
Source: Hartshorne II.5 and III.4, invertibility on the relative Čech complex. -/
theorem reflects_boundary {i : ℕ}
    (D : GradedModule ℂ (n + 1)) (N : ℕ)
    (z : GradedModule.cochain D (i + 1))
    (hz : cochain k D (i + 1) z = 0)
    (v : GradedModule.cochain (D.shift N) i)
    (hv : cochain k (D.shift N) i v = 0)
    (hdv : GradedModule.d (D.shift N) i v =
      (GradedModule.coordinateRaiseHom D N k).cochainMap (i + 1) z) :
    ∃ u, cochain k D i u = 0 ∧ GradedModule.d D i u = z := by
  let u := divide k D N i v
  have hu := divide_drop k D N i v
  refine ⟨u, hu, ?_⟩
  apply raise_injective k D N _ z (d_zero k D u hu) hz
  have hcomm := LinearMap.congr_fun
    (GradedModule.Hom.cochainMap_comm (GradedModule.coordinateRaiseHom D N k) i).symm u
  change (GradedModule.coordinateRaiseHom D N k).cochainMap (i + 1) (GradedModule.d D i u) =
    GradedModule.d (D.shift N) i
      ((GradedModule.coordinateRaiseHom D N k).cochainMap i u) at hcomm
  rw [hcomm, divide_spec k D N i v hv, hdv]


#print axioms raise_zero
#print axioms d_zero
#print axioms raise_injective
#print axioms divide
#print axioms divide_drop
#print axioms divide_spec
#print axioms reflects_boundary
end HodgeLean.Foundations.Library.Hilbert.PivotDeletion
