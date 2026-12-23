module

public import HodgeLean.Foundations.Program.G34Native.PeripheralAnnulusCrossingSquare

@[expose] public section

/-! # The exact path-class equation for one annular crossing -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Twisting a path from the outer edge to the inner edge is homotopic to that
path followed by one positive full circle at the inner endpoint. The original
endpoints, literal twisted path and circle parameter are all retained.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, annular twists;
Hatcher, Algebraic Topology, §1.1, the boundary routes of a homotopy square. -/
theorem peripheral_annulus_crossing_path (S : Set ℂ) {inner outer : ℝ}
    (hio : inner < outer) (hS : ∀ a ∈ S, ‖a‖ < inner ∨ outer < ‖a‖)
    {x y : {z : ℂ // z ∉ S}} (p : Path x y)
    (hp : ∀ u, inner ≤ ‖(p u : ℂ)‖ ∧ ‖(p u : ℂ)‖ ≤ outer)
    (hx : outer ≤ ‖(x : ℂ)‖) (hy : ‖(y : ℂ)‖ ≤ inner) :
    ∃ (q : Path x y) (c : Path y y),
      (∀ u, (q u : ℂ) = peripheralRadialMap (peripheralAnnulusAngle inner outer) (p u)) ∧
      (∀ t, (c t : ℂ) =
        Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (y : ℂ)) ∧
      (p.trans c).Homotopic q := by
  let pC : C(unitInterval, ℂ) := ⟨fun u => (p u : ℂ), continuous_subtype_val.comp p.continuous⟩
  let F := peripheralAnnulusCrossingSquare S inner outer hS pC hp
  have hF0 : ∀ u, F (0, u) = p u := by
    intro u
    apply Subtype.ext
    exact peripheral_radial_interpolation_zero _ _
  have hFx : ∀ t, F (t, 0) = x := by
    intro t
    apply Subtype.ext
    change peripheralRadialInterpolation (peripheralAnnulusAngle inner outer) t (p 0 : ℂ) = x
    rw [p.source]
    exact peripheral_annulus_interpolation_outer hio t x hx
  have hF01 : F (0, 1) = y := (hF0 1).trans p.target
  have hF11 : F (1, 1) = y := by
    apply Subtype.ext
    change peripheralRadialInterpolation (peripheralAnnulusAngle inner outer) 1 (p 1 : ℂ) = y
    rw [p.target, peripheral_radial_interpolation_one]
    exact peripheral_annulus_plane_fixed hio y (Or.inl hy)
  let q : Path x y := ((peripheralSquareVertical 1).map F.continuous).cast
    (hFx 1).symm hF11.symm
  let c : Path y y := ((peripheralSquareHorizontal 1).map F.continuous).cast
    hF01.symm hF11.symm
  refine ⟨q, c, ?_, ?_, ?_⟩
  · intro u
    exact peripheral_radial_interpolation_one _ _
  · intro t
    change peripheralRadialInterpolation (peripheralAnnulusAngle inner outer) t (p 1 : ℂ) = _
    rw [p.target]
    exact peripheral_annulus_interpolation_inner hio t y hy
  · apply peripheral_fixed_start_square F p q c hF0 _ hFx
    · intro u
      rfl
    · intro t
      rfl

end HodgeLean.Foundations.Program.G34Native
