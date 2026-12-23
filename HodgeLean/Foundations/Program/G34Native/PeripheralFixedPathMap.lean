module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph

@[expose] public section

/-! # Mapping path portions in a pointwise fixed region -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A pointwise fixed path retains its literal mapped representative after endpoint casts. -/
theorem peripheral_path_map_fixed {X : Type} [TopologicalSpace X] (f : C(X, X))
    {x y : X} (hx : f x = x) (hy : f y = y) (p : Path x y)
    (hp : ∀ t, f (p t) = p t) :
    (p.map f.continuous).cast hx.symm hy.symm = p := by
  apply Path.ext
  funext t
  exact hp t

/-- A mapped three-piece stem retains both pointwise fixed side portions. -/
theorem peripheral_map_stem_fixed_sides {X : Type} [TopologicalSpace X] (f : C(X, X))
    {o x y z : X} (ho : f o = o) (hx : f x = x) (hy : f y = y) (hz : f z = z)
    (a : Path o x) (p : Path x y) (b : Path y z)
    (ha : ∀ t, f (a t) = a t) (hb : ∀ t, f (b t) = b t) :
    (((a.trans p).trans b).map f.continuous).cast ho.symm hz.symm =
      (a.trans ((p.map f.continuous).cast hx.symm hy.symm)).trans b := by
  rw [Path.map_trans, Path.map_trans,
    Path.cast_trans _ _ ho.symm hy.symm hz.symm,
    Path.cast_trans _ _ ho.symm hx.symm hy.symm,
    peripheral_path_map_fixed f ho hx a ha,
    peripheral_path_map_fixed f hy hz b hb]

end HodgeLean.Foundations.Program.G34Native
