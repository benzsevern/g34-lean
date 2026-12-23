module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardVertices
public import HodgeLean.Foundations.Program.G34Native.PeripheralArcProduct

@[expose] public section

/-! # Actual regular paths of the standard sphere model -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- The upper regular vertex in the literal punctured standard sphere. -/
def peripheralStandardBase (n : ℕ) : {z : OnePoint ℂ // z ∉ Set.range (peripheralStandardBranch n)} :=
  ⟨mr_basePoint, (peripheral_standard_regular_vertices n).2.1⟩

/-- The lower regular vertex in that same punctured sphere. -/
def peripheralStandardOther (n : ℕ) : {z : OnePoint ℂ // z ∉ Set.range (peripheralStandardBranch n)} :=
  ⟨hg3_bottom, (peripheral_standard_regular_vertices n).2.2⟩

/-- The regular arcs as paths between the actual regular vertices.
Source: G32 Figure 1; the explicit standard arc equations. -/
def peripheralStandardPath (n : ℕ) (i : Fin (n + 2)) :
    Path (peripheralStandardBase n) (peripheralStandardOther n) where
  toFun t := ⟨peripheralStandardArc n i t, peripheral_standard_arc_avoids n i t⟩
  continuous_toFun := (peripheralStandardArc n i).continuous.subtype_mk _
  source' := by
    apply Subtype.ext
    change peripheralStandardArc n i 0 = ((mr_basePoint : ℂ) : OnePoint ℂ)
    norm_num [peripheralStandardArc, hg5_face_apply, hg5_wedge, mr_basePoint, mr_centre]
  target' := by
    apply Subtype.ext
    change peripheralStandardArc n i 1 = ((hg3_bottom : ℂ) : OnePoint ℂ)
    norm_num [peripheralStandardArc, hg5_face_apply, hg5_wedge, hg3_bottom, mr_centre]
    ring

/-- Every regular path projects to the same oriented characteristic edge. -/
theorem peripheral_standard_path_projection (n : ℕ) (i : Fin (n + 2)) (t : unitInterval) :
    (peripheralStandardPath n i t : OnePoint ℂ) =
      (peripheralStandardDelta n).edge (Sum.inr (Sum.inl (i, ()))) t :=
  (congrArg (fun f : C(unitInterval, OnePoint ℂ) => f t)
    (peripheral_standard_arc_faces n i).1).symm

/-- The actual adjacent-arc classes in the standard punctured sphere.
Source: Hatcher, Algebraic Topology, §1.2, loops from adjacent cuts. -/
def peripheralStandardTuple (n : ℕ) :
    Fin (n + 2) → FundamentalGroup
      ((Set.range (peripheralStandardBranch n))ᶜ : Set (OnePoint ℂ)) (peripheralStandardBase n) :=
  fun i => FundamentalGroup.fromPath
    ⟦(peripheralStandardPath n i).trans (peripheralStandardPath n (finRotate (n + 2) i)).symm⟧

/-- The actual standard tuple satisfies the required reversed-product relation. -/
theorem peripheral_standard_tuple_product (n : ℕ) :
    (List.ofFn (peripheralStandardTuple n)).reverse.prod = 1 :=
  peripheral_adjacent_arcs_product (by omega) (peripheralStandardPath n)

#print axioms peripheral_standard_tuple_product
#print axioms peripheralStandardBase
#print axioms peripheralStandardOther
#print axioms peripheralStandardPath
#print axioms peripheral_standard_path_projection
#print axioms peripheralStandardTuple

end HodgeLean.Foundations.Program.G34Native
