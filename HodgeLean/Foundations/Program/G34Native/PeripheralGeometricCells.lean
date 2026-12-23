module

public import HodgeLean.Foundations.Program.G34Native.PeripheralEdgeCells

@[expose] public section

/-! # Geometric cells from a peripheral monodromy presentation -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Lift a compatible sphere decomposition through the retained branched cover, with
root-labelled incidence and equivariant oriented edges. The result retains the surface
and action; it asserts existence, not projection equations for the output maps.
Source: Hatcher, Algebraic Topology, §§1.3, 2.2; `triangle_cells_exists`,
`lifted_faces_from_projection`, `lifted_ends_of_vertices`, `lifted_edges_deck`. -/
theorem GaloisCurveCover.peripheral_cells_lift_aux
    {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) (hr : 2 ≤ r)
    (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y})
    (γ : Fin r → FundamentalGroup D.puncturedBase y)
    (hm : ∀ j,
      D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
        MulOpposite.op (D.root j))
    (B : PeripheralBaseCells D.branch y γ) :
    ∃ F : hg8_DeltaMap D.root D.C,
      Function.Injective F.vert ∧
      hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F))
        hg8_Iends (hg8_edge1 F) ∧
      hg8_Cells (hg8_skel1 F) hg8_bd F.tri ∧
      ∀ (h : G) ε,
        (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
          (F.edge ε) = F.edge (hg2_actEdge h ε) := by
  obtain ⟨F, hv, ht, hp, hd⟩ := D.peripheral_delta (by omega) y x γ hm B
  refine ⟨F, hv, D.peripheral_edge_cells (by omega) y γ B F hp hd, ht, ?_⟩
  intro h ε
  ext t
  exact (hd h ε t).symm

#print axioms GaloisCurveCover.peripheral_cells_lift_aux
end HodgeLean.Foundations.Program.G34Native
