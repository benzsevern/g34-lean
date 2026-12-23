module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLiftedVertices
public import HodgeLean.Foundations.Program.G34Native.PeripheralSkeletonLift

@[expose] public section

/-! # Compatible characteristic maps above the peripheral base cells -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

theorem GaloisCurveCover.peripheral_delta
    {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) (hr : 0 < r) (y : D.puncturedBase)
    (x : D.puncturedMap ⁻¹' {y})
    (γ : Fin r → FundamentalGroup D.puncturedBase y)
    (hm : ∀ i, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      x (γ i) = MulOpposite.op (D.root i))
    (B : PeripheralBaseCells D.branch y γ) :
    ∃ F : hg8_DeltaMap D.root D.C,
      Function.Injective F.vert ∧
      hg8_Cells (hg8_skel1 F) hg8_bd F.tri ∧
      (∀ ε t, D.map (F.edge ε t) = B.base.edge ((edgeSheetEquiv G r ε).1) t) ∧
      ∀ h ε t, F.edge (hg2_actEdge h ε) t = h • F.edge ε t := by
  obtain ⟨L, hc, hp, h0, hd⟩ := D.peripheral_triangles y x γ B
  obtain ⟨he, hv⟩ := D.peripheral_lifted_vertices hr y x γ hm B L hp h0 hd
  let F := liftedDeltaMap hr D.root L
    (D.peripheral_lifted_faces y x γ hm B L hp h0 hd) he
  have hproj : ∀ ε t, D.map (F.edge ε t) =
      B.base.edge ((edgeSheetEquiv G r ε).1) t := by
    rintro (⟨i, g⟩ | ⟨i, g⟩ | ⟨i, g⟩) t
    · exact (hp (Sum.inl (i, g)) _).trans
        (congrArg (fun f : C(unitInterval, OnePoint ℂ) => f t)
          (B.base.faces (Sum.inl (i, ()))).2.2)
    · exact (hp (Sum.inl (i, g)) _).trans
        (congrArg (fun f : C(unitInterval, OnePoint ℂ) => f t)
          (B.base.faces (Sum.inl (i, ()))).2.1)
    · exact (hp (Sum.inl (i, g)) _).trans
        (congrArg (fun f : C(unitInterval, OnePoint ℂ) => f t)
          (B.base.faces (Sum.inl (i, ()))).1)
  have hdeck : ∀ h ε t, F.edge (hg2_actEdge h ε) t = h • F.edge ε t := by
    intro h ε t
    exact (congrArg (fun f : C(unitInterval, D.C) => f t)
      (lifted_edges_deck L (fun h => (D.holomorphic_action h).continuous) hd h ε)).symm
  have hs := D.peripheral_skeleta hr B.base F hproj hdeck
  refine ⟨F, hv, ?_, hproj, hdeck⟩
  change hg8_Cells (hg8_skel1 F) hg8_bd L
  rw [hs.2]
  exact hc

#print axioms GaloisCurveCover.peripheral_delta
end HodgeLean.Foundations.Program.G34Native
