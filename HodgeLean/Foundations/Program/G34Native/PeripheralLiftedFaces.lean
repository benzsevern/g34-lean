module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFaceGeometry
public import HodgeLean.Foundations.Program.G34Native.LiftedFacesFromProjection
public import HodgeLean.Foundations.Program.G34Native.ArcLiftEndpoints

@[expose] public section

/-! # Face incidence from the retained adjacent arc monodromy -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity Topology
namespace HodgeLean.Foundations.Program.G34Native

theorem GaloisCurveCover.peripheral_lifted_faces
    {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) (y : D.puncturedBase)
    (x : D.puncturedMap ⁻¹' {y})
    (γ : Fin r → FundamentalGroup D.puncturedBase y)
    (hm : ∀ i, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      x (γ i) = MulOpposite.op (D.root i))
    (B : PeripheralBaseCells D.branch y γ)
    (L : hg2_Tri G r → C(StdSimplex ℝ (Fin 3), D.C))
    (hp : ∀ τ a, D.map (L τ a) = B.base.tri ((triangleSheetEquiv G r τ).1) a)
    (h0 : ∀ τ, L τ (StdSimplex.single 0) = (triangleSheetEquiv G r τ).2 •
      ((x : D.puncturedSurface) : D.C))
    (hd : ∀ h τ a, L (hg2_actTri h τ) a = h • L τ a) :
    ∀ τ, hg5_face (L τ) 0 = liftedEdge L (hg2_face0 D.root τ) ∧
      hg5_face (L τ) 1 = liftedEdge L (hg2_face1 τ) ∧
      hg5_face (L τ) 2 = liftedEdge L (hg2_face2 τ) := by
  let A : Fin r → Path (X := D.puncturedBase) y (show D.puncturedBase from B.other) := B.arc
  have hclass (i : Fin r) : FundamentalGroup.fromPath
      ⟦(A i).trans (A (finRotate r i)).symm⟧ = γ i := B.arc_class i
  have hpf (τ : hg2_Tri G r) (k : Fin 3) (t : unitInterval) :
      D.map (hg5_face (L τ) k t) =
        hg5_face (B.base.tri ((triangleSheetEquiv G r τ).1)) k t := hp τ _
  have h1 (i : Fin r) (g : G) :
      hg5_face (L (Sum.inr (i, g))) 1 =
        hg5_face (L (Sum.inl (finRotate r i, g))) 1 := by
    apply D.edge_unique_start
    · intro t
      rw [hpf, hpf]
      simp only [triangleSheetEquiv, Equiv.coe_fn_mk]
      rw [(B.base.faces (Sum.inr (i, ()))).2.1,
        (B.base.faces (Sum.inl (finRotate r i, ()))).2.1]
      rfl
    · intro t ht
      rw [hpf]
      exact B.face_one_regular _ t
    · rw [(hg5_face_vertex _).2.2.1, (hg5_face_vertex _).2.2.1, h0, h0]
      rfl
  have h2 (i : Fin r) (g : G) :
      hg5_face (L (Sum.inr (i, g))) 2 = hg5_face (L (Sum.inl (i, g))) 2 := by
    apply D.edge_unique_start
    · intro t
      rw [hpf, hpf]
      simp only [triangleSheetEquiv, Equiv.coe_fn_mk]
      rw [(B.base.faces (Sum.inr (i, ()))).2.2,
        (B.base.faces (Sum.inl (i, ()))).2.2]
      rfl
    · intro t ht
      rw [hpf]
      exact B.face_two_regular _ t ht
    · rw [(hg5_face_vertex _).1, (hg5_face_vertex _).1, h0, h0]
      rfl
  let Γ (i : Fin r) : C(unitInterval, D.puncturedSurface) :=
    ⟨fun t => ⟨hg5_face (L (Sum.inl (i, 1))) 1 t, by
      change D.map _ ∉ Set.range D.branch
      rw [hpf]
      exact B.face_one_regular _ t⟩,
      by
        apply Continuous.subtype_mk
        exact (hg5_face (L (Sum.inl (i, 1))) 1).continuous⟩
  have hΓ (i : Fin r) (t : unitInterval) : D.puncturedMap (Γ i t) = A i t := by
    apply Subtype.ext
    change D.map (hg5_face (L (Sum.inl (i, 1))) 1 t) = _
    rw [hpf]
    simp only [triangleSheetEquiv, Equiv.coe_fn_mk]
    rw [(B.base.faces (Sum.inl (i, ()))).2.1]
    exact (B.arc_projection i t).symm
  have hΓ0 (i : Fin r) : Γ i 0 = (x : D.puncturedSurface) := by
    apply Subtype.ext
    change hg5_face (L (Sum.inl (i, 1))) 1 0 = _
    rw [(hg5_face_vertex _).2.2.1, h0]
    exact one_smul _ _
  have hend (i : Fin r) :
      L (Sum.inl (i, 1)) (StdSimplex.single 2) =
        D.root i • L (Sum.inl (finRotate r i, 1)) (StdSimplex.single 2) := by
    have hmono (j : Fin r) :
        (D.puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
          ⟦A j⟧ x : D.puncturedSurface) = Γ j 1 :=
      D.puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy_eq_apply_one
        (funext (hΓ j)) (hΓ0 j)
    have hs := arc_monodromy_step D.puncturedMap_isQuotientCoveringMap x
      (A i) (A (finRotate r i)) (D.root i)
      (by rw [hclass, hm])
    rw [hmono, hmono] at hs
    have he := congrArg Subtype.val hs
    change hg5_face (L (Sum.inl (i, 1))) 1 1 =
      D.root i • hg5_face (L (Sum.inl (finRotate r i, 1))) 1 1 at he
    rwa [(hg5_face_vertex _).2.2.2.1, (hg5_face_vertex _).2.2.2.1] at he
  apply lifted_faces_of_B D.root L
  · intro i g
    apply D.edge_unique_end
    · intro t
      rw [hpf, hpf]
      simp only [triangleSheetEquiv, Equiv.coe_fn_mk]
      rw [(B.base.faces (Sum.inr (i, ()))).1,
        (B.base.faces (Sum.inl (i, ()))).1]
      rfl
    · intro t ht
      rw [hpf]
      exact B.face_zero_regular _ t ht
    · rw [(hg5_face_vertex _).2.2.2.2.2, (hg5_face_vertex _).2.2.2.2.2,
        ← (hg5_face_vertex (L (Sum.inr (i, g)))).2.2.2.1, h1,
        (hg5_face_vertex _).2.2.2.1]
      have hdeck (j : Fin r) (a : G) : L (Sum.inl (j, a)) (StdSimplex.single 2) =
          a • L (Sum.inl (j, 1)) (StdSimplex.single 2) := by
        simpa only [hg2_actTri, mul_one] using hd a (Sum.inl (j, 1)) (StdSimplex.single 2)
      rw [hdeck (finRotate r i) g, hdeck i (g * (D.root i)⁻¹), hend i,
        mul_smul, inv_smul_smul]
  · exact h1
  · exact h2

#print axioms GaloisCurveCover.peripheral_lifted_faces
end HodgeLean.Foundations.Program.G34Native
