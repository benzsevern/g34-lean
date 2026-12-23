module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLiftedFaces

@[expose] public section

/-! # Endpoints and inertia cosets of the peripheral triangle lifts -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity Topology
namespace HodgeLean.Foundations.Program.G34Native

theorem GaloisCurveCover.peripheral_lifted_vertices
    {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) (hr : 0 < r) (y : D.puncturedBase)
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
    (∀ ε, liftedEdge L ε 0 = liftedVert hr D.root L (hg2_src D.root ε) ∧
      liftedEdge L ε 1 = liftedVert hr D.root L (hg2_tgt D.root ε)) ∧
    Function.Injective (liftedVert hr D.root L) := by
  let A : Fin r → Path (X := D.puncturedBase) y (show D.puncturedBase from B.other) := B.arc
  have hclass (i : Fin r) : FundamentalGroup.fromPath
      ⟦(A i).trans (A (finRotate r i)).symm⟧ = γ i := B.arc_class i
  have faces := D.peripheral_lifted_faces y x γ hm B L hp h0 hd
  let V (i : Fin r) (g : G) := L (Sum.inl (i, g)) (StdSimplex.single 1)
  have hVg (i : Fin r) (g : G) : V i (g * D.root i) = V i g := by
    have e2 := congrArg (fun σ : C(unitInterval, D.C) => σ 1)
      (faces (Sum.inr (i, g * D.root i))).2.2
    have e0 := congrArg (fun σ : C(unitInterval, D.C) => σ 0)
      (faces (Sum.inr (i, g * D.root i))).1
    simp only [liftedEdge, hg2_face2, hg2_face0, mul_inv_cancel_right] at e2 e0
    rw [(hg5_face_vertex _).2.1, (hg5_face_vertex _).2.1] at e2
    rw [(hg5_face_vertex _).2.2.2.2.1, (hg5_face_vertex _).2.2.2.2.1] at e0
    exact e2.symm.trans e0
  have hVz (i : Fin r) (g : G) (n : ℤ) : V i (g * D.root i ^ n) = V i g := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, ← mul_assoc, hVg, ih]
    | pred n ih =>
      rw [← ih, ← hVg i (g * D.root i ^ (-(n : ℤ) - 1)), mul_assoc, ← zpow_add_one]
      congr 3; ring
  have hVout (i : Fin r) (g : G) :
      V i ((g : G ⧸ Subgroup.zpowers (D.root i)).out) = V i g := by
    obtain ⟨⟨h, hh⟩, he⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers (D.root i)) g
    rw [he]
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    exact hVz i g n
  have hdeck (i : Fin r) (h g : G) : V i (h * g) = h • V i g :=
    hd h (Sum.inl (i, g)) _
  have hpf (τ : hg2_Tri G r) (k : Fin 3) (t : unitInterval) :
      D.map (hg5_face (L τ) k t) =
        hg5_face (B.base.tri ((triangleSheetEquiv G r τ).1)) k t := hp τ _
  let Γ (i : Fin r) (g : G) : C(unitInterval, D.puncturedSurface) :=
    ⟨fun t => ⟨hg5_face (L (Sum.inl (i, g))) 1 t, by
      change D.map _ ∉ Set.range D.branch
      rw [hpf]; exact B.face_one_regular _ t⟩,
      by
        apply Continuous.subtype_mk
        exact (hg5_face (L (Sum.inl (i, g))) 1).continuous⟩
  have hΓ (i : Fin r) (g : G) (t : unitInterval) :
      D.puncturedMap (Γ i g t) = A i t := by
    apply Subtype.ext
    change D.map (hg5_face (L (Sum.inl (i, g))) 1 t) = _
    rw [hpf]
    change hg5_face (B.base.tri (Sum.inl (i, ()))) 1 t = _
    rw [(B.base.faces (Sum.inl (i, ()))).2.1]
    exact (B.arc_projection i t).symm
  have hΓ0 (i : Fin r) (g : G) : Γ i g 0 = g • (x : D.puncturedSurface) := by
    apply Subtype.ext
    change hg5_face (L (Sum.inl (i, g))) 1 0 = _
    rw [(hg5_face_vertex _).2.2.1, h0]
    rfl
  have hv2 (i : Fin r) (g : G) : L (Sum.inl (i, g)) (StdSimplex.single 2) =
      (g * (hg2_Q D.root i)⁻¹) • ((Γ ⟨0, hr⟩ 1 1 : D.puncturedSurface) : D.C) := by
    have he := arc_lift_endpoint D.puncturedMap_isQuotientCoveringMap x hr D.root γ
      A hclass hm (Γ ⟨0, hr⟩ 1) (hΓ _ _) (by simpa using hΓ0 ⟨0, hr⟩ 1)
      i g (Γ i g) (hΓ i g) (hΓ0 i g)
    have he' := congrArg Subtype.val he
    change hg5_face (L (Sum.inl (i, g))) 1 1 = _ at he'
    rwa [(hg5_face_vertex _).2.2.2.1] at he'
  have hQ0 : hg2_Q D.root ⟨0, hr⟩ = 1 := by simp [hg2_Q, Fin.lt_def]
  refine ⟨lifted_ends_of_vertices hr D.root L ?_ (fun i g => (hVout i g).symm) ?_, ?_⟩
  · intro i g
    rw [h0, h0]
    rfl
  · intro i g
    rw [hv2, hv2, hQ0, inv_one, mul_one]
  · let vb : hg2_Vert D.root → hg2_Vert (fun _ : Fin r => (1 : Unit))
      | Sum.inl _ => Sum.inl ()
      | Sum.inr (Sum.inl _) => Sum.inr (Sum.inl ())
      | Sum.inr (Sum.inr ⟨i, _⟩) =>
        Sum.inr (Sum.inr ⟨i, QuotientGroup.mk (1 : Unit)⟩)
    have hfv (v : hg2_Vert D.root) :
        D.map (liftedVert hr D.root L v) = B.base.vert (vb v) := by
      rcases v with g | g | ⟨i, c⟩
      · exact (hp _ _).trans ((B.triangle_zero _).trans B.first_vertex.symm)
      · exact (hp _ _).trans ((B.triangle_two _).trans B.other_vertex.symm)
      · exact (hp _ _).trans ((B.triangle_branch i ()).1.trans (B.branch_vertex i).symm)
    intro v w he
    have hb := B.injective_vertices ((hfv v).symm.trans ((congrArg D.map he).trans (hfv w)))
    rcases v with g | g | ⟨i, c⟩ <;> rcases w with k | k | ⟨j, d⟩
    all_goals first | (exfalso; revert hb; simp [vb]; done) | skip
    · change L (Sum.inl (⟨0, hr⟩, g)) (StdSimplex.single 0) =
        L (Sum.inl (⟨0, hr⟩, k)) (StdSimplex.single 0) at he
      rw [h0, h0] at he
      have hh : g • (x : D.puncturedSurface) = k • (x : D.puncturedSurface) :=
        Subtype.ext he
      have := D.puncturedMap_isQuotientCoveringMap.isCancelSMul
      exact congrArg Sum.inl (IsCancelSMul.right_cancel g k _ hh)
    · change L (Sum.inl (⟨0, hr⟩, g)) (StdSimplex.single 2) =
        L (Sum.inl (⟨0, hr⟩, k)) (StdSimplex.single 2) at he
      rw [hv2, hv2, hQ0, inv_one, mul_one, mul_one] at he
      have hh : g • (Γ ⟨0, hr⟩ 1 1) = k • (Γ ⟨0, hr⟩ 1 1) := Subtype.ext he
      have := D.puncturedMap_isQuotientCoveringMap.isCancelSMul
      rw [IsCancelSMul.right_cancel g k _ hh]
    · have hij : i = j := by
        simp only [vb, Sum.inr.injEq, Sigma.mk.injEq] at hb
        exact hb.1
      subst j
      change V i c.out = V i d.out at he
      obtain ⟨c₀, hc₀, hrot⟩ := D.rotation i
      have hcard (g : G) : Nat.card (MulAction.stabilizer G (V i g)) =
          orderOf (D.root i) := by
        rw [hrot.2.1]
        apply hg5_stab_card D.galois.2
        exact (hp _ _).trans ((B.triangle_branch i ()).1.trans hc₀.symm)
      have hc := hg5_coset_eq (D.root i) (V i) (hdeck i) (hVg i) hcard _ _ he
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hc
      rw [hc]

#print axioms GaloisCurveCover.peripheral_lifted_vertices
end HodgeLean.Foundations.Program.G34Native
