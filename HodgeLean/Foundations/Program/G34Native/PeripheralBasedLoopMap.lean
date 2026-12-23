module

public import HodgeLean.Foundations.Program.G34Native.PeripheralSpherePresentation
public import HodgeLean.Foundations.Program.G34Native.PeripheralArcTransport

@[expose] public section

/-! # Exact based loop transport with both endpoint casts -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A homeomorphism induces an equivalence at a specified equal image base point. -/
theorem peripheral_pi1_equivOfEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) (y : Y) (hy : e x = y) :
    ∃ g : FundamentalGroup X x ≃* FundamentalGroup Y y,
      g.toMonoidHom = FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ hy := by
  subst y
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map e x
  refine ⟨g, ?_⟩
  apply MonoidHom.ext
  intro p
  obtain ⟨a, ha⟩ := Quotient.exists_rep p.toPath
  have hp : FundamentalGroup.fromPath ⟦a⟧ = p := congrArg FundamentalGroup.fromPath ha
  rw [← hp, FundamentalGroup.mapOfEq_apply]
  apply (hg a).trans
  apply CategoryTheory.End.ext
  change ⟦a.map e.continuous⟧ =
    (Path.Homotopic.Quotient.map ⟦a⟧ ⟨e, e.continuous⟩).cast rfl rfl
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  exact Path.Homotopic.Quotient.mk_map a ⟨e, e.continuous⟩

/-- Retain the literal fundamental group map of a homeomorphism as an equivalence. -/
theorem peripheral_pi1_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    ∃ g : FundamentalGroup X x ≃* FundamentalGroup Y (e x),
      g.toMonoidHom = FundamentalGroup.map ⟨e, e.continuous⟩ x := by
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map e x
  refine ⟨g, ?_⟩
  apply MonoidHom.ext
  intro p
  obtain ⟨a, ha⟩ := Quotient.exists_rep p.toPath
  have hp : FundamentalGroup.fromPath ⟦a⟧ = p := congrArg FundamentalGroup.fromPath ha
  rw [← hp]
  exact hg a

/-- Both endpoint casts retain the same adjacent-loop class. -/
theorem peripheral_adjacent_class_mapOfEq_cast {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {x z : X} {y w : Y} (P Q : Path x z)
    (f : C(X, Y)) (hy : f x = y) (hw : f z = w) :
    FundamentalGroup.fromPath
      ⟦((P.map f.continuous).cast hy.symm hw.symm).trans
        ((Q.map f.continuous).cast hy.symm hw.symm).symm⟧ =
      FundamentalGroup.mapOfEq f hy (FundamentalGroup.fromPath ⟦P.trans Q.symm⟧) := by
  subst w
  exact peripheral_adjacent_class_mapOfEq P Q f hy

/-- Map a stem-conjugated circle and retain the constructor's parenthesization. -/
theorem peripheral_stem_circle_mapOfEq {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {x z : X} {y : Y} (k : Path x z) (c : Path z z)
    (f : C(X, Y)) (hy : f x = y) :
    FundamentalGroup.fromPath
      ⟦((k.map f.continuous).cast hy.symm rfl).trans
        ((c.map f.continuous).trans ((k.map f.continuous).cast hy.symm rfl).symm)⟧ =
      FundamentalGroup.mapOfEq f hy (FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧) := by
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath ⟦_⟧ = FundamentalGroup.fromPath
    ⟦(((k.trans c).trans k.symm).map f.continuous).cast hy.symm hy.symm⟧
  apply (congrArg FundamentalGroup.fromPath (Quotient.sound
    (Path.Homotopic.trans_assoc ((k.map f.continuous).cast hy.symm rfl)
      (c.map f.continuous) ((k.map f.continuous).cast hy.symm rfl).symm).symm)).trans
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

/-- An equivalence transports the free universal property with every generator retained. -/
theorem peripheral_free_family_map {ι A B : Type} [Group A] [Group B]
    (a : ι → A) (hu : ∀ (H : Type) [Group H] (v : ι → H),
      ∃! φ : A →* H, ∀ i, φ (a i) = v i) (g : A ≃* B) :
    ∀ (H : Type) [Group H] (v : ι → H),
      ∃! φ : B →* H, ∀ i, φ (g (a i)) = v i := by
  intro H _ v
  obtain ⟨φ, hφ, huniq⟩ := hu H v
  refine ⟨φ.comp g.symm.toMonoidHom, ?_, ?_⟩
  · intro i
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.symm_apply_apply] using hφ i
  · intro ψ hψ
    have heq : ψ.comp g.toMonoidHom = φ := huniq _ hψ
    ext x
    have hx := DFunLike.congr_fun heq (g.symm x)
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.apply_symm_apply] using hx

#print axioms peripheral_pi1_equivOfEq
#print axioms peripheral_adjacent_class_mapOfEq_cast
#print axioms peripheral_stem_circle_mapOfEq
#print axioms peripheral_free_family_map
end HodgeLean.Foundations.Program.G34Native
