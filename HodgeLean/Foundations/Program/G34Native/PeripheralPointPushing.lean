module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPointPushHomotopy
public import HodgeLean.Foundations.Program.G34Native.PeripheralPointPushSphere

@[expose] public section

/-! # Point pushing at the actual regular point -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Every inner action is induced by a sphere map fixing all punctures and the base.
The specified convention is conjugation by g on the left.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §4.2.1,
Theorem 4.6 and its proof (the induced inner action of point pushing). -/
theorem peripheral_point_pushing_aux {r : ℕ} (hr : 3 ≤ r)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (y : {z : OnePoint ℂ // z ∉ Set.range b})
    (g : FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y) :
    ∃ P : PeripheralBasedHomeomorph b y,
      ∀ x, P.induced x = g * x * g⁻¹ := by
  classical
  obtain ⟨q, hq⟩ := Quotient.exists_rep g.toPath
  have hclass : FundamentalGroup.fromPath ⟦q⟧ = g :=
    congrArg FundamentalGroup.fromPath hq
  have hne : (Set.range b).Nonempty := ⟨b ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
  obtain ⟨F, hbij, h0, hmarks, htrack⟩ :=
    peripheral_sphere_point_motion (Set.range b) (Set.finite_range b) hne y q
  let e : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    (F.continuous.comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun z => F (1, z)) (hbij 1))
  let E : PeripheralBasedHomeomorph b y := {
    sphere := e
    branch := fun i => hmarks 1 (b i) ⟨i, rfl⟩
    base := (htrack 1).trans (congrArg Subtype.val q.target) }
  let f : C({z : OnePoint ℂ // z ∉ Set.range b},
      {z : OnePoint ℂ // z ∉ Set.range b}) := ⟨E.punctured, E.punctured.continuous⟩
  have havoid (t : unitInterval) (z : {z : OnePoint ℂ // z ∉ Set.range b}) :
      F (t, z) ∉ Set.range b := by
    rintro ⟨i, hi⟩
    exact z.property ⟨i, (hbij t).1 ((hmarks t (b i) ⟨i, rfl⟩).trans hi)⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id _) f := {
    toFun := fun w => ⟨F (w.1, w.2), havoid w.1 w.2⟩
    continuous_toFun := (F.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (h0 z)
    map_one_left := fun _ => rfl }
  have htrace : ((H.evalAt y).cast rfl E.punctured_base.symm : Path y y) = q := by
    apply Path.ext
    funext t
    exact Subtype.ext (htrack t)
  refine ⟨E, ?_⟩
  intro x
  have h := peripheral_homotopy_inner_action f H y E.punctured_base x
  rw [htrace, hclass] at h
  exact h

#print axioms peripheral_point_pushing_aux

end HodgeLean.Foundations.Program.G34Native
