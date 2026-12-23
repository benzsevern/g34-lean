module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPointPushPlane
public import HodgeLean.Foundations.Program.RiemannRochProofs

@[expose] public section

/-! # Extending a loop in a finitely punctured sphere -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- An arbitrary loop off a finite nonempty sphere set extends to an ambient family
fixing that set pointwise, with the specified loop as its base-point track.
Source: `RiemannRochTop_move_puncture`; `peripheral_plane_point_motion`. -/
theorem peripheral_sphere_point_motion (B : Set (OnePoint ℂ))
    (hB : B.Finite) (hne : B.Nonempty) (y : {z : OnePoint ℂ // z ∉ B})
    (q : Path y y) :
    ∃ F : C(unitInterval × OnePoint ℂ, OnePoint ℂ),
      (∀ t, Function.Bijective (fun z => F (t, z))) ∧
      (∀ z, F (0, z) = z) ∧
      (∀ t z, z ∈ B → F (t, z) = z) ∧
      ∀ t, F (t, y) = (q t : OnePoint ℂ) := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨e, he⟩ := RiemannRochTop_move_puncture p
  have hqfin (t : unitInterval) : e (q t) ≠ OnePoint.infty := by
    intro h
    exact (q t).property ((e.injective (h.trans he.symm)) ▸ hp)
  choose u hu using fun t => OnePoint.ne_infty_iff_exists.mp (hqfin t)
  have huc : Continuous u := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    have hh : (fun t => (u t : OnePoint ℂ)) = fun t => e (q t) := funext hu
    change Continuous (fun t => (u t : OnePoint ℂ))
    rw [hh]
    exact e.continuous.comp (continuous_subtype_val.comp q.continuous)
  let A : Set ℂ := {z | e.symm (z : OnePoint ℂ) ∈ B}
  have hA : A.Finite := hB.preimage (e.symm.injective.comp OnePoint.coe_injective).injOn
  letI : Fintype A := hA.fintype
  have hua (t : unitInterval) (z : A) : u t ≠ (z : ℂ) := by
    intro h
    apply (q t).property
    have hh : e (q t) = (z : OnePoint ℂ) := (hu t).symm.trans (congrArg ((↑) : ℂ → OnePoint ℂ) h)
    have hz := z.property
    change e.symm (z : OnePoint ℂ) ∈ B at hz
    rwa [← hh, e.symm_apply_apply] at hz
  obtain ⟨G, hb, h0, hm, hi, htr⟩ :=
    peripheral_plane_point_motion (fun z : A => (z : ℂ)) Subtype.val_injective ⟨u, huc⟩ hua
  change ∀ t, G (t, (u 0 : OnePoint ℂ)) = (u t : OnePoint ℂ) at htr
  let F : C(unitInterval × OnePoint ℂ, OnePoint ℂ) :=
    ⟨fun w => e.symm (G (w.1, e w.2)),
      e.symm.continuous.comp (G.continuous.comp
        (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩
  refine ⟨F, fun t => e.symm.bijective.comp ((hb t).comp e.bijective), ?_, ?_, ?_⟩
  · intro z
    change e.symm (G (0, e z)) = z
    rw [h0, e.symm_apply_apply]
  · intro t z hz
    change e.symm (G (t, e z)) = z
    by_cases hh : e z = OnePoint.infty
    · rw [hh, hi]
      exact (congrArg e.symm hh).symm.trans (e.symm_apply_apply z)
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hh
      have hwA : w ∈ A := by
        change e.symm (w : OnePoint ℂ) ∈ B
        rw [hw, e.symm_apply_apply]
        exact hz
      rw [← hw, hm t ⟨w, hwA⟩, hw, e.symm_apply_apply]
  · intro t
    change e.symm (G (t, e y)) = (q t : OnePoint ℂ)
    have hy : (u 0 : OnePoint ℂ) = e y := by rw [hu, q.source]
    rw [← hy, htr]
    exact (congrArg e.symm (hu t)).trans (e.symm_apply_apply (q t))

#print axioms peripheral_sphere_point_motion
end HodgeLean.Foundations.Program.G34Native
