module

public import HodgeLean.Foundations.Program.BraidBridgesThreeIsotopy

@[expose] public section

/-! # Extending one moving affine point with finitely many stationary marks -/
set_option maxHeartbeats 400000
noncomputable section
open Set
namespace HodgeLean.Foundations.Program.G34Native

/-- A point moving away from finitely many stationary points extends to a sphere family.
The family fixes infinity and retains the moving point's actual track.
Source: `b65x_isotopy_sphere` (finite-point isotopy extension). -/
theorem peripheral_plane_point_motion {J : Type} [Fintype J]
    (a : J → ℂ) (ha : Function.Injective a) (q : C(unitInterval, ℂ))
    (hq : ∀ t j, q t ≠ a j) :
    ∃ F : C(unitInterval × OnePoint ℂ, OnePoint ℂ),
      (∀ t, Function.Bijective (fun z => F (t, z))) ∧
      (∀ z, F (0, z) = z) ∧
      (∀ t j, F (t, (a j : OnePoint ℂ)) = a j) ∧
      (∀ t, F (t, OnePoint.infty) = OnePoint.infty) ∧
      ∀ t, F (t, (q 0 : OnePoint ℂ)) = q t := by
  classical
  let e := Fintype.equivFin (Option J)
  let P : ℝ → Fin (Fintype.card (Option J)) → ℂ := fun t j =>
    (e.symm j).elim (q (Set.projIcc 0 1 zero_le_one t)) a
  have hP : Continuous P := by
    apply continuous_pi
    intro j
    cases h : e.symm j with
    | none => simpa only [P, h, Option.elim_none, Function.comp_def] using
        q.continuous.comp continuous_projIcc
    | some i => simpa only [P, h, Option.elim_some] using
        (continuous_const : Continuous (fun _ : ℝ => a i))
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (P t) := by
    intro t ht i j hij
    apply e.symm.injective
    have hopt : Function.Injective (fun j : Option J => j.elim (q (Set.projIcc 0 1 zero_le_one t)) a) := by
      intro u v h
      cases u with
      | none => cases v with
        | none => rfl
        | some j => exact (hq _ j h).elim
      | some i => cases v with
        | none => exact (hq _ i h.symm).elim
        | some j => exact congrArg some (ha h)
    exact hopt hij
  obtain ⟨Φ, E, hE, hb, h0, htr⟩ := b65x_isotopy_sphere P hP hinj
  let F : C(unitInterval × OnePoint ℂ, OnePoint ℂ) :=
    ⟨fun w => (E w).2, continuous_snd.comp E.continuous⟩
  have hf (t : unitInterval) (z : OnePoint ℂ) :
      F (t, z) = OnePoint.map (Φ t) z := congrArg Prod.snd (hE t z)
  have hp (t : unitInterval) (j : Option J) :
      P t (e j) = j.elim (q t) a := by
    simp only [P, e.symm_apply_apply, Set.projIcc_val]
  have hp0 (j : Option J) : P 0 (e j) = j.elim (q 0) a := hp 0 j
  refine ⟨F, fun t => ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hf] using b65x_map_bijective (hb t)
  · intro z
    rw [hf]
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg ((↑) : ℂ → OnePoint ℂ) (h0 z)
  · intro t j
    rw [hf, OnePoint.map_some]
    have ht := htr t t.2 (e (some j))
    rw [hp0, hp] at ht
    exact congrArg ((↑) : ℂ → OnePoint ℂ) ht
  · intro t
    rw [hf]
    rfl
  · intro t
    rw [hf, OnePoint.map_some]
    have ht := htr t t.2 (e none)
    rw [hp0, hp] at ht
    exact congrArg ((↑) : ℂ → OnePoint ℂ) ht

#print axioms peripheral_plane_point_motion
end HodgeLean.Foundations.Program.G34Native
