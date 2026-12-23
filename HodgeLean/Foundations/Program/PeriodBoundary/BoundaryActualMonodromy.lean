module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedSlice
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLoopIdentification

@[expose] public section


/-! # Commutation of the retained coordinate deck transformations -/
noncomputable section
open Topology
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- Coordinate deck translations commute on the actual product cover.
Source: Schmid, Invent. Math. 22 (1973), §4, the product covering group. -/
theorem boundary_actual_deck_commute {n : ℕ} (i j : Fin n) (z : Fin n → ℍ) :
    boundary_polydiscDeck i (boundary_polydiscDeck j z) = boundary_polydiscDeck j (boundary_polydiscDeck i z) := by
  classical
  by_cases hij : i = j
  · subst j; rfl
  · funext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [boundary_polydiscDeck, Function.update_apply]

#print axioms boundary_actual_deck_commute

/-- Every coordinate deck translation is continuous on the actual cover.
Source: Schmid, Invent. Math. 22 (1973), §4, coordinate translations. -/
theorem boundary_actual_deck_continuous {n : ℕ} (i : Fin n) :
    Continuous (boundary_polydiscDeck i : (Fin n → ℍ) → (Fin n → ℍ)) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k = i
  · subst k
    simp only [boundary_polydiscDeck, Function.update_self]
    apply UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    simp only [Function.comp_def, UpperHalfPlane.coe_vadd]
    exact continuous_const.add (UpperHalfPlane.continuous_coe.comp (continuous_apply i))
  · simpa only [boundary_polydiscDeck, Function.update_of_ne hk] using
      (continuous_apply k : Continuous (fun z : Fin n → ℍ ↦ z k))

#print axioms boundary_actual_deck_continuous

/-- The actual coordinate loops commute as based homotopy classes. Their
chosen lifted paths need not vary only in the indicated coordinate.
Source: Hatcher, Algebraic Topology, Proposition 1.12; Schmid, §4. -/
theorem boundary_actual_loop_commute {n : ℕ} (z₀ : Fin n → ℍ) (i j : Fin n) :
    (Path.Homotopic.Quotient.mk (boundary_loop z₀ i)).trans
      (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)) =
    (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)).trans
      (Path.Homotopic.Quotient.mk (boundary_loop z₀ i)) := by
  letI := boundary_cover_simplyConnected n
  let κ := fun k : Fin n ↦ PathConnectedSpace.somePath z₀ (boundary_polydiscDeck k z₀)
  let η := fun k l : Fin n ↦ (κ k).trans ((κ l).map (boundary_actual_deck_continuous k))
  have hη (k l : Fin n) : HEq
      ((Path.Homotopic.Quotient.mk (boundary_loop z₀ k)).trans
        (Path.Homotopic.Quotient.mk (boundary_loop z₀ l)))
      (Path.Homotopic.Quotient.mk ((η k l).map (boundary_cover n).continuous)) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    apply Path.Homotopic.hpath_hext
    intro t
    simp only [η, κ, Path.trans_apply, Path.map_coe, Function.comp_apply,
      boundary_loop, Path.cast_coe]
    split_ifs
    · rfl
    · exact (boundary_cover_deck k _).symm
  let θ := (η j i).cast rfl (boundary_actual_deck_commute i j z₀)
  have hh : Path.Homotopic.Quotient.mk ((η i j).map (boundary_cover n).continuous) =
      Path.Homotopic.Quotient.mk (θ.map (boundary_cover n).continuous) :=
    Quotient.sound ((SimplyConnectedSpace.paths_homotopic (η i j) θ).map (boundary_cover n))
  have hc : HEq (Path.Homotopic.Quotient.mk (θ.map (boundary_cover n).continuous))
      (Path.Homotopic.Quotient.mk ((η j i).map (boundary_cover n).continuous)) :=
    Path.Homotopic.hpath_hext fun _ ↦ rfl
  exact eq_of_heq ((hη i j).trans ((heq_of_eq hh).trans (hc.trans (hη j i).symm)))

#print axioms boundary_actual_loop_commute

/-- The actual rational coordinate monodromies commute on the retained fibre.
Source: Schmid, Invent. Math. 22 (1973), §4, commuting local monodromies. -/
theorem boundary_actual_monodromy_commute {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ) (i j : Fin n) :
    Commute (boundary_monodromy V z₀ i).toLinearMap
      (boundary_monodromy V z₀ j).toLinearMap := by
  show _ * _ = _ * _
  apply LinearMap.ext
  intro x
  change V.L.transport (Path.Homotopic.Quotient.mk (boundary_loop z₀ i))
    (V.L.transport (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)) x) = _
  rw [← V.L.d1per_transport_trans, boundary_actual_loop_commute,
    V.L.d1per_transport_trans]
  rfl

#print axioms boundary_actual_monodromy_commute

/-- Unipotent coordinate monodromies give commuting actual logarithms.
Source: Schmid, Invent. Math. 22 (1973), §4, finite logarithms. -/
theorem boundary_actual_log_commute {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1)) (i j : Fin n) :
    Commute (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap)
      (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap) := by
  have hN (k : Fin n) : e1_monodromyLog (boundary_monodromy V z₀ k).toLinearMap =
      e1_logUnipotent (boundary_monodromy V z₀ k).toLinearMap := by
    have he := e1_monodromyLog_eq (m := 1) (by norm_num) (by simpa using hT k)
    norm_num only [Nat.cast_one, inv_one, one_smul] at he
    exact he
  have hr {A B : Module.End ℚ (V.L.fiber (boundary_cover n z₀))}
      (h : Commute A B) : Commute A (e1_logUnipotent B) := by
    unfold e1_logUnipotent
    apply Commute.sum_right
    intro k _
    exact ((h.sub_right (Commute.one_right A)).pow_right (k + 1)).smul_right _
  rw [hN i, hN j]
  exact (hr (hr (boundary_actual_monodromy_commute V z₀ i j)).symm).symm

#print axioms boundary_actual_log_commute
/-- Transport from product coordinates back to the retained open polydisc.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
def boundary_product_punctured (n : ℕ) :
    C((Fin n → e1_punctured), boundary_punctured n) :=
  ⟨(boundary_punctured_homeomorph n).symm,
    (boundary_punctured_homeomorph n).symm.continuous⟩

/-- The abstract product-coordinate transport is the actual deposited deck monodromy.
Source: Schmid, Invent. Math. 22 (1973), §4; Hatcher, Proposition 1.12.
-/
theorem boundary_coordinateT_actual {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ) (j : Fin n) :
    boundary_coordinateT (V.L.pullback (boundary_product_punctured n))
      (fun k ↦ e1_cover (z₀ k))
      (fun k ↦ Path.Homotopic.Quotient.mk (e1_loop (z₀ k))) j =
      (boundary_monodromy V z₀ j).toLinearMap := by
  unfold boundary_coordinateT
  rw [d1_LocalSystem.pullback_transport, ← boundary_loop_product]
  have hp : ((Path.Homotopic.Quotient.mk (boundary_loop z₀ j)).map
      (boundary_punctured_product n)).map (boundary_product_punctured n) =
      Path.Homotopic.Quotient.mk (boundary_loop z₀ j) := by
    exact eq_of_heq (Path.Homotopic.hpath_hext (fun t ↦ rfl))
  exact congrArg (fun γ ↦ (V.L.transport γ).toLinearMap) hp

/-- The logarithms in B's actual simultaneous untwist are commuting nilpotents.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_actual_logs {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ)
    (hu : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1)) :
    (∀ j, IsNilpotent (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap)) ∧
      ∀ i j, Commute (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap)
        (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap) := by
  have he : ∀ j, e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap =
      e1_logUnipotent (boundary_monodromy V z₀ j).toLinearMap := by
    intro j
    have h := e1_monodromyLog_eq (K := ℚ) (T := (boundary_monodromy V z₀ j).toLinearMap)
      (m := 1) one_pos (by simpa only [pow_one] using hu j)
    calc
      _ = _ := h
      _ = _ := by ext x; simp
  simp only [he]
  exact ⟨fun j ↦ e1_logUnipotent_isNilpotent_aux (hu j),
    fun i j ↦ boundary_commute_logs (boundary_actual_monodromy_commute V z₀ i j)⟩

end HodgeLean.Foundations.Program
