module

public import HodgeLean.Foundations.Program.LimitMixedHodge

@[expose] public section


/-!
# Retained geometry for simultaneous untwisting

Coordinate monodromies and their logarithms are defined from path transport
in D1's rational local system. They are not freely chosen matrices.
-/

noncomputable section
open Filter Topology Manifold
open scoped UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program

/-- The product of `n` punctured unit discs as an open complex manifold.
Source: Schmid, Invent. Math. 22 (1973), §4, before (4.12). -/
def boundary_punctured (n : ℕ) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨{u | ∀ j, u j ∈ e1_punctured}, by
    convert (isOpen_iInter_of_finite fun j : Fin n ↦
      e1_punctured.isOpen.preimage (continuous_apply (A := fun _ : Fin n ↦ ℂ) j)) using 1
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    rfl⟩

/-- The coordinate exponential covering of the punctured polydisc.
Source: Schmid, Invent. Math. 22 (1973), §4, before (4.12). -/
def boundary_cover (n : ℕ) : C((Fin n → ℍ), boundary_punctured n) where
  toFun z := ⟨fun j ↦ (e1_cover (z j) : ℂ), fun j ↦ (e1_cover (z j)).property⟩
  continuous_toFun := (continuous_pi fun j ↦
    continuous_subtype_val.comp (e1_cover.continuous.comp (continuous_apply j))).subtype_mk _

/-- Translation by one in the selected covering coordinate.
Source: Schmid, Invent. Math. 22 (1973), §4, before (4.12). -/
def boundary_polydiscDeck {n : ℕ} (j : Fin n) (z : Fin n → ℍ) : Fin n → ℍ :=
  Function.update z j ((1 : ℝ) +ᵥ z j)

theorem boundary_cover_deck {n : ℕ} (j : Fin n) (z : Fin n → ℍ) :
    boundary_cover n (boundary_polydiscDeck j z) = boundary_cover n z := by
  apply Subtype.ext
  funext k
  by_cases h : k = j
  · subst k
    simpa only [boundary_cover, ContinuousMap.coe_mk, boundary_polydiscDeck, Function.update_self] using
      congrArg Subtype.val (e1_cover_vadd (z j))
  · simp only [boundary_cover, ContinuousMap.coe_mk, boundary_polydiscDeck,
      Function.update_of_ne h]

/-- The coordinate loop, using the same reference point for every direction.
Source: Schmid, Invent. Math. 22 (1973), §4, before (4.12);
Hatcher, Algebraic Topology, §1.3. -/
def boundary_loop {n : ℕ} (z₀ : Fin n → ℍ) (j : Fin n) :
    Path (boundary_cover n z₀) (boundary_cover n z₀) :=
  ((PathConnectedSpace.somePath z₀ (boundary_polydiscDeck j z₀)).map (boundary_cover n).continuous).cast
    rfl (boundary_cover_deck j z₀).symm

variable {n : ℕ} (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))

/-- Actual coordinate monodromy on the rational reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4, before (4.12). -/
def boundary_monodromy (z₀ : Fin n → ℍ) (j : Fin n) :
    V.L.fiber (boundary_cover n z₀) ≃ₗ[ℚ] V.L.fiber (boundary_cover n z₀) :=
  V.L.transport (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))

/-- The lifted filtration, with inverse transport to the retained reference
fibre, as in E1.
Source: Schmid, Invent. Math. 22 (1973), §4; E1 `e1_periodMap`. -/
def boundary_lifted (z₀ z : Fin n → ℍ) (p : ℤ) :
    Submodule ℂ (V.L.cFiber (boundary_cover n z₀)) :=
  (V.F p (boundary_cover n z)).map
    ((V.L.transport (Path.Homotopic.Quotient.mk
      ((PathConnectedSpace.somePath z z₀).map (boundary_cover n).continuous))).toLinearMap.baseChange ℂ)

/-- The simultaneous untwist in E1's sign convention. Comparison with the manuscript requires its logarithms to match the
negatives of the transported rational logarithms under the retained marking.
Source: Schmid, Invent. Math. 22 (1973), (4.9)--(4.12);
E1 `e1_untwisted`. -/
def boundary_untwisted (z₀ z : Fin n → ℍ) (p : ℤ) :
    Submodule ℂ (V.L.cFiber (boundary_cover n z₀)) :=
  (boundary_lifted V z₀ z p).map (e1_expNil
    (∑ j, (z j : ℂ) •
      (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ))

end HodgeLean.Foundations.Program
