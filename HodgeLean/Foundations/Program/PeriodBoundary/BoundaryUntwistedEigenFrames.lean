module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistedEigenFramesProofs

/-! G34 degeneration unit U4, general form. Implication from a flat rational endomorphism `J`
of a free polarized variation over the punctured polydisc to (a) invariance of each eigenspace of
its complexification on the reference fibre under every coordinate monodromy and under the
untwisting operator, and (b) given Schmid-form analytic frames of the untwisted Hodge planes, a
split quadratic for `J` and a constant rank `r` of the eigen-meets at punctured points, local
analytic frames of length `r` of the eigen-meets near every point, boundary points included.
Not claimed: the instantiation at the G34 slit datum (waits for unit U3), the value `r = 4`, the
graph coordinate `ψ` (unit U5). -/

@[expose] public section

noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- (U4 (a), monodromy) Every eigenspace of the complexified flat rational endomorphism on the
reference fibre is invariant under every coordinate monodromy.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §3, proof of Lemma 3.5
(`lem:constancy`: the field acts by flat endomorphisms), checked against source; Griffiths,
Periods of Integrals III, Publ. Math. IHÉS 38 (1970), §1, citation not checked against the text. -/
theorem boundary_monodromy_eigenspace_stable {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (z₀ : Fin n → ℍ) (j : Fin n) (a : ℂ) :
    ∀ x ∈ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a,
      (boundary_monodromy V z₀ j).toLinearMap.baseChange ℂ x ∈
        Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a :=
  boundary_monodromy_eigenspace_stable_aux V J hJ z₀ j a

example {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (z₀ : Fin n → ℍ) (j : Fin n) (a : ℂ) :
    ∀ x ∈ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a,
      (boundary_monodromy V z₀ j).toLinearMap.baseChange ℂ x ∈
        Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a :=
  boundary_monodromy_eigenspace_stable V J hJ z₀ j a

#print axioms boundary_monodromy_eigenspace_stable

/-- (U4 (a), untwist) Every eigenspace of the complexified flat rational endomorphism on the
reference fibre is invariant under the simultaneous untwisting operator of `boundary_untwisted`.
Source: G34 v1.5, §8, the paragraph before Lemma 8.3 (l.494: the untwisted period map and the
scalar extension along a fixed embedding `K ⊂ ℂ`), checked against source; Schmid,
Variation of Hodge Structure: The Singularities of the Period Mapping, Invent. Math. 22 (1973),
(4.9)–(4.12), citation not checked against the text. -/
theorem boundary_untwist_eigenspace_stable {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (z₀ z : Fin n → ℍ) (a : ℂ) :
    ∀ x ∈ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a,
      e1_expNil (∑ j, (z j : ℂ) •
          (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ) x ∈
        Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a :=
  boundary_untwist_eigenspace_stable_aux V J hJ z₀ z a

example {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (z₀ z : Fin n → ℍ) (a : ℂ) :
    ∀ x ∈ Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a,
      e1_expNil (∑ j, (z j : ℂ) •
          (e1_monodromyLog (boundary_monodromy V z₀ j).toLinearMap).baseChange ℂ) x ∈
        Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a :=
  boundary_untwist_eigenspace_stable V J hJ z₀ z a

#print axioms boundary_untwist_eigenspace_stable

/-- (U4 (b), general form) Let the spans of an analytic independent frame `σ` on an open subset of
the unit polydisc be the untwisted Hodge planes at the points of the punctured polydisc, let `J` be
a flat rational endomorphism preserving the Hodge step, whose complexification on the reference
fibre satisfies a split quadratic with roots `a ≠ b`, and let the untwisted planes meet the
`a`-eigenspace in rank `r` at the punctured points. Then near every point of the open set, including
points of the boundary divisor, the meet `span σ ⊓ eig a` has an analytic independent frame of
length `r`, which spans `boundary_untwisted ⊓ eig a` at the punctured points. Source: G34 v1.5, §8,
l.494 and Lemma 8.3 (`lem:hodgetate`, l.496–502), checked against source; Schmid, Invent. Math. 22
(1973), (4.12) and (4.16)–(4.17), citation not checked against the text; Lang, Algebra, rev. 3rd
ed., GTM 211 (2002), Ch. XIII, §4 (semicontinuity of rank), citation not checked against the text.
-/
theorem boundary_untwisted_inf_eigenspace_frames {n m r : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (p : ℤ) (z₀ : Fin n → ℍ)
    (hF : ∀ z, ∀ x ∈ V.F p (boundary_cover n z),
      (J (boundary_cover n z)).baseChange ℂ x ∈ V.F p (boundary_cover n z))
    (a b : ℂ) (hab : a ≠ b)
    (hquad : ∀ x : V.L.cFiber (boundary_cover n z₀),
      (J (boundary_cover n z₀)).baseChange ℂ
          ((J (boundary_cover n z₀)).baseChange ℂ x - b • x) =
        a • ((J (boundary_cover n z₀)).baseChange ℂ x - b • x))
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hUdisc : ∀ u ∈ U, ∀ j, ‖u j‖ < 1)
    (σ : Fin m → (Fin n → ℂ) → V.L.cFiber (boundary_cover n z₀))
    (hσ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) U)
    (hli : ∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u))
    (hspan : ∀ z, (boundary_cover n z).val ∈ U →
      Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover n z).val) =
        boundary_untwisted V z₀ z p)
    (hr : ∀ z, (boundary_cover n z).val ∈ U →
      Module.finrank ℂ ↥(boundary_untwisted V z₀ z p ⊓
        Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a) = r)
    (u₀ : Fin n → ℂ) (hu₀ : u₀ ∈ U) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ u₀ ∈ W ∧ W ⊆ U ∧
      ∃ τ : Fin r → (Fin n → ℂ) → V.L.cFiber (boundary_cover n z₀),
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) W) ∧
        (∀ u ∈ W, LinearIndependent ℂ (fun i ↦ τ i u) ∧
          Submodule.span ℂ (Set.range fun i ↦ τ i u) =
            Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
              Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a) ∧
        ∀ z, (boundary_cover n z).val ∈ W →
          Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover n z).val) =
            boundary_untwisted V z₀ z p ⊓
              Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a :=
  boundary_untwisted_inf_eigenspace_frames_aux V J hJ p z₀ hF a b hab hquad U hU hUdisc σ hσ hli
    hspan hr u₀ hu₀

example {n m r : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (p : ℤ) (z₀ : Fin n → ℍ)
    (hF : ∀ z, ∀ x ∈ V.F p (boundary_cover n z),
      (J (boundary_cover n z)).baseChange ℂ x ∈ V.F p (boundary_cover n z))
    (a b : ℂ) (hab : a ≠ b)
    (hquad : ∀ x : V.L.cFiber (boundary_cover n z₀),
      (J (boundary_cover n z₀)).baseChange ℂ
          ((J (boundary_cover n z₀)).baseChange ℂ x - b • x) =
        a • ((J (boundary_cover n z₀)).baseChange ℂ x - b • x))
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hUdisc : ∀ u ∈ U, ∀ j, ‖u j‖ < 1)
    (σ : Fin m → (Fin n → ℂ) → V.L.cFiber (boundary_cover n z₀))
    (hσ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) U)
    (hli : ∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u))
    (hspan : ∀ z, (boundary_cover n z).val ∈ U →
      Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover n z).val) =
        boundary_untwisted V z₀ z p)
    (hr : ∀ z, (boundary_cover n z).val ∈ U →
      Module.finrank ℂ ↥(boundary_untwisted V z₀ z p ⊓
        Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a) = r)
    (u₀ : Fin n → ℂ) (hu₀ : u₀ ∈ U) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ u₀ ∈ W ∧ W ⊆ U ∧
      ∃ τ : Fin r → (Fin n → ℂ) → V.L.cFiber (boundary_cover n z₀),
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) W) ∧
        (∀ u ∈ W, LinearIndependent ℂ (fun i ↦ τ i u) ∧
          Submodule.span ℂ (Set.range fun i ↦ τ i u) =
            Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓
              Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a) ∧
        ∀ z, (boundary_cover n z).val ∈ W →
          Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover n z).val) =
            boundary_untwisted V z₀ z p ⊓
              Module.End.eigenspace ((J (boundary_cover n z₀)).baseChange ℂ) a :=
  boundary_untwisted_inf_eigenspace_frames V J hJ p z₀ hF a b hab hquad U hU hUdisc σ hσ hli
    hspan hr u₀ hu₀

#print axioms boundary_untwisted_inf_eigenspace_frames

end HodgeLean.Foundations.Program
