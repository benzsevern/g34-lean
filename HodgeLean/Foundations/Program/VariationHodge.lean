module

public import HodgeLean.Foundations.Program.VariationHodgeProofs

@[expose] public section

/-!
# Abstract polarized variations of Hodge structure

This module states statements about the polarized variations of Hodge structure of
`VariationHodgeDefs`: a local system on a complex manifold `B` (a representation of the
fundamental groupoid), the flat bundle `𝓛 ⊗ 𝒪_B` with its flat connection, a Hodge filtration
by holomorphic subbundles with Griffiths transversality, and a flat polarization.

Claimed: each fibre carries a rational Hodge structure and a polarisation in the sense of
`HodgeBlocks.QHodgeStructure` and `HodgeBlocks.Polarisation`, built from the filtration; the
flat connection kills flat sections and satisfies the Leibniz rule; on a simply connected open
set the period map lands in the period domain, is holomorphic and is horizontal, as the
implication from the variation's fields; in chart coordinates it gives a `FamilyPeriodMap`.

Not claimed: no geometric family is constructed (no Gauss--Manin connection of a smooth
projective morphism), no global period map to `Γ \ D`, and no statement about limits or
monodromy.
-/

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Filtration

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- Complex conjugation exchanges the Hodge pieces `H^{p,q}` and `H^{q,p}`.
Source: Deligne, *Théorie de Hodge II*, Publ. Math. IHES 40 (1971), §1.2. -/
theorem d1_hodgePiece_conj (n : ℤ) (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (p q : ℤ) :
    (d1_hodgePiece n G (p, q)).map (sigmaQ V) = d1_hodgePiece n G (q, p) :=
  d1_hodgePiece_conj_aux n G p q

example (G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) :
    (d1_hodgePiece 1 G (1, 0)).map (sigmaQ V) = d1_hodgePiece 1 G (0, 1) :=
  d1_hodgePiece_conj 1 G 1 0

/-- A Hodge filtration of weight `n` is the filtration of a Hodge decomposition:
`ℂ ⊗ V = ⊕_{p+q=n} F^p ∩ \bar F^q`.
Source: Deligne, *Théorie de Hodge II*, §1.2; Voisin, *Hodge Theory I*, ch. 7. -/
theorem d1_hodgePiece_isInternal {n : ℤ} {G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)}
    (hG : d1_IsHodgeFiltration n G) : DirectSum.IsInternal (d1_hodgePiece n G) :=
  d1_hodgePiece_isInternal_aux hG

example {G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)} (hG : d1_IsHodgeFiltration 1 G) :
    DirectSum.IsInternal (d1_hodgePiece 1 G) :=
  d1_hodgePiece_isInternal hG

/-- The first Hodge--Riemann relation `Q(F^p, F^{n-p+1}) = 0` makes the Hodge pieces
`H^{p,q}` and `H^{p',q'}` orthogonal unless `(p', q') = (q, p)`.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§2; Cattani--El Zein--Griffiths--Lê, *Hodge Theory* (2014), Chapter 3. -/
theorem d1_fiber_orthogonal {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    {G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)} (hP : d1_IsPolarizedFiltration n Q G)
    (p q p' q' : ℤ) (hne : (p', q') ≠ (q, p))
    (x : ℂ ⊗[ℚ] V) (hx : x ∈ d1_hodgePiece n G (p, q))
    (y : ℂ ⊗[ℚ] V) (hy : y ∈ d1_hodgePiece n G (p', q')) :
    Q.baseChange ℂ x y = 0 :=
  d1_fiber_orthogonal_aux hP p q p' q' hne x hx y hy

example {Q : LinearMap.BilinForm ℚ V} {G : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)}
    (hP : d1_IsPolarizedFiltration 1 Q G) (x y : ℂ ⊗[ℚ] V)
    (hx : x ∈ d1_hodgePiece 1 G (1, 0)) (hy : y ∈ d1_hodgePiece 1 G (1, 0)) :
    Q.baseChange ℂ x y = 0 :=
  d1_fiber_orthogonal hP 1 0 1 0 (by decide) x hx y hy

/-- For a rational `(-1)^n`-symmetric form and `p + q = n`, the number
`i^{p-q} Q(x, \bar x)` is real.
Source: Cattani--El Zein--Griffiths--Lê, *Hodge Theory* (2014), Chapter 3,
discussion of Hodge--Riemann forms. -/
theorem d1_fiber_hermitian_real {n : ℤ} {Q : LinearMap.BilinForm ℚ V}
    (hQ : ∀ x y, Q x y = ((-1 : ℚ) ^ n) * Q y x) (p q : ℤ) (hpq : p + q = n)
    (x : ℂ ⊗[ℚ] V) :
    (Iexp (p - q) * Q.baseChange ℂ x (sigmaQ V x)).im = 0 :=
  d1_fiber_hermitian_real_aux hQ p q hpq x

example {Q : LinearMap.BilinForm ℚ V} (hQ : ∀ x y, Q x y = ((-1 : ℚ) ^ (1 : ℤ)) * Q y x)
    (x : ℂ ⊗[ℚ] V) : (Iexp (1 - 0) * Q.baseChange ℂ x (sigmaQ V x)).im = 0 :=
  d1_fiber_hermitian_real hQ 1 0 (by norm_num) x

end Filtration

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

/-- Holomorphy in Mathlib's chosen coordinates is holomorphy of every linear functional, so it
does not depend on the basis.
Source: Huybrechts, *Complex Geometry*, §1.1 and §2.1. -/
theorem d1_isHolomorphicOn_iff_dual [IsManifold 𝓘(ℂ, E) ω B]
    {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H] (f : B → H) (U : Set B) :
    d1_IsHolomorphicOn E f U ↔
      ∀ ψ : Module.Dual ℂ H, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (ψ ∘ f) U :=
  d1_isHolomorphicOn_iff_dual_aux f U

example (f : E → ℂ) (U : Set E) :
    d1_IsHolomorphicOn E f U ↔
      ∀ ψ : Module.Dual ℂ ℂ, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (ψ ∘ f) U :=
  d1_isHolomorphicOn_iff_dual f U

/-- The flat connection of a local system kills its flat sections.
Source: Deligne, *Équations différentielles à points singuliers réguliers*, LNM 163, I.2.17;
Voisin, *Hodge Theory I*, ch. 9. -/
theorem d1_connection_flatSection [IsManifold 𝓘(ℂ, E) ω B] (L : d1_LocalSystem B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) (x : L.cFiber b₀)
    (b : U) (v : E) :
    L.connection E U hU b₀ (L.flatSection U hU b₀ x) b v = 0 :=
  d1_connection_flatSection_aux L U hU hUo b₀ x b v

example (L : d1_LocalSystem E) (U : Set E) (hU : IsSimplyConnected U) (hUo : IsOpen U)
    (b₀ : U) (v : E) : L.connection E U hU b₀ (L.flatSection U hU b₀ 0) b₀ v = 0 :=
  d1_connection_flatSection L U hU hUo b₀ 0 b₀ v

/-- The flat connection does not depend on the simply connected open set or the reference point
used to trivialise `𝓛 ⊗ 𝒪`, so the local operators glue to one connection on `B`.
Source: Deligne, LNM 163, I.2.17; Voisin, *Hodge Theory I*, ch. 9. -/
theorem d1_connection_congr [IsManifold 𝓘(ℂ, E) ω B] (L : d1_LocalSystem B)
    (U U' : Set B) (hU : IsSimplyConnected U) (hU' : IsSimplyConnected U')
    (hUo : IsOpen U) (hUo' : IsOpen U') (b₀ : U) (b₀' : U') (s : ∀ b, L.cFiber b)
    (hs : L.IsHolomorphicSectionOn E U' hU' b₀' s) (b : B) (hb : b ∈ U) (hb' : b ∈ U')
    (v : E) :
    L.connection E U hU b₀ s ⟨b, hb⟩ v = L.connection E U' hU' b₀' s ⟨b, hb'⟩ v :=
  d1_connection_congr_aux L U U' hU hU' hUo hUo' b₀ b₀' s hs b hb hb' v

example (L : d1_LocalSystem E) (U : Set E) (hU : IsSimplyConnected U) (hUo : IsOpen U)
    (b₀ b₁ : U) (s : ∀ b, L.cFiber b) (hs : L.IsHolomorphicSectionOn E U hU b₁ s) (v : E) :
    L.connection E U hU b₀ s b₀ v = L.connection E U hU b₁ s b₀ v :=
  d1_connection_congr L U U hU hU hUo hUo b₀ b₁ s hs b₀ b₀.2 b₀.2 v

/-- The flat connection satisfies the Leibniz rule `∇(g s) = dg ⊗ s + g ∇s`.
Source: Deligne, LNM 163, I.2; Voisin, *Hodge Theory I*, ch. 9. -/
theorem d1_connection_leibniz [IsManifold 𝓘(ℂ, E) ω B] (L : d1_LocalSystem B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U)
    (g : B → ℂ) (s : ∀ b, L.cFiber b)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω g U) (hs : L.IsHolomorphicSectionOn E U hU b₀ s)
    (b : U) (v : E) :
    L.connection E U hU b₀ (fun b' ↦ g b' • s b') b v =
      (show ℂ from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) g b v) • s b +
        g b • L.connection E U hU b₀ s b v :=
  d1_connection_leibniz_aux L U hU hUo b₀ g s hg hs b v

example (L : d1_LocalSystem E) (U : Set E) (hU : IsSimplyConnected U) (hUo : IsOpen U)
    (b₀ : U) (s : ∀ b, L.cFiber b) (hs : L.IsHolomorphicSectionOn E U hU b₀ s) (v : E) :
    L.connection E U hU b₀ (fun b' ↦ (2 : ℂ) • s b') b₀ v =
      (show ℂ from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun _ : E ↦ (2 : ℂ)) b₀ v) • s b₀ +
        (2 : ℂ) • L.connection E U hU b₀ s b₀ v :=
  d1_connection_leibniz L U hU hUo b₀ (fun _ ↦ 2) s contMDiffOn_const hs b₀ v

end Connection

section Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

/-- The rational Hodge structure on the fibre `𝓛_b`, built from the Hodge filtration at `b`.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Deligne, *Théorie de Hodge II*, §1.2. -/
def d1_fiberHodgeStructure [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B) (b : B) :
    QHodgeStructure V.weight (V.L.fiber b) where
  H := d1_hodgePiece V.weight (fun p ↦ V.F p b)
  supported := d1_hodgePiece_supported V.weight (fun p ↦ V.F p b)
  isInternal := d1_hodgePiece_isInternal (V.polarized b).hodge
  conj_symm := d1_hodgePiece_conj V.weight (fun p ↦ V.F p b)

example [IsManifold 𝓘(ℂ, E) ω B]
    (V : d1_PolarizedVHS E B) (b : B) : QHodgeStructure V.weight (V.L.fiber b) :=
  d1_fiberHodgeStructure V b

/-- The flat form polarizes every fibre Hodge structure.
Source: Griffiths, Publ. Math. IHES 38 (1970), §§1--2; Cattani--El Zein--Griffiths--Lê,
*Hodge Theory* (2014), Definition 3.1.8. -/
def d1_fiberPolarisation [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B) (b : B) :
    Polarisation (d1_fiberHodgeStructure V b) where
  form := V.Q b
  nondegenerate := (V.polarized b).nondegenerate
  symm := (V.polarized b).symm
  orthogonal p q p' q' hne x hx y hy :=
    d1_fiber_orthogonal (V.polarized b) p q p' q' hne x hx y hy
  hermitian_real p q hpq x _ := d1_fiber_hermitian_real (V.polarized b).symm p q hpq x
  positive := (V.polarized b).riemann_second

example [IsManifold 𝓘(ℂ, E) ω B]
    (V : d1_PolarizedVHS E B) (b : B) : Polarisation (d1_fiberHodgeStructure V b) :=
  d1_fiberPolarisation V b

end Fibre

section PeriodMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

/-- On a simply connected set the period map takes values in the period domain of the
reference fibre.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Carlson--Müller-Stach--Peters, *Period
Mappings and Period Domains* (2017), ch. 4. -/
theorem d1_periodMap_mem [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B) (U : Set B)
    (hU : IsSimplyConnected U) (b₀ : U) (b : B) (hb : b ∈ U) :
    d1_periodMap V U hU b₀ b ∈
      d1_PeriodDomain V.weight (V.Q b₀) (d1_hodgeNumbers V b₀) :=
  d1_periodMap_mem_aux V U hU b₀ b hb

example [IsManifold 𝓘(ℂ, E) ω B]
    (V : d1_PolarizedVHS E B) (U : Set B) (hU : IsSimplyConnected U) (b₀ : U) :
    d1_periodMap V U hU b₀ b₀ ∈
      d1_PeriodDomain V.weight (V.Q b₀) (d1_hodgeNumbers V b₀) :=
  d1_periodMap_mem V U hU b₀ b₀ b₀.2

/-- On a simply connected open set, every step of the period map is a holomorphic family of
subspaces of the reference fibre.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§1; Griffiths, Publ. Math. IHES 38 (1970), §1. -/
theorem d1_periodMap_holomorphic [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) (p : ℤ) :
    d1_IsHolomorphicFamilyOn E (fun b ↦ d1_periodMap V U hU b₀ b p) U :=
  d1_periodMap_holomorphic_aux V U hU hUo b₀ p

example (V : d1_PolarizedVHS E E) (hU : IsSimplyConnected (Set.univ : Set E))
    (b₀ : (Set.univ : Set E)) :
    d1_IsHolomorphicFamilyOn E (fun b ↦ d1_periodMap V Set.univ hU b₀ b 1) Set.univ :=
  d1_periodMap_holomorphic V Set.univ hU isOpen_univ b₀ 1

/-- Griffiths transversality makes the period map horizontal.
Source: Griffiths, *Periods of integrals on algebraic manifolds II*, Amer. J. Math. 90
(1968), §1; Griffiths, Publ. Math. IHES 38 (1970), §1. -/
theorem d1_periodMap_horizontal [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) :
    d1_IsHorizontalOn E (d1_periodMap V U hU b₀) U :=
  d1_periodMap_horizontal_aux V U hU hUo b₀

example (V : d1_PolarizedVHS E E) (hU : IsSimplyConnected (Set.univ : Set E))
    (b₀ : (Set.univ : Set E)) :
    d1_IsHorizontalOn E (d1_periodMap V Set.univ hU b₀) Set.univ :=
  d1_periodMap_horizontal V Set.univ hU isOpen_univ b₀

/-- The reference point lies in the open set where the period map stays in the chart centred
at the reference filtration.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Carlson--Müller-Stach--Peters, ch. 4. -/
theorem d1_mem_chartDomain [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) (lo : ℤ) (m : ℕ) :
    (b₀ : B) ∈ d1_chartDomain V U hU b₀ lo m :=
  d1_mem_chartDomain_aux V U hU hUo b₀ lo m

example (V : d1_PolarizedVHS E E) (hU : IsSimplyConnected (Set.univ : Set E))
    (b₀ : (Set.univ : Set E)) : (b₀ : E) ∈ d1_chartDomain V Set.univ hU b₀ 0 2 :=
  d1_mem_chartDomain V Set.univ hU isOpen_univ b₀ 0 2

/-- In the chart centred at the reference filtration, the period map is holomorphic.
Source: Griffiths, Amer. J. Math. 90 (1968); Carlson--Müller-Stach--Peters, ch. 4. -/
theorem d1_chartPeriod_holomorphic [IsManifold 𝓘(ℂ, E) ω B] (V : d1_PolarizedVHS E B)
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) (lo : ℤ) (m : ℕ) :
    ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, Fin m → Fin (Module.finrank ℂ (V.L.cFiber b₀)) →
        Fin (Module.finrank ℂ (V.L.cFiber b₀)) → ℂ) ω
      (d1_chartPeriod V U hU b₀ lo m) (d1_chartDomain V U hU b₀ lo m) :=
  d1_chartPeriod_holomorphic_aux V U hU hUo b₀ lo m

example (V : d1_PolarizedVHS E E) (hU : IsSimplyConnected (Set.univ : Set E))
    (b₀ : (Set.univ : Set E)) :
    ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, Fin 2 → Fin (Module.finrank ℂ (V.L.cFiber b₀)) →
        Fin (Module.finrank ℂ (V.L.cFiber b₀)) → ℂ) ω
      (d1_chartPeriod V Set.univ hU b₀ 0 2) (d1_chartDomain V Set.univ hU b₀ 0 2) :=
  d1_chartPeriod_holomorphic V Set.univ hU isOpen_univ b₀ 0 2

end PeriodMap

section Adapter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Over an open subset of a complex normed space, the period map in chart coordinates is a
`FamilyPeriodMap` on the chart domain, with target the chart image of the period domain.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Carlson--Müller-Stach--Peters, ch. 4. -/
def d1_familyPeriodMap (V : d1_PolarizedVHS E E) (U : Set E) (hU : IsSimplyConnected U)
    (hUo : IsOpen U) (b₀ : U) (lo : ℤ) (m : ℕ) :
    FamilyPeriodMap E (Fin m → Fin (Module.finrank ℂ (V.L.cFiber b₀)) →
      Fin (Module.finrank ℂ (V.L.cFiber b₀)) → ℂ) :=
  d1_familyPeriodMap_aux V U hU hUo b₀ lo m

example (V : d1_PolarizedVHS E E) (U : Set E) (hU : IsSimplyConnected U) (hUo : IsOpen U)
    (b₀ : U) : (d1_familyPeriodMap V U hU hUo b₀ 0 2).period = d1_chartPeriod V U hU b₀ 0 2 :=
  rfl

end Adapter

end HodgeLean.Foundations.Program
