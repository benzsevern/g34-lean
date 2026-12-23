module

public import HodgeLean.Adapters.NormalConeB3Support
public import HodgeLean.Adapters.NormalConeB3CoeffChart

@[expose] public section

/-! # Diagonal cone coefficient: points over the generic point of a component of `V ∩ W`

Let `z` be the generic point of a component of `V ∩ W`, `V = closure {u}`, `W = closure {v}`.
A point of `V ∩ W` that generalizes `z` is `z`; so a point of `Y ×ₖ Y` in `V ×ₖ W` and on the
diagonal that generalizes `δ(z)` is `δ(z)`. In an affine chart around `δ(z)` this says that the
only prime below the prime of `δ(z)` containing the ideals of `V ×ₖ W` and of the diagonal is that
prime, and in the local ring at `δ(z)` that `V(𝔞 + 𝔡)` is the closed point.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

/-- A point whose generalizations are all equal to it is the generic point of an irreducible
component.
Source: Mathlib, `IsIrreducible.isGenericPoint_genericPoint_closure` (schemes are quasi-sober). -/
theorem a3b3_mem_irreducibleComponents_of {Z : Scheme.{u}} (ζ : Z)
    (h : ∀ ζ₁ : Z, ζ₁ ⤳ ζ → ζ₁ = ζ) : closure ({ζ} : Set Z) ∈ irreducibleComponents Z := by
  refine ⟨isIrreducible_singleton.closure, fun T hT hsub => ?_⟩
  have hg := hT.isGenericPoint_genericPoint_closure
  have hζ : hT.genericPoint ⤳ ζ := by
    rw [specializes_iff_mem_closure, hg.def]
    exact subset_closure (hsub (subset_closure (Set.mem_singleton ζ)))
  rw [h _ hζ] at hg
  rw [hg.def]
  exact subset_closure

section points
variable {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}

/-- A point of `closure {u} ∩ closure {v}` that generalizes the generic point of a component of
the intersection is that generic point.
Source: Mathlib, `Scheme.IdealSheafData.range_subschemeι` and the maximality of irreducible
components; theorem `a3m_support_sup_primeIdeal`. -/
theorem a3b3_eq_of_specializes_component (u v : Y)
    (w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme)
    (hw : closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme)
    (y : Y) (hy : y ∈ closure {u} ∩ closure {v})
    (hyz : y ⤳ (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) :
    y = (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w := by
  rw [← a3m_support_sup_primeIdeal, ← Scheme.IdealSheafData.range_subschemeι] at hy
  obtain ⟨w', rfl⟩ := hy
  have h1 : w' ⤳ w :=
    (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι.isClosedEmbedding.isInducing.specializes_iff.1
      hyz
  have hsub : closure ({w} : Set _) ⊆ closure {w'} :=
    closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 h1)) isClosed_closure
  have heq := hw.2 isIrreducible_singleton.closure hsub
  have h2 : w ⤳ w' := specializes_iff_mem_closure.2 (heq (subset_closure rfl))
  rw [(h1.antisymm h2).eq]

/-- A diagonal point in `closure {u} ×ₖ closure {v}` that generalizes `δ(z)`, for `z` the generic
point of a component of the intersection, is `δ(z)`.
Source: theorems `a3b3_productIdeal_fst_snd` and `a3b3_eq_of_specializes_component`. -/
theorem a3b3_diag_eq_of_specializes [IsSeparated p] (u v : Y)
    (w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme)
    (hw : closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme)
    (y : Y) (x : (a3b3_productIdeal p u v).subscheme)
    (hx : (a3b3_productIdeal p u v).subschemeι x = pullback.diagonal p y)
    (hyz : pullback.diagonal p y ⤳
      pullback.diagonal p ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)) :
    y = (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w := by
  have hfs := a3b3_productIdeal_fst_snd (p := p) u v x
  have hfst : (pullback.fst p p) (pullback.diagonal p y) = y := by
    rw [← Scheme.Hom.comp_apply (pullback.diagonal p) (pullback.fst p p), pullback.diagonal_fst]
    rfl
  have hsnd : (pullback.snd p p) (pullback.diagonal p y) = y := by
    rw [← Scheme.Hom.comp_apply (pullback.diagonal p) (pullback.snd p p), pullback.diagonal_snd]
    rfl
  rw [hx, hfst, hsnd] at hfs
  exact a3b3_eq_of_specializes_component u v w hw y hfs
    ((pullback.diagonal p).isClosedEmbedding.isInducing.specializes_iff.1 hyz)

/-- In an affine chart `U` around `δ(z)`, a prime below the prime of `δ(z)` containing the ideals
of `closure {u} ×ₖ closure {v}` and of the diagonal is the prime of `δ(z)`.
Source: theorems `a3b3_fromSpec_mem_support` and `a3b3_diag_eq_of_specializes`; Mathlib,
`Scheme.Hom.support_ker`. -/
theorem a3b3_chart_prime_eq [IsSeparated p] (u v : Y)
    (w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme)
    (hw : closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme)
    (U : (pullback p p : Scheme.{u}).Opens) (hU : IsAffineOpen U)
    (hzU : pullback.diagonal p ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) ∈ U)
    (𝔮 : Ideal Γ((pullback p p : Scheme.{u}), U)) [𝔮.IsPrime]
    (hK : (a3b3_productIdeal p u v).ideal ⟨U, hU⟩ ≤ 𝔮)
    (hI : (a3b3_diagonalIdeal p).ideal ⟨U, hU⟩ ≤ 𝔮)
    (hle : 𝔮 ≤ (hU.primeIdealOf ⟨_, hzU⟩).asIdeal) :
    𝔮 = (hU.primeIdealOf ⟨_, hzU⟩).asIdeal := by
  set Q : Spec Γ((pullback p p : Scheme.{u}), U) := ⟨𝔮, inferInstance⟩
  have hKs := (a3b3_fromSpec_mem_support _ U hU Q).2 hK
  have hIs := (a3b3_fromSpec_mem_support _ U hU Q).2 hI
  change hU.fromSpec Q ∈ ((a3b3_productIdeal p u v).support : Set _) at hKs
  change hU.fromSpec Q ∈ ((a3b3_diagonalIdeal p).support : Set _) at hIs
  rw [← Scheme.IdealSheafData.range_subschemeι] at hKs
  rw [a3b3_diagonalIdeal, Scheme.Hom.support_ker] at hIs
  rw [(pullback.diagonal p).isClosedEmbedding.isClosed_range.closure_eq] at hIs
  obtain ⟨x, hx⟩ := hKs
  obtain ⟨y, hy⟩ := hIs
  have hsp : hU.fromSpec Q ⤳ hU.fromSpec (hU.primeIdealOf ⟨_, hzU⟩) :=
    ((PrimeSpectrum.le_iff_specializes Q _).1 hle).map hU.fromSpec.base.hom.continuous
  rw [IsAffineOpen.fromSpec_primeIdealOf] at hsp
  have hyz := a3b3_diag_eq_of_specializes u v w hw y x (hx.trans hy.symm) (hy ▸ hsp)
  have : hU.fromSpec Q = hU.fromSpec (hU.primeIdealOf ⟨_, hzU⟩) := by
    rw [IsAffineOpen.fromSpec_primeIdealOf, ← hy, hyz]
  exact congrArg PrimeSpectrum.asIdeal (hU.isOpenImmersion_fromSpec.base_open.injective this)

end points

/-- In a localization `B = R_𝔭`, if the only prime of `R` below `𝔭` containing two ideals is `𝔭`,
then the only prime of `B` containing their extensions is the closed point.
Source: Mathlib, `IsLocalization.map_under` and `IsLocalization.AtPrime.under_maximalIdeal`. -/
theorem a3b3_localization_prime_eq {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (𝔭 : Ideal R) [𝔭.IsPrime] [IsLocalization.AtPrime B 𝔭] (𝔞 𝔡 : Ideal R)
    (h : ∀ 𝔮 : Ideal R, 𝔮.IsPrime → 𝔞 ≤ 𝔮 → 𝔡 ≤ 𝔮 → 𝔮 ≤ 𝔭 → 𝔮 = 𝔭)
    (𝔮 : Ideal B) (h𝔮 : 𝔮.IsPrime) (h𝔞 : 𝔞.map (algebraMap R B) ≤ 𝔮)
    (h𝔡 : 𝔡.map (algebraMap R B) ≤ 𝔮) : 𝔮 = 𝔭.map (algebraMap R B) := by
  have := IsLocalization.AtPrime.isLocalRing B 𝔭
  have hle : 𝔮.comap (algebraMap R B) ≤ 𝔭 := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal B 𝔭]
    exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal h𝔮.ne_top)
  have hq := h _ (Ideal.comap_isPrime _ _) (Ideal.map_le_iff_le_comap.1 h𝔞)
    (Ideal.map_le_iff_le_comap.1 h𝔡) hle
  rw [← IsLocalization.map_under 𝔭.primeCompl B 𝔮]
  exact congrArg _ hq

end HodgeLean.Adapters
