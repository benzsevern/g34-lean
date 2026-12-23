module

public import HodgeLean.Foundations.Library.BundleThom.Thom

@[expose] public section

/-! # Zero-section naturality in rational singular cohomology

Checked: forgetting relative support commutes with pullback, and every commuting
zero-section square gives the corresponding Euler comparison once the normalized
Thom pullback has been established. Open: normalization for arbitrary bundle
pullbacks and the construction of higher Chern classes.
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular Bundle
namespace HodgeLean.Foundations.Library.ChernWhitney

/-- Naturality of the actual relative-to-absolute operation.
Source: Hatcher, Algebraic Topology, §3.1, maps of pairs. -/
theorem forget_naturality {P Q : TopPair} (f : P ⟶ Q) (n : ℕ)
    (u : RelativeCohomology ℚ Q n) :
    relativeCohomologyToAbsolute ℚ P n (relativeCohomologyMap ℚ n f u) =
      cohomologyMap ℚ n (TopPair.Hom.fst f) (relativeCohomologyToAbsolute ℚ Q n u) := by
  have hd := congrArg HomologicalComplex.linearDualMap
    (TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ) f)
  rw [HomologicalComplex.linearDualMap_comp, HomologicalComplex.linearDualMap_comp] at hd
  have hh := congrArg (fun a => HomologicalComplex.homologyMap a n) hd
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hh
  exact ConcreteCategory.congr_hom hh u

/-- Pulling a supported class through a commuting section square commutes with
forgetting support and restricting to the section. No bundle or class identity
is encoded in the square.
Source: Bott–Tu, Differential Forms in Algebraic Topology, §6, Euler pullback. -/
theorem section_pullback {P Q : TopPair} {B C : TopCat}
    (f : P ⟶ Q) (s : B ⟶ P.fst) (t : C ⟶ Q.fst) (g : B ⟶ C)
    (hs : s ≫ TopPair.Hom.fst f = g ≫ t) (n : ℕ)
    (u : RelativeCohomology ℚ Q n) :
    cohomologyMap ℚ n s
        (relativeCohomologyToAbsolute ℚ P n (relativeCohomologyMap ℚ n f u)) =
      cohomologyMap ℚ n g
        (cohomologyMap ℚ n t (relativeCohomologyToAbsolute ℚ Q n u)) := by
  rw [forget_naturality]
  have h := LinearMap.congr_fun (cohomologyMap_comp ℚ n s (TopPair.Hom.fst f))
    (relativeCohomologyToAbsolute ℚ Q n u)
  rw [hs, cohomologyMap_comp] at h
  exact h.symm

open HodgeLean.Foundations.BundleThom
variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
variable (k : ℕ) (E : B → Type)
variable [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
variable [∀ b, TopologicalSpace (E b)]
variable [TopologicalSpace (TotalSpace (Fin k → ℂ) E)]
variable [FiberBundle (Fin k → ℂ) E] [VectorBundle ℂ (Fin k → ℂ) E]

/-- General Euler comparison for a normalized Thom pullback through a section
square. The Thom equality is an explicit premise; this theorem does not prove
normalization of a geometric bundle map.
Source: Bott–Tu, Differential Forms in Algebraic Topology, §6. -/
theorem bundleEuler_of_supported_pullback {Q : TopPair} {C : TopCat}
    (f : TopPair.ofSubset (X := i1_totalSpace k E) (i1_zeroSupport k E)ᶜ ⟶ Q)
    (g : TopCat.of B ⟶ C) (t : C ⟶ Q.fst)
    (u : RelativeCohomology ℚ Q (2 * k))
    (hs : TopCat.ofHom (i1_zeroSection k E) ≫ TopPair.Hom.fst f = g ≫ t)
    (hu : relativeCohomologyMap ℚ (2 * k) f u = i1_bundleThom k E) :
    i1_bundleEuler k E = cohomologyMap ℚ (2 * k) g
      (cohomologyMap ℚ (2 * k) t (relativeCohomologyToAbsolute ℚ Q (2 * k) u)) := by
  have h := section_pullback f (TopCat.ofHom (i1_zeroSection k E)) t g hs (2 * k) u
  rw [hu] at h
  exact h

#print axioms forget_naturality
#print axioms section_pullback
#print axioms bundleEuler_of_supported_pullback
end HodgeLean.Foundations.Library.ChernWhitney
