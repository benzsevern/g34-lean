module

public import HodgeLean.Foundations.Program.G34Native.SmoothCapIntersectionProofs

@[expose] public section

/-! # Homeomorphisms carrying the fundamental class preserve intersection forms

Scope. Claimed: `intersection_transport_of_fundamentalClass`: a homeomorphism `E : C ≃ₜ D` of
compact connected Riemann surfaces whose singular `H₂` map carries a fundamental class of `C` to a
fundamental class of `D` (each characterized by its local orientation classes) carries each
intersection-computing form on periods to the other, provided every integral class of `H₁(D)` is
the cap product of an integral `1`-cocycle with the fundamental class of `D` (Poincaré duality,
taken as a binder). The route: the cap formula `smooth_cap_intersection_aux` on both surfaces and
naturality of the cap product. Not claimed: the Poincaré duality binder, or the fundamental-class
binder for any particular homeomorphism. -/

set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

namespace FundamentalClassIntersectionTransport

/-- Pulling a `1`-cocycle back along a simplicial map gives a `1`-cocycle.
Source: Hatcher, Algebraic Topology, §3.1 (induced maps on cochains commute with `δ`). -/
theorem cochainMap_cocycle {X Y : SSet.{0}} (f : X ⟶ Y)
    (ψ : Simplicial.Cochain ℤ Y 1) (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0) :
    (Simplicial.cochainMap ℤ f 1 ψ).comp (Simplicial.boundary ℤ 1) = 0 := by
  ext c
  change ψ (((SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)).f 1).hom
      (((X.chainComplex (ModuleCat.of ℤ ℤ)).d (1 + 1) 1).hom c)) = 0
  have h := congrArg ψ (ConcreteCategory.congr_hom
    ((SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)).comm (1 + 1) 1) c).symm
  refine h.trans ?_
  exact LinearMap.congr_fun hψ (((SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)).f (1 + 1)).hom c)

/-- Naturality of the cap product with a `1`-cocycle on homology.
Source: Hatcher, Algebraic Topology, §3.3 (naturality `f_*(f^*φ ⌢ c) = φ ⌢ f_* c`);
`AlgebraicTopology.Simplicial.cap_naturality`. -/
theorem capHomologyMap_naturality {X Y : SSet.{0}} (f : X ⟶ Y)
    (ψ : Simplicial.Cochain ℤ Y 1) (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0)
    (c : (X.chainComplex (ModuleCat.of ℤ ℤ)).homology (1 + 1)) :
    (HomologicalComplex.homologyMap (SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)) 1).hom
        (Simplicial.capHomologyMap ℤ 1 1 (Simplicial.cochainMap ℤ f 1 ψ)
          (cochainMap_cocycle f ψ hψ) c) =
      Simplicial.capHomologyMap ℤ 1 1 ψ hψ
        ((HomologicalComplex.homologyMap (SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)) (1 + 1)).hom
          c) := by
  let F := SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)
  let Fpq := (HomologicalComplex.shortComplexFunctor
    (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (1 + 1)).map F
  let Fq := (HomologicalComplex.shortComplexFunctor
    (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 1).map F
  have h :
      ShortComplex.homologyMap
        (Simplicial.capShortComplexHom ℤ 1 1 (Simplicial.cochainMap ℤ f 1 ψ)
          (cochainMap_cocycle f ψ hψ) ≫ Fq) =
      ShortComplex.homologyMap (Fpq ≫ Simplicial.capShortComplexHom ℤ 1 1 ψ hψ) := by
    apply Simplicial.homologyMap_eq_of_τ₂_eq
    simp only [ShortComplex.comp_τ₂]
    exact ModuleCat.hom_ext (LinearMap.ext fun c => Simplicial.cap_naturality ℤ f 1 1 ψ c)
  rw [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp] at h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) c

end FundamentalClassIntersectionTransport

open FundamentalClassIntersectionTransport in
/-- A homeomorphism of compact connected Riemann surfaces whose `H₂` map carries a fundamental
class to a fundamental class preserves the intersection forms on periods, given Poincaré duality
(every integral class of `H₁(D)` is a cap with the fundamental class of `D`).
Source: Hatcher, Algebraic Topology, §3.3 (Theorem 3.30, Poincaré duality, and naturality of the
cap product); `smooth_cap_intersection_aux` (the cap-first intersection convention); Farb–Margalit,
A Primer on Mapping Class Groups, §6.1 (orientation-preserving homeomorphisms preserve algebraic
intersection), citation not checked against the text. -/
theorem intersection_transport_of_fundamentalClass
    {C D : Type} [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C]
    [TopologicalSpace D] [T2Space D] [CompactSpace D] [ConnectedSpace D]
    [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ, ℂ) ω D]
    (E : C ≃ₜ D)
    (P : b6m_H1 C →ₗ[ℤ] b3_periodLattice ℂ C)
    (hP : ∀ γ : b3_SmoothLoop ℂ C, P (b6m_loopClass C γ) = b3_latticePeriod ℂ C γ)
    (S : b6m_H1 D →ₗ[ℤ] b3_periodLattice ℂ D)
    (hS : ∀ δ : b3_SmoothLoop ℂ D, S (b6m_loopClass D δ) = b3_latticePeriod ℂ D δ)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ C)) (hQ : b3_IsIntersectionForm ℂ Q)
    (R : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D)) (hR : b3_IsIntersectionForm ℂ R)
    (wC : Homology ℤ (TopCat.of C) 2)
    (hwC : ∀ x : C, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wC =
      b6m_surfaceLocalClass ℤ x)
    (wD : Homology ℤ (TopCat.of D) 2)
    (hwD : ∀ x : D, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom wD =
      b6m_surfaceLocalClass ℤ x)
    (hE : homologyMap ℤ 2 (TopCat.ofHom ⟨E, E.continuous⟩) wC = wD)
    (hdual : ∀ u : b6m_H1 D, ∃ (ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of D)) 1)
      (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0), Simplicial.capHomologyMap ℤ 1 1 ψ hψ wD = u)
    (u v : b6m_H1 C) :
    R (S (b6m_H1Equiv E u)) (S (b6m_H1Equiv E v)) = Q (P u) (P v) := by
  let f : TopCat.of C ⟶ TopCat.of D := TopCat.ofHom ⟨E, E.continuous⟩
  let F := SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ)
  obtain ⟨ψ, hψ, hu⟩ := hdual (b6m_H1Equiv E u)
  let φ := Simplicial.cochainMap ℤ (TopCat.toSSet.map f) 1 ψ
  have hφ : φ.comp (Simplicial.boundary ℤ 1) = 0 := cochainMap_cocycle _ ψ hψ
  have hcap : Simplicial.capHomologyMap ℤ 1 1 φ hφ wC = u := by
    apply (b6m_H1Equiv E).injective
    rw [← hu, ← hE]
    exact capHomologyMap_naturality (TopCat.toSSet.map f) ψ hψ wC
  obtain ⟨z, rfl⟩ := ((SingularChainComplex ℤ (TopCat.of C)).sc 1).moduleCatHomologyClass_surjective v
  let z' : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of D)).sc 1).g.hom :=
    ⟨(F.f 1).hom z.1, LinearMap.mem_ker.mpr (by
      have hz : ((SingularChainComplex ℤ (TopCat.of C)).sc 1).g.hom z.1 = 0 := z.2
      have hc : ((SingularChainComplex ℤ (TopCat.of D)).sc 1).g.hom ((F.f 1).hom z.1) =
          (F.f ((ComplexShape.down ℕ).next 1)).hom
            (((SingularChainComplex ℤ (TopCat.of C)).sc 1).g.hom z.1) :=
        ConcreteCategory.congr_hom (F.comm 1 ((ComplexShape.down ℕ).next 1)) z.1
      rw [hc, hz]; exact (ModuleCat.Hom.hom (F.f ((ComplexShape.down ℕ).next 1))).map_zero)⟩
  have hz' : ((SingularChainComplex ℤ (TopCat.of D)).sc 1).moduleCatHomologyClass z' =
      b6m_H1Equiv E (((SingularChainComplex ℤ (TopCat.of C)).sc 1).moduleCatHomologyClass z) :=
    (ShortComplex.moduleCatHomologyClass_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 1).map F)
      z).symm
  rw [← hu, ← hz', smooth_cap_intersection_aux S hS R hR wD hwD ψ hψ z', ← hcap,
    smooth_cap_intersection_aux P hP Q hQ wC hwC φ hφ z]
  rfl

#print axioms intersection_transport_of_fundamentalClass

end HodgeLean.Foundations.Program.G34Native
