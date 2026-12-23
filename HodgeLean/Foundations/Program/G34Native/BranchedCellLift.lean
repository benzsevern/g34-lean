module

public import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricCover
public import HodgeLean.Foundations.Program.PrymParabolicSimplicesLift

@[expose] public section

/-! # Lifting compact triangles with one branch vertex -/
set_option maxHeartbeats 400000
noncomputable section
open Topology Convexity Filter
namespace HodgeLean.Foundations.Program.G34Native

/-- Agreement over a dense connected unramified subset determines a lift, including its
values over branch points.
Source: Hatcher, Algebraic Topology, §1.3, uniqueness of lifts; Hausdorff continuity. -/
theorem GaloisCurveCover.lift_unique_dense {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r) {A : Type} [TopologicalSpace A]
    (S : Set A) (hSc : IsPreconnected S) (hSd : Dense S)
    (σ σ' : C(A, D.C)) (heq : ∀ a, D.map (σ a) = D.map (σ' a))
    (hm : ∀ a ∈ S, D.map (σ a) ∉ Set.range D.branch)
    (a₀ : A) (ha₀ : a₀ ∈ S) (h0 : σ a₀ = σ' a₀) : σ = σ' := by
  letI : PreconnectedSpace S := Subtype.preconnectedSpace hSc
  let L : C(S, D.puncturedSurface) :=
    ⟨fun a => ⟨σ a, hm a a.2⟩,
      (σ.continuous.comp continuous_subtype_val).subtype_mk (fun a => hm a a.2)⟩
  have hm' : ∀ a : S, σ' a ∈ D.puncturedSurface := by
    intro a
    change D.map (σ' a) ∉ Set.range D.branch
    rw [← heq]
    exact hm a a.2
  let L' : C(S, D.puncturedSurface) :=
    ⟨fun a => ⟨σ' a, hm' a⟩,
      (σ'.continuous.comp continuous_subtype_val).subtype_mk hm'⟩
  have hp : D.puncturedMap ∘ L = D.puncturedMap ∘ L' := by
    funext a
    exact Subtype.ext (heq a)
  have hinit : L ⟨a₀, ha₀⟩ = L' ⟨a₀, ha₀⟩ := Subtype.ext h0
  have hu := D.puncturedMap_isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq
    L.continuous L'.continuous hp _ hinit
  apply DFunLike.ext
  intro a
  exact congrFun (Continuous.ext_on hSd σ.continuous σ'.continuous
    (fun a ha => congrArg Subtype.val (congrFun hu ⟨a, ha⟩))) a

#print axioms GaloisCurveCover.lift_unique_dense
end HodgeLean.Foundations.Program.G34Native
