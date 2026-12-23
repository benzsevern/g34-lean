module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedUnitSteps
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedUnitKernel
public import HodgeLean.Foundations.Library.BaseChange.CoherentFiniteSums
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.FiniteFreeSections
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
public import Mathlib.AlgebraicGeometry.Noetherian

/-! # The kernel of the unit of `a^* ⊣ a_*` along a closed immersion (C2 of B6c)

The body of one statement about the unit `G ⟶ a_* a^* G` along a closed immersion `a`, for a
coherent `G`; the body of `projectiveFlattening_closedRestriction_kernel_aux` rests on it (the
epimorphism half, `ProjectiveFlatteningClosedUnitSteps.closedImmersion_unit_epi_of_isQuasicoherent`,
is filled):

* `closedImmersion_unit_kernel_generation_aux`: for `a` the base change of a closed immersion
  `g : S' ⟶ S` into an affine Noetherian base, the kernel of the unit is the image of a coherent
  module whose image in `G ⊗ N`, for every invertible `N`, lies in `ker(Γ(S) → Γ(S')) • Γ(G ⊗ N)`
  (on an affine open `U` the unit is `M ⟶ M ⊗_A A/I`, `A = Γ(S)`, `I = ker(A → Γ(S'))`, whose
  kernel is `I M`, the image of `M^k`, `(mⱼ) ↦ Σ fⱼ mⱼ`, for generators `f₁, …, f_k` of `I`).
  The body takes `E = ⨁_{j ∈ T} G` and `ProjectiveFlatteningClosedUnitKernel.generatorSum` for a
  finite generating set `T` of `I`; the epimorphism comes from
  `ProjectiveFlatteningClosedUnitKernel.exists_sum_of_unit_app_eq_zero` on affine opens.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningClosedUnitProofs

attribute [local instance] Abelian.hasFiniteBiproducts

universe u

/-- Proof of `closedImmersion_unit_kernel_generation`. -/
theorem closedImmersion_unit_kernel_generation_aux
    {X X' S S' : Scheme.{u}} (a : X' ⟶ X) (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S)
    [IsAffine S] [IsLocallyNoetherian S] [IsClosedImmersion g] (hsq : IsPullback a p' p g)
    (G : X.Modules) [G.IsQuasicoherent] [G.IsFiniteType] :
    ∃ (E : X.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType)
      (φ : E ⟶ kernel ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G)),
      Epi φ ∧ ∀ (N : X.Modules), N.IsInvertible → ∀ x : Γ(E ⊗ N, p ⁻¹ᵁ ⊤),
        ((φ ≫ kernel.ι _) ▷ N).app (p ⁻¹ᵁ ⊤) x ∈
          RingHom.ker (g.appLE ⊤ ⊤ g.preimage_top.ge).hom •
            (⊤ : Submodule Γ(S, ⊤) Γ((Scheme.Modules.pushforward p).obj (G ⊗ N), ⊤)) := by
  classical
  have : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (RingHom.ker (g.appLE ⊤ ⊤ g.preimage_top.ge).hom)
  have hT' : ∀ j : T, (j : Γ(S, ⊤)) ∈ RingHom.ker (g.appLE ⊤ ⊤ g.preimage_top.ge).hom := by
    intro j
    rw [← hT]
    exact Submodule.subset_span j.2
  have hE : (⨁ fun _ : T => G).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_finite_biproduct _
  have hE' : (⨁ fun _ : T => G).IsFiniteType := Scheme.Modules.isFiniteType_finite_biproduct _
  have hφ := ProjectiveFlatteningClosedUnitKernel.generatorSum_comp_unit_eq_zero a p p' g hsq T hT' G
  refine ⟨⨁ fun _ : T => G, hE, hE',
    kernel.lift _ (ProjectiveFlatteningClosedUnitKernel.generatorSum p T G) hφ, ?_, ?_⟩
  · apply (Scheme.Modules.Hom.epi_iff_locallySurjective _).mpr
    intro U t x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    refine ⟨V, hVU, hxV, ?_⟩
    have hs : ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G).app V
        ((kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G)).app V
          ((kernel ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G)).presheaf.map
            (homOfLE hVU).op t)) = 0 :=
      congrArg (fun ψ => ψ.app V
          ((kernel ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G)).presheaf.map
            (homOfLE hVU).op t))
        (kernel.condition ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G))
    obtain ⟨c, hc⟩ := ProjectiveFlatteningClosedUnitKernel.exists_sum_of_unit_app_eq_zero
      a p p' g hsq G T hT V hV _ hs
    refine ⟨(Scheme.Modules.biproductSectionsEquiv T (fun _ : T => G) V).symm c,
      (Scheme.Modules.Hom.mono_iff_injective
        (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G))).mp
        inferInstance V ?_⟩
    exact (congrArg (fun ψ => ψ.app V
        ((Scheme.Modules.biproductSectionsEquiv T (fun _ : T => G) V).symm c))
      (kernel.lift_ι _ _ hφ)).trans
      ((ProjectiveFlatteningClosedUnitKernel.generatorSum_app_symm p T G V c).trans hc)
  · intro N _ x
    rw [kernel.lift_ι]
    exact ProjectiveFlatteningClosedUnitKernel.generatorSum_whiskerRight_app_mem p T _ hT' G N x

#print axioms closedImmersion_unit_kernel_generation_aux

end ProjectiveFlatteningClosedUnitProofs

end HodgeLean.Foundations.Library.Hilbert
