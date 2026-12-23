module

import HodgeLean.Foundations.AnalyticGermRemmertStein
import Lean.Util.CollectAxioms
public import HodgeLean.Foundations.Program.G34Native.MarkedUntwistedLimitDefs
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryDiagonalLimit
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryEigenframes

@[expose] public section

noncomputable section
open Filter Topology
open scoped BigOperators Matrix UpperHalfPlane
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

theorem marked_smoothing_extend_untwisted_aux
    (W : Set (Fin 17 → ℂ)) (hW : IsOpen W)
    (period : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hψ : AnalyticOnNhd ℂ ψ (W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}))
    (C : ℝ) (hbound : ∀ t ∈ W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}, ‖ψ t‖ ≤ C)
    (hgraph : ∀ t ∈ (marked_smoothing_domain ⟨W, hW⟩ : Set (Fin 17 → ℂ)),
      ((Matrix.toLin' (wtr_toMat 4 (period t))).graph.map
        (chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap)) =
        (Matrix.toLin' (wtr_toMat 4 (ψ t))).graph) :
    ∃ Ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ,
      AnalyticOnNhd ℂ Ψ W ∧
      Set.EqOn Ψ ψ (W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}) ∧
      ∀ t ∈ (marked_smoothing_domain ⟨W, hW⟩ : Set (Fin 17 → ℂ)),
        ((Matrix.toLin' (wtr_toMat 4 (period t))).graph.map
          (chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
            (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap)) =
          (Matrix.toLin' (wtr_toMat 4 (Ψ t))).graph := by
  let δ : (Fin 17 → ℂ) → ℂ := fun t ↦ ∏ j, t j
  have hδ : AnalyticOnNhd ℂ δ W :=
    Finset.univ.analyticOnNhd_fun_prod fun j _ ↦
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 17 ↦ ℂ) j).analyticOnNhd W
  have hδne (t : Fin 17 → ℂ) : δ t ≠ 0 ↔ ∀ j, t j ≠ 0 := by
    simp only [δ, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
  have hdense : Dense (Set.pi Set.univ (fun _ : Fin 17 ↦ ({0} : Set ℂ)ᶜ)) :=
    dense_pi Set.univ fun _ _ ↦ dense_compl_singleton 0
  have hnz : ∀ x ∈ W, ¬ (δ =ᶠ[𝓝 x] fun _ ↦ 0) := by
    intro x _ hx
    obtain ⟨U, hU, hopen, hxU⟩ := eventually_nhds_iff.mp hx
    obtain ⟨y, hy, hyU⟩ := hdense.exists_mem_open hopen ⟨x, hxU⟩
    exact (hδne y).mpr (fun j ↦ Set.notMem_singleton_iff.mp
      (Set.mem_pi.mp hy j (Set.mem_univ j))) (hU y hyU)
  have hset : W \ {t | δ t = 0} = W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0} := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, hδne]
  have hentry (k : Fin (4 ^ 2)) :
      ∃ F : (Fin 17 → ℂ) → ℂ, AnalyticOnNhd ℂ F W ∧
        Set.EqOn F (fun t ↦ ψ t k) (W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}) := by
    obtain ⟨F, hF, heq, _⟩ := adim8_hypersurface_extension 16 W hW δ
      (fun t ↦ ψ t k) hδ hnz
      (by
        rw [hset]
        exact (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin (4 ^ 2) ↦ ℂ) k).comp_analyticOnNhd hψ) C
      (fun t ht ↦ (norm_le_pi_norm (ψ t) k).trans (hbound t (hset ▸ ht)))
    exact ⟨F, hF, hset ▸ heq⟩
  choose F hF heq using hentry
  have hEq : Set.EqOn (fun t k ↦ F k t) ψ (W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0}) :=
    fun t ht ↦ funext fun k ↦ heq k ht
  refine ⟨fun t k ↦ F k t, AnalyticOnNhd.pi hF, hEq, ?_⟩
  intro t ht
  have hpos : t ∈ W ∩ {t : Fin 17 → ℂ | ∀ j, 0 < (t j).re} := ht
  rw [Set.mem_inter_iff, Set.mem_ofPred_eq] at hpos
  have hmem : t ∈ W ∩ {t : Fin 17 → ℂ | ∀ j, t j ≠ 0} := by
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨hpos.1, fun j hj ↦ (lt_irrefl (0 : ℝ)) ?_⟩
    simpa only [hj, Complex.zero_re] using hpos.2 j
  rw [hEq hmem]
  exact hgraph t ht

theorem marked_smoothing_diagonal_limit_plane_aux
    (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))}
    (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
    (A : Module.End ℂ (V.L.cFiber (e1_cover z₀))) (a₁ a₂ : ℂ) (hne : a₁ ≠ a₂)
    (i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] A.eigenspace a₁)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (Ψ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (σ : (Fin 4 ⊕ Fin 4) → (Fin 17 → ℂ) → V.L.cFiber (e1_cover z₀))
    (hσ : ∀ k, ContinuousAt (fun t ↦ d1_coord _ (σ k t)) 0)
    (hli : LinearIndependent ℂ (fun k ↦ σ k 0))
    (hleft : ∀ k, σ (Sum.inl k) 0 =
      i (chartCoords.symm (Pi.single k 1, Matrix.toLin' (wtr_toMat 4 (Ψ 0)) (Pi.single k 1))))
    (hright : ∀ k, A (σ (Sum.inr k) 0) = a₂ • σ (Sum.inr k) 0)
    (u : ℍ → Fin 17 → ℂ) (hu : Tendsto u UpperHalfPlane.atImInfty (𝓝 0))
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (hN : (LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j))).map
      ((A.eigenspace a₁).subtype ∘ₗ i.toLinearMap) ≤
      LinearMap.range ((e1_N V z₀).baseChange ℂ))
    (hdiag : ∀ᶠ z in UpperHalfPlane.atImInfty, e1_untwisted V z₀ z 1 =
      Submodule.span ℂ (Set.range fun k ↦ σ k (u z))) :
    (e1_limitHodge V z₀ 1).comap
      ((A.eigenspace a₁).subtype ∘ₗ i.toLinearMap) =
      (Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap chartCoords.toLinearMap ∧
    Module.finrank ℂ ((Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap
      chartCoords.toLinearMap) = 4 ∧
    ((Matrix.toLin' (wtr_toMat 4 (Ψ 0))).graph.comap chartCoords.toLinearMap) ⊓
      LinearMap.range (Matrix.toLin' (∑ j, g34b_Mlog ι ε c j)) = ⊥ := by
  let e : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let σFin := fun (k : Fin 8) t ↦ σ (e.symm k) t
  have hrange (t : Fin 17 → ℂ) :
      Set.range (fun k ↦ σFin k t) = Set.range (fun k ↦ σ k t) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨e.symm k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨e k, by simp only [σFin, e.symm_apply_apply]⟩
  have hσFin : ∀ k, ContinuousAt (fun t ↦ d1_coord _ (σFin k t)) 0 :=
    fun k ↦ hσ (e.symm k)
  have hliFin : LinearIndependent ℂ (fun k ↦ σFin k 0) :=
    hli.comp e.symm e.symm.injective
  have hdiagFin : ∀ᶠ z in UpperHalfPlane.atImInfty, e1_untwisted V z₀ z 1 =
      Submodule.span ℂ (Set.range fun k ↦ σFin k (u z)) :=
    hdiag.mono fun z hz ↦ (hrange (u z)).symm ▸ hz
  have hlim := boundary_diagonal_limit V z₀ hw h0 hΛ σFin hσFin hliFin u hu hdiagFin
  rw [hrange 0] at hlim
  have htrans := boundary_diagonal_inf_range V z₀ hw h0 hΛ σFin hσFin hliFin u hu hdiagFin
  rw [hrange 0] at htrans
  let P := Submodule.span ℂ (Set.range fun k ↦ σ k 0)
  let E := A.eigenspace a₁
  let m := E.subtype ∘ₗ i.toLinearMap
  have hm : Function.Injective m := E.subtype_injective.comp i.injective
  let T := Matrix.toLin' (wtr_toMat 4 (Ψ 0))
  let L := chartCoords.symm.toLinearMap ∘ₗ (LinearMap.id.prod T)
  let G := T.graph.comap chartCoords.toLinearMap
  have hL : Function.Injective L := chartCoords.symm.injective.comp
    (fun _ _ h ↦ congrArg Prod.fst h)
  have hG : G = LinearMap.range L := by
    ext x
    constructor
    · intro hx
      have h := (LinearMap.mem_graph_iff T (chartCoords x)).mp hx
      refine ⟨(chartCoords x).1, ?_⟩
      change chartCoords.symm ((chartCoords x).1, T (chartCoords x).1) = x
      rw [← h]
      exact chartCoords.symm_apply_apply x
    · rintro ⟨v, rfl⟩
      apply (LinearMap.mem_graph_iff T (chartCoords (L v))).mpr
      change (chartCoords (chartCoords.symm (v, T v))).2 =
        T (chartCoords (chartCoords.symm (v, T v))).1
      rw [chartCoords.apply_symm_apply]
  have hselect : P ⊓ E = Submodule.span ℂ (Set.range fun k ↦ σ (Sum.inl k) 0) :=
    boundary_eigenframe_intersection (fun k ↦ σ k 0) A a₁ a₂ hne
      (by
        intro k
        rw [hleft k]
        exact Module.End.mem_eigenspace_iff.mp
          (i (chartCoords.symm (Pi.single k 1, T (Pi.single k 1)))).property) hright
  have hspan : (LinearMap.range L).map m =
      Submodule.span ℂ (Set.range fun k ↦ σ (Sum.inl k) 0) := by
    let b := Pi.basisFun ℂ (Fin 4)
    have hcolumn (k : Fin 4) : (m.comp L) (b k) = σ (Sum.inl k) 0 := by
      change (m.comp L) (Pi.basisFun ℂ (Fin 4) k) = σ (Sum.inl k) 0
      rw [Pi.basisFun_apply]
      exact (hleft k).symm
    rw [← LinearMap.range_comp, ← Submodule.map_top, ← b.span_eq, Submodule.map_span,
      ← Set.range_comp']
    exact congrArg (fun f : Fin 4 → V.L.cFiber (e1_cover z₀) ↦ Submodule.span ℂ (Set.range f))
      (funext hcolumn)
  have hplane : P.comap m = G := by
    rw [hG, ← Submodule.comap_map_eq_of_injective hm (LinearMap.range L), hspan, ← hselect]
    ext x
    exact ⟨fun hx ↦ Submodule.mem_inf.mpr ⟨hx, (i x).property⟩,
      fun hx ↦ (Submodule.mem_inf.mp hx).1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hlim]
    exact hplane
  · change Module.finrank ℂ G = 4
    rw [hG, LinearMap.finrank_range_of_inj hL, Module.finrank_fin_fun]
  · apply le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨hxG, hxN⟩ := Submodule.mem_inf.mp hx
    have hxP : m x ∈ P := Submodule.mem_comap.mp (hplane.symm ▸ hxG)
    have hxR := hN (Submodule.mem_map.mpr ⟨x, hxN, rfl⟩)
    have hxInf : m x ∈ P ⊓ LinearMap.range ((e1_N V z₀).baseChange ℂ) :=
      Submodule.mem_inf.mpr ⟨hxP, hxR⟩
    have hxBot : m x ∈ (⊥ : Submodule ℂ (V.L.cFiber (e1_cover z₀))) :=
      htrans ▸ hxInf
    have hzero := (Submodule.mem_bot ℂ).mp hxBot
    exact (Submodule.mem_bot ℂ).mpr (hm (hzero.trans (map_zero m).symm))

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``marked_smoothing_extend_untwisted_aux,
      ``marked_smoothing_diagonal_limit_plane_aux] do
    for dependency in ← collectAxioms theoremName do
      unless allowed.contains dependency do
        throwError "{theoremName}: forbidden dependency {dependency}"

end HodgeLean.Foundations.Program.G34Native
