module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingPositiveChart

import HodgeLean.Foundations.Program.ComponentTransportNormalizedPathWord
import HodgeLean.Foundations.Program.RiemannRochProofs

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

private def branchChange {r : ℕ} {a b : Fin r → OnePoint ℂ} (h : a = b) :
    ↥(Set.range a)ᶜ ≃ₜ ↥(Set.range b)ᶜ :=
  Homeomorph.setCongr (congrArg (fun v : Fin r → OnePoint ℂ ↦ (Set.range v)ᶜ) h)

private theorem branchChange_id {r : ℕ} {a : Fin r → OnePoint ℂ}
    (h : a = a) (y : ↥(Set.range a)ᶜ) :
    FundamentalGroup.map ⟨branchChange h, (branchChange h).continuous⟩ y =
      MonoidHom.id (FundamentalGroup ↥(Set.range a)ᶜ y) := by
  apply MonoidHom.ext
  intro η
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective η.toPath
  have he : FundamentalGroup.fromPath ⟦c⟧ = η := congrArg FundamentalGroup.fromPath hc
  subst η
  change FundamentalGroup.fromPath ⟦c.map (branchChange h).continuous⟧ =
    FundamentalGroup.fromPath ⟦c⟧
  have hc' : c.map (branchChange h).continuous = c := by
    apply Path.ext
    funext t
    exact Subtype.ext rfl
  exact congrArg (fun q ↦ FundamentalGroup.fromPath ⟦q⟧) hc'

private theorem branchChange_apply_id {r : ℕ} {a : Fin r → OnePoint ℂ}
    (h : a = a) (y : ↥(Set.range a)ᶜ) (η : FundamentalGroup ↥(Set.range a)ᶜ y) :
    FundamentalGroup.map ⟨branchChange h, (branchChange h).continuous⟩ y η = η :=
  DFunLike.congr_fun (branchChange_id h y) η

private theorem identity_map_apply {X : Type} [TopologicalSpace X] (y : X)
    (η : FundamentalGroup X y) :
    FundamentalGroup.map (ContinuousMap.id X) y η = η := by
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective η.toPath
  have he : FundamentalGroup.fromPath ⟦c⟧ = η := congrArg FundamentalGroup.fromPath hc
  subst η
  exact congrArg (fun q ↦ FundamentalGroup.fromPath ⟦q⟧) (Path.map_id c)

set_option maxHeartbeats 400000 in
private theorem move_presentation {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (E : X ≃ₜ Y) (y : X) {r : ℕ} (γ : Fin r → FundamentalGroup X y)
    (hp : (List.ofFn γ).prod = 1)
    (hu : ∀ (K : Type) [Group K] (v : Fin r → K), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup X y →* K, ∀ j, φ (γ j) = v j) :
    let δ := fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ y (γ j)
    (List.ofFn δ).prod = 1 ∧
      ∀ (K : Type) [Group K] (v : Fin r → K), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup Y (E y) →* K, ∀ j, φ (δ j) = v j := by
  obtain ⟨f, hf⟩ := RiemannRochTop_homeomorph_pi1_map E y
  have hf' : f.toMonoidHom = FundamentalGroup.map ⟨E, E.continuous⟩ y := by
    apply MonoidHom.ext
    intro a
    obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    have ha : FundamentalGroup.fromPath ⟦c⟧ = a := congrArg FundamentalGroup.fromPath hc
    rw [← ha]
    exact hf c
  dsimp only
  rw [← hf']
  constructor
  · simpa only [map_list_prod, List.map_ofFn, Function.comp_def, map_one,
      MulEquiv.coe_toMonoidHom] using congrArg f hp
  · intro K _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hu K v hv
    refine ⟨φ.comp f.symm.toMonoidHom, ?_, ?_⟩
    · intro j
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        f.symm_apply_apply] using hφ j
    · intro ψ hψ
      have hh := huniq (ψ.comp f.toMonoidHom) hψ
      apply MonoidHom.ext
      intro a
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        f.apply_symm_apply] using DFunLike.congr_fun hh (f.symm a)

private def retargetChart {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D F : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀)
    (hb : ∀ t, (D t).branch = (F t).branch) : CoverConfigurationTrivialization F b₀ where
  chart :=
    ((Homeomorph.refl B).prodCongr (branchChange (hb b₀).symm)).trans
      (T.chart.trans (Homeomorph.setCongr
        (s := {p : B × OnePoint ℂ | p.2 ∈ (D p.1).puncturedBase})
        (t := {p : B × OnePoint ℂ | p.2 ∈ (F p.1).puncturedBase})
        (Set.ext fun p ↦ by
          change p.2 ∉ Set.range (D p.1).branch ↔ p.2 ∉ Set.range (F p.1).branch
          rw [hb p.1])))
  move t := (branchChange (hb b₀).symm).trans ((T.move t).trans (branchChange (hb t)))
  chart_fibre t z := by
    apply Subtype.ext
    exact congrArg (fun q : PuncturedCoverConfiguration D ↦ q.val)
      (T.chart_fibre t (branchChange (hb b₀).symm z))
  move_reference z := by
    apply Subtype.ext
    exact congrArg (fun q : (D b₀).puncturedBase ↦ q.val)
      (T.move_reference (branchChange (hb b₀).symm z))

private theorem export_retained_tuple {G : Type} [Group G] [Finite G] {r : ℕ}
    (A : GaloisCurveCover G r) (g : Fin r → G) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (hr : 2 ≤ r)
    (y : A.puncturedBase) (γ : Fin r → FundamentalGroup A.puncturedBase y)
    (hp : (List.ofFn γ).prod = 1)
    (hu : ∀ (K : Type) [Group K] (v : Fin r → K), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup A.puncturedBase y →* K, ∀ j, φ (γ j) = v j)
    (hper : ∀ j, ∃ L : PeripheralLasso (Set.range A.branch) y (A.branch j.rev),
      FundamentalGroup.fromPath ⟦L.loop⟧ = γ j) :
    ∃ F : GaloisCurveCover G r, F.root = g ∧
      ∃ hb : A.branch = F.branch,
        ∃ x : F.puncturedMap ⁻¹' {branchChange hb y}, ∀ j,
          F.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x
            (FundamentalGroup.map ⟨branchChange hb, (branchChange hb).continuous⟩ y (γ j)) =
            MulOpposite.op (F.root j.rev) := by
  let P (b : Fin r → OnePoint ℂ) (z : ↥(Set.range b)ᶜ)
      (δ : Fin r → FundamentalGroup ↥(Set.range b)ᶜ z) : Prop :=
    ∃ hb : A.branch = b,
      (⟨z, δ⟩ : Σ w : ↥(Set.range b)ᶜ, Fin r → FundamentalGroup ↥(Set.range b)ᶜ w) =
        ⟨branchChange hb y, fun j ↦ FundamentalGroup.map
          ⟨branchChange hb, (branchChange hb).continuous⟩ y (γ j)⟩
  have hP : P A.branch y γ := by
    refine ⟨rfl, ?_⟩
    exact congrArg
      (fun δ : Fin r → FundamentalGroup A.puncturedBase y ↦
        (⟨y, δ⟩ : Σ w : A.puncturedBase, Fin r → FundamentalGroup A.puncturedBase w))
      (funext fun j ↦ (branchChange_apply_id rfl y (γ j)).symm)
  obtain ⟨F, hroot, hb, z, x, δ, _, _, hm, _, hkeep⟩ :=
    NielsenPeripheralCoverExport.ofPresentation hr g hg hne A.branch A.branch_injective
      P y γ hp hu hper hP
  obtain ⟨hc, hkeep⟩ := hkeep
  have ht (pair : Σ w : F.puncturedBase, Fin r → FundamentalGroup F.puncturedBase w)
      (heq : pair = ⟨branchChange hc y, fun j ↦ FundamentalGroup.map
        ⟨branchChange hc, (branchChange hc).continuous⟩ y (γ j)⟩)
      (h : ∃ u : F.puncturedMap ⁻¹' {pair.1}, ∀ j,
        F.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u (pair.2 j) =
          MulOpposite.op (F.root j.rev)) :
      ∃ u : F.puncturedMap ⁻¹' {branchChange hb.symm y}, ∀ j,
        F.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u
          (FundamentalGroup.map ⟨branchChange hb.symm, (branchChange hb.symm).continuous⟩
            y (γ j)) = MulOpposite.op (F.root j.rev) := by
    -- The two components are transported together because the tuple depends on the point.
    exact Eq.mp (congrArg (fun v ↦ ∃ u : F.puncturedMap ⁻¹' {v.1}, ∀ j,
      F.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u (v.2 j) =
        MulOpposite.op (F.root j.rev)) heq) h
  exact ⟨F, hroot, hb.symm, ht ⟨z, δ⟩ hkeep ⟨x, hm⟩⟩

set_option maxHeartbeats 400000 in
private theorem reference_tuple_transport {G : Type} [Group G] [Finite G]
    {D F : GaloisCurveCover G 20} (h : F = D) (hb : D.branch = F.branch)
    (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y})
    (γ : Fin 20 → FundamentalGroup D.puncturedBase y)
    (hp : (List.ofFn γ).prod = 1)
    (hu : ∀ (K : Type) [Group K] (v : Fin 20 → K), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup D.puncturedBase y →* K, ∀ j, φ (γ j) = v j)
    (hm : ∀ j, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
      MulOpposite.op (D.root j.rev))
    (hs : MarkedCoverSlitPresentation.ReferenceSlits (Set.range D.branch) y γ) :
    let J := branchChange hb
    let δ := fun j ↦ FundamentalGroup.map ⟨J, J.continuous⟩ y (γ j)
    ∃ x' : F.puncturedMap ⁻¹' {J y},
      (List.ofFn δ).prod = 1 ∧
      (∀ (K : Type) [Group K] (v : Fin 20 → K), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup F.puncturedBase (J y) →* K, ∀ j, φ (δ j) = v j) ∧
      (∀ j, F.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x' (δ j) =
        MulOpposite.op (F.root j.rev)) ∧
      MarkedCoverSlitPresentation.ReferenceSlits (Set.range F.branch) (J y) δ := by
  subst F
  let P (δ : Fin 20 → FundamentalGroup D.puncturedBase y) : Prop :=
    ∃ x' : D.puncturedMap ⁻¹' {y},
      (List.ofFn δ).prod = 1 ∧
      (∀ (K : Type) [Group K] (v : Fin 20 → K), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup D.puncturedBase y →* K, ∀ j, φ (δ j) = v j) ∧
      (∀ j, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x' (δ j) =
        MulOpposite.op (D.root j.rev)) ∧
      MarkedCoverSlitPresentation.ReferenceSlits (Set.range D.branch) y δ
  have hdata : P γ := ⟨x, hp, hu, hm, hs⟩
  exact Eq.mpr (congrArg P (funext fun j ↦ branchChange_apply_id hb y (γ j))) hdata

set_option maxHeartbeats 400000 in
theorem marked_plumbing_compact_transport_aux (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    ∃ F : ↥(Slit e) → GaloisCurveCover PrintedReflectionGroup 20,
      MarkedPlumbingTransportedMarking e he (markedPlumbingPositiveChart e he) F := by
  classical
  let D := markedPlumbingSelectedCover e he
  let b₀ := markedPlumbingSlitReference e he
  let T := markedPlumbingPositiveChart e he
  have href : markedPlumbingSlitIndex e he b₀ = printedCoverBase :=
    marked_root_plumbing_selector_reference e (markedPlumbingBaseReference e).property
  have hroot (t : ↥(Slit e)) : (D t).root = printedMonodromy :=
    (markedPrintedCover_marking (markedPlumbingSlitIndex e he t)).1
  have hrefData := markedPlumbingReferenceCoverData.retains
  change NielsenPeripheralCoverExport.Retains
    (markedPrintedGeometricPrymFamily.cover printedCoverBase) (fun b y γ ↦
      MarkedCoverSlitPresentation.ReferenceSlits (Set.range b) y γ) at hrefData
  rw [← href] at hrefData
  obtain ⟨y, x, γ, hp, hu, hm, hper, hs⟩ := hrefData
  let γt (t : ↥(Slit e)) := fun j ↦
    FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ y (γ j)
  have hex (t : ↥(Slit e)) : ∃ F : GaloisCurveCover PrintedReflectionGroup 20,
      (t = b₀ → F = D b₀) ∧ (D t).root = F.root ∧
      ∃ hb : (D t).branch = F.branch,
        ∃ u : F.puncturedMap ⁻¹' {branchChange hb (T.move t y)}, ∀ j,
          F.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u
            (FundamentalGroup.map ⟨branchChange hb, (branchChange hb).continuous⟩
              (T.move t y) (γt t j)) = MulOpposite.op (F.root j.rev) := by
    by_cases h : t = b₀
    · subst t
      have hT : (⟨T.move b₀, (T.move b₀).continuous⟩ : C(_, _)) = ContinuousMap.id _ :=
        ContinuousMap.ext T.move_reference
      refine ⟨D b₀, fun _ ↦ rfl, rfl, rfl, ?_⟩
      have hbase (f : C((D b₀).puncturedBase, (D b₀).puncturedBase))
          (hf : f = ContinuousMap.id _) :
          ∃ u : (D b₀).puncturedMap ⁻¹' {f y}, ∀ j,
            (D b₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u
              (FundamentalGroup.map f y (γ j)) = MulOpposite.op ((D b₀).root j.rev) := by
        subst f
        exact ⟨x, fun j ↦ (congrArg (fun η ↦
          (D b₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x η)
          (identity_map_apply y (γ j))).trans (hm j)⟩
      obtain ⟨u, hu⟩ := hbase _ hT
      exact ⟨u, fun j ↦ (congrArg (fun η ↦
        (D b₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u η)
        (branchChange_apply_id rfl (T.move b₀ y) (γt b₀ j))).trans (hu j)⟩
    · obtain ⟨hpt, hut⟩ := move_presentation (T.move t) y γ hp hu
      have hpert j : ∃ M : PeripheralLasso (Set.range (D t).branch)
          (T.move t y) ((D t).branch j.rev),
          FundamentalGroup.fromPath ⟦M.loop⟧ = γt t j := by
        obtain ⟨L, hL⟩ := hper j
        obtain ⟨M, hM⟩ := (MarkedPlumbingPositiveChartProofs.sharedChart e he).property t y j.rev L
        exact ⟨M, hM.trans (congrArg _ hL)⟩
      obtain ⟨F, hr, hb, u, hu⟩ := export_retained_tuple (D t) printedMonodromy
        printedMonodromy_nielsen printedMonodromy_nontrivial (by omega)
        (T.move t y) (γt t) hpt hut hpert
      exact ⟨F, fun hh ↦ (h hh).elim, (hroot t).trans hr.symm, hb, u, hu⟩
  choose F hf hr hb hmatch using hex
  let U := retargetChart T hb
  obtain ⟨x', hp', hu', hm', hs'⟩ :=
    reference_tuple_transport (hf b₀ rfl) (hb b₀) y x γ hp hu hm hs
  let J := branchChange (hb b₀)
  refine ⟨F, hf b₀ rfl, hr, hb, U, fun _ _ ↦ rfl,
    J y, x', _, hp', hu', hm', hs', fun t ↦ ?_⟩
  let L : C((D b₀).puncturedBase, (F b₀).puncturedBase) := ⟨J, J.continuous⟩
  let M : C((F b₀).puncturedBase, (F t).puncturedBase) := ⟨U.move t, (U.move t).continuous⟩
  let K : C((D b₀).puncturedBase, (D t).puncturedBase) := ⟨T.move t, (T.move t).continuous⟩
  let N : C((D t).puncturedBase, (F t).puncturedBase) :=
    ⟨branchChange (hb t), (branchChange (hb t)).continuous⟩
  have hcomp : M.comp L = N.comp K := ContinuousMap.ext fun _ ↦ Subtype.ext rfl
  obtain ⟨u, hu⟩ := hmatch t
  refine ⟨u, fun j ↦ ?_⟩
  have hfun (f g : C((D b₀).puncturedBase, (F t).puncturedBase)) (h : f = g) :
      HEq (FundamentalGroup.map f y (γ j)) (FundamentalGroup.map g y (γ j)) := by
    subst g
    rfl
  have hloop := (rtc_map_comp L M y (γ j)).symm.trans
    ((eq_of_heq (hfun _ _ hcomp)).trans (rtc_map_comp K N y (γ j)))
  calc
    _ = MulOpposite.op ((F t).root j.rev) :=
      (congrArg ((F t).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite u)
        hloop).trans (hu j)
    _ = MulOpposite.op ((F b₀).root j.rev) := by
      rw [← hr t, ← hr b₀, hroot t, hroot b₀]
    _ = _ := (hm' j).symm

theorem reference_surface_identification_aux {G : Type} [Group G] {r : ℕ}
    {A B : GaloisCurveCover G r} (h : B = A) :
    ∃ I : A.puncturedSurface ≃ₜ B.puncturedSurface,
      (∀ (g : G) z, I (g • z) = g • I z) ∧
      ∀ z, (B.puncturedMap (I z)).val = (A.puncturedMap z).val := by
  subst B
  exact ⟨Homeomorph.refl _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

end HodgeLean.Foundations.Program.G34Native
