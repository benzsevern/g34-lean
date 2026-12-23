module

public import HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayInflation

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs

open HodgeLean.Foundations.Program

/-- The fibre identification at a point equal to itself is the identity.
Source: Mathlib `CategoryTheory.eqToHom_refl`. -/
theorem fiberEqTransport_self {B : Type} [TopologicalSpace B] (L : d1_LocalSystem B) {x : B}
    (h : x = x) (v : L.fiber x) : L.fiberEqTransport h v = v := by
  rw [d1_LocalSystem.fiberEqTransport, eqToHom_refl, L.functor.map_id]
  rfl

/-- On a simply connected, locally path-connected space, transport along any class of paths
carries the value of a global flat section at the start to its value at the end.
Source: `SimplyConnected.isFlatSection_transport_of_simplyConnected`,
`SimplyConnected.globalFlatSection_eval_bijective`. -/
theorem transport_globalFlatSection {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (L : d1_LocalSystem X) (s : L.flatSections ⊤) {y z : X}
    (q : Path.Homotopic.Quotient y z) :
    L.transport q (s.1 ⟨y, trivial⟩) = s.1 ⟨z, trivial⟩ := by
  have ht := SimplyConnected.isFlatSection_transport_of_simplyConnected L y (s.1 ⟨y, trivial⟩)
  have hts : (⟨fun w ↦ L.transport (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y w.1))
      (s.1 ⟨y, trivial⟩), ht⟩ : L.flatSections ⊤) = s := by
    apply (SimplyConnected.globalFlatSection_eval_bijective L y).1
    change L.transport (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y y))
      (s.1 ⟨y, trivial⟩) = s.1 ⟨y, trivial⟩
    rw [Subsingleton.elim (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y y))
      (Path.Homotopic.Quotient.mk (Path.refl y)), L.d1per_transport_refl]
  have hz : L.transport (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y z))
      (s.1 ⟨y, trivial⟩) = s.1 ⟨z, trivial⟩ :=
    congrArg (fun t : L.flatSections ⊤ ↦ t.1 ⟨z, trivial⟩) hts
  rw [Subsingleton.elim q (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y z))]
  exact hz

/-- Two concatenations of paths with the same underlying functions give the same morphism of
the fundamental groupoid, up to the identification of equal endpoints.
Source: Mathlib `Path.ext`, `CategoryTheory.eqToHom_refl`. -/
theorem mk_trans_comp_eqToHom {X : Type} [TopologicalSpace X] {u v v' w w' : X}
    (a : Path u v) (b : Path v w) (a' : Path u v') (b' : Path v' w') (hv : v' = v)
    (hw : w' = w) (ha : ⇑a' = ⇑a) (hb : ⇑b' = ⇑b) :
    (Path.Homotopic.Quotient.mk (a'.trans b') :
        FundamentalGroupoid.mk u ⟶ FundamentalGroupoid.mk w') ≫
      eqToHom (congrArg FundamentalGroupoid.mk hw) =
    (Path.Homotopic.Quotient.mk (a.trans b) :
        FundamentalGroupoid.mk u ⟶ FundamentalGroupoid.mk w) := by
  subst hv hw
  obtain rfl : a' = a := Path.ext ha
  obtain rfl : b' = b := Path.ext hb
  rw [eqToHom_refl, Category.comp_id]

/-- Along a group isomorphism `e`, coefficient maps `φ`, `ψ` inverse to each other on the
underlying modules give maps on group cohomology with `map e.symm ψ ∘ map e φ = id`.
Source: Mathlib `groupCohomology.map_comp`, `groupCohomology.map_congr`, `groupCohomology.map_id`. -/
theorem groupCohomology_map_symm_map_apply {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {A : Rep ℚ H} {B : Rep ℚ G} (φ : Rep.res e.toMonoidHom A ⟶ B)
    (ψ : Rep.res e.symm.toMonoidHom B ⟶ A)
    (h : ∀ v, ψ.hom.toLinearMap (φ.hom.toLinearMap v) = v) (n : ℕ)
    (z : groupCohomology A n) :
    (groupCohomology.map e.symm.toMonoidHom ψ n).hom
      ((groupCohomology.map e.toMonoidHom φ n).hom z) = z := by
  have hc := groupCohomology.map_comp e.toMonoidHom e.symm.toMonoidHom φ ψ n
  have h1 : groupCohomology.map (e.toMonoidHom.comp e.symm.toMonoidHom)
      ((Rep.resFunctor e.symm.toMonoidHom).map φ ≫ ψ) n = 𝟙 _ := by
    rw [← groupCohomology.map_id]
    refine groupCohomology.map_congr ?_ ?_ n
    · ext x
      simp
    · ext v
      exact h v
  rw [h1] at hc
  have := congrArg (fun m ↦ m.hom z) hc
  simp only [ModuleCat.hom_id, ModuleCat.hom_comp, LinearMap.id_apply,
    LinearMap.comp_apply] at this
  exact this.symm

/-- A commuting square of group homomorphisms with coefficient maps whose composites agree gives
a commuting square on first group cohomology.
Source: Mathlib `groupCohomology.map_comp`, `groupCohomology.map_congr`. -/
theorem groupCohomology_map_square {G₁ H₁ G₂ H₂ : Type} [Group G₁] [Group H₁] [Group G₂]
    [Group H₂] (a : G₂ →* H₂) (b : H₂ →* H₁) (c : G₂ →* G₁) (d : G₁ →* H₁)
    (hcomm : b.comp a = d.comp c) {A : Rep ℚ H₁} {B : Rep ℚ H₂} {C : Rep ℚ G₁} {D : Rep ℚ G₂}
    (φb : Rep.res b A ⟶ B) (φa : Rep.res a B ⟶ D) (φd : Rep.res d A ⟶ C)
    (φc : Rep.res c C ⟶ D)
    (hlin : φa.hom.toLinearMap ∘ₗ φb.hom.toLinearMap = φc.hom.toLinearMap ∘ₗ φd.hom.toLinearMap)
    (z : groupCohomology A 1) :
    (groupCohomology.map a φa 1).hom ((groupCohomology.map b φb 1).hom z) =
      (groupCohomology.map c φc 1).hom ((groupCohomology.map d φd 1).hom z) := by
  have l := groupCohomology.map_comp b a φb φa 1
  have r := groupCohomology.map_comp d c φd φc 1
  have m : groupCohomology.map (b.comp a) ((Rep.resFunctor a).map φb ≫ φa) 1 =
      groupCohomology.map (d.comp c) ((Rep.resFunctor c).map φd ≫ φc) 1 := by
    refine groupCohomology.map_congr hcomm ?_ 1
    ext v
    exact LinearMap.congr_fun hlin v
  have := congrArg (fun q ↦ q.hom z) (l.symm.trans (m.trans r))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

end HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type} [TopologicalSpace B]

theorem sheafH1_inflation_exact_aux (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G)
    {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) :
    ∃ κ : groupCohomology.H1 (Rep.of ρ) →+ Sheaf.H.{0} L.toAbSheaf 1,
      Function.Injective κ ∧ (∀ c, L.sheafH1Comap p c = 0 ↔ c ∈ κ.range) ∧
      ∀ {B' E' G' W' : Type} [TopologicalSpace B'] [TopologicalSpace E'] [Group G']
        [MulAction G' E'] [AddCommGroup W'] [Module ℚ W'] (f : C(B', B)) (p' : C(E', B'))
        (hp' : IsQuotientCoveringMap p' G') (ρ' : Representation ℚ G'ᵐᵒᵖ W')
        (φ' : ((L.pullback f).pullback p').flatSections ⊤ ≃ₗ[ℚ] W'),
          (L.pullback f).IsDeckSectionCoefficient p' (fun g _ ↦ hp'.map_smul g) ρ' φ' →
        ∀ (fLift : C(E', E)) (hfLift : ∀ y, p (fLift y) = f (p' y)) (σ : G' →* G),
          (∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) →
        ∀ (τ : W →ₗ[ℚ] W') (hτ : ∀ g : G'ᵐᵒᵖ, τ ∘ₗ ρ (MonoidHom.op σ g) = ρ' g ∘ₗ τ),
          L.IsSectionPullbackCoefficient p p' f fLift hfLift φ φ' τ →
        ∃ κ' : groupCohomology.H1 (Rep.of ρ') →+ Sheaf.H.{0} (L.pullback f).toAbSheaf 1,
          Function.Injective κ' ∧
            (∀ c, (L.pullback f).sheafH1Comap p' c = 0 ↔ c ∈ κ'.range) ∧
            ∀ z, κ' ((groupCohomology.map (MonoidHom.op σ) (Rep.ofHom ⟨τ, hτ⟩) 1).hom z) =
              L.sheafH1Comap f (κ z) := by
  exact Library.SheafLocalSystem.CartanLerayInflation.quotientCovering_sheafH1_inflation_aux
    L p hp ρ φ hφ

theorem sheafH1_equiv_H1_of_quotientCovering_aux (L : d1_LocalSystem B)
    {E : Type} [TopologicalSpace E] {G : Type} [Group G] [MulAction G E]
    (p : C(E, B)) (hp : IsQuotientCoveringMap p G)
    (hE : Subsingleton (Sheaf.H.{0} (L.pullback p).toAbSheaf 1))
    {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
    (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) :
    ∃ e : Sheaf.H.{0} L.toAbSheaf 1 ≃+ groupCohomology.H1 (Rep.of ρ),
      ∀ {B' E' G' W' : Type} [TopologicalSpace B'] [TopologicalSpace E'] [Group G']
        [MulAction G' E'] [AddCommGroup W'] [Module ℚ W'] (f : C(B', B)) (p' : C(E', B'))
        (hp' : IsQuotientCoveringMap p' G'),
        Subsingleton (Sheaf.H.{0} ((L.pullback f).pullback p').toAbSheaf 1) →
        ∀ (ρ' : Representation ℚ G'ᵐᵒᵖ W')
          (φ' : ((L.pullback f).pullback p').flatSections ⊤ ≃ₗ[ℚ] W'),
          (L.pullback f).IsDeckSectionCoefficient p' (fun g _ ↦ hp'.map_smul g) ρ' φ' →
        ∀ (fLift : C(E', E)) (hfLift : ∀ y, p (fLift y) = f (p' y)) (σ : G' →* G),
          (∀ (g : G') (y : E'), fLift (g • y) = σ g • fLift y) →
        ∀ (τ : W →ₗ[ℚ] W') (hτ : ∀ g : G'ᵐᵒᵖ, τ ∘ₗ ρ (MonoidHom.op σ g) = ρ' g ∘ₗ τ),
          L.IsSectionPullbackCoefficient p p' f fLift hfLift φ φ' τ →
        ∃ e' : Sheaf.H.{0} (L.pullback f).toAbSheaf 1 ≃+ groupCohomology.H1 (Rep.of ρ'),
          ∀ c, e' (L.sheafH1Comap f c) =
            (groupCohomology.map (MonoidHom.op σ) (Rep.ofHom ⟨τ, hτ⟩) 1).hom (e c) := by
  obtain ⟨κ, hinj, hker, hnat⟩ := sheafH1_inflation_exact_aux L p hp ρ φ hφ
  have hbij : Function.Bijective κ :=
    ⟨hinj, fun c ↦ AddMonoidHom.mem_range.mp ((hker c).1 (hE.elim _ _))⟩
  refine ⟨(AddEquiv.ofBijective κ hbij).symm, ?_⟩
  intro B' E' G' W' _ _ _ _ _ _ f p' hp' hE' ρ' φ' hφ' fLift hfLift σ hσ τ hτ hpc
  obtain ⟨κ', hinj', hker', hnat'⟩ := hnat f p' hp' ρ' φ' hφ' fLift hfLift σ hσ τ hτ hpc
  have hbij' : Function.Bijective κ' :=
    ⟨hinj', fun c ↦ AddMonoidHom.mem_range.mp ((hker' c).1 (hE'.elim _ _))⟩
  refine ⟨(AddEquiv.ofBijective κ' hbij').symm, fun c ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hbij.2 c
  rw [← hnat' z]
  exact ((AddEquiv.ofBijective κ' hbij').symm_apply_apply _).trans
    (congrArg _ ((AddEquiv.ofBijective κ hbij).symm_apply_apply z).symm)

theorem flatSections_eval_deckSectionCoefficient_aux (L : d1_LocalSystem B)
    [PathConnectedSpace B] {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] {p : E → B} (hp : IsCoveringMap p) {x₀ : B}
    (e₀ : p ⁻¹' {x₀}) :
    ∃ φ : (L.pullback ⟨p, hp.continuous⟩).flatSections ⊤ ≃ₗ[ℚ] L.fiber x₀,
      (∀ s, φ s = L.fiberEqTransport (e₀.2 : p e₀ = x₀) (s.1 ⟨e₀, trivial⟩)) ∧
      L.IsDeckSectionCoefficient ⟨p, hp.continuous⟩ (fun g x ↦ deck.proj_smul g x)
        (L.deckFiberMonodromy hp e₀) φ ∧
      Function.Bijective (L.deckH1ToMonodromyH1 hp e₀) := by
  obtain ⟨e₀, he₀⟩ := e₀
  change p e₀ = x₀ at he₀
  subst he₀
  let ev : (L.pullback ⟨p, hp.continuous⟩).flatSections ⊤ →ₗ[ℚ] L.fiber (p e₀) :=
    { toFun := fun s ↦ s.1 ⟨e₀, trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ := LinearEquiv.ofBijective ev
    (HodgeLean.Foundations.Library.SheafLocalSystem.SimplyConnected.globalFlatSection_eval_bijective
      (L.pullback ⟨p, hp.continuous⟩) e₀)
  refine ⟨φ, fun s ↦ ?_, ?_, ?_⟩
  · exact (HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.fiberEqTransport_self
      L _ _).symm
  · intro g s x
    let ψ := HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.fundamentalGroupEquivDeck hp
      (⟨e₀, rfl⟩ : p ⁻¹' {p e₀})
    let γ : FundamentalGroup B (p e₀) := ψ.symm (MulOpposite.op g)
    have hu0 : (φ.symm (L.deckFiberMonodromy hp ⟨e₀, rfl⟩ (MulOpposite.op g) (φ s))).1
        ⟨e₀, trivial⟩ = L.transport γ.asHom (s.1 ⟨e₀, trivial⟩) :=
      φ.apply_symm_apply _
    obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
    have hsmul := HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.fundamentalGroupEquivDeck_smul
      hp (⟨e₀, rfl⟩ : p ⁻¹' {p e₀}) γ
    have hψγ : ψ γ = MulOpposite.op g := ψ.apply_symm_apply _
    rw [hψγ, MulOpposite.unop_op, ← hc,
      IsCoveringMap.coe_monodromy_mk] at hsmul
    let Γp : Path e₀ ((g : E ≃ₜ E) e₀) :=
      { toContinuousMap := hp.liftPath c e₀ (c.source.trans rfl)
        source' := hp.liftPath_zero ..
        target' := hsmul.symm }
    let δ := PathConnectedSpace.somePath e₀ x
    let r := Γp.trans (δ.map (g : E ≃ₜ E).continuous)
    have h1 := HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.transport_globalFlatSection
      (L.pullback ⟨p, hp.continuous⟩)
      (φ.symm (L.deckFiberMonodromy hp ⟨e₀, rfl⟩ (MulOpposite.op g) (φ s)))
      (Path.Homotopic.Quotient.mk δ)
    have h2 : (L.pullback ⟨p, hp.continuous⟩).transport (Path.Homotopic.Quotient.mk r)
        (s.1 ⟨e₀, trivial⟩) = s.1 ⟨g • x, trivial⟩ :=
      HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.transport_globalFlatSection
        (L.pullback ⟨p, hp.continuous⟩) s (Path.Homotopic.Quotient.mk r)
    rw [← h1, hu0, ← h2]
    have key : (γ.asHom ≫ (Path.Homotopic.Quotient.mk (δ.map hp.continuous) :
          FundamentalGroupoid.mk (p e₀) ⟶ FundamentalGroupoid.mk (p x))) =
        (Path.Homotopic.Quotient.mk (r.map hp.continuous) :
          FundamentalGroupoid.mk (p e₀) ⟶ FundamentalGroupoid.mk (p ((g : E ≃ₜ E) x))) ≫
          eqToHom (congrArg FundamentalGroupoid.mk (deck.proj_smul g x)) := by
      rw [← hc, Path.map_trans]
      refine (HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.mk_trans_comp_eqToHom
        c (δ.map hp.continuous) _ _ (deck.proj_smul g e₀) (deck.proj_smul g x) ?_ ?_).symm
      · funext t
        exact congrFun (hp.liftPath_lifts c e₀ (c.source.trans rfl)) t
      · funext t
        exact deck.proj_smul g (δ t)
    have hk : (L.functor.map (γ.asHom : FundamentalGroupoid.mk (p e₀) ⟶ FundamentalGroupoid.mk (p e₀)) ≫
          L.functor.map (Path.Homotopic.Quotient.mk (δ.map hp.continuous) :
            FundamentalGroupoid.mk (p e₀) ⟶ FundamentalGroupoid.mk (p x))).hom (s.1 ⟨e₀, trivial⟩) =
        (L.functor.map (Path.Homotopic.Quotient.mk (r.map hp.continuous) :
            FundamentalGroupoid.mk (p e₀) ⟶ FundamentalGroupoid.mk (p ((g : E ≃ₜ E) x))) ≫
          L.functor.map (eqToHom (congrArg FundamentalGroupoid.mk (deck.proj_smul g x)))).hom
          (s.1 ⟨e₀, trivial⟩) := by
      rw [← L.functor.map_comp, ← L.functor.map_comp]
      exact congrArg (fun m ↦ (L.functor.map m).hom (s.1 ⟨e₀, trivial⟩)) key
    exact hk
  · let ψ := HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.fundamentalGroupEquivDeck hp
      (⟨e₀, rfl⟩ : p ⁻¹' {p e₀})
    let ψ' : Rep.res ψ.symm.toMonoidHom (Rep.of (L.monodromy (p e₀))) ⟶
        Rep.of (L.deckFiberMonodromy hp ⟨e₀, rfl⟩) :=
      Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl }
    refine Function.bijective_iff_has_inverse.mpr
      ⟨(groupCohomology.map ψ.symm.toMonoidHom ψ' 1).hom, fun z ↦ ?_, fun z ↦ ?_⟩
    · exact HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.groupCohomology_map_symm_map_apply
        ψ _ ψ' (fun _ ↦ rfl) 1 z
    · exact HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.groupCohomology_map_symm_map_apply
        ψ.symm ψ' _ (fun _ ↦ rfl) 1 z

theorem deckH1_naturality_of_lift_aux (L : d1_LocalSystem B) [PathConnectedSpace B]
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → B} (hp : IsCoveringMap p) {x₀ : B} (e₀ : p ⁻¹' {x₀})
    {B' E' : Type} [TopologicalSpace B'] [TopologicalSpace E'] [PathConnectedSpace B']
    [SimplyConnectedSpace E'] [LocallyPathConnectedSpace E']
    {p' : E' → B'} (hp' : IsCoveringMap p') (f : C(B', B)) {x' : B'} (e₀' : p' ⁻¹' {x'})
    (γ : Path x₀ (f x'))
    (φ : (L.pullback ⟨p, hp.continuous⟩).flatSections ⊤ ≃ₗ[ℚ] L.fiber x₀)
    (hφ : ∀ s, φ s = L.fiberEqTransport (e₀.2 : p e₀ = x₀) (s.1 ⟨e₀, trivial⟩))
    (φ' : ((L.pullback f).pullback ⟨p', hp'.continuous⟩).flatSections ⊤ ≃ₗ[ℚ]
      (L.pullback f).fiber x')
    (hφ' : ∀ s, φ' s = (L.pullback f).fiberEqTransport (e₀'.2 : p' e₀' = x')
      (s.1 ⟨e₀', trivial⟩)) :
    ∃ (fLift : C(E', E)) (hfLift : ∀ y, p (fLift y) = f (p' y)) (σ : deck p' →* deck p)
      (hτ : ∀ g : (deck p')ᵐᵒᵖ,
        (L.functor.map (basePointIso f x' γ).inv).hom ∘ₗ
            L.deckFiberMonodromy hp e₀ (MonoidHom.op σ g) =
          (L.pullback f).deckFiberMonodromy hp' e₀' g ∘ₗ
            (L.functor.map (basePointIso f x' γ).inv).hom),
      (∀ (g : deck p') (y : E'), fLift (g • y) = σ g • fLift y) ∧
      L.IsSectionPullbackCoefficient ⟨p, hp.continuous⟩ ⟨p', hp'.continuous⟩ f fLift hfLift φ φ'
        (L.functor.map (basePointIso f x' γ).inv).hom ∧
      ∀ z, (L.pullback f).deckH1ToMonodromyH1 hp' e₀'
          ((groupCohomology.map (MonoidHom.op σ) (Rep.ofHom ⟨_, hτ⟩) 1).hom z) =
        L.monodromyH1Comap f x' γ (L.deckH1ToMonodromyH1 hp e₀ z) := by
  obtain ⟨e₀, he₀⟩ := e₀
  change p e₀ = x₀ at he₀
  subst he₀
  obtain ⟨e₀', he₀'⟩ := e₀'
  change p' e₀' = x' at he₀'
  subst he₀'
  have hγ0 : γ 0 = p e₀ := γ.source
  have hΛp : p ∘ hp.liftPath γ e₀ hγ0 = γ := hp.liftPath_lifts γ e₀ hγ0
  have hΛ0 : hp.liftPath γ e₀ hγ0 0 = e₀ := hp.liftPath_zero ..
  have he₁ : p (hp.liftPath γ e₀ hγ0 1) = f (p' e₀') := (congrFun hΛp 1).trans γ.target
  obtain ⟨fLift, ⟨hF0, hFp⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (f.comp ⟨p', hp'.continuous⟩) e₀' (hp.liftPath γ e₀ hγ0 1) he₁
  have hfLift : ∀ y, p (fLift y) = f (p' y) := fun y ↦ congrFun hFp y
  have hdeck : ∀ (g₁ g₂ : deck p) (e : E), g₁ • e = g₂ • e → g₁ = g₂ := by
    intro g₁ g₂ e h
    have h1 := HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.deck_eq_one_of_smul_eq hp (g₂⁻¹ * g₁) (e := e)
      (by rw [mul_smul, h, inv_smul_smul])
    exact (inv_mul_eq_one.mp h1).symm
  have hσex : ∀ g' : deck p', ∃ g : deck p, ∀ y, fLift (g' • y) = g • fLift y := by
    intro g'
    obtain ⟨g, hg⟩ := HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.exists_deck_smul_eq hp (e₁ := fLift (g' • e₀'))
      (e₂ := fLift e₀') (by rw [hfLift, hfLift, deck.proj_smul g' e₀'])
    refine ⟨g, fun y ↦ ?_⟩
    have hfun : (fun y ↦ fLift (g' • y)) = (fun y ↦ g • fLift y) := by
      refine hp.eq_of_comp_eq (fLift.continuous.comp (g' : E' ≃ₜ E').continuous)
        ((g : E ≃ₜ E).continuous.comp fLift.continuous) ?_ e₀' hg.symm
      funext y
      change p (fLift (g' • y)) = p (g • fLift y)
      rw [deck.proj_smul g (fLift y), hfLift, hfLift, deck.proj_smul g' y]
    exact congrFun hfun y
  let σ : deck p' →* deck p := MonoidHom.mk' (fun g' ↦ (hσex g').choose) (fun a b ↦ by
    refine hdeck _ _ (fLift e₀') ?_
    rw [← (hσex (a * b)).choose_spec, mul_smul, mul_smul, ← (hσex b).choose_spec,
      ← (hσex a).choose_spec])
  have hσ : ∀ (g : deck p') (y : E'), fLift (g • y) = σ g • fLift y :=
    fun g y ↦ (hσex g).choose_spec y
  let ψ := HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.fundamentalGroupEquivDeck hp (⟨e₀, rfl⟩ : p ⁻¹' {p e₀})
  let ψ' := HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.fundamentalGroupEquivDeck hp' (⟨e₀', rfl⟩ : p' ⁻¹' {p' e₀'})
  have hK : ∀ h, ψ (fundamentalGroupComap f (p' e₀') γ h) = MonoidHom.op σ (ψ' h) := by
    intro h
    apply MulOpposite.unop_injective
    apply hdeck _ _ e₀
    refine (HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.fundamentalGroupEquivDeck_smul hp (⟨e₀, rfl⟩ : p ⁻¹' {p e₀})
      (fundamentalGroupComap f (p' e₀') γ h)).trans ?_
    have hs' := HodgeLean.Foundations.Library.SheafLocalSystem.DeckGroup.fundamentalGroupEquivDeck_smul hp' (⟨e₀', rfl⟩ : p' ⁻¹' {p' e₀'}) h
    obtain ⟨c', hc'⟩ := Path.Homotopic.Quotient.mk_surjective h.asHom
    rw [← hc', IsCoveringMap.coe_monodromy_mk] at hs'
    have hαhom : (basePointIso f (p' e₀') γ).hom = Path.Homotopic.Quotient.mk γ.symm := by
      change @CategoryTheory.inv (FundamentalGroupoid B) _ (FundamentalGroupoid.mk (p e₀))
        (FundamentalGroupoid.mk (f (p' e₀'))) (Path.Homotopic.Quotient.mk γ) _ = _
      rw [← CategoryTheory.Groupoid.inv_eq_inv]
      rfl
    have hasHom : (fundamentalGroupComap f (p' e₀') γ h).asHom =
        Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ)
          (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (c'.map f.continuous))
            (Path.Homotopic.Quotient.mk γ.symm)) := by
      change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ)
          (Path.Homotopic.Quotient.trans ((FundamentalGroupoid.map f).map h.asHom)
            (basePointIso f (p' e₀') γ).hom) = _
      rw [hαhom, ← hc']
      rfl
    rw [hasHom, hp.monodromy_trans_apply, hp.monodromy_trans_apply]
    have hm1 : (hp.monodromy (Path.Homotopic.Quotient.mk γ) ⟨e₀, rfl⟩ : E) =
        hp.liftPath γ e₀ hγ0 1 := IsCoveringMap.coe_monodromy_mk ..
    have hm2 : (hp.monodromy (Path.Homotopic.Quotient.mk (c'.map f.continuous))
        (hp.monodromy (Path.Homotopic.Quotient.mk γ) ⟨e₀, rfl⟩) : E) =
        σ (ψ' h).unop • hp.liftPath γ e₀ hγ0 1 := by
      have hpΓ : p ∘ ⇑(fLift.comp (hp'.liftPath c' e₀' (c'.source.trans rfl))) =
          ⇑(c'.map f.continuous) := by
        funext t
        change p (fLift (hp'.liftPath c' e₀' (c'.source.trans rfl) t)) = f (c' t)
        rw [hfLift]
        exact congrArg f (congrFun (hp'.liftPath_lifts c' e₀' (c'.source.trans rfl)) t)
      have hΓ0 : (fLift.comp (hp'.liftPath c' e₀' (c'.source.trans rfl))) 0 =
          (hp.monodromy (Path.Homotopic.Quotient.mk γ) ⟨e₀, rfl⟩ : E) := by
        change fLift (hp'.liftPath c' e₀' (c'.source.trans rfl) 0) = _
        rw [hp'.liftPath_zero, hF0, hm1]
      rw [hp.monodromy_eq_apply_one hpΓ hΓ0]
      change fLift (hp'.liftPath c' e₀' (c'.source.trans rfl) 1) = _
      rw [← hs', hσ, hF0]
    have hpΓ : p ∘ ⇑((⟨_, ((σ (ψ' h).unop : deck p) : E ≃ₜ E).continuous⟩ : C(E, E)).comp
        ((hp.liftPath γ e₀ hγ0).comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)) =
        ⇑γ.symm := by
      funext t
      change p ((σ (ψ' h).unop : E ≃ₜ E) (hp.liftPath γ e₀ hγ0 (unitInterval.symm t))) =
        γ (unitInterval.symm t)
      exact (deck.proj_smul _ _).trans (congrFun hΛp _)
    have hΓ0 : ((⟨_, ((σ (ψ' h).unop : deck p) : E ≃ₜ E).continuous⟩ : C(E, E)).comp
        ((hp.liftPath γ e₀ hγ0).comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)) 0 =
        (hp.monodromy (Path.Homotopic.Quotient.mk (c'.map f.continuous))
          (hp.monodromy (Path.Homotopic.Quotient.mk γ) ⟨e₀, rfl⟩) : E) := by
      change (σ (ψ' h).unop : E ≃ₜ E) (hp.liftPath γ e₀ hγ0 (unitInterval.symm 0)) = _
      rw [unitInterval.symm_zero, hm2]
      rfl
    rw [hp.monodromy_eq_apply_one hpΓ hΓ0]
    change (σ (ψ' h).unop : E ≃ₜ E) (hp.liftPath γ e₀ hγ0 (unitInterval.symm 1)) = _
    rw [unitInterval.symm_one, hΛ0]
    rfl
  have hτ : ∀ g : (deck p')ᵐᵒᵖ,
      (L.functor.map (basePointIso f (p' e₀') γ).inv).hom ∘ₗ
          L.deckFiberMonodromy hp ⟨e₀, rfl⟩ (MonoidHom.op σ g) =
        (L.pullback f).deckFiberMonodromy hp' ⟨e₀', rfl⟩ g ∘ₗ
          (L.functor.map (basePointIso f (p' e₀') γ).inv).hom := by
    intro g
    obtain ⟨h, rfl⟩ := ψ'.surjective g
    change (L.functor.map (basePointIso f (p' e₀') γ).inv).hom ∘ₗ
        L.monodromy (p e₀) (ψ.symm (MonoidHom.op σ (ψ' h))) =
      (L.pullback f).monodromy (p' e₀') (ψ'.symm (ψ' h)) ∘ₗ
        (L.functor.map (basePointIso f (p' e₀') γ).inv).hom
    rw [← hK h, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    exact (L.monodromyComapHom f (p' e₀') γ).hom.isIntertwining' h
  refine ⟨fLift, hfLift, σ, hτ, hσ, ?_, fun z ↦ ?_⟩
  · intro s y
    have hs0 : φ s = s.1 ⟨e₀, trivial⟩ := (hφ s).trans
      (HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.fiberEqTransport_self L _ _)
    have ht0 : (φ'.symm ((L.functor.map (basePointIso f (p' e₀') γ).inv).hom (φ s))).1
        ⟨e₀', trivial⟩ =
        (L.functor.map (basePointIso f (p' e₀') γ).inv).hom (s.1 ⟨e₀, trivial⟩) := by
      have h1 := hφ' (φ'.symm ((L.functor.map (basePointIso f (p' e₀') γ).inv).hom (φ s)))
      exact ((h1.trans
        (HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.fiberEqTransport_self
          (L.pullback f) _ _)).symm).trans ((φ'.apply_symm_apply _).trans (congrArg _ hs0))
    let δ' := PathConnectedSpace.somePath e₀' y
    let Λp : Path e₀ (fLift e₀') :=
      { toContinuousMap := hp.liftPath γ e₀ hγ0
        source' := hΛ0
        target' := hF0.symm }
    let δ := Λp.trans (δ'.map fLift.continuous)
    have h1 := HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.transport_globalFlatSection
      ((L.pullback f).pullback ⟨p', hp'.continuous⟩)
      (φ'.symm ((L.functor.map (basePointIso f (p' e₀') γ).inv).hom (φ s)))
      (Path.Homotopic.Quotient.mk δ')
    have h2 : (L.pullback ⟨p, hp.continuous⟩).transport (Path.Homotopic.Quotient.mk δ)
        (s.1 ⟨e₀, trivial⟩) = s.1 ⟨fLift y, trivial⟩ :=
      HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.transport_globalFlatSection
        (L.pullback ⟨p, hp.continuous⟩) s (Path.Homotopic.Quotient.mk δ)
    refine h1.symm.trans ((congrArg _ ht0).trans (Eq.trans ?_ (congrArg _ h2)))
    have key : ((Path.Homotopic.Quotient.mk γ :
          FundamentalGroupoid.mk (p e₀) ⟶ FundamentalGroupoid.mk (f (p' e₀'))) ≫
        (Path.Homotopic.Quotient.mk ((δ'.map hp'.continuous).map f.continuous) :
          FundamentalGroupoid.mk (f (p' e₀')) ⟶ FundamentalGroupoid.mk (f (p' y)))) =
        (Path.Homotopic.Quotient.mk (δ.map hp.continuous) :
          FundamentalGroupoid.mk (p e₀) ⟶ FundamentalGroupoid.mk (p (fLift y))) ≫
          eqToHom (congrArg FundamentalGroupoid.mk (hfLift y)) := by
      rw [Path.map_trans]
      refine (HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.mk_trans_comp_eqToHom γ
        ((δ'.map hp'.continuous).map f.continuous) _ _ (hfLift e₀') (hfLift y) ?_ ?_).symm
      · funext t
        exact congrFun hΛp t
      · funext t
        exact hfLift (δ' t)
    have hk : (L.functor.map (Path.Homotopic.Quotient.mk γ :
            FundamentalGroupoid.mk (p e₀) ⟶ FundamentalGroupoid.mk (f (p' e₀'))) ≫
          L.functor.map (Path.Homotopic.Quotient.mk ((δ'.map hp'.continuous).map f.continuous) :
            FundamentalGroupoid.mk (f (p' e₀')) ⟶ FundamentalGroupoid.mk (f (p' y)))).hom
            (s.1 ⟨e₀, trivial⟩) =
        (L.functor.map (Path.Homotopic.Quotient.mk (δ.map hp.continuous) :
            FundamentalGroupoid.mk (p e₀) ⟶ FundamentalGroupoid.mk (p (fLift y))) ≫
          L.functor.map (eqToHom (congrArg FundamentalGroupoid.mk (hfLift y)))).hom
          (s.1 ⟨e₀, trivial⟩) := by
      rw [← L.functor.map_comp, ← L.functor.map_comp]
      exact congrArg (fun m ↦ (L.functor.map m).hom (s.1 ⟨e₀, trivial⟩)) key
    exact hk
  · exact HodgeLean.Foundations.Library.SheafLocalSystem.CartanLerayProofs.groupCohomology_map_square ψ'.toMonoidHom (MonoidHom.op σ)
      (fundamentalGroupComap f (p' e₀') γ) ψ.toMonoidHom
      (by ext h; exact (hK h).symm) _ _ _ _ (by exact LinearMap.ext fun _ ↦ rfl) z

end d1_LocalSystem

end HodgeLean.Foundations.Program
