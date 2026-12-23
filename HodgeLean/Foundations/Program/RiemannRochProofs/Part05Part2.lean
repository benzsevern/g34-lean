module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part05Part1

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

/-- RiemannRochTop: positive circle free bases retain the inverse-product relation at the outer boundary. -/
lemma RiemannRochTop_positive_basis_outer_relation
    (A : Set ℂ) (hA : A.Finite) (hne : A.Nonempty) (hi : Set.InjOn Complex.re A)
    (o : {z : ℂ // z ∉ A})
    (ho : ∀ b ∈ A, (o : ℂ).re = b.re → (o : ℂ).im < b.im) :
    ∃ γ : A → FundamentalGroup {z : ℂ // z ∉ A} o,
      (∀ a : A, ∃ ρ : ℝ, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < ρ ∧
        (∀ z : ℂ, ‖z‖ < ρ → z ≠ 0 → (a : ℂ) + z ∉ A) ∧
        ∃ (y : {z : ℂ // z ∉ A}) (k : Path o y) (c : Path y y),
          (∀ t b, b ∈ A → (k t : ℂ).re = b.re → (k t : ℂ).im < b.im) ∧
          (∀ t, (c t : ℂ) = (a : ℂ) +
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) ∧
          FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧ = γ a) ∧
      (∃ n : ℕ, ∃ e : Fin (n + 1) ≃ A, ∃ R L : ℝ,
        0 < R ∧ 2 * R < L ∧ (∀ z ∈ A, ‖z‖ ≤ R) ∧
        StrictMono (fun i ↦ (e i : ℂ).re) ∧
        ∃ x : {z : ℂ // z ∉ A}, ∃ k : Path o x, ∃ c : Path x x,
          (∀ t b, b ∈ A → (k t : ℂ).re = b.re → (k t : ℂ).im < b.im) ∧
          (∀ t, (c t : ℂ) =
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (L : ℂ)) ∧
          FundamentalGroup.fromPath ⟦(k.trans c.symm).trans k.symm⟧ =
            (List.ofFn (fun i ↦ γ (e i))).prod⁻¹) ∧
      ∀ (G : Type) [Group G] (v : A → G),
        ∃! φ : FundamentalGroup {z : ℂ // z ∉ A} o →* G, ∀ a, φ (γ a) = v a := by
  obtain ⟨ε, hε, hiso, γ₀, hgeom, _, hu⟩ :=
    RiemannRochTop_cut_loops_universal_property A hA hi o ho
  let γ := fun a ↦ (γ₀ a)⁻¹
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨p, q, α, δ, β, hα, hδ, hβ, hp, hq, heq⟩ := hgeom a
    obtain ⟨w, hw, hnorm, hdisk, y, k, c, hk, hc, hclass⟩ :=
      RiemannRochTop_cut_inverse_positive_circle A hA a a.property (ε a) (hε a)
        (hiso a) α δ β hα hδ hβ hp hq
    exact ⟨ε a, w, hw, hnorm, hdisk, y, k, c, hk, hc, hclass.trans (congrArg Inv.inv heq)⟩
  · obtain ⟨n, e, R, L, hR, hRL, hbound, he, x, k, c, hk, hc, hclass⟩ :=
      RiemannRochTop_cut_family_outer_relation A hA hne hi ε hε hiso o ho γ₀ hgeom
    refine ⟨n, e, R, L, hR, hRL, hbound, he, x, k, c, hk, hc, ?_⟩
    rw [List.prod_inv_reverse, List.map_ofFn]
    simpa only [γ, Function.comp_def, inv_inv] using hclass
  · intro G _ v
    obtain ⟨φ, hφ, huniq⟩ := hu G (fun a ↦ (v a)⁻¹)
    refine ⟨φ, ?_, ?_⟩
    · intro a
      simp only [γ, map_inv, hφ, inv_inv]
    · intro ψ hψ
      apply huniq ψ
      intro a
      have h := congrArg Inv.inv (hψ a)
      simpa only [γ, map_inv, inv_inv] using h

/-- RiemannRochTop: positive puncture circles form a free generating family with isolated disk neighborhoods. -/
lemma RiemannRochTop_positive_circles_universal_property
    (A : Set ℂ) (hA : A.Finite) (hi : Set.InjOn Complex.re A)
    (x : {z : ℂ // z ∉ A})
    (hx : ∀ b ∈ A, (x : ℂ).re = b.re → (x : ℂ).im < b.im) :
    ∃ γ : A → FundamentalGroup {z : ℂ // z ∉ A} x,
      (∀ a : A, ∃ R : ℝ, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < R ∧
        (∀ z : ℂ, ‖z‖ < R → z ≠ 0 → (a : ℂ) + z ∉ A) ∧
        ∃ (y : {z : ℂ // z ∉ A}) (k : Path x y) (c : Path y y),
          (∀ t, ∀ b ∈ A, (k t : ℂ).re = b.re → (k t : ℂ).im < b.im) ∧
          (∀ t, (c t : ℂ) = (a : ℂ) +
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) ∧
          FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧ = γ a) ∧
      Subgroup.closure (Set.range γ) = ⊤ ∧
      ∀ (G : Type) [Group G] (v : A → G),
        ∃! φ : FundamentalGroup {z : ℂ // z ∉ A} x →* G, ∀ a, φ (γ a) = v a := by
  obtain ⟨ε, hε, hiso, γ₀, hgeom, hgen, hu⟩ :=
    RiemannRochTop_cut_loops_universal_property A hA hi x hx
  let γ := fun a ↦ (γ₀ a)⁻¹
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨p, q, α, δ, β, hα, hδ, hβ, hp, hq, heq⟩ := hgeom a
    obtain ⟨y, k, c, hk, hc, hloop⟩ :=
      RiemannRochTop_cut_loop_inverse_circle A hA a a.property (ε a) (hε a)
        (hiso a) α δ β hα hδ hβ hp hq
    let w : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (ε a / 2 : ℝ)
    have hw : w ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [hε a])))
    have hnorm : ‖w‖ < ε a := by
      simp only [w, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (show 0 < ε a / 2 by linarith [hε a])]
      linarith [hε a]
    have hdisk : ∀ z : ℂ, ‖z‖ < ε a → z ≠ 0 → (a : ℂ) + z ∉ A := by
      intro z hz hz0 hmem
      have heq := hiso a ((a : ℂ) + z) hmem (by
        simpa only [Complex.add_re, add_sub_cancel_left] using
          (Complex.abs_re_le_norm z).trans_lt hz)
      exact hz0 (add_left_cancel (heq.trans (add_zero (a : ℂ)).symm))
    refine ⟨ε a, w, hw, hnorm, hdisk, y, k, c, hk, ?_, ?_⟩
    · intro t
      rw [hc t]
      congr 1
      dsimp only [w]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    · have hclass : γ₀ a =
          (FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧)⁻¹ := by
        calc
          γ₀ a = FundamentalGroup.fromPath ⟦(α.trans δ).trans β⟧ := heq.symm
          _ = FundamentalGroup.fromPath ⟦(k.trans c.symm).trans k.symm⟧ :=
            congrArg FundamentalGroup.fromPath (Quotient.sound hloop)
          _ = _ := RiemannRochTop_based_reverse_class k c
      simp only [γ, hclass, inv_inv]
  · apply top_unique
    rw [← hgen]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨a, rfl⟩
    have h : γ a ∈ Subgroup.closure (Set.range γ) :=
      Subgroup.subset_closure (Set.mem_range_self a)
    have hh := (Subgroup.closure (Set.range γ)).inv_mem h
    change (γ₀ a)⁻¹⁻¹ ∈ Subgroup.closure (Set.range γ) at hh
    rw [inv_inv] at hh
    exact hh
  · intro G _ v
    obtain ⟨φ, hφ, huniq⟩ := hu G (fun a ↦ (v a)⁻¹)
    refine ⟨φ, ?_, ?_⟩
    · intro a
      simp only [γ, map_inv, hφ, inv_inv]
    · intro ψ hψ
      apply huniq ψ
      intro a
      have h := congrArg Inv.inv (hψ a)
      simpa only [γ, map_inv, inv_inv] using h

/-- RiemannRochTop: basepoint transport acts on loop classes by adjoining a stem and its reverse. -/
lemma RiemannRochTop_basepoint_equiv_circle {X : Type} [TopologicalSpace X]
    {x y : X} (k : Path x y) (c : Path y y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm
      (FundamentalGroup.fromPath ⟦c⟧) =
        FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧ := by
  change FundamentalGroup.fromPath ⟦k.symm.symm.trans (c.trans k.symm)⟧ = _
  rw [Path.symm_symm]
  exact congrArg FundamentalGroup.fromPath
    (Quotient.sound (Path.Homotopic.trans_assoc k c k.symm).symm)

/-- RiemannRochTop: vertically separated punctures have a free fundamental group at slit-domain basepoints. -/
lemma RiemannRochTop_vertical_punctured_plane_free
    (A : Set ℂ) (hA : A.Finite) (hi : Set.InjOn Complex.re A)
    (x : {z : ℂ // z ∉ A})
    (hx : ∀ b ∈ A, (x : ℂ).re = b.re → (x : ℂ).im < b.im) :
    Nonempty (FreeGroup A ≃* FundamentalGroup {z : ℂ // z ∉ A} x) := by
  obtain ⟨_, _, _, γ, _, hgen, hu⟩ := RiemannRochTop_cut_loops_universal_property A hA hi x hx
  obtain ⟨φ, hφ, _⟩ := hu (FreeGroup A) FreeGroup.of
  let ψ := FreeGroup.lift γ
  have hleft : φ.comp ψ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ, FreeGroup.lift_apply_of, hφ]
  have hinj : Function.Injective ψ :=
    Function.LeftInverse.injective (fun g ↦ congrArg (fun f : FreeGroup A →* FreeGroup A ↦ f g) hleft)
  have hsurj : Function.Surjective ψ := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hgen
  exact ⟨MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩⟩

/-- RiemannRochTop: removing finitely many plane points preserves path connectedness. -/
lemma RiemannRochTop_finite_punctured_plane_pathConnected
    (A : Set ℂ) (hA : A.Finite) : PathConnectedSpace {z : ℂ // z ∉ A} := by
  have hopen : IsOpen Aᶜ := hA.isClosed.isOpen_compl
  have hconn : IsPreconnected Aᶜ := by
    simpa only [Set.sdiff_eq, Set.univ_inter] using
      b4cov_isPreconnected_diff_finite isOpen_univ isPreconnected_univ hA
        (fun z _ ↦ b4cov_goodPoint (E := ℂ) (by simp) z)
  obtain ⟨z, hz⟩ := hA.exists_notMem
  letI : ConnectedSpace {z : ℂ // z ∉ A} :=
    isConnected_iff_connectedSpace.mp ⟨⟨z, hz⟩, hconn⟩
  letI : LocallyPathConnectedSpace {z : ℂ // z ∉ A} := hopen.locallyPathConnectedSpace
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance

/-- RiemannRochTop: the vertical puncture free-group description holds at every basepoint. -/
lemma RiemannRochTop_vertical_punctured_plane_free_at
    (A : Set ℂ) (hA : A.Finite) (hi : Set.InjOn Complex.re A)
    (x : {z : ℂ // z ∉ A}) :
    Nonempty (FreeGroup A ≃* FundamentalGroup {z : ℂ // z ∉ A} x) := by
  obtain ⟨_, hSA, hS⟩ := RiemannRochTop_finite_slit_domain A hA
  let S := {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im}
  letI : ContractibleSpace S := hS
  let z : S := Classical.choice inferInstance
  let y : {z : ℂ // z ∉ A} := ⟨z.val, hSA z.property⟩
  obtain ⟨e⟩ := RiemannRochTop_vertical_punctured_plane_free A hA hi y z.property
  letI := RiemannRochTop_finite_punctured_plane_pathConnected A hA
  exact ⟨e.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath y x))⟩

/-- RiemannRochTop: every finite punctured plane has the free group on its punctures. -/
lemma RiemannRochTop_finite_punctured_plane_free
    (A : Set ℂ) (hA : A.Finite) (x : {z : ℂ // z ∉ A}) :
    Nonempty (FreeGroup A ≃* FundamentalGroup {z : ℂ // z ∉ A} x) := by
  obtain ⟨_, e, _, hi⟩ := RiemannRochTop_finite_vertical_position A hA
  let eB : {z : ℂ // z ∉ A} ≃ₜ {z : ℂ // z ∉ e '' A} := e.subtype (by
    intro z
    constructor
    · intro hz he
      obtain ⟨w, hw, heq⟩ := he
      exact hz (e.injective heq ▸ hw)
    · intro hz hza
      exact hz ⟨z, hza, rfl⟩)
  obtain ⟨f⟩ := RiemannRochTop_vertical_punctured_plane_free_at (e '' A) (hA.image e) hi (eB x)
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv eB.toHomotopyEquiv
  let g : FundamentalGroup {z : ℂ // z ∉ A} x ≃*
      FundamentalGroup {z : ℂ // z ∉ e '' A} (eB x) :=
    F.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)
  exact ⟨(FreeGroup.freeGroupCongr (e.toEquiv.image A)).trans (f.trans g.symm)⟩

/-- RiemannRochTop: positive circle bases for horizontally separated punctures allow any basepoint. -/
lemma RiemannRochTop_positive_circles_free_at
    (A : Set ℂ) (hA : A.Finite) (hi : Set.InjOn Complex.re A)
    (x : {z : ℂ // z ∉ A}) :
    ∃ γ : A → FundamentalGroup {z : ℂ // z ∉ A} x,
      (∀ a : A, ∃ R : ℝ, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < R ∧
        (∀ z : ℂ, ‖z‖ < R → z ≠ 0 → (a : ℂ) + z ∉ A) ∧
        ∃ (y : {z : ℂ // z ∉ A}) (k : Path x y) (c : Path y y),
          (∀ t, (c t : ℂ) = (a : ℂ) +
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) ∧
          FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧ = γ a) ∧
      ∀ (G : Type) [Group G] (v : A → G),
        ∃! φ : FundamentalGroup {z : ℂ // z ∉ A} x →* G, ∀ a, φ (γ a) = v a := by
  obtain ⟨_, hSA, hS⟩ := RiemannRochTop_finite_slit_domain A hA
  let S := {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im}
  letI : ContractibleSpace S := hS
  let z : S := Classical.choice inferInstance
  let o : {z : ℂ // z ∉ A} := ⟨z.val, hSA z.property⟩
  obtain ⟨γ₀, hgeom, _, hu⟩ :=
    RiemannRochTop_positive_circles_universal_property A hA hi o z.property
  letI := RiemannRochTop_finite_punctured_plane_pathConnected A hA
  let l : Path x o := PathConnectedSpace.somePath x o
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath l.symm
  refine ⟨fun a ↦ e (γ₀ a), ?_, ?_⟩
  · intro a
    obtain ⟨R, w, hw, hR, hdisk, y, k, c, _, hc, hclass⟩ := hgeom a
    refine ⟨R, w, hw, hR, hdisk, y, l.trans k, c, hc, ?_⟩
    apply Eq.trans ?_ (congrArg e hclass)
    apply Eq.trans ?_ (RiemannRochTop_basepoint_equiv_circle l ((k.trans c).trans k.symm)).symm
    apply congrArg FundamentalGroup.fromPath
    apply Quotient.sound
    exact (Path.Homotopic.trans_assoc (l.trans k) c (l.trans k).symm).trans
      (RiemannRochTop_rebase_internal_segments l k c l k)
  · intro G _ v
    obtain ⟨φ, hφ, huniq⟩ := hu G v
    refine ⟨φ.comp e.symm.toMonoidHom, ?_, ?_⟩
    · intro a
      simpa using hφ a
    · intro ψ hψ
      have heq : ψ.comp e.toMonoidHom = φ := huniq _ hψ
      ext g
      have h := congrArg (fun f ↦ f (e.symm g)) heq
      simpa using h

/-- RiemannRochTop: adjoining a basepoint stem transports every represented local circle class. -/
lemma RiemannRochTop_rebase_circle_class {X : Type} [TopologicalSpace X]
    {x o y : X} (l : Path x o) (k : Path o y) (c : Path y y) :
    FundamentalGroup.fromPath ⟦((l.trans k).trans c).trans (l.trans k).symm⟧ =
      FundamentalGroup.fundamentalGroupMulEquivOfPath l.symm
        (FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧) := by
  apply Eq.trans ?_ (RiemannRochTop_basepoint_equiv_circle l ((k.trans c).trans k.symm)).symm
  apply congrArg FundamentalGroup.fromPath
  apply Quotient.sound
  exact (Path.Homotopic.trans_assoc (l.trans k) c (l.trans k).symm).trans
    (RiemannRochTop_rebase_internal_segments l k c l k)

/-- RiemannRochTop: positive bases and their outer relation persist at arbitrary basepoints. -/
lemma RiemannRochTop_positive_basis_outer_at
    (A : Set ℂ) (hA : A.Finite) (hne : A.Nonempty) (hi : Set.InjOn Complex.re A)
    (x : {z : ℂ // z ∉ A}) :
    ∃ γ : A → FundamentalGroup {z : ℂ // z ∉ A} x,
      (∀ a : A, ∃ ρ : ℝ, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < ρ ∧
        (∀ z : ℂ, ‖z‖ < ρ → z ≠ 0 → (a : ℂ) + z ∉ A) ∧
        ∃ (y : {z : ℂ // z ∉ A}) (k : Path x y) (c : Path y y),
          (∀ t, (c t : ℂ) = (a : ℂ) +
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) ∧
          FundamentalGroup.fromPath ⟦(k.trans c).trans k.symm⟧ = γ a) ∧
      (∃ n : ℕ, ∃ e : Fin (n + 1) ≃ A, ∃ R L : ℝ,
        0 < R ∧ 2 * R < L ∧ (∀ z ∈ A, ‖z‖ ≤ R) ∧
        StrictMono (fun i ↦ (e i : ℂ).re) ∧
        ∃ y : {z : ℂ // z ∉ A}, ∃ k : Path x y, ∃ c : Path y y,
          (∀ t, (c t : ℂ) =
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (L : ℂ)) ∧
          FundamentalGroup.fromPath ⟦(k.trans c.symm).trans k.symm⟧ =
            (List.ofFn (fun i ↦ γ (e i))).prod⁻¹) ∧
      ∀ (G : Type) [Group G] (v : A → G),
        ∃! φ : FundamentalGroup {z : ℂ // z ∉ A} x →* G, ∀ a, φ (γ a) = v a := by
  obtain ⟨_, hSA, hS⟩ := RiemannRochTop_finite_slit_domain A hA
  let S := {z : ℂ | ∀ b ∈ A, z.re = b.re → z.im < b.im}
  letI : ContractibleSpace S := hS
  let z : S := Classical.choice inferInstance
  let o : {z : ℂ // z ∉ A} := ⟨z.val, hSA z.property⟩
  obtain ⟨γ₀, hgeom, hout, hu⟩ :=
    RiemannRochTop_positive_basis_outer_relation A hA hne hi o z.property
  letI := RiemannRochTop_finite_punctured_plane_pathConnected A hA
  let l : Path x o := PathConnectedSpace.somePath x o
  let E := FundamentalGroup.fundamentalGroupMulEquivOfPath l.symm
  refine ⟨fun a ↦ E (γ₀ a), ?_, ?_, ?_⟩
  · intro a
    obtain ⟨ρ, w, hw, hρ, hdisk, y, k, c, _, hc, hclass⟩ := hgeom a
    exact ⟨ρ, w, hw, hρ, hdisk, y, l.trans k, c, hc,
      (RiemannRochTop_rebase_circle_class l k c).trans (congrArg E hclass)⟩
  · obtain ⟨n, e, R, L, hR, hRL, hbound, he, y, k, c, _, hc, hclass⟩ := hout
    refine ⟨n, e, R, L, hR, hRL, hbound, he, y, l.trans k, c, hc, ?_⟩
    have h := (RiemannRochTop_rebase_circle_class l k c.symm).trans (congrArg E hclass)
    simpa only [map_inv, map_list_prod, List.map_ofFn, Function.comp_def] using h
  · intro G _ v
    obtain ⟨φ, hφ, huniq⟩ := hu G v
    refine ⟨φ.comp E.symm.toMonoidHom, ?_, ?_⟩
    · intro a
      simpa using hφ a
    · intro ψ hψ
      have heq : ψ.comp E.toMonoidHom = φ := huniq _ hψ
      ext g
      have h := congrArg (fun f ↦ f (E.symm g)) heq
      simpa using h

/-- RiemannRochTop: the fundamental-group equivalence of a homeomorphism maps loop representatives. -/
lemma RiemannRochTop_homeomorph_pi1_map {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (x : X) :
    ∃ e : FundamentalGroup X x ≃* FundamentalGroup Y (h x),
      ∀ c : Path x x, e (FundamentalGroup.fromPath ⟦c⟧) =
        FundamentalGroup.fromPath ⟦c.map h.continuous⟧ := by
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv h.toHomotopyEquiv
  exact ⟨F.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x), fun _ ↦ rfl⟩

/-- RiemannRochTop: every finite punctured plane has a free basis of positive isolated puncture circles. -/
lemma RiemannRochTop_finite_positive_circles_free
    (A : Set ℂ) (hA : A.Finite) (x : {z : ℂ // z ∉ A}) :
    ∃ γ : A → FundamentalGroup {z : ℂ // z ∉ A} x,
      (∀ a : A, ∃ R : ℝ, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < R ∧
        (∀ z : ℂ, ‖z‖ < R → z ≠ 0 → (a : ℂ) + z ∉ A) ∧
        ∃ (y : {z : ℂ // z ∉ A}) (k : Path x y) (d : Path y y),
          (∀ t, (d t : ℂ) = (a : ℂ) +
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) ∧
          FundamentalGroup.fromPath ⟦(k.trans d).trans k.symm⟧ = γ a) ∧
      ∀ (G : Type) [Group G] (v : A → G),
        ∃! φ : FundamentalGroup {z : ℂ // z ∉ A} x →* G, ∀ a, φ (γ a) = v a := by
  obtain ⟨c, hc, hi⟩ := RiemannRochTop_finite_complex_scaling A hA
  let e := Homeomorph.mulLeft₀ c hc
  let eB : {z : ℂ // z ∉ A} ≃ₜ {z : ℂ // z ∉ e '' A} := e.subtype (by
    intro z
    constructor
    · intro hz he
      obtain ⟨w, hw, heq⟩ := he
      exact hz (e.injective heq ▸ hw)
    · intro hz hza
      exact hz ⟨z, hza, rfl⟩)
  let J : A ≃ (e '' A) := e.toEquiv.image A
  obtain ⟨γ₀, hgeom, hu⟩ :=
    RiemannRochTop_positive_circles_free_at (e '' A) (hA.image e) hi (eB x)
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map eB.symm (eB x)
  rw [← eB.symm_apply_apply x]
  refine ⟨fun a ↦ g (γ₀ (J a)), ?_, ?_⟩
  · intro a
    obtain ⟨R, w, hw, hR, hdisk, y, k, d, hd, hclass⟩ := hgeom (J a)
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hnorm : ‖c⁻¹ * w‖ < R / ‖c‖ := by
      rw [norm_mul, norm_inv, inv_mul_eq_div]
      exact (div_lt_div_iff_of_pos_right hcn).mpr hR
    have hdisk' : ∀ z : ℂ, ‖z‖ < R / ‖c‖ → z ≠ 0 → (a : ℂ) + z ∉ A := by
      intro z hz hz0 hmem
      have hcz : ‖c * z‖ < R := by
        rw [norm_mul, mul_comm]
        exact (lt_div_iff₀ hcn).mp hz
      apply hdisk (c * z) hcz (mul_ne_zero hc hz0)
      refine ⟨(a : ℂ) + z, hmem, ?_⟩
      change c * ((a : ℂ) + z) = c * (a : ℂ) + c * z
      ring
    refine ⟨R / ‖c‖, c⁻¹ * w, mul_ne_zero (inv_ne_zero hc) hw, hnorm, hdisk',
      eB.symm y, k.map eB.symm.continuous, d.map eB.symm.continuous, ?_, ?_⟩
    · intro t
      change c⁻¹ * (d t : ℂ) = _
      rw [hd t]
      change c⁻¹ * (c * (a : ℂ) +
        Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) = _
      rw [mul_add, inv_mul_cancel_left₀ hc]
      ring
    · have hm := (hg ((k.trans d).trans k.symm)).symm.trans (congrArg g hclass)
      simpa only [Path.map_trans, Path.map_symm] using hm
  · intro G _ v
    obtain ⟨φ, hφ, huniq⟩ := hu G (fun a ↦ v (J.symm a))
    refine ⟨φ.comp g.symm.toMonoidHom, ?_, ?_⟩
    · intro a
      simpa using hφ (J a)
    · intro ψ hψ
      have heq : ψ.comp g.toMonoidHom = φ := by
        apply huniq
        intro a
        simpa using hψ (J.symm a)
      ext z
      have h := congrArg (fun f ↦ f (g.symm z)) heq
      simpa using h

/-- RiemannRochTop: finite punctured planes have positive free bases with an outer inverse-product representative. -/
lemma RiemannRochTop_finite_positive_basis_outer
    (A : Set ℂ) (hA : A.Finite) (hne : A.Nonempty) (x : {z : ℂ // z ∉ A}) :
    ∃ γ : A → FundamentalGroup {z : ℂ // z ∉ A} x,
      (∀ a : A, ∃ ρ : ℝ, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < ρ ∧
        (∀ z : ℂ, ‖z‖ < ρ → z ≠ 0 → (a : ℂ) + z ∉ A) ∧
        ∃ (y : {z : ℂ // z ∉ A}) (k : Path x y) (d : Path y y),
          (∀ t, (d t : ℂ) = (a : ℂ) +
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) ∧
          FundamentalGroup.fromPath ⟦(k.trans d).trans k.symm⟧ = γ a) ∧
      (∃ n : ℕ, ∃ j : Fin (n + 1) ≃ A, ∃ R : ℝ, ∃ w : ℂ,
        0 < R ∧ 2 * R < ‖w‖ ∧ (∀ z ∈ A, ‖z‖ ≤ R) ∧
        ∃ y : {z : ℂ // z ∉ A}, ∃ k : Path x y, ∃ d : Path y y,
          (∀ t, (d t : ℂ) =
            Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) ∧
          FundamentalGroup.fromPath ⟦(k.trans d.symm).trans k.symm⟧ =
            (List.ofFn (fun i ↦ γ (j i))).prod⁻¹) ∧
      ∀ (G : Type) [Group G] (v : A → G),
        ∃! φ : FundamentalGroup {z : ℂ // z ∉ A} x →* G, ∀ a, φ (γ a) = v a := by
  obtain ⟨c, hc, hi⟩ := RiemannRochTop_finite_complex_scaling A hA
  let e := Homeomorph.mulLeft₀ c hc
  let eB : {z : ℂ // z ∉ A} ≃ₜ {z : ℂ // z ∉ e '' A} := e.subtype (by
    intro z
    constructor
    · intro hz he
      obtain ⟨w, hw, heq⟩ := he
      exact hz (e.injective heq ▸ hw)
    · intro hz hza
      exact hz ⟨z, hza, rfl⟩)
  let J : A ≃ (e '' A) := e.toEquiv.image A
  obtain ⟨γ₀, hgeom, hout, hu⟩ :=
    RiemannRochTop_positive_basis_outer_at (e '' A) (hA.image e) (hne.image e) hi (eB x)
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map eB.symm (eB x)
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [← eB.symm_apply_apply x]
  refine ⟨fun a ↦ g (γ₀ (J a)), ?_, ?_, ?_⟩
  · intro a
    obtain ⟨R, w, hw, hR, hdisk, y, k, d, hd, hclass⟩ := hgeom (J a)
    have hnorm : ‖c⁻¹ * w‖ < R / ‖c‖ := by
      rw [norm_mul, norm_inv, inv_mul_eq_div]
      exact (div_lt_div_iff_of_pos_right hcn).mpr hR
    have hdisk' : ∀ z : ℂ, ‖z‖ < R / ‖c‖ → z ≠ 0 → (a : ℂ) + z ∉ A := by
      intro z hz hz0 hmem
      have hcz : ‖c * z‖ < R := by
        rw [norm_mul, mul_comm]
        exact (lt_div_iff₀ hcn).mp hz
      apply hdisk (c * z) hcz (mul_ne_zero hc hz0)
      refine ⟨(a : ℂ) + z, hmem, ?_⟩
      change c * ((a : ℂ) + z) = c * (a : ℂ) + c * z
      ring
    refine ⟨R / ‖c‖, c⁻¹ * w, mul_ne_zero (inv_ne_zero hc) hw, hnorm, hdisk',
      eB.symm y, k.map eB.symm.continuous, d.map eB.symm.continuous, ?_, ?_⟩
    · intro t
      change c⁻¹ * (d t : ℂ) = _
      rw [hd t]
      change c⁻¹ * (c * (a : ℂ) +
        Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w) = _
      rw [mul_add, inv_mul_cancel_left₀ hc]
      ring
    · have hm := (hg ((k.trans d).trans k.symm)).symm.trans (congrArg g hclass)
      simpa only [Path.map_trans, Path.map_symm] using hm
  · obtain ⟨n, j, R, L, hR, hRL, hbound, _, y, k, d, hd, hclass⟩ := hout
    have hL : 0 ≤ L := by linarith
    have hn : ‖c⁻¹ * (L : ℂ)‖ = L / ‖c‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL,
        inv_mul_eq_div]
    refine ⟨n, j.trans J.symm, R / ‖c‖, c⁻¹ * (L : ℂ), div_pos hR hcn, ?_, ?_,
      eB.symm y, k.map eB.symm.continuous, d.map eB.symm.continuous, ?_, ?_⟩
    · rw [hn, ← mul_div_assoc]
      exact (div_lt_div_iff_of_pos_right hcn).mpr hRL
    · intro z hz
      have hb := hbound (e z) ⟨z, hz, rfl⟩
      change ‖c * z‖ ≤ R at hb
      rw [norm_mul] at hb
      exact (le_div_iff₀ hcn).mpr (by simpa only [mul_comm] using hb)
    · intro t
      change c⁻¹ * (d t : ℂ) = _
      rw [hd t]
      ring
    · have hm := (hg ((k.trans d.symm).trans k.symm)).symm.trans (congrArg g hclass)
      simpa only [Path.map_trans, Path.map_symm, map_inv, map_list_prod, List.map_ofFn,
        Function.comp_def, Equiv.trans_apply, Equiv.apply_symm_apply] using hm
  · intro G _ v
    obtain ⟨φ, hφ, huniq⟩ := hu G (fun a ↦ v (J.symm a))
    refine ⟨φ.comp g.symm.toMonoidHom, ?_, ?_⟩
    · intro a
      simpa using hφ (J a)
    · intro ψ hψ
      have heq : ψ.comp g.toMonoidHom = φ := by
        apply huniq
        intro a
        simpa using hψ (J.symm a)
      ext z
      have h := congrArg (fun f ↦ f (g.symm z)) heq
      simpa using h

/-- RiemannRochTop: affine inclusion identifies complements of sphere sets containing infinity. -/
lemma RiemannRochTop_affine_complement_homeomorph
    (B : Set (OnePoint ℂ)) (hinfty : OnePoint.infty ∈ B) :
    ∃ e : {z : ℂ // (z : OnePoint ℂ) ∉ B} ≃ₜ {y : OnePoint ℂ // y ∉ B},
      ∀ z, (e z : OnePoint ℂ) = (z.val : OnePoint ℂ) := by
  have hsub : Bᶜ ⊆ Set.range ((↑) : ℂ → OnePoint ℂ) := by
    intro y hy
    exact OnePoint.ne_infty_iff_exists.mp (fun h ↦ hy (h.symm ▸ hinfty))
  let e := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphOfSubsetRange hsub
  exact ⟨e, fun _ ↦ rfl⟩

/-- RiemannRochTop: finite sphere complements containing an infinity puncture are path connected. -/
lemma RiemannRochTop_affine_sphere_complement_pathConnected
    (B : Set (OnePoint ℂ)) (hB : B.Finite) (hinfty : OnePoint.infty ∈ B) :
    PathConnectedSpace {y : OnePoint ℂ // y ∉ B} := by
  let A := ((↑) : ℂ → OnePoint ℂ) ⁻¹' B
  have hA : A.Finite := hB.preimage OnePoint.coe_injective.injOn
  letI : PathConnectedSpace {z : ℂ // (z : OnePoint ℂ) ∉ B} :=
    RiemannRochTop_finite_punctured_plane_pathConnected A hA
  obtain ⟨e, _⟩ := RiemannRochTop_affine_complement_homeomorph B hinfty
  exact e.pathConnectedSpace

/-- RiemannRochTop: outer circles have stems from every basepoint and isolated inverse-coordinate disks. -/
lemma RiemannRochTop_outer_circle_reference
    (B : Set (OnePoint ℂ)) (hB : B.Finite) (hinfty : OnePoint.infty ∈ B)
    (y₀ : ↥Bᶜ) (a : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∃ w : ℂ, w ≠ 0 ∧ ‖w⁻¹‖ < R ∧
      (∀ z : ℂ, ‖z‖ < R → z ≠ 0 → ((a + z⁻¹ : ℂ) : OnePoint ℂ) ∉ B) ∧
      ∃ (y : ↥Bᶜ) (k : Path y₀ y) (d : Path y y), ∀ t, (d t : OnePoint ℂ) =
        ((a + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w : ℂ) : OnePoint ℂ) := by
  obtain ⟨ρ, hρ, hbound⟩ := RiemannRochTop_finite_sphere_affine_bound B hB a
  let w : ℂ := (ρ + 1 : ℝ)
  have hn : ‖w‖ = ρ + 1 := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < ρ + 1 by linarith)]
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by rw [hn]; linarith)
  have hw : ρ ≤ ‖w‖ := by rw [hn]; linarith
  have hwinv : ‖w⁻¹‖ < ρ⁻¹ := by
    rw [norm_inv, hn]
    exact inv_strictAnti₀ hρ (by linarith)
  obtain ⟨y, d, hd⟩ := RiemannRochTop_outer_affine_circle B a ρ hbound w hw
  letI : PathConnectedSpace ↥Bᶜ :=
    RiemannRochTop_affine_sphere_complement_pathConnected B hB hinfty
  exact ⟨ρ⁻¹, inv_pos.mpr hρ, w, hw0, hwinv,
    RiemannRochTop_infinity_disk_avoids B a ρ hρ hbound,
    y, PathConnectedSpace.somePath y₀ y, d, hd⟩

/-- RiemannRochTop: affine sphere bases retain an isolated positive infinity representative of their inverse product. -/
lemma RiemannRochTop_sphere_positive_basis_outer
    (B : Set (OnePoint ℂ)) (hB : B.Finite) (hinfty : OnePoint.infty ∈ B)
    (hne : ∃ a : ℂ, (a : OnePoint ℂ) ∈ B) (y₀ : {y : OnePoint ℂ // y ∉ B}) :
    ∃ γ : {a : ℂ // (a : OnePoint ℂ) ∈ B} → FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀,
      (∀ a : {a : ℂ // (a : OnePoint ℂ) ∈ B}, ∃ R : ℝ, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < R ∧
        (∀ z : ℂ, ‖z‖ < R → z ≠ 0 → (((a : ℂ) + z : ℂ) : OnePoint ℂ) ∉ B) ∧
        ∃ (y : {y : OnePoint ℂ // y ∉ B}) (k : Path y₀ y) (d : Path y y),
          (∀ t, (d t : OnePoint ℂ) =
            (((a : ℂ) + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w : ℂ) : OnePoint ℂ)) ∧
          FundamentalGroup.fromPath ⟦(k.trans d).trans k.symm⟧ = γ a) ∧
      (∃ n : ℕ, ∃ j : Fin (n + 1) ≃ {a : ℂ // (a : OnePoint ℂ) ∈ B},
        ∃ R : ℝ, 0 < R ∧ ∃ w : ℂ, w ≠ 0 ∧ ‖w⁻¹‖ < R ∧
          (∀ z : ℂ, ‖z‖ < R → z ≠ 0 → ((z⁻¹ : ℂ) : OnePoint ℂ) ∉ B) ∧
          ∃ (y : {y : OnePoint ℂ // y ∉ B}) (k : Path y₀ y) (d : Path y y),
            (∀ t, (d t : OnePoint ℂ) =
              ((Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w : ℂ) : OnePoint ℂ)) ∧
            FundamentalGroup.fromPath ⟦(k.trans d.symm).trans k.symm⟧ =
              (List.ofFn (fun i ↦ γ (j i))).prod⁻¹) ∧
      ∀ (G : Type) [Group G] (v : {a : ℂ // (a : OnePoint ℂ) ∈ B} → G),
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀ →* G, ∀ a, φ (γ a) = v a := by
  let A := ((↑) : ℂ → OnePoint ℂ) ⁻¹' B
  have hA : A.Finite := hB.preimage OnePoint.coe_injective.injOn
  obtain ⟨e, he⟩ := RiemannRochTop_affine_complement_homeomorph B hinfty
  obtain ⟨γ₀, hgeom, hout, hu⟩ :=
    RiemannRochTop_finite_positive_basis_outer A hA hne (e.symm y₀)
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map e (e.symm y₀)
  rw [← e.apply_symm_apply y₀]
  refine ⟨fun a ↦ g (γ₀ a), ?_, ?_, ?_⟩
  · intro a
    obtain ⟨R, w, hw, hR, hdisk, y, k, d, hd, hclass⟩ := hgeom a
    refine ⟨R, w, hw, hR, hdisk, e y, k.map e.continuous, d.map e.continuous, ?_, ?_⟩
    · intro t
      change (e (d t) : OnePoint ℂ) = _
      rw [he, hd]
    · have hm := (hg ((k.trans d).trans k.symm)).symm.trans (congrArg g hclass)
      simpa only [Path.map_trans, Path.map_symm] using hm
  · obtain ⟨n, j, R, w, hR, hw, hbound, y, k, d, hd, hclass⟩ := hout
    have hρ : 0 < 2 * R := by positivity
    have hw0 : w ≠ 0 := norm_pos_iff.mp (hρ.trans hw)
    have hwinv : ‖w⁻¹‖ < (2 * R)⁻¹ := by
      rw [norm_inv]
      exact inv_strictAnti₀ hρ hw
    have hb : ∀ b : ℂ, (b : OnePoint ℂ) ∈ B → ‖b - 0‖ < 2 * R := by
      intro b hb
      have h := hbound b hb
      simpa only [sub_zero] using (lt_of_le_of_lt h (by linarith : R < 2 * R))
    have hdisk := RiemannRochTop_infinity_disk_avoids B 0 (2 * R) hρ hb
    refine ⟨n, j, (2 * R)⁻¹, inv_pos.mpr hρ, w, hw0, hwinv, ?_,
      e y, k.map e.continuous, d.map e.continuous, ?_, ?_⟩
    · simpa only [zero_add] using hdisk
    · intro t
      change (e (d t) : OnePoint ℂ) = _
      rw [he, hd]
    · have hm := (hg ((k.trans d.symm).trans k.symm)).symm.trans (congrArg g hclass)
      simpa only [Path.map_trans, Path.map_symm, map_inv, map_list_prod, List.map_ofFn,
        Function.comp_def] using hm
  · intro G _ v
    obtain ⟨φ, hφ, huniq⟩ := hu G v
    refine ⟨φ.comp g.symm.toMonoidHom, ?_, ?_⟩
    · intro a
      simpa using hφ a
    · intro ψ hψ
      have heq : ψ.comp g.toMonoidHom = φ := huniq _ hψ
      ext z
      have h := congrArg (fun f ↦ f (g.symm z)) heq
      simpa using h

/-- RiemannRochTop: sphere complements punctured at infinity have positive affine circle bases. -/
lemma RiemannRochTop_sphere_affine_positive_basis
    (B : Set (OnePoint ℂ)) (hB : B.Finite) (hinfty : OnePoint.infty ∈ B)
    (y₀ : {y : OnePoint ℂ // y ∉ B}) :
    ∃ γ : {a : ℂ // (a : OnePoint ℂ) ∈ B} → FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀,
      (∀ a : {a : ℂ // (a : OnePoint ℂ) ∈ B}, ∃ R : ℝ, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < R ∧
        (∀ z : ℂ, ‖z‖ < R → z ≠ 0 → (((a : ℂ) + z : ℂ) : OnePoint ℂ) ∉ B) ∧
        ∃ (y : {y : OnePoint ℂ // y ∉ B}) (k : Path y₀ y) (d : Path y y),
          (∀ t, (d t : OnePoint ℂ) =
            (((a : ℂ) + Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * w : ℂ) : OnePoint ℂ)) ∧
          FundamentalGroup.fromPath ⟦(k.trans d).trans k.symm⟧ = γ a) ∧
      ∀ (G : Type) [Group G] (v : {a : ℂ // (a : OnePoint ℂ) ∈ B} → G),
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀ →* G, ∀ a, φ (γ a) = v a := by
  let A := ((↑) : ℂ → OnePoint ℂ) ⁻¹' B
  have hA : A.Finite := hB.preimage OnePoint.coe_injective.injOn
  obtain ⟨e, he⟩ := RiemannRochTop_affine_complement_homeomorph B hinfty
  obtain ⟨γ₀, hgeom, hu⟩ := RiemannRochTop_finite_positive_circles_free A hA (e.symm y₀)
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map e (e.symm y₀)
  rw [← e.apply_symm_apply y₀]
  refine ⟨fun a ↦ g (γ₀ a), ?_, ?_⟩
  · intro a
    obtain ⟨R, w, hw, hR, hdisk, y, k, d, hd, hclass⟩ := hgeom a
    refine ⟨R, w, hw, hR, hdisk, e y, k.map e.continuous, d.map e.continuous, ?_, ?_⟩
    · intro t
      change (e (d t) : OnePoint ℂ) = _
      rw [he, hd]
    · have hm := (hg ((k.trans d).trans k.symm)).symm.trans (congrArg g hclass)
      simpa only [Path.map_trans, Path.map_symm] using hm
  · intro G _ v
    obtain ⟨φ, hφ, huniq⟩ := hu G v
    refine ⟨φ.comp g.symm.toMonoidHom, ?_, ?_⟩
    · intro a
      simpa using hφ a
    · intro ψ hψ
      have heq : ψ.comp g.toMonoidHom = φ := huniq _ hψ
      ext z
      have h := congrArg (fun f ↦ f (g.symm z)) heq
      simpa using h

/-- RiemannRochTop: finite affine puncture generators have the universal property and rotation monodromy. -/
lemma RiemannRochTop_sphere_affine_monodromy_basis
    (B : Set (OnePoint ℂ)) (hB : B.Finite) (hinfty : OnePoint.infty ∈ B)
    (y₀ : {y : OnePoint ℂ // y ∉ B}) :
    ∃ γ : {a : ℂ // (a : OnePoint ℂ) ∈ B} → FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀,
      (∀ (H : Type) [Group H] (v : {a : ℂ // (a : OnePoint ℂ) ∈ B} → H),
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ B} y₀ →* H, ∀ a, φ (γ a) = v a) ∧
      ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (hE' : Module.finrank ℂ E' = 1) (C' : Type) [TopologicalSpace C']
        [ChartedSpace E' C'] [IsManifold 𝓘(ℂ, E') ω C']
        [T2Space C'] [CompactSpace C'] [ConnectedSpace C'] (G : Type) [Group G] [Finite G]
        [MulAction G C'] [FaithfulSMul G C'],
        (∀ g : G, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E') ω (fun x : C' ↦ g • x)) →
        ∀ f : C' → OnePoint ℂ, ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, ℂ) ω f → b4_IsGaloisCover G f →
        (∀ x, f x ∉ B → MulAction.stabilizer G x = ⊥) →
        ∀ (a : {a : ℂ // (a : OnePoint ℂ) ∈ B}) (c : Path y₀ y₀),
          FundamentalGroup.fromPath ⟦c⟧ = γ a →
        ∀ (Γ : C(unitInterval, C')) (l : G), (∀ t, f (Γ t) = (c t : OnePoint ℂ)) →
          Γ 1 = l • Γ 0 → ∃ q, f q = ((a : ℂ) : OnePoint ℂ) ∧ b4_IsRotGen E' q l := by
  obtain ⟨γ, hgeom, hu⟩ := RiemannRochTop_sphere_affine_positive_basis B hB hinfty y₀
  refine ⟨γ, hu, ?_⟩
  intro E' _ _ hE' C' _ _ _ _ _ _ G _ _ _ _ hG f hf hgal hfree a c hc Γ l hΓ hend
  obtain ⟨R, w, hw0, hw, havoid, y, k, d, hd, hclass⟩ := hgeom a
  exact RiemannRochTop_rotGen_affine_circle hE' hG f hf hgal B hB hfree
    a R havoid w hw hw0 k d hd c (hc.trans hclass.symm) Γ l hΓ hend

/-- RiemannRochTop: the exponential covering identifies the punctured-plane group with integers. -/
lemma RiemannRochTop_punctured_plane_group (z : {z : ℂ // z ≠ 0}) :
    Nonempty (FundamentalGroup {z : ℂ // z ≠ 0} z ≃* Multiplicative ℤ) := by
  have hperiod : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact ⟨(Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
    ⟨Complex.log z, Subtype.ext (Complex.exp_log z.property)⟩).trans
      (MulOpposite.opMulEquiv.symm.trans
        (AddSubgroup.zmultiplesEquivInt hperiod).toMultiplicative)⟩

/-- RiemannRochTop: two distinct sphere punctures have punctured-plane complement. -/
lemma RiemannRochTop_two_punctures_homeomorph (b : Fin 2 → OnePoint ℂ)
    (hb : Function.Injective b) :
    Nonempty ({y : OnePoint ℂ // y ∉ Set.range b} ≃ₜ {z : ℂ // z ≠ 0}) := by
  obtain ⟨e, he⟩ := RiemannRochTop_move_puncture (b 0)
  have hne : e (b 1) ≠ OnePoint.infty := by
    rw [← he]
    exact fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (hb (e.injective h))
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hne
  let T : Set (OnePoint ℂ) := {OnePoint.infty, (a : OnePoint ℂ)}
  have himage : e '' Set.range b = T := by
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, T, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl he
      · exact Or.inr ha.symm
    · rintro (rfl | rfl)
      · exact ⟨0, he⟩
      · exact ⟨1, ha.symm⟩
  let ep := e.subtype (p := fun y ↦ y ∉ Set.range b) (q := fun y ↦ y ∉ T)
    (fun y ↦ by rw [← himage]; simp)
  have hsub : Tᶜ ⊆ Set.range ((↑) : ℂ → OnePoint ℂ) := by
    intro y hy
    exact OnePoint.ne_infty_iff_exists.mp (fun h ↦ hy (by simp [T, h]))
  let ea := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphOfSubsetRange hsub
  let et := (Homeomorph.addRight (-a)).subtype
    (p := fun z : ℂ ↦ (z : OnePoint ℂ) ∉ T) (q := fun z : ℂ ↦ z ≠ 0)
    (fun z ↦ by simp [T, ← sub_eq_add_neg, sub_eq_zero])
  exact ⟨ep.trans (ea.symm.trans et)⟩

/-- RiemannRochTop: the two-puncture fundamental group is infinite cyclic. -/
lemma RiemannRochTop_two_punctures_group (b : Fin 2 → OnePoint ℂ)
    (hb : Function.Injective b) (y₀ : {y : OnePoint ℂ // y ∉ Set.range b}) :
    Nonempty (FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀ ≃*
      Multiplicative ℤ) := by
  obtain ⟨e⟩ := RiemannRochTop_two_punctures_homeomorph b hb
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  obtain ⟨q⟩ := RiemannRochTop_punctured_plane_group (e y₀)
  let q₀ : FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀ ≃*
      FundamentalGroup {z : ℂ // z ≠ 0} (e y₀) :=
    F.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk y₀)
  exact ⟨q₀.trans q⟩

/-- RiemannRochTop: an infinite cyclic group has the presentation by two inverse generators. -/
lemma RiemannRochTop_cyclic_pair_presentation (Γ : Type) [Group Γ]
    (e : Γ ≃* Multiplicative ℤ) :
    ∃ γ : Fin 2 → Γ, (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (k : Fin 2 → H), (List.ofFn k).prod = 1 →
        ∃! φ : Γ →* H, ∀ j, φ (γ j) = k j) := by
  let g : Γ := e.symm (Multiplicative.ofAdd 1)
  let γ : Fin 2 → Γ := ![g, g⁻¹]
  refine ⟨γ, by simp [γ, List.ofFn_succ], ?_⟩
  intro H _ k hk
  have hk' : k 0 * k 1 = 1 := by simpa [List.ofFn_succ] using hk
  have hk1 : k 1 = (k 0)⁻¹ := eq_inv_of_mul_eq_one_right hk'
  let φ : Γ →* H := (zpowersHom H (k 0)).comp e.toMonoidHom
  have hφ0 : φ g = k 0 := by simp [φ, g]
  refine ⟨φ, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hφ0
    · change φ g⁻¹ = k 1
      rw [map_inv, hφ0, hk1]
  · intro ψ hψ
    have hψ0 : ψ g = k 0 := hψ 0
    have hcomp : ψ.comp e.symm.toMonoidHom = zpowersHom H (k 0) := by
      apply (zpowersHom H).symm.injective
      change ψ (e.symm (Multiplicative.ofAdd 1)) = k 0 ^ (1 : ℤ)
      rw [zpow_one]
      exact hψ0
    ext x
    have hx := congrArg (fun f : Multiplicative ℤ →* H ↦ f (e x)) hcomp
    change ψ x = zpowersHom H (k 0) (e x)
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using hx

/-- RiemannRochTop: the two-puncture sphere has the two-generator universal property. -/
lemma RiemannRochTop_two_punctures_presentation (b : Fin 2 → OnePoint ℂ)
    (hb : Function.Injective b) (y₀ : {y : OnePoint ℂ // y ∉ Set.range b}) :
    ∃ γ : Fin 2 → FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀,
      (List.ofFn γ).prod = 1 ∧
      (∀ (H : Type) [Group H] (k : Fin 2 → H), (List.ofFn k).prod = 1 →
        ∃! φ : FundamentalGroup {y : OnePoint ℂ // y ∉ Set.range b} y₀ →* H,
          ∀ j, φ (γ j) = k j) := by
  obtain ⟨e⟩ := RiemannRochTop_two_punctures_group b hb y₀
  exact RiemannRochTop_cyclic_pair_presentation _ e

/-- RiemannRochTop: adjoining the inverse product turns a free basis into a one-relation presentation. -/
lemma RiemannRochTop_adjoin_inverse_product {r : ℕ} {Γ : Type} [Group Γ]
    (γ : Fin r → Γ)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H), ∃! φ : Γ →* H, ∀ j, φ (γ j) = v j) :
    let δ : Fin (r + 1) → Γ := Fin.cases ((List.ofFn γ).prod)⁻¹ γ
    (List.ofFn δ).prod = 1 ∧
      ∀ (H : Type) [Group H] (v : Fin (r + 1) → H), (List.ofFn v).prod = 1 →
        ∃! φ : Γ →* H, ∀ j, φ (δ j) = v j := by
  dsimp only
  constructor
  · simp [List.ofFn_succ]
  · intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hu H (fun j ↦ v j.succ)
    have hfirst : v 0 = ((List.ofFn (fun j : Fin r ↦ v j.succ)).prod)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      simpa only [List.ofFn_succ, List.prod_cons] using hv
    refine ⟨φ, ?_, ?_⟩
    · intro j
      induction j using Fin.cases with
      | zero =>
        simpa only [Fin.cases_zero, map_inv, map_list_prod, List.map_ofFn,
          Function.comp_def, hφ] using hfirst.symm
      | succ j => exact hφ j
    · intro ψ hψ
      exact huniq ψ (fun j ↦ hψ j.succ)

/-- RiemannRochTop: the abstract group with one generator per puncture and their product as relation. -/
abbrev RiemannRochTop_sphereGroup (r : ℕ) :=
  PresentedGroup ({(List.ofFn (FreeGroup.of : Fin r → FreeGroup (Fin r))).prod} :
    Set (FreeGroup (Fin r)))

/-- RiemannRochTop: the defining generators have product one and the required universal property. -/
lemma RiemannRochTop_sphereGroup_presentation (r : ℕ) :
    (List.ofFn (PresentedGroup.of : Fin r → RiemannRochTop_sphereGroup r)).prod = 1 ∧
    (∀ (H : Type) [Group H] (k : Fin r → H), (List.ofFn k).prod = 1 →
      ∃! φ : RiemannRochTop_sphereGroup r →* H, ∀ j, φ (PresentedGroup.of j) = k j) := by
  constructor
  · have h := PresentedGroup.one_of_mem
      (Set.mem_singleton (List.ofFn (FreeGroup.of : Fin r → FreeGroup (Fin r))).prod)
    rw [map_list_prod, List.map_ofFn] at h
    exact h
  · intro H _ k hk
    have hrel : ∀ w ∈ ({(List.ofFn (FreeGroup.of : Fin r → FreeGroup (Fin r))).prod} :
        Set (FreeGroup (Fin r))), FreeGroup.lift k w = 1 := by
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst w
      simpa only [map_list_prod, List.map_ofFn, Function.comp_def, FreeGroup.lift_apply_of] using hk
    refine ⟨PresentedGroup.toGroup hrel, fun _ ↦ PresentedGroup.toGroup.of hrel, ?_⟩
    intro φ hφ
    exact PresentedGroup.ext fun j ↦ (hφ j).trans (PresentedGroup.toGroup.of hrel).symm

/-- RiemannRochTop: eliminating one puncture generator gives the free group on the others. -/
lemma RiemannRochTop_sphereGroup_free (r : ℕ) :
    Nonempty (RiemannRochTop_sphereGroup (r + 1) ≃* FreeGroup (Fin r)) := by
  let k : Fin (r + 1) → FreeGroup (Fin r) :=
    Fin.cases ((List.ofFn (FreeGroup.of : Fin r → FreeGroup (Fin r))).prod)⁻¹ FreeGroup.of
  have hk : (List.ofFn k).prod = 1 := by
    simp [k, List.ofFn_succ]
  obtain ⟨φ, hφ, -⟩ := (RiemannRochTop_sphereGroup_presentation (r + 1)).2
    (FreeGroup (Fin r)) k hk
  let ψ : FreeGroup (Fin r) →* RiemannRochTop_sphereGroup (r + 1) :=
    FreeGroup.lift (fun j ↦ PresentedGroup.of j.succ)
  have hleft : ψ.comp φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro j
    induction j using Fin.cases with
    | zero =>
      have hrel : (PresentedGroup.of (0 : Fin (r + 1)) :
          RiemannRochTop_sphereGroup (r + 1)) *
          (List.ofFn (fun j : Fin r ↦ (PresentedGroup.of j.succ :
            RiemannRochTop_sphereGroup (r + 1)))).prod = 1 := by
        simpa only [List.ofFn_succ, List.prod_cons] using
          (RiemannRochTop_sphereGroup_presentation (r + 1)).1
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hφ, k, Fin.cases_zero,
        map_inv, map_list_prod, List.map_ofFn]
      change ((List.ofFn (fun j : Fin r ↦ (PresentedGroup.of j.succ :
        RiemannRochTop_sphereGroup (r + 1)))).prod)⁻¹ = PresentedGroup.of 0
      exact (eq_inv_of_mul_eq_one_left hrel).symm
    | succ j =>
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hφ, k, Fin.cases_succ,
        ψ, FreeGroup.lift_apply_of]
  have hright : φ.comp ψ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ, FreeGroup.lift_apply_of,
      hφ, k, Fin.cases_succ]
  exact ⟨{
    toFun := φ
    invFun := ψ
    left_inv := fun x ↦ congrArg (fun h : RiemannRochTop_sphereGroup (r + 1) →*
      RiemannRochTop_sphereGroup (r + 1) ↦ h x) hleft
    right_inv := fun x ↦ congrArg (fun h : FreeGroup (Fin r) →* FreeGroup (Fin r) ↦ h x) hright
    map_mul' := φ.map_mul }⟩

/-- RiemannRochTop: transport the puncture presentation across a group isomorphism. -/
lemma RiemannRochTop_presentation_transport (r : ℕ) (Γ : Type) [Group Γ]
    (e : Γ ≃* RiemannRochTop_sphereGroup r) :
    (List.ofFn (fun j : Fin r ↦ e.symm (PresentedGroup.of j))).prod = 1 ∧
    (∀ (H : Type) [Group H] (k : Fin r → H), (List.ofFn k).prod = 1 →
      ∃! φ : Γ →* H, ∀ j, φ (e.symm (PresentedGroup.of j)) = k j) := by
  obtain ⟨hprod, hlift⟩ := RiemannRochTop_sphereGroup_presentation r
  constructor
  · have h := congrArg e.symm hprod
    simpa only [map_list_prod, List.map_ofFn, Function.comp_def, map_one] using h
  · intro H _ k hk
    obtain ⟨ψ, hψ, huniq⟩ := hlift H k hk
    refine ⟨ψ.comp e.toMonoidHom, ?_, ?_⟩
    · intro j
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
        using hψ j
    · intro φ hφ
      have h := huniq (φ.comp e.symm.toMonoidHom) hφ
      ext x
      have hx := congrArg (fun f : RiemannRochTop_sphereGroup r →* H ↦ f (e x)) h
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
        using hx


end HodgeLean.Foundations.Program
