module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ToSheafDefs
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.ToSheafProofs

open HodgeLean.Foundations.Program

variable {B : Type} [TopologicalSpace B]

/-- A concatenation of two paths inside `W` stays inside `W`.
Source: Mathlib `Path.trans_range`. -/
theorem trans_mem_of_mem {W : Set B} {a b c : B} (γ₁ : Path a b) (γ₂ : Path b c)
    (h₁ : ∀ t, γ₁ t ∈ W) (h₂ : ∀ t, γ₂ t ∈ W) (t : unitInterval) : (γ₁.trans γ₂) t ∈ W := by
  have hmem : (γ₁.trans γ₂) t ∈ Set.range (γ₁.trans γ₂) := Set.mem_range_self t
  rw [Path.trans_range] at hmem
  rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    exact h₁ s
  · rw [← hs]
    exact h₂ s

/-- Inside any open neighbourhood `V` of `x` there is a path-connected open neighbourhood `W` of `x`
in which any two paths with the same end points are homotopic in `B`. Source: Hatcher, *Algebraic
Topology* (2002), §1.3, p. 64 (semilocally simply connected, locally path-connected spaces; citation
not checked against the text); Mathlib `IsOpen.pathComponentIn`. -/
theorem exists_good_nhd [LocallyPathConnectedSpace B]
    (hsl : ∀ x : B, ∃ U ∈ nhds x, ∀ (y z : B) (γ γ' : Path y z),
      (∀ t, γ t ∈ U) → (∀ t, γ' t ∈ U) → γ.Homotopic γ')
    (x : B) (V : Opens B) (hxV : x ∈ V) :
    ∃ W : Opens B, x ∈ W ∧ W ≤ V ∧ IsPathConnected (W : Set B) ∧
      ∀ (y z : B) (γ γ' : Path y z), (∀ t, γ t ∈ W) → (∀ t, γ' t ∈ W) → γ.Homotopic γ' := by
  obtain ⟨U, hU, h⟩ := hsl x
  have hF : IsOpen (interior U ∩ (V : Set B)) := isOpen_interior.inter V.isOpen
  have hxF : x ∈ interior U ∩ (V : Set B) := ⟨mem_interior_iff_mem_nhds.mpr hU, hxV⟩
  refine ⟨⟨pathComponentIn (interior U ∩ (V : Set B)) x, hF.pathComponentIn x⟩,
    mem_pathComponentIn_self hxF, fun y hy ↦ (pathComponentIn_subset hy).2,
    isPathConnected_pathComponentIn hxF, ?_⟩
  intro y z γ γ' hγ hγ'
  exact h y z γ γ' (fun t ↦ interior_subset (pathComponentIn_subset (hγ t)).1)
    (fun t ↦ interior_subset (pathComponentIn_subset (hγ' t)).1)

end HodgeLean.Foundations.Library.SheafLocalSystem.ToSheafProofs

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

open HodgeLean.Foundations.Library.SheafLocalSystem

variable {B : Type} [TopologicalSpace B]

theorem stalkToFiber_germ_aux (L : d1_LocalSystem B) (U : Opens B) (x : B) (hx : x ∈ U)
    (s : L.flatSections U) :
    (L.stalkToFiber x).hom (L.toSheaf.presheaf.germ U x hx s) = s.1 ⟨x, hx⟩ := by
  have h := Limits.colimit.ι_desc (L.stalkCocone x) (op ⟨U, hx⟩)
  exact congrArg (fun f ↦ f.hom s) h

theorem stalkToFiber_bijective_aux (L : d1_LocalSystem B) [LocallyPathConnectedSpace B]
    (hsl : ∀ x : B, ∃ U ∈ nhds x, ∀ (y z : B) (γ γ' : Path y z),
      (∀ t, γ t ∈ U) → (∀ t, γ' t ∈ U) → γ.Homotopic γ')
    (x : B) :
    Function.Bijective (L.stalkToFiber x).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro g hg
    obtain ⟨U, hxU, s, rfl⟩ := L.toSheaf.presheaf.exists_germ_eq g
    rw [stalkToFiber_germ_aux L U x hxU s] at hg
    obtain ⟨W₀, hW₀U, hxW₀, hflat⟩ := s.2 ⟨x, hxU⟩
    obtain ⟨W, hxW, hWW₀, hpc, -⟩ := ToSheafProofs.exists_good_nhd hsl x W₀ hxW₀
    have hWU : W ≤ U := hWW₀.trans hW₀U
    have hzero : L.toSheaf.presheaf.map (homOfLE hWU).op s = 0 := by
      apply Subtype.ext
      funext y
      have hj := hpc.joinedIn x hxW y y.2
      have hval := hflat x y hxW₀ (hWW₀ y.2) hj.somePath (fun t ↦ hWW₀ (hj.somePath_mem t))
      rw [hg, map_zero] at hval
      exact hval.symm
    rw [← L.toSheaf.presheaf.germ_res_apply (homOfLE hWU) x hxW s, hzero, map_zero]
  · intro v
    obtain ⟨W, hxW, -, hpc, hW⟩ := ToSheafProofs.exists_good_nhd hsl x ⊤ trivial
    let p : ∀ y : W, Path x (y : B) := fun y ↦ (hpc.joinedIn x hxW y y.2).somePath
    have hp : ∀ (y : W) t, p y t ∈ W := fun y t ↦ (hpc.joinedIn x hxW y y.2).somePath_mem t
    let s : ∀ y : W, L.fiber y := fun y ↦ L.transport (Path.Homotopic.Quotient.mk (p y)) v
    have hs : L.IsFlatSection W s := by
      intro y
      refine ⟨W, le_rfl, y.2, ?_⟩
      intro a b ha hb γ hγ
      have hhom : Path.Homotopic.Quotient.mk ((p ⟨a, ha⟩).trans γ) =
          Path.Homotopic.Quotient.mk (p ⟨b, hb⟩) :=
        Path.Homotopic.Quotient.eq.mpr
          (hW x b _ _ (ToSheafProofs.trans_mem_of_mem _ _ (hp ⟨a, ha⟩) hγ) (hp ⟨b, hb⟩))
      show L.transport _ (L.transport _ v) = L.transport _ v
      rw [← d1per_transport_trans, ← Path.Homotopic.Quotient.mk_trans, hhom]
    refine ⟨L.toSheaf.presheaf.germ W x hxW (⟨s, hs⟩ : L.flatSections W), ?_⟩
    rw [stalkToFiber_germ_aux L W x hxW ⟨s, hs⟩]
    have hrefl : Path.Homotopic.Quotient.mk (p ⟨x, hxW⟩) =
        Path.Homotopic.Quotient.mk (Path.refl x) :=
      Path.Homotopic.Quotient.eq.mpr (hW x x _ _ (hp ⟨x, hxW⟩) (fun _ ↦ hxW))
    show L.transport _ v = v
    rw [hrefl, d1per_transport_refl]

end d1_LocalSystem

end HodgeLean.Foundations.Program
