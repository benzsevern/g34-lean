module

public import HodgeLean.Foundations.Program.G34Native.NielsenPeripheralCoverExport
public import HodgeLean.Foundations.Program.G34Native.PrintedCoverFamily
public import HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitPresentation

@[expose] public section

/-! # Downstream choices retaining geometric peripheral monodromy -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

namespace MarkedCoverFamily

attribute [local instance] b4cov_sphChartedSpace

/-- At the reference branch configuration, select the cover using the prescribed slit basis.
Source: `MarkedCoverSlitPresentation.exists_reference`. -/
def ReferenceWhenApplicable {r : ℕ} (b : Fin r → OnePoint ℂ) (y : ↥(Set.range b)ᶜ)
    (γ : Fin r → FundamentalGroup ↥(Set.range b)ᶜ y) : Prop :=
  ∀ hr : r = 20, b ∘ Fin.cast hr.symm = AppendixAffineCut.affineBranch →
    MarkedCoverSlitPresentation.ReferenceSlits (Set.range b) y (γ ∘ Fin.cast hr.symm)

/-- Select from covers whose actual monodromy uses the specified reference marking when applicable.
Source: `NielsenPeripheralCoverExport.ofPresentation`. -/
theorem exists_retaining_marking {G : Type} [Group G] [Finite G]
    {r : ℕ} (hr : 2 ≤ r) (g : Fin r → G) (hg : b4_Nielsen g) (hne : ∀ j, g j ≠ 1)
    (b : Fin r → OnePoint ℂ) (hb : Function.Injective b) :
    ∃ D : GaloisCurveCover G r, D.root = g ∧ D.branch = b ∧
      NielsenPeripheralCoverExport.Retains D ReferenceWhenApplicable := by
  classical
  by_cases href : ∃ h : r = 20, b ∘ Fin.cast h.symm = AppendixAffineCut.affineBranch
  · obtain ⟨h, hbranch⟩ := href
    subst r
    have heq : b = AppendixAffineCut.affineBranch := by simpa using hbranch
    subst b
    obtain ⟨y, γ, hp, hu, hper, hslit⟩ := MarkedCoverSlitPresentation.exists_reference
    exact NielsenPeripheralCoverExport.ofPresentation hr g hg hne _ hb ReferenceWhenApplicable
      y γ hp hu hper (fun _ _ ↦ by simpa using hslit)
  · obtain ⟨y, hy⟩ := HurwitzPrymRR_exists_not_mem (Module.finrank_self ℂ) (Set.finite_range b)
    obtain ⟨γ, hp, hu, hper⟩ := peripheral_presentation_on_set hr (b ∘ Fin.rev)
      (hb.comp Fin.rev_injective) (Set.range b) (Fin.rev_surjective.range_comp b).symm ⟨y, hy⟩
    exact NielsenPeripheralCoverExport.ofPresentation hr g hg hne b hb ReferenceWhenApplicable
      ⟨y, hy⟩ γ hp hu hper (fun h hbranch ↦ (href ⟨h, hbranch⟩).elim)

end MarkedCoverFamily

/-- Construct the compact cover and its retained marking together from the supplied data.
Source: `NielsenPeripheralCoverExport.ofPresentationData`. -/
def NielsenCoverIndex.suppliedCover {G : Type} [Group G] [Finite G] {r : ℕ}
    {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g) (hne : ∀ j, g j ≠ 1)
    (s : NielsenCoverIndex g) (p : OrderedBranchPresentation s.branch) :=
  NielsenPeripheralCoverExport.ofPresentationData hr s.tuple
    (b4_nielsen_of_sameComponent s.component hg)
    (component_root_nontrivial s.component hne) s.branch s.distinct
    (fun _ _ _ ↦ True) p.y p.gamma p.prod_eq p.universal p.lassos p.lasso_class trivial

/-- Choose through the geometric peripheral existence statement, preserving the original cover selection separately.
Source: Forster, Theorem 8.4; `GaloisCurveCover.exists_of_nielsen_peripheral`. -/
def NielsenCoverIndex.markedCover {G : Type} [Group G] [Finite G] {r : ℕ}
    {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g) (hne : ∀ j, g j ≠ 1)
    (s : NielsenCoverIndex g) : GaloisCurveCover G r :=
  match s.presentation with
  | none => Classical.choose (MarkedCoverFamily.exists_retaining_marking hr s.tuple
      (b4_nielsen_of_sameComponent s.component hg)
      (component_root_nontrivial s.component hne) s.branch s.distinct)
  | some p => (s.suppliedCover hr hg hne p).1.val

/-- The new selection retains its tuple and branch values.
Source: `GaloisCurveCover.exists_of_nielsen_peripheral`. -/
theorem NielsenCoverIndex.markedCover_marking {G : Type} [Group G] [Finite G] {r : ℕ}
    {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g) (hne : ∀ j, g j ≠ 1)
    (s : NielsenCoverIndex g) :
    (s.markedCover hr hg hne).root = s.tuple ∧
      (s.markedCover hr hg hne).branch = s.branch := by
  unfold NielsenCoverIndex.markedCover
  split
  · exact ⟨(Classical.choose_spec (MarkedCoverFamily.exists_retaining_marking hr s.tuple
      (b4_nielsen_of_sameComponent s.component hg)
      (component_root_nontrivial s.component hne) s.branch s.distinct)).1,
      (Classical.choose_spec (MarkedCoverFamily.exists_retaining_marking hr s.tuple
        (b4_nielsen_of_sameComponent s.component hg)
        (component_root_nontrivial s.component hne) s.branch s.distinct)).2.1⟩
  · exact (s.suppliedCover hr hg hne _).1.property

/-- The selected cover has the forward peripheral presentation in either index case.
Source: `NielsenPeripheralCoverExport.RetainsData.retains`. -/
theorem NielsenCoverIndex.markedCover_retains {G : Type} [Group G] [Finite G] {r : ℕ}
    {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g) (hne : ∀ j, g j ≠ 1)
    (s : NielsenCoverIndex g) :
    NielsenPeripheralCoverExport.Retains (s.markedCover hr hg hne) (fun _ _ _ ↦ True) := by
  unfold NielsenCoverIndex.markedCover
  split
  · obtain ⟨y, x, γ, hp, hu, hm, hl, _⟩ :=
      (Classical.choose_spec (MarkedCoverFamily.exists_retaining_marking hr s.tuple
        (b4_nielsen_of_sameComponent s.component hg)
        (component_root_nontrivial s.component hne) s.branch s.distinct)).2.2
    exact ⟨y, x, γ, hp, hu, hm, hl, trivial⟩
  · exact (s.suppliedCover hr hg hne _).2.retains

/-- Based presentation and exact monodromy on the marked selection's actual punctured map.
Source: Forster, Theorem 8.4; `GaloisCurveCover.exists_of_nielsen_peripheral`. -/
theorem marked_cover_based_presentation {G : Type} [Group G] [Finite G] {r : ℕ}
    {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g) (hne : ∀ j, g j ≠ 1)
    (s : NielsenCoverIndex g) :
    let D := s.markedCover hr hg hne
    ∃ (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y})
      (γ : Fin r → FundamentalGroup D.puncturedBase y),
      (List.ofFn γ).reverse.prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin r → H),
        (List.ofFn v).reverse.prod = 1 →
          ∃! φ : FundamentalGroup D.puncturedBase y →* H, ∀ j, φ (γ j) = v j) ∧
      ∀ j, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
        MulOpposite.op (D.root j) :=
  by
    let D := s.markedCover hr hg hne
    have h := s.markedCover_retains hr hg hne
    obtain ⟨y, x, γ, hp, hu, hm, _, _⟩ := h
    obtain ⟨hprod, huniv⟩ := based_presentation_reverse γ hp hu
    refine ⟨y, x, (fun j ↦ γ j.rev), hprod, huniv, ?_⟩
    intro j
    change D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j.rev) =
      MulOpposite.op (D.root j)
    have hj := hm j.rev
    rw [Fin.rev_rev] at hj
    exact hj

/-- The printed component with the additional based data retained at selection.
Source: `NielsenCoverIndex.markedCover`. -/
def markedPrintedCover (s : PrintedCoverIndex) : GaloisCurveCover PrintedReflectionGroup 20 :=
  s.markedCover (by omega) printedMonodromy_nielsen printedMonodromy_nontrivial

/-- Local data of the marked printed covers.
Source: `NielsenCoverIndex.markedCover_marking`. -/
theorem markedPrintedCover_marking (s : PrintedCoverIndex) :
    (markedPrintedCover s).root = s.tuple ∧ (markedPrintedCover s).branch = s.branch :=
  s.markedCover_marking (by omega) printedMonodromy_nielsen printedMonodromy_nontrivial

/-- The reference selection retains its slit marking on the actual punctured cover.
Source: `MarkedCoverSlitPresentation.exists_reference` and `NielsenPeripheralCoverExport.ofPresentation`. -/
theorem MarkedCoverFamily.reference_slit_presentation :
    NielsenPeripheralCoverExport.Retains (markedPrintedCover printedCoverBase)
      (fun b y γ ↦ MarkedCoverSlitPresentation.ReferenceSlits (Set.range b) y γ) := by
  have h : (markedPrintedCover printedCoverBase).root = printedCoverBase.tuple ∧
      (markedPrintedCover printedCoverBase).branch = printedCoverBase.branch ∧
      NielsenPeripheralCoverExport.Retains (markedPrintedCover printedCoverBase)
        MarkedCoverFamily.ReferenceWhenApplicable :=
    Classical.choose_spec (MarkedCoverFamily.exists_retaining_marking (by omega)
      printedCoverBase.tuple (b4_nielsen_of_sameComponent printedCoverBase.component printedMonodromy_nielsen)
      (component_root_nontrivial printedCoverBase.component printedMonodromy_nontrivial)
      printedCoverBase.branch printedCoverBase.distinct)
  obtain ⟨_, hb, y, x, γ, hp, hu, hm, hper, hs⟩ := h
  have hbranch : (markedPrintedCover printedCoverBase).branch ∘ Fin.cast (rfl : 20 = 20) =
      AppendixAffineCut.affineBranch := by
    exact congrArg (fun b ↦ b ∘ Fin.cast (rfl : 20 = 20)) hb
  refine ⟨y, x, γ, hp, hu, hm, hper, ?_⟩
  have hs' := hs rfl hbranch
  change MarkedCoverSlitPresentation.ReferenceSlits
    (Set.range (markedPrintedCover printedCoverBase).branch) y (γ ∘ Fin.cast (rfl : 20 = 20)) at hs'
  rw [Fin.cast_refl] at hs'
  exact hs'

#print axioms NielsenCoverIndex.markedCover
#print axioms NielsenCoverIndex.markedCover_marking
#print axioms marked_cover_based_presentation
#print axioms markedPrintedCover
#print axioms markedPrintedCover_marking
end HodgeLean.Foundations.Program.G34Native
