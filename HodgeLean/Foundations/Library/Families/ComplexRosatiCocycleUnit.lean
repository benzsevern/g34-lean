module

public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.Monoidal
public import HodgeLean.Foundations.LefschetzOneOne.ModuleTransport

/-! # Cocycle coordinates of the structure module for the trivial factor

The analytified structure module is the analytic structure module (`analytifyUnitIso`, main's
`trivialAnalyticComparison`), and a holomorphic function `g` on an open `U` has the lattice-periodic
coordinate `z ↦ g (u.cover z)` on the cover: the structure module has cocycle coordinates for the
factor `1` (`nonempty_hasCocycleCoordinates_unit`). This is a witness that the hypotheses are
jointly satisfiable (`M := 𝒪_X`, `e := 1`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleUnit

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The analytified structure module is the analytic structure module.
Source: Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), §2
(`𝒪_X^h = 𝒪_{X^h}`), citation not checked against the text; main's `trivialAnalyticComparison`. -/
def analytifyUnitIso :
    (analytifyModules X).obj (𝟙_ X.left.Modules) ≅ SheafOfModules.unit (analyticRing X) :=
  trivialAnalyticComparison X

variable {X}

/-- The value of a holomorphic function on `U` at the image of a point of the cover.
Source: definition of `holSubring`. -/
abbrev unitValue (u : MarkedUniformization X) {U : Opens (ComplexPoint X)}
    (g : (analyticRing X).obj.obj (op U)) (z : u.domain 0 U) : ℂ :=
  (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val
    ⟨u.cover (z.val + 0), z.2⟩

/-- A cocycle section for the trivial factor takes the same value at points of the cover with the
same image.
Source: definitions of `cocycleSectionsOn` and `MarkedUniformization.fibres`. -/
theorem unit_section_eq_of_cover_eq (u : MarkedUniformization X) {U : Opens (ComplexPoint X)}
    (s : u.cocycleSectionsOn (fun _ _ ↦ 1) U) {z w : u.domain 0 U}
    (h : u.cover z.val = u.cover w.val) : s.val z = s.val w := by
  obtain ⟨l, hl⟩ := (u.fibres z.val w.val).mp h
  have hw : w = u.shift l z := Subtype.ext hl
  subst hw
  exact ((s.2.2 l z).trans (one_mul _)).symm

/-- The coordinate of a holomorphic function is a cocycle section for the trivial factor.
Source: `MarkedUniformization.holomorphic_iff`, `MarkedUniformization.fibres`. -/
theorem unitValue_mem (u : MarkedUniformization X) {U : Opens (ComplexPoint X)}
    (g : (analyticRing X).obj.obj (op U)) : unitValue u g ∈ u.cocycleSectionsOn (fun _ _ ↦ 1) U := by
  let g' : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) := g
  refine ⟨?_, fun l z ↦ ?_⟩
  · obtain ⟨G, hG, hval⟩ := (u.holomorphic_iff U g'.val).mp g'.2
    refine ⟨fun z ↦ G (z + 0), hG.comp (differentiable_id.add_const 0).differentiableOn
      (fun _ hz ↦ hz), fun z ↦ hval ⟨z.val + 0, z.2⟩⟩
  · have hc : u.cover (z.val + 0) =
        u.cover (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l + 0) :=
      (u.fibres (z.val + 0) (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l + 0)).mpr
        ⟨l, add_right_comm _ _ _⟩
    change g'.val ⟨u.cover (z.val + b5_lattice (Fin u.rank → ℤ) u.filtration l + 0), _⟩ =
      1 * g'.val ⟨u.cover (z.val + 0), z.2⟩
    rw [one_mul]
    exact congrArg g'.val (Subtype.ext hc.symm)

/-- The coordinate map of holomorphic functions on `U`, as an additive map.
Source: definition of `unitValue`. -/
def unitCoordinate (u : MarkedUniformization X) (U : Opens (ComplexPoint X)) :
    (analyticRing X).obj.obj (op U) →+ u.cocycleSectionsOn (fun _ _ ↦ 1) U where
  toFun g := ⟨unitValue u g, unitValue_mem u g⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A point whose image lies in `U` lies in the domain over `U`.
Source: definition of `MarkedUniformization.domain`. -/
theorem domain_mem_of_cover (u : MarkedUniformization X) {U : Opens (ComplexPoint X)}
    {z : b5_V (Fin u.rank → ℤ) u.filtration} (h : u.cover z ∈ U) : z ∈ u.domain 0 U := by
  change u.cover (z + 0) ∈ U
  rwa [add_zero]

/-- The coordinate map is injective: the cover is surjective.
Source: `MarkedUniformization.surjective_cover`. -/
theorem unitCoordinate_injective (u : MarkedUniformization X) (U : Opens (ComplexPoint X)) :
    Function.Injective (unitCoordinate u U) := by
  intro g₁ g₂ h
  let a : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) := g₁
  let b : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) := g₂
  have hab : a = b := by
    refine Subtype.ext (funext fun x ↦ ?_)
    obtain ⟨z, hz⟩ := u.surjective_cover x.val
    have hzU : z ∈ u.domain 0 U := domain_mem_of_cover u (hz ▸ x.2)
    have hp : (⟨u.cover (z + 0), hzU⟩ : U) = x := Subtype.ext ((congrArg u.cover (add_zero z)).trans hz)
    have h' := congrFun (congrArg Subtype.val h) ⟨z, hzU⟩
    change a.val ⟨u.cover (z + 0), hzU⟩ = b.val ⟨u.cover (z + 0), hzU⟩ at h'
    rwa [hp] at h'
  exact hab

/-- The coordinate map is surjective: a lattice-periodic holomorphic function on the cover of `U`
descends to a holomorphic function on `U`.
Source: `MarkedUniformization.holomorphic_iff`, `MarkedUniformization.fibres`. -/
theorem unitCoordinate_surjective (u : MarkedUniformization X) (U : Opens (ComplexPoint X)) :
    Function.Surjective (unitCoordinate u U) := by
  intro s
  let pick : U → u.domain 0 U := fun x ↦
    ⟨(u.surjective_cover x.val).choose,
      domain_mem_of_cover u (((u.surjective_cover x.val).choose_spec).symm ▸ x.2)⟩
  have hpick (x : U) : u.cover (pick x).val = x.val := (u.surjective_cover x.val).choose_spec
  let gfun : U → ℂ := fun x ↦ s.val (pick x)
  obtain ⟨G, hG, hval⟩ := s.2.1
  have hhol : (f4_analytification X).IsHolFun gfun := by
    refine (u.holomorphic_iff U gfun).mpr ⟨G, hG.mono fun z hz ↦ domain_mem_of_cover u hz,
      fun z ↦ ?_⟩
    have hzU : z.val ∈ u.domain 0 U := domain_mem_of_cover u z.2
    have he : s.val (pick ⟨u.cover z.val, z.2⟩) = s.val ⟨z.val, hzU⟩ :=
      unit_section_eq_of_cover_eq u s (hpick _)
    exact he.trans (hval ⟨z.val, hzU⟩)
  let g' : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) := ⟨gfun, hhol⟩
  refine ⟨g', Subtype.ext (funext fun z ↦ ?_)⟩
  change s.val (pick ⟨u.cover (z.val + 0), z.2⟩) = s.val z
  exact unit_section_eq_of_cover_eq u s ((hpick _).trans (congrArg u.cover (add_zero z.val)))

/-- **The structure module has cocycle coordinates for the trivial factor**: a section over `U` goes
to `z ↦ g (u.cover z)` for the holomorphic function `g` it is. Source: Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), §2.1 (the trivial factor gives the trivial bundle), citation not
checked against the text; `MarkedUniformization.holomorphic_iff`. -/
theorem nonempty_hasCocycleCoordinates_unit (u : MarkedUniformization X) :
    Nonempty (HasCocycleCoordinates X (𝟙_ X.left.Modules) u (fun _ _ ↦ 1)) :=
  ⟨{ sections := fun U ↦
        ((SheafOfModules.evaluation (analyticRing X) (op U)).mapIso
          (analytifyUnitIso X)).toLinearEquiv.toAddEquiv.trans
          (AddEquiv.ofBijective (unitCoordinate u U)
            ⟨unitCoordinate_injective u U, unitCoordinate_surjective u U⟩)
     restrict := fun {U V} hVU s z ↦ by
        change unitValue u ((analytifyUnitIso X).hom.val.app (op V)
            (((analytifyModules X).obj (𝟙_ X.left.Modules)).val.map (homOfLE hVU).op s)) z =
          unitValue u ((analytifyUnitIso X).hom.val.app (op U) s) ⟨z.val, hVU z.2⟩
        rw [PresheafOfModules.naturality_apply]
        rfl
     smul := fun U g s z ↦ by
        have hs : ((analytifyUnitIso X).hom.val.app (op U)).hom (g • s) =
            g • ((analytifyUnitIso X).hom.val.app (op U)).hom s :=
          map_smul ((analytifyUnitIso X).hom.val.app (op U)).hom g s
        change unitValue u (((analytifyUnitIso X).hom.val.app (op U)).hom (g • s)) z =
          (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val
            ⟨u.cover (z.val + 0), z.2⟩ *
              unitValue u (((analytifyUnitIso X).hom.val.app (op U)).hom s) z
        rw [hs]
        rfl }⟩

end HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleUnit

#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleUnit.analytifyUnitIso
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleUnit.nonempty_hasCocycleCoordinates_unit
