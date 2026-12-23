module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4a

@[expose] public section

/-! # Fibres of a family over a complex point of a base: objects

For a morphism `h : Z ⟶ S` and a complex point `s : Spec ℂ ⟶ S` that is a section of the structure
map `qS : S ⟶ Spec ℂ`, the fibre is `pullback h s`, with structure map `pullback.fst h s ≫ q`. For
`i : K ⟶ Z` over `S`, `flatFibreMap i h hK hiK s` is the induced map of fibres `K_s ⟶ Z_s`; over the
line and its rational points it is `a3b4a_fibreMap`. The lemmas here supply the finiteness
instances (locally of finite type, quasi-compact, separated, Noetherian) that the normalized cycle
class predicate `a3b4_IsCycleClass` and the image cycle `a3b3_imageCycle` need on fibres and on
open subschemes. No definition here chooses a witness from an open theorem.
-/

noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert
open CategoryTheory Limits AlgebraicGeometry HodgeLean.Adapters

/-- A complex point that is a section of the structure map is locally of finite type.
Source: Mathlib, `AlgebraicGeometry.locallyOfFiniteType_of_comp`; Stacks Project, Tag 01T8. -/
theorem flatFibre_point_locallyOfFiniteType {S : Scheme.{0}}
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) (s : Spec (CommRingCat.of ℂ) ⟶ S)
    (hs : s ≫ qS = 𝟙 _) : LocallyOfFiniteType s := by
  haveI : LocallyOfFiniteType (s ≫ qS) := by rw [hs]; infer_instance
  exact locallyOfFiniteType_of_comp s qS

example {S : Scheme.{0}} (qS : S ⟶ Spec (CommRingCat.of ℂ)) (s : Spec (CommRingCat.of ℂ) ⟶ S)
    (hs : s ≫ qS = 𝟙 _) : LocallyOfFiniteType s :=
  flatFibre_point_locallyOfFiniteType qS s hs

/-- Every morphism out of the one-point scheme `Spec ℂ` is quasi-compact.
Source: Mathlib, `AlgebraicGeometry.QuasiCompact` and `Set.Subsingleton.isCompact`. -/
theorem flatFibre_point_quasiCompact {S : Scheme.{0}} (s : Spec (CommRingCat.of ℂ) ⟶ S) :
    QuasiCompact s :=
  ⟨fun _ _ _ => Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton⟩

example {S : Scheme.{0}} (s : Spec (CommRingCat.of ℂ) ⟶ S) : QuasiCompact s :=
  flatFibre_point_quasiCompact s

/-- A section of the structure map is a monomorphism, hence separated.
Source: Mathlib, `AlgebraicGeometry.isSeparated_of_mono`; Stacks Project, Tag 01KU. -/
theorem flatFibre_point_isSeparated {S : Scheme.{0}}
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) (s : Spec (CommRingCat.of ℂ) ⟶ S)
    (hs : s ≫ qS = 𝟙 _) : IsSeparated s := by
  haveI : Mono s := mono_of_mono_fac hs
  infer_instance

example {S : Scheme.{0}} (qS : S ⟶ Spec (CommRingCat.of ℂ)) (s : Spec (CommRingCat.of ℂ) ⟶ S)
    (hs : s ≫ qS = 𝟙 _) : IsSeparated s :=
  flatFibre_point_isSeparated qS s hs

/-- The fibre of a Noetherian scheme over a complex point of the base is Noetherian.
Source: Mathlib, `LocallyOfFiniteType.isLocallyNoetherian` and `quasiCompact_iff_compactSpace`;
Hartshorne, *Algebraic Geometry* (1977), II, Exercise 3.13. -/
theorem flatFibre_isNoetherian {Z S : Scheme.{0}} [IsNoetherian Z] (h : Z ⟶ S)
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) (s : Spec (CommRingCat.of ℂ) ⟶ S)
    (hs : s ≫ qS = 𝟙 _) : IsNoetherian (pullback h s : Scheme.{0}) :=
  haveI := flatFibre_point_locallyOfFiniteType qS s hs
  haveI := flatFibre_point_quasiCompact s
  haveI : IsLocallyNoetherian (pullback h s : Scheme.{0}) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst h s)
  haveI : CompactSpace (pullback h s : Scheme.{0}) :=
    (quasiCompact_iff_compactSpace (pullback.fst h s)).1 inferInstance
  { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }

example {Z S : Scheme.{0}} [IsNoetherian Z] (h : Z ⟶ S) (qS : S ⟶ Spec (CommRingCat.of ℂ))
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    IsNoetherian (pullback h s : Scheme.{0}) :=
  flatFibre_isNoetherian h qS s hs

/-- An open subscheme of a Noetherian scheme is Noetherian.
Source: Mathlib, `NoetherianSpace.isCompact` and the instance `IsLocallyNoetherian U`;
Hartshorne, *Algebraic Geometry* (1977), II, Exercise 3.13. -/
theorem flatFibre_open_isNoetherian {Z : Scheme.{0}} [IsNoetherian Z] (U : Z.Opens) :
    IsNoetherian (U : Scheme.{0}) :=
  haveI : CompactSpace (U : Scheme.{0}) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set Z))
  { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }

example {Z : Scheme.{0}} [IsNoetherian Z] (U : Z.Opens) : IsNoetherian (U : Scheme.{0}) :=
  flatFibre_open_isNoetherian U

/-- The map of fibres over a complex point `s` of the base induced by a morphism `i : K ⟶ Z` over
the base.
Source: Fulton, *Intersection Theory*, second edition (1998), §§1.7 and 10.1 (the fibre
`K_s = K ×_S s` of a family). -/
def flatFibreMap {K Z S : Scheme.{0}} (i : K ⟶ Z) (h : Z ⟶ S) (hK : K ⟶ S) (hiK : i ≫ h = hK)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) : pullback hK s ⟶ pullback h s :=
  pullback.map hK s h s i (𝟙 _) (𝟙 _) (by rw [hiK, Category.comp_id])
    (by rw [Category.id_comp, Category.comp_id])

/-- Over the line and its rational points the fibre map is `a3b4a_fibreMap`.
Source: definitions. -/
example {K Z : Scheme.{0}} (i : K ⟶ Z) (h : Z ⟶ a3b2_line ℂ) (hK : K ⟶ a3b2_line ℂ)
    (hiK : i ≫ h = hK) (s : ℂ) :
    flatFibreMap i h hK hiK (a3b2_point ℂ s) = a3b4a_fibreMap i h hK hiK s := rfl

end HodgeLean.Foundations.Library.Hilbert
