module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedDefs
public import HodgeLean.Foundations.Program.PrymSelectedRealizationProofsInterfaces
public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedTorus
public import HodgeLean.Foundations.Motives.CorrespondenceHomPullbackSheafComparison

/-! # HMWC unit P8a, first half: the universal generator and its transport (filled)

The split of P8a (`exists_transportedGenerator_aux`):
- `weilMarkedTorus_exists_generator`: on any `weil_marked_torus`, the Weil operator `W.J` is the degree-one
  pull-back of an algebraic endomorphism (the transported lattice map preserves the Hodge filtration,
  `b63g_modelMap_filtration`, and `g32x_exists_end_of_filtration` realizes it).
- `exists_universalGenerator`: the same on the universal fibre `((F).univ m).X` (it is a `weil_marked_torus`,
  `boundary_g34_universalFamily_fibres`), with the pull-back written as `CupProductOfNatural.sheafPullbackLinear`
  (`homPullback_eq_sheafPullback`).
- `transportedPoint_conj`: the transport by `e` of the conjugate `e.hom ≫ u ≫ e.inv` acts on points as `u`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedGenerator

local notation "B" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- On a marked torus with a retained quadratic lattice action `J`, the Weil operator `W.J` is the degree-one
pull-back of an algebraic endomorphism. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
§1.2 (rational representation of a homomorphism) and Theorem 4.5.1 (citation not checked against the text);
`g32x_exists_end_of_filtration`, `b63g_modelMap_filtration`. -/
theorem weilMarkedTorus_exists_generator (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (P : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hP : b2_IsWeightOne Λ P)
    (E : LinearMap.BilinForm ℤ Λ) (hE : b2_IsRiemannForm Λ P E)
    (J : Λ →+ Λ) (hJ : ∀ x, J (J x) = (-3 : ℤ) • x)
    (hJP : P ≤ P.comap (b2_cplxMap J)) :
    ∃ f : AbelianEnd (weil_marked_torus Λ P hP E hE J hJ hJP).X,
      homPullback f.hom 1 = (weil_marked_torus Λ P hP E hE J hJ hJP).W.J :=
  @g32x_exists_end_of_filtration (weil_marked_torus Λ P hP E hE J hJ hJP).X
    (weil_marked_torus Λ P hP E hE J hJ hJP).grp (weil_marked_torus Λ P hP E hE J hJ hJP).comm
    (weil_marked_torus Λ P hP E hE J hJ hJP).integral (weil_marked_torus Λ P hP E hE J hJ hJP).smooth
    (weil_marked_torus Λ P hP E hE J hJ hJP).projective
    (b63g_modelMap Λ P hP E hE J) (b63g_modelMap_filtration Λ P hP E hE J hJP)

/-- The universal generator: on the universal fibre at `m`, the Weil operator `W.J` is the degree-one pull-back,
on constant-sheaf cohomology, of an algebraic group endomorphism. Source: G34 v1.5, Definition 2.1
(def:weiltype, TeX lines 139–141) and §2.1 (subsec:moduli, TeX lines 149–150; checked against source);
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.2 (citation not checked against the text);
`weilMarkedTorus_exists_generator`, `homPullback_eq_sheafPullback`. -/
theorem exists_universalGenerator (m : B) :
    ∃ u : AbelianEnd (boundary_g34_universalFamily.univ m).X,
      CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap u.hom)) 1 =
        (boundary_g34_universalFamily.univ m).W.J := by
  have hex : ∃ u : AbelianEnd (boundary_g34_universalFamily.univ m).X,
      homPullback u.hom 1 = (boundary_g34_universalFamily.univ m).W.J := by
    rw [boundary_g34_universalFamily_fibres]
    exact weilMarkedTorus_exists_generator _ _ _ _ _ _ _ _
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, LinearMap.ext fun x ↦ ?_⟩
  exact (CupProductOfNatural.sheafPullbackLinear_apply _ 1 x).trans
    ((Motives.homPullback_eq_sheafPullback u.hom 1 x).symm.trans (congrArg (fun g ↦ g x) hu))

/-- The transport by an isomorphism `e` of the conjugate `e.hom ≫ u ≫ e.inv` acts on points as `u`.
Source: `Point.map` of a composite (Category.assoc, `Iso.inv_hom_id`). -/
theorem transportedPoint_conj {X Y : Over CSpec} (e : X ≅ Y) (u : Y ⟶ Y)
    (hj : Continuous (Point.map (e.hom ≫ u ≫ e.inv))) :
    (Point.continuousMap e.hom).comp
        ((⟨Point.map (e.hom ≫ u ≫ e.inv), hj⟩ : C(ComplexPoint X, ComplexPoint X)).comp
          (Point.continuousMap e.inv)) = Point.continuousMap u :=
  ContinuousMap.ext fun z ↦ by
    change ((z ≫ e.inv) ≫ e.hom ≫ u ≫ e.inv) ≫ e.hom = z ≫ u
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

#print axioms weilMarkedTorus_exists_generator
#print axioms exists_universalGenerator
#print axioms transportedPoint_conj

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedGenerator
