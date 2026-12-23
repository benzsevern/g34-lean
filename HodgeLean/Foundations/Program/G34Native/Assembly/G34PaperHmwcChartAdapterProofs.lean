module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RelativeOrderLocusInputs
public import HodgeLean.Foundations.Library.Families.WeilModuliU6bProofs
public import HodgeLean.Foundations.Library.Families.ComponentOpens

/-! # Chart-input U6b over `ℂ`, the body

Body of `G34PaperHmwc.weilModel_of_chartObjects` (`G34PaperHmwcChartAdapter.lean`), unit 4 of the W2/W3 table. On
each affine chart of the ordinary model, unit 3 (`exists_finite_affine_weil_representer`, C2a) gives a finite
representer of Weil structures on base changes of the supplied chart object; `exists_chart_representer` records
that application together with the finite presentation of the representer. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Families HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcChartAdapterProofs

open G34PaperModuli G34PaperModuliA2W G34PaperHmwc

local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally g34Delta

/-- Unit 3 on one affine chart of the ordinary model: the C2a representer over `Γ(M, U)`, made a `ℂ`-algebra by the
structure map, is finite and of finite presentation and represents Weil structures on every base change of the
chart object.
Source: G34 v1.5, §2.1, `subsec:moduli` (TeX line 150; checked against source); C2a's
`exists_finite_affine_weil_representer`; Mathlib `AlgebraicGeometry.IsFinite.SpecMap_iff` and
`RingHom.FinitePresentation.of_finiteType`. -/
theorem exists_chart_representer {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n) (U : M.M.affineOpens)
    (X : PolarisedAbelianScheme 8 (g34N + 1) n Γ(M.M, U)) (hX : Theta Γ(M.M, U) X) :
    ∃ (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of Γ(M.M, U)))
      (ptZ : ∀ (T : Type) [CommRing T] (φ : Γ(M.M, U) →+* T)
        (X' : PolarisedAbelianScheme 8 (g34N + 1) n T),
        PolarisedAbelianScheme.IsPullback φ X X' → WeilStructure O star 4 X' →
          SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ),
      IsFinite ζ ∧ LocallyOfFinitePresentation ζ ∧ WeilStructure.Represents O star 4 X ζ ptZ := by
  let _ : Algebra ℂ Γ(M.M, U) := (Spec.preimage (U.2.fromSpec ≫ M.πM)).hom.toAlgebra
  have : Algebra.FiniteType ℂ Γ(M.M, U) := by
    have := M.finitePresentation
    have := WeilModuliU6bCharts.isOpenImmersion_fromSpec U
    have hg : LocallyOfFiniteType (Spec.map (Spec.preimage (U.2.fromSpec ≫ M.πM))) := by
      rw [Spec.map_preimage]; infer_instance
    exact RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hg)
  have : IsNoetherianRing Γ(M.M, U) := Algebra.FiniteType.isNoetherianRing ℂ _
  obtain ⟨B₀, _, _, a, pt, ha, hrep⟩ := exists_finite_affine_weil_representer hn X hX
  refine ⟨Spec (CommRingCat.of B₀), Spec.map (CommRingCat.ofHom a.toRingHom), pt, ?_, ?_, hrep⟩
  · exact (IsFinite.SpecMap_iff _).mpr ha
  · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.FinitePresentation.of_finiteType.mp ha.finiteType)

/-- Unit 4 gluing step: supplied finite, finitely presented chart representers of Weil structures for the chart
objects glue to a Weil fine model over the ordinary model, by the U6b argument after its chart choice (U6a's
transitions, the ported Zariski gluing and the four chart steps of `WeilModuliU6bProofs`).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
Thm. `CerednikDrinfeld.QM.exists_represents_qmStructure_pairs_of_satisfying_isFineModuli_of_qmStructure_of_isUnit_two_of_finiteType`
(adapted to Weil pairs as in `WeilModuliU6bProofs`; checked against source); G34 v1.5, §2.1, `subsec:moduli`
(TeX line 150; checked against source). -/
theorem exists_weilModel_of_chartRepresenters {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    (XU : ∀ U : M.M.affineOpens, PolarisedAbelianScheme 8 (g34N + 1) n Γ(M.M, U))
    (hQU : ∀ U : M.M.affineOpens, Theta Γ(M.M, U) (XU U))
    (hXU : ∀ U : M.M.affineOpens,
      (M.pt Γ(M.M, U) (U.2.fromSpec ≫ M.πM) ⟨XU U, hQU U⟩).1 = U.2.fromSpec)
    (Z : M.M.affineOpens → Scheme.{0}) (ζ : ∀ U : M.M.affineOpens, Z U ⟶ Spec (CommRingCat.of Γ(M.M, U)))
    (ptZ : ∀ (U : M.M.affineOpens) (T : Type) [CommRing T] (φ : Γ(M.M, U) →+* T)
      (X' : PolarisedAbelianScheme 8 (g34N + 1) n T),
      PolarisedAbelianScheme.IsPullback φ (XU U) X' → WeilStructure O star 4 X' →
        SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U))
    (hZfin : ∀ U : M.M.affineOpens, IsFinite (ζ U))
    (hZlfp : ∀ U : M.M.affineOpens, LocallyOfFinitePresentation (ζ U))
    (hrep : ∀ U : M.M.affineOpens, WeilStructure.Represents O star 4 (XU U) (ζ U) (ptZ U)) :
    ∃ K : WeilModel M, ∀ U : M.M.affineOpens,
      ∃ (Z : Scheme.{0}) (ι : Z ⟶ K.K) (ζ : Z ⟶ Spec (CommRingCat.of Γ(M.M, U)))
        (ptZ : ∀ (T : Type) [CommRing T] (φ : Γ(M.M, U) →+* T)
          (X' : PolarisedAbelianScheme 8 (g34N + 1) n T),
          PolarisedAbelianScheme.IsPullback φ (XU U) X' → WeilStructure O star 4 X' →
            SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ),
        IsOpenImmersion ι ∧ IsPullback ι ζ K.forget U.2.fromSpec ∧ IsFinite ζ ∧
          LocallyOfFinitePresentation ζ ∧ WeilStructure.Represents O star 4 (XU U) ζ ptZ := by
  have hn' : IsUnit ((n : ℕ) : ℂ) := G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn
  have hQ := G34HModForgetFrameCarrier.thetaTypeLocally_stable (N := g34N) (n := n) g34Delta
  have hnU : ∀ U : M.M.affineOpens, IsUnit ((n : ℕ) : Γ(M.M, U)) := fun U => by
    have h := hn'.map ((M.πM.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)
    simpa using h
  obtain ⟨ρ, ρ_id, ρ_comp, hsq, hρpt⟩ :=
    WeilModuli.weilStructure_exists_transition_affineOpens O star 4 hn ℂ hn' Theta hQ M.M M.πM M.pt M.fine XU hQU
      hXU Z ζ ptZ (fun U => ⟨hZfin U, hZlfp U⟩) hrep
  obtain ⟨M₁, f, ι, hιopen, hιsq, hιρ, -, hP⟩ :=
    AlgebraicGeometry.Scheme.exists_hom_isPullback_opensInclusion_of_forall_affineOpens_isPullback
      M.M Z (fun U => ζ U ≫ U.2.isoSpec.inv) ρ ρ_id ρ_comp hsq
  have : ∀ U : M.M.affineOpens, IsOpenImmersion (ι U) := hιopen
  have hsq' : ∀ U : M.M.affineOpens, IsPullback (ι U) (ζ U) f U.2.fromSpec := fun U => by
    have h2 : IsPullback (ζ U) (ι U) U.2.fromSpec f := by
      refine IsPullback.of_iso (hιsq U) (Iso.refl _) U.2.isoSpec (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp
      · simp
      · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc U.2.isoSpec U.1.ι).symm
      · simp
    exact h2.flip
  have hsep' : ∀ U V : M.M.affineOpens, IsAffineOpen ((U : M.M.Opens) ⊓ (V : M.M.Opens)) := by
    intro U V
    have := M.separated
    have : IsSeparated (terminal.from M.M) := by
      rw [show terminal.from M.M = M.πM ≫ terminal.from _ from terminal.hom_ext _ _]
      infer_instance
    have : IsAffineHom (pullback.diagonal (terminal.from M.M)) := inferInstance
    exact U.2.inf V.2
  have hcompat : ∀ (U V : M.M.affineOpens) (hVU : (V : M.M.Opens) ≤ (U : M.M.Opens)) (T : Type) [CommRing T]
      (φ : Γ(M.M, V) →+* T) (X' X'' : PolarisedAbelianScheme 8 (g34N + 1) n T)
      (hX' : PolarisedAbelianScheme.IsPullback φ (XU V) X')
      (hX'' : PolarisedAbelianScheme.IsPullback (φ.comp (M.M.presheaf.map (homOfLE hVU).op).hom) (XU U) X'')
      (s' : WeilStructure O star 4 X') (s'' : WeilStructure O star 4 X''), WeilStructure.Iso s' s'' →
      (ptZ V T φ X' hX' s').1 ≫ ι V =
        (ptZ U T (φ.comp (M.M.presheaf.map (homOfLE hVU).op).hom) X'' hX'' s'').1 ≫ ι U := by
    intro U V hVU T _ φ X' X'' hX' hX'' s' s'' h
    rw [← hιρ (show V ≤ U from hVU), ← Category.assoc, hρpt (show V ≤ U from hVU) T φ X' X'' hX' hX'' s' s'' h]
  have hq := fun (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (u : WeilPair O star 4 8 (g34N + 1) n Theta S) =>
    WeilModuliU6bCharts.exists_chartPoint M.fine hQ hsep' f XU hQU hXU ι hsq' ptZ hrep hcompat S s u
  let ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair O star 4 8 (g34N + 1) n Theta S → SchemeHomOver s (f ≫ M.πM) :=
    fun S _ s u => ⟨(hq S s u).choose, by rw [← Category.assoc, (hq S s u).choose_spec.1]; exact (M.pt S s u.1).2⟩
  have hptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (u : WeilPair O star 4 8 (g34N + 1) n Theta S), (ptK S s u).1 ≫ f = (M.pt S s u.1).1 ∧
        ∀ (S' : Type) [CommRing S'] (ψ : S →+* S') (v : Spec (CommRingCat.of S') ⟶ M₁),
          WeilModuliU6bCharts.IsChartAnswer M.pt XU ι ptZ s u S' ψ v →
            Spec.map (CommRingCat.ofHom ψ) ≫ (ptK S s u).1 = v :=
    fun S _ s u => ⟨(hq S s u).choose_spec.1, (hq S s u).choose_spec.2.1⟩
  have hfinf : IsFinite f := by
    have hZL : IsZariskiLocalAtTarget @IsFinite.{0} :=
      @HasAffineProperty.instIsZariskiLocalAtTarget _ _
        IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
    refine hP @IsFinite ?_
    intro U
    have : IsFinite (ζ U) := hZfin U
    infer_instance
  have : QuasiCompact M.πM := M.quasiCompact
  have : LocallyOfFinitePresentation M.πM := M.finitePresentation
  refine ⟨{ K := M₁
            πK := f ≫ M.πM
            ptK := ptK
            fine := ⟨fun S _ s u u' hI => ?_, fun S S' _ _ φ s s' hs u u' hPB => ?_,
              fun S _ s x => ?_, fun S _ s u u' heq => ?_⟩
            noetherian := WeilModuli.noetherianSpace_of_isFinite (πM := M.πM) f
            forget := f
            forget_over := rfl
            finite := hfinf
            forget_point := fun S _ s u => (hptK S s u).1 },
    fun U => ⟨Z U, ι U, ζ U, ptZ U, inferInstance, hsq' U, hZfin U, hZlfp U, hrep U⟩⟩
  · exact WeilModuliU6bProofs.ptK_iso M.fine hQ hsep' f XU hQU hXU ι hsq' ptZ hrep hcompat ptK hptK S s u u' hI
  · exact WeilModuliU6bProofs.ptK_pullback M.fine hQ hsep' f XU hQU hXU ι hsq' ptZ hrep hcompat ptK hptK S S' φ s s'
      hs u u' hPB
  · exact WeilModuliU6bProofs.ptK_surjective hn hnU M.fine hQ hsep' f XU hQU hXU ι hsq' ptZ hrep hcompat ptK hptK S s x
  · exact WeilModuliU6bProofs.ptK_injective hn hnU M.fine hQ f XU hQU hXU ι ptZ hrep ptK hptK S s u u' heq

/-- Unit 4: chart-input U6b over `ℂ`. Given chart objects on the affine opens of the ordinary model whose points are
the chart inclusions, the representers of unit 3 glue to a Weil fine model, finite over the ordinary model, whose
restriction over each chart is that chart's representer.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
Thm. `CerednikDrinfeld.QM.exists_represents_qmStructure_pairs_of_satisfying_isFineModuli_of_qmStructure_of_isUnit_two_of_finiteType`
(adapted to Weil pairs as in `WeilModuliU6bProofs`; checked against source); G34 v1.5, §2.1, `subsec:moduli`
(TeX line 150; checked against source). -/
theorem weilModel_of_chartObjects_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    (XU : ∀ U : M.M.affineOpens, PolarisedAbelianScheme 8 (g34N + 1) n Γ(M.M, U))
    (hQU : ∀ U : M.M.affineOpens, Theta Γ(M.M, U) (XU U))
    (hXU : ∀ U : M.M.affineOpens,
      (M.pt Γ(M.M, U) (U.2.fromSpec ≫ M.πM) ⟨XU U, hQU U⟩).1 = U.2.fromSpec) :
    ∃ K : WeilModel M, ∀ U : M.M.affineOpens,
      ∃ (Z : Scheme.{0}) (ι : Z ⟶ K.K) (ζ : Z ⟶ Spec (CommRingCat.of Γ(M.M, U)))
        (ptZ : ∀ (T : Type) [CommRing T] (φ : Γ(M.M, U) →+* T)
          (X' : PolarisedAbelianScheme 8 (g34N + 1) n T),
          PolarisedAbelianScheme.IsPullback φ (XU U) X' → WeilStructure O star 4 X' →
            SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ),
        IsOpenImmersion ι ∧ IsPullback ι ζ K.forget U.2.fromSpec ∧ IsFinite ζ ∧
          LocallyOfFinitePresentation ζ ∧ WeilStructure.Represents O star 4 (XU U) ζ ptZ := by
  have hZ := fun U : M.M.affineOpens => exists_chart_representer hn M U (XU U) (hQU U)
  choose Z ζ ptZ hZfin hZlfp hrep using hZ
  exact exists_weilModel_of_chartRepresenters hn M XU hQU hXU Z ζ ptZ hZfin hZlfp hrep

#print axioms exists_chart_representer
#print axioms exists_weilModel_of_chartRepresenters
#print axioms weilModel_of_chartObjects_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcChartAdapterProofs

end
