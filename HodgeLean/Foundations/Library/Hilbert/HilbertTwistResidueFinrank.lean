module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensor
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationChecks

/-! # Step 3 of the uniform Hilbert degree from unit 5

Implication from residue-fibre data to the residue fibre of the pushforward for the twisted
Hilbert sheaf: for a closed subscheme `J` of `ℙⁿ_T`, flat over an affine locally Noetherian
test base `T`, vanishing of the first Čech cohomology of the fibre restriction `Fy` over
`Spec κ(y)` on every cover, and `dim Γ(Fy) = k`, at every point `y`, imply that the residue
fibre `Γ(Spec κ(y), (T.fromSpecResidueField y)^* (p_* F))` of the pushforward of
`F = i_* i^* pr₁^* 𝒪(d)` has dimension `k` over `κ(y)`, at every point `y`.

`hilbertTwistRestriction_residue_finrank_from_fibres` has the statement of step 3 of
`uniformHilbertTwistKernelDegree`, copied binder for binder, under a new name.
Its body is assembled: unit 1 (`hilbertFamily_projective_noetherian`,
`hilbertTwistRestriction_flatSections`) supplies the hypotheses of unit 5, unit 5's
`pushforward_isQuasicoherent_of_qcqs` and main's `pushforwardBaseChangeMap_affineChartTensor`
identify the residue fibre with `Γ(Spec κ(y), ⊤) ⊗ Γ(T, p_* F)`, the consumer's own fibres
(`productMap_isPullback`) with unit 2b (`hilbertTwistRestriction_residue_iso`) are the family
of fibres of unit 5, and `residueFibre_sections_finrank_of_fibre_H1` concludes. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap productMap_isPullback)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Step 3 of the uniform degree, from unit 5: the residue fibre of the pushed-forward twisted
structure sheaf has the dimension of the fibre's sections when the fibres have no first Čech
cohomology.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm. 12.11(a)-(b)
and Prop. 8.5; Mumford, Abelian Varieties, Tata Inst. Fund. Res. Stud. Math. 5, Oxford Univ.
Press, 2nd ed. 1974, §5, Corollary 3; Nitsure, Construction of Hilbert and Quot Schemes,
arXiv:math/0504590v1, §3, Theorem 3.7(3) with `i = 1`, `d = 0`. -/
theorem hilbertTwistRestriction_residue_finrank_from_fibres (n d k : ℕ)
    (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (hfib : ∀ y : T.left,
      let Ty := Over.mk (T.left.fromSpecResidueField y ≫ T.hom)
      let fy : Ty ⟶ T := Over.homMk (T.left.fromSpecResidueField y) rfl
      let Jy := J.comap (productMap (degreeProjectiveSpace n) fy)
      let py := pullback.snd (degreeProjectiveSpace n).hom Ty.hom
      let qy := hilbertTwistRestriction Jy (projectiveDegreeTwist n d)
      let Fy := (Scheme.Modules.pushforward Jy.subschemeι).obj
        ((Scheme.Modules.pullback Jy.subschemeι).obj
          ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom Ty.hom)).obj
            (projectiveDegreeTwist n d)))
      (∀ (K : (pullback (degreeProjectiveSpace n).hom Ty.hom).OrderedAffineCover) (i : ℕ),
        Subsingleton ((toOModulePresheaf (R := T.left.residueField y) py Fy).HSucc K i)) ∧
      Module.finrank Γ(Ty.left, ⊤) Γ((Scheme.Modules.pushforward py).obj Fy, ⊤) = k) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    ∀ y : T.left, Module.finrank (Γ(Spec (T.left.residueField y), ⊤))
      Γ((Scheme.Modules.pullback (T.left.fromSpecResidueField y)).obj
        ((Scheme.Modules.pushforward p).obj
          ((Scheme.Modules.pushforward J.subschemeι).obj
            ((Scheme.Modules.pullback J.subschemeι).obj
              ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
                (projectiveDegreeTwist n d))))), ⊤) = k := by
  intro p y
  obtain ⟨hR, hproj⟩ := hilbertFamily_projective_noetherian n T
  obtain ⟨-, ⟨hFq, hFf, hFflat⟩⟩ := hilbertTwistRestriction_flatSections n d T J hflat
  haveI := hR
  haveI := hproj
  haveI := hFq
  haveI := hFf
  haveI : IsProjective (degreeProjectiveSpace n).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  haveI : IsProjective p :=
    HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  haveI : IsProper p := IsProjective.isProper
  have hqc := pushforward_isQuasicoherent_of_qcqs p
    ((Scheme.Modules.pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback J.subschemeι).obj
        ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
          (projectiveDegreeTwist n d))))
  obtain ⟨e, -, -⟩ := HodgeLean.Foundations.Library.BaseChange.pushforwardBaseChangeMap_affineChartTensor
    p (pullback.snd p (T.left.fromSpecResidueField y)) (pullback.fst p (T.left.fromSpecResidueField y))
    (T.left.fromSpecResidueField y) pullback.condition.symm _ hqc
    ⟨⊤, isAffineOpen_top T.left⟩ ⟨⊤, isAffineOpen_top _⟩ le_top
  refine e.finrank_eq.symm.trans ((residueFibre_sections_finrank_of_fibre_H1 (S := T.left) p _
    hFflat
    (fun y => pullback (degreeProjectiveSpace n).hom
      (Over.mk (T.left.fromSpecResidueField y ≫ T.hom)).hom)
    (fun y => pullback.snd (degreeProjectiveSpace n).hom
      (Over.mk (T.left.fromSpecResidueField y ≫ T.hom)).hom)
    (fun y => productMap (degreeProjectiveSpace n)
      (Over.homMk (T.left.fromSpecResidueField y) rfl :
        Over.mk (T.left.fromSpecResidueField y ≫ T.hom) ⟶ T))
    (fun y => productMap_isPullback (degreeProjectiveSpace n) _)
    (fun y => (Scheme.Modules.pushforward
        (J.comap (productMap (degreeProjectiveSpace n)
          (Over.homMk (T.left.fromSpecResidueField y) rfl :
            Over.mk (T.left.fromSpecResidueField y ≫ T.hom) ⟶ T))).subschemeι).obj
      ((Scheme.Modules.pullback
        (J.comap (productMap (degreeProjectiveSpace n)
          (Over.homMk (T.left.fromSpecResidueField y) rfl :
            Over.mk (T.left.fromSpecResidueField y ≫ T.hom) ⟶ T))).subschemeι).obj
        ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom
          (Over.mk (T.left.fromSpecResidueField y ≫ T.hom)).hom)).obj
            (projectiveDegreeTwist n d))))
    (fun y => by
      obtain ⟨-, ι, -⟩ := hilbertTwistRestriction_residue_iso n d T J hflat y
      exact ⟨ι⟩)
    (fun y K => (hfib y).1 K 0) y).trans (hfib y).2)

#print axioms hilbertTwistRestriction_residue_finrank_from_fibres

end HodgeLean.Foundations.Library.Hilbert
