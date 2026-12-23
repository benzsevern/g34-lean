# Correspondence between the printed statements and the Lean statements

Printed text: G34 v1.5 (doi:10.5281/zenodo.23567073). Line numbers are those of its LaTeX source;
`printed/VERSIONS.md` maps them to v1.7. Lean text: commit `81d95349f1` of the author's development repository.

Verdicts: **Matches** (same content), **Differs** (same content in another presentation, or a convention
to be aware of), **Lean is weaker**, **Lean is stronger**.

## Common vocabulary

| Printed item | Lean | Verdict and reason |
| --- | --- | --- |
| Complex abelian variety | `A : Over (Spec ↧ℂ)` with `GrpObj A`, `IsCommMonObj A`, `IsIntegral A.left`, `Smooth A.hom`, `IsProjective A.hom` | Matches: a smooth projective integral commutative group scheme over ℂ. |
| Action of K = ℚ(√−3), Theorems A and B | `W : HodgeBlocks.WeilAction (abelianWeightOneHodgeStructure A) 3` | Differs in presentation: `W.J` is a rational endomorphism of H¹(A, ℚ) with square −3 that preserves the Hodge pieces. An embedding of K in End(A) ⊗ ℚ induces one. The converse, that each such operator comes from End(A) ⊗ ℚ, is classical and is not formalized; it is not needed, since the Lean statements hold for every such operator. |
| Weil type, both embeddings with multiplicity n | `hW : W.IsWeilType` | Matches in cohomology: half of each eigenspace of `W.J` lies in H^{1,0}. |
| Polarization E on H₁(A, ℚ) | `pol : HQ A 2`, `hη` (nondegenerate), `_hPos` or `hPos` (`PolarizationPositive`) | Differs in presentation: a class in H²(A, ℚ), whose alternating form on H¹ polarizes the weight-one Hodge structure. |
| E(ax, y) = E(x, āy) | `hRos : IsRosatiSkew … W.J` | Matches for the generator √−3, which determines the condition for K. |
| Discriminant in ℚˣ/Nm Kˣ | `weilDatumClass … W hη hRos` | Differs in presentation: the determinant class of the Hermitian form on H¹, where the paper uses H₁. Only the split class in dimension eight is used, and the row in Theorem A discusses it. |
| The Weil classes are algebraic | `WeilClassesAlgebraic … W hW` | Matches: the whole rational subspace of Weil classes lies in the ℚ-span of the classes of algebraic cycles. |
| Every Hodge class is algebraic | `∀ p, Hdg^p(Y; ℚ) ≤ algebraicCycleClassSpan Y p` | Matches. |
| The power A^m | `P : AbelianPowerData A Y r` | Matches: `Y` with projections to and inclusions of `r` copies of `A`, as group homomorphisms satisfying the biproduct identities. Lean also allows `r = 0`. |

## Theorem A (printed lines 77–79)

`HodgeLean.Papers.G34.G34TheoremA.g34_theoremA`, whose statement is `G34TheoremAStatement A`
(`HodgeLean/Papers/SkeletonG34Defs.lean`).

| Printed | Lean | Verdict and reason |
| --- | --- | --- |
| Every polarized abelian eightfold of Weil type for K | all `A`, `W`, `hW`, `pol`, `hη`, `hRos`, `_hPos`, and `_hDim : dim A.left = 8` | Matches. The quantifier covers every member, not only those of the constructed family. |
| Split discriminant | `_hDisc : weilDatumClass … = 1` | Matches: for n = 4 the printed split class is (−1)⁴ = 1. Passing from H₁ to H¹ replaces the determinant by its inverse up to factors that are norms in even dimension, so the class 1 is preserved. This last comparison is made on paper, not in Lean. |
| The Weil classes are algebraic | `WeilClassesAlgebraic … W hW` | Matches. |

## Theorem B (printed lines 81–83)

`HodgeLean.Papers.G34.G34TheoremB.g34_theoremB`, whose statement is `G34TheoremBStatement A`.

| Printed | Lean | Verdict and reason |
| --- | --- | --- |
| Every polarized abelian sixfold of Weil type for K | as in Theorem A, with `_hDim : dim A.left = 6` | Matches. |
| Of any discriminant | no hypothesis on `weilDatumClass` | Matches. |
| The Weil classes are algebraic | `WeilClassesAlgebraic … W hW` | Matches. |

## Theorem C (printed lines 85–87)

`HodgeLean.Papers.G34.G34TheoremC.g34_theoremC_group` states the condition on the Hodge group as printed.
`HodgeLean.Papers.G34.G34TheoremC.g34_theoremC` states it on Lie algebras; the first follows from the second.

| Printed | Lean | Verdict and reason |
| --- | --- | --- |
| A sixfold as in Theorem B | `θ : L →ₐ[ℚ] AbelianEnd0 A`, `u` with `u² = −3` and `ℚ[u] = L`, `pol`, `hη`, `hRos`, `hPos`, `hDim` | Matches. Here K acts through End(A) ⊗ ℚ, as printed. Weil type is not a separate hypothesis; the proof obtains it from the condition on the Hodge group. |
| The Hodge group is SU_H | `hHg : g2_HodgeGroupEqGk …` in `g34_theoremC_group` | Matches: an equality of algebraic groups. |
| The same condition on Lie algebras | `hGk : HodgeLieIsGk …` in `g34_theoremC` | Differs: an equality of complex Lie algebras. The left side is the complexified Hodge Lie algebra, defined as the smallest rational Lie algebra whose complexification contains the grading operator. The right side is the Lie algebra of operators that commute with K, are skew for the polarization and satisfy the trace conditions defining the special unitary algebra. `g2_pw_hodgeLieIsGk` derives it from the equality of groups. |
| Every Hodge class on every power is algebraic | all `r`, `Y`, `P`, `p` | Matches, with `r = 0` included. |

The sentence after Theorem C, that it holds outside a countable union of proper closed subvarieties of the
moduli space, is **not formalized**. Theorem 11.2 (`thm:powers`, lines 614–616) is
formalized as `HodgeLean.Foundations.Program.G32Native.h11s_g34_theorem112_group`, with no restriction on
the dimension but for K = ℚ(√−3) only; the printed theorem allows any imaginary quadratic field K.

## Corollary on abelian sixfolds of type III (`cor:typeIII`, printed lines 632–640)

`HodgeLean.Papers.G34.g34_cor_typeIII`.

| Printed | Lean | Verdict and reason |
| --- | --- | --- |
| D a totally definite quaternion algebra over ℚ | `D = ℍ[ℚ, a, 0, c]` with `ha : a < 0`, `hc : c < 0` | Matches: every such algebra has a presentation of this form. |
| D contains ℚ(√−3); equivalently each finite ramified prime is 3 or ≡ 2 mod 3 | `hD`: −3 is not a square in ℚ_p at each prime p where D ramifies | Matches. `quaternion_embeds_quadratic_iff` proves the equivalence with the embedding. |
| A polarized abelian sixfold with an action of an order of D, of PEL type | `rho : D →ₐ[ℚ] AbelianEnd0 A`, `hdim`, `pol`, `hpol`, `hpos`, and `hadj` | Matches for a single member: `hadj` says the adjoint of the action of d is the action of its quaternion conjugate. The order itself does not appear, only its rational span. |
| A family over a connected Shimura variety, whose general member has endomorphism algebra D | none | Differs: the family and its moduli space are outside the statement. |
| A member whose Hodge group is the generic Hodge group of the family | `hGroup`: the Hodge group equals `pelGenericGroup` | Differs, by convention: the generic group is taken to be the Zariski identity component of the group of D-linear isometries of the polarization. That this is the generic Hodge group of the printed family is Abdulali's description (§4 of the cited paper) and is not formalized. |
| Every Hodge class on every power is algebraic | all `Y`, `r`, `power`, `p` | Matches, with `r = 0` included. |

`typeIII_generic_member_exists` proves that the hypothesis `hGroup` is met: there is a polarized abelian
sixfold with endomorphism algebra (−3, b), b < 0, whose Hodge group equals this group.
`typeIII_generic_member_corollary_check` (`TypeIIIGenericMemberOpenChecks.lean`) applies `g34_cor_typeIII` to that
sixfold with no hypotheses left, so all the assumptions of the corollary hold together on an actual example.

## Where the formal proof departs from the printed proof

The theorem statements are compared above. This section lists the places where the Lean proof takes a
different route from the printed proof of v1.5, and the printed statements that have no Lean theorem.
Labels are those of the TeX source.

**Different route**

- `thm:transfer`, Theorem A: the paper has a general transfer theorem for a dominant component of a Hurwitz space. Lean treats the G34 case only: an explicit marked family of covers over a 17-dimensional slit patch, whose period map has an image with interior in the period domain. (`markedPrintedGeometricPrymFamily`, `G34TopOfOpenUnread.g34_actual_theoremA_of_open''`)
- `lem:locus`: the paper uses relative Hilbert schemes, resolves their components and cites Voisin for local constancy of fibre classes. Lean also uses Hilbert schemes and resolutions, but has its own argument for local constancy, works with finite sums of effective classes, and fixes explicit marked fibre isomorphisms. (`exists_paperHilbertSpaces`, `fibreGysin_of_flat_smoothBase`, `weilAlgLocusSpreading`)
- `subsec:moduli`: the paper cites van Geemen for the moduli space. Lean states the needed properties as a structure and constructs a space with them at level three, over the lattice of the family with its ℤ[√−3]-action, which need not be stable under the maximal order. (`AlgebraicModuliCarrier`, `hmwc_feeds_w4`)
- `thm:brauer`: the paper states a criterion for a general group. Lean has the general Brauer induction step, and applies it to the printed character to get a signed identity on the marked Jacobian; the terms come from an existence statement and are not listed. (`supplier_brauer_decomposition_aux`, `Prop46.signedIdentity`)
- `lem:schoen`, `lem:schoenR`: the paper quotes Schoen's Theorem 2.0 and Corollary 3.1 and replaces one step. Lean carries out the construction for the supplier curves: the tower of blow-ups and normalizations, the comparison of classes on it, and the resulting algebraic classes. (`SupplierCyclicChartTower`, `supplier_cyc_algebraic_of_units`, `Prop46.markedSchoenInput_holds`)
- `prop:supply`, Step 1: the paper compares characters of the centralizer of G in the symplectic group. Lean does not form that group; it checks invariance under Milne's Lefschetz group directly, from the determinant weights. (`Prop46.balancedWeights`, `Prop46.canonical_coupledModel_fixed`)
- `prop:supply`, Step 2: the paper passes to the factor by an idempotent. Lean uses the closed immersion of the factor in the Jacobian and Poincaré reducibility. (`Prop46.milneHeadInc`, `AbelianQuotient.subvariety_retraction`)
- `cor:everymember`: used in Lean only for the members over the slit patch. (`TheoremAWitness.theoremA_hCor47_holds`)
- `lem:localmon`: the paper uses admissible covers. Lean computes the monodromy from an explicit plumbing family of marked covers. (`markedPlumbingTransportedFamily`)
- `lem:hodgetate`, `lem:tangentspan`, `prop:boundary`: the paper has a criterion for a general group and branch tuple. Lean verifies the conditions for the G34 matrices only, and obtains the open set from the period map of the marked family on a punctured polydisc, through a polydisc extension of Schmid type. (`g34b_h1`, `g34b_h3`, `schmid_polydisc_extension_aux`, `g34b_tangent_surjective_deposited`)
- `prop:compensation`, Theorem B: the paper treats every imaginary quadratic K and n ≥ 4. Lean treats K = ℚ(√−3), from eightfolds to sixfolds. (`g34f_theoremB_of_theoremA`)
- `lem:sl`, `thm:powers`: the paper uses invariants of the group SL. Lean uses invariants of its Lie algebra, obtained from Schur–Weyl theory, and passes from the Hodge group to its Lie algebra. The result is for K = ℚ(√−3). (`skeltt_invariants`, `g2_pw_hodgeLieIsGk`, `h11s_g34_theorem112`)
- `cor:typeIII`: the paper quotes Abdulali. Lean carries out the argument, including the change of quaternion presentation, for one sixfold whose Hodge group is the stated group. It also shows that such sixfolds exist, which the paper does not state. (`g34_cor_typeIII`, `typeIII_generic_member_exists`)

**Printed, with no Lean theorem**

- The remark after Theorem C on very general members of the family.
- `rem:witness`: the explicit identity with 84 suppliers is written down as a proposition only (`G34SupplierIdentityStatement`); no theorem establishes it and Theorem A does not use it.
- `rem:reflection` and `rem:boundary`: no Lean counterpart was found.
- The general forms of `thm:transfer`, `prop:boundary` and `prop:compensation` described above.
- The type III discriminant example: only its arithmetic is checked, not the corresponding sixfolds.

**Limits of this comparison.** Statements and main declarations were compared. The inside of the tower built
for `lem:schoen` was not matched line by line with the printed sheaf argument, and `ex:supplier` was not
compared.
