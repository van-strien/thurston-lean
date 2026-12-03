# thurston-lean

> **Paper:** S. van Strien, *Entire, meromorphic and rational Thurston maps: existence and uniqueness of realizations* — [hexagon:2612.00333v1](https://hexagonmath.org/2612.00333v1)
>
> **Interactive Proof Verification Map:** [huggingface.co/spaces/van-strien/thurston-proof-map](https://huggingface.co/spaces/van-strien/thurston-proof-map) — start here to browse all 58 results, trace the full dependency graph, inspect Lean 4 coverage alongside AI referee notes, and check all 54 references.
>
> **Companion Lean 4 & Ledger Mirror:** [huggingface.co/datasets/van-strien/thurston-lean](https://huggingface.co/datasets/van-strien/thurston-lean)

Companion Lean 4 formalizations, audit ledger, and static Proof Verification Map pipeline
(`tools/space/`, `ledger/`) by Daniel van Strien for S. van Strien, *Entire, meromorphic and
rational Thurston maps: existence and uniqueness of realizations* (version 22, 3 December 2026).

## Verification scope and AI use

The Lean 4 formalizations, multi-model AI refereeing and citation-checking pipeline, and
interactive Proof Verification Map were built by Daniel van Strien using AI coding and proving
agents. Results in this repository and the companion Space fall into three distinct tiers:

1. **Machine-checked in Lean 4 + Mathlib (`Thurston/Core/`):** 18 standalone combinatorial,
   linear-algebraic, metric, measure-theoretic, analytic, and counterexample modules. Although AI
   agents drafted the proof scripts, every audited theorem is independently checked by the Lean 4
   kernel with only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Machine-checked from explicit interfaces (`Thurston/Conditional/`):** Theorem 2.1 (`l:record`)
   and the Matrix Lemma (`l:matrix`), verified by the Lean 4 kernel conditional on explicitly stated
   Teichmüller and covering hypotheses.
3. **AI-reviewed (not formalized in Lean):** The remaining geometric and analytic arguments—and the
   manuscript as a whole—are **not** formalized end to end in Lean 4. Parallel multi-model AI
   referee passes (Gemini, alongside open-weights models
   [`moonshotai/Kimi-K3.1-Pro`](https://huggingface.co/moonshotai/Kimi-K3.1-Pro),
   [`deepseek-ai/DeepSeek-V4.1-Flash`](https://huggingface.co/deepseek-ai/DeepSeek-V4.1-Flash), and
   [`zai-org/GLM-5.3`](https://huggingface.co/zai-org/GLM-5.3) run via
   [Hugging Face Inference Providers](https://huggingface.co/docs/inference-providers)) and
   citation checks are provided as an audit aid, not a proof certificate or substitute for human
   mathematical verification.

## Layout

The Lean library is organized into two layers according to what each theorem assumes:

### 1. `Thurston/Core/` — Pure Mathlib (zero extra axioms, no external interfaces)

18 standalone modules proved directly from Lean 4 + Mathlib:

| File | Manuscript (v22) | Main theorems |
| --- | --- | --- |
| `Thurston/Core/HilbertQuadraticDecay.lean` | Lemma 5.1 (`l:hilbert`) | `lemma_5_1`, `lemma_5_1_core` |
| `Thurston/Core/TransportL1Convergence.lean` | Prop 5.2 (`l:transport`), Lemma 12.8 (`lem:ep-mixed`), `eq:omega` | `ep_hilbert_decay`, `transport_L1_error_le`, `transport_L1_tendsto_zero`, `pushforward_ratio_tendsto_one_of_error`, `acModulus_tendsto_zero` |
| `Thurston/Core/LevyCycleChains.lean` | Lemma 4.5 (`lem:chain`) | `chain_has_levy_cycle_of_deg_one_block`, `chain_prod_deg_ge_two_pow` |
| `Thurston/Core/IterateMatrix.lean` | Lemma 4.3 (`lem:iterate`) | `pow_thurstonMatrix_eq_sum_chains`, `iterate_matrix_eq_sum_lifts` |
| `Thurston/Core/LevyObstruction.lean` | Lemma 4.4 (`lem:levy-obstruction`) | `levy_stable_multicurve_exists`, `spectralRadius_ge_one_of_pow_diag_ge_one`, `levy_obstruction` |
| `Thurston/Core/VerticalCylinderObstruction.lean` | Prop 4.9 (`p:vertical-gen`), Prop 4.10 (`l:cylinder-levy`) | `vertical_cylinder_double_cover_tsum_ge`, `tendsto_pow_zero_of_spectralRadius_lt_one`, `vertical_cylinder_obstruction`, `cylinder_gives_levy_cycle` |
| `Thurston/Core/BoundedOrbitFixedPoint.lean` | Prop 2.9 (`prop:reduction`) | `cauchySeq_of_step_contraction`, `prop_reduction_bounded_orbit`, `unbounded_orbit_of_no_fixedPoint`, `properSpace_strict_contraction_bounded_orbit` |
| `Thurston/Core/RiemannHurwitzPoles.lean` | Lemma 7.10 (`cor:poles`), Lemma 2.3 (`lem:saturation`) | `cor_poles_lower_bound`, `cor_poles_equality_rigidity`, `lem_saturation_counting`, `lem_saturation_uniform_bound` |
| `Thurston/Core/RationalComponentTree.lean` | Theorem 7.11 (`thm:rat-components`, combinatorial core) | `card_nonflat_le`, `rat_components_j_star_bound`, `no_node_pole_at_depth_ge_r`, `flat_step_unramified_at_node`, `no_flat_run_with_node`, `thm_rat_components_combinatorial` |
| `Thurston/Core/FiniteCoverSelection.lean` | Lemma 6.1 (`l:finitecover`, core engines) | `exists_sheet_density_gt_of_bounded_fiber`, `fiber_alignment_defect_le_tsum`, `orbit_finite_and_card_le_of_mass_bound`, `subgroup_ne_top_of_finite_orbit_of_infinite_transitive` |
| `Thurston/Core/AnnulusLaurentDecay.lean` | Prop 7.2 (`l:cylinder-mass`, analytic estimates) | `simple_pole_ball_integral_eq`, `simple_pole_disk_integral_le`, `laurent_tail_bound`, `laurent_band_mass_error_le`, `middle_third_const_mode_bounds` |
| `Thurston/Core/PersistenceContradiction.lean` | Section 8 (`sec:persistence`) & `eq:modulus` | `rayModulus_exists_hitting_time`, `tendsto_coverage_of_sequential`, `persistence_contradiction`, `persistence_contradiction_rayModulus_of_sequential` |
| `Thurston/Core/HyperbolicAnnulusArea.lean` | Lemma 9.1 (`l:hyparea`) | `annulus_mod_mul_sq_le_area`, `hyparea_sum_le` |
| `Thurston/Core/PerronObstructionBounds.lean` | Prop 9.2 (`p:necessity-obstruction`), Prop 12.2 (`prop:ep-matrix`) | `necessity_no_obstruction`, `ep_matrix_entries_bounded`, `ep_matrix_eig_le_one` |
| `Thurston/Core/PushforwardHolomorphic.lean` | Lemma 2.A (`l:pushforward`, holomorphy) | `pushHolomorphic` |
| `Thurston/Core/CoveringAreaPushforward.lean` | Lemma 2.A (`l:pushforward`, area & `L¹` push-forward) | `exists_sheetedCover_of_isCoveringMapOn`, `areaFormula_of_isCoveringMapOn`, `pushContraction_of_isCoveringMapOn`, `pushCoeff_norm_lt_of_isCoveringMapOn` |
| `Thurston/Core/HyperbolicCircumcenter.lean` | Theorem 12.1 (`thm:ep-qr` Part 2, circumcenter & measurability) | `circumcenter_exists_unique`, `tailCircumcenter_exists_unique`, `tailCircumcenter_isometry_equivariant`, `measurable_unique_minimizer`, `measurable_tailCircumcenter` |
| `Thurston/Core/Counterexamples.lean` | Remark 12.6 (`rem:ep-twist`), Remark 9.3 (`r:poly`) | `radialTwistHomeomorph`, `radialTwist_no_continuous_extension`, `polyMarks_card`, `polyMarks_forward_invariant`, `polyMap2_fibers`, `polyPullback_exact_cancellation`, `polyPushforward_zero_cancellation` |

### 2. `Thurston/Conditional/` — Proved from explicitly stated classical interfaces

| Path | Manuscript (v22) | Main theorems |
| --- | --- | --- |
| `Thurston/Conditional/WolffDenjoy/` | Section 2 (Wolff–Denjoy / Theorem 2.1 `l:record`) | `Thurston.theorem_2_1`, `Thurston.theorem_2_1_stated`, `Thurston.lemma_2_1`, `Thurston.inter_eq_sum_of_simple`, `Thurston.finite_dim_of_invariance_of_dimension`, plus consistency model `interface_has_model` |
| `Thurston/Conditional/MatrixSpectralRadius.lean` | Matrix lemma (`l:matrix`, Berstein–Levy spectral radius bound) | `Thurston.Conditional.matrix_lemma`, `Thurston.Conditional.matrix_lemma_eigenvalue`, `Thurston.Conditional.matrix_lemma_tendsto`, `Thurston.Conditional.cycleMatrix_pow_self`, `Thurston.Conditional.cycleMatrix_eigenvalue_norm_pow` |

### 3. Axiom audit

`Thurston/Audit.lean` imports every `Core` and `Conditional` module and checks every main theorem
with `#guard_msgs in #print axioms ...` (91 audited declarations). The build fails if any audited
theorem uses `sorryAx` or any axiom outside Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Proof Map & Hugging Face Hub Sync

- `tools/space/` and `ledger/` hold the static Proof Verification Map builder (`build_navigator.py`,
  `template.html`, `extract_v22_dag.py`) and the v22 DAG + audit ledger (`v22_dag.json`,
  `audit_overlay_v22.json`, `DATASET_README.md`). Raw `.tex`/`.pdf` manuscript files are never
  committed.
- `.github/workflows/sync-hub.yml` uses Hugging Face Trusted Publishers (GitHub Actions OIDC, no
  long-lived `HF_TOKEN`) to sync pushes on `main` to the two `van-strien` Hub repos:
  - Dataset: `datasets/van-strien/thurston-lean`
  - Static Space: `spaces/van-strien/thurston-proof-map`

## Build and checks

```sh
lake exe cache get                        # prebuilt Mathlib cache
lake build                                # builds all Core + Conditional modules and Thurston/Audit.lean
python3 tools/space/build_navigator.py    # builds local static Space into _site/space/
```
