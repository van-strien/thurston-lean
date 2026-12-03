# `Thurston/`

`lake build` checks every Lean file in this directory and runs `Thurston/Audit.lean`.

## Structure

- **`Core/`** — 18 standalone pure-Mathlib modules (zero external interfaces, zero extra axioms):
  - `HilbertQuadraticDecay.lean` — Lemma 5.1 (`l:hilbert`)
  - `TransportL1Convergence.lean` — Prop 5.2 (`l:transport`), Lemma 12.8 (`lem:ep-mixed`), `eq:omega`
  - `LevyCycleChains.lean` — Lemma 4.5 (`lem:chain`)
  - `IterateMatrix.lean` — Lemma 4.3 (`lem:iterate`)
  - `LevyObstruction.lean` — Lemma 4.4 (`lem:levy-obstruction`)
  - `VerticalCylinderObstruction.lean` — Prop 4.9 (`p:vertical-gen`), Prop 4.10 (`l:cylinder-levy`)
  - `BoundedOrbitFixedPoint.lean` — Prop 2.9 (`prop:reduction`)
  - `RiemannHurwitzPoles.lean` — Lemma 7.10 (`cor:poles`), Lemma 2.3 (`lem:saturation`)
  - `RationalComponentTree.lean` — Theorem 7.11 (`thm:rat-components`, combinatorial core)
  - `FiniteCoverSelection.lean` — Lemma 6.1 (`l:finitecover`, core engines)
  - `AnnulusLaurentDecay.lean` — Prop 7.2 (`l:cylinder-mass`, analytic estimates)
  - `PersistenceContradiction.lean` — Section 8 (`sec:persistence`) & `eq:modulus`
  - `HyperbolicAnnulusArea.lean` — Lemma 9.1 (`l:hyparea`)
  - `PerronObstructionBounds.lean` — Prop 9.2 (`p:necessity-obstruction`), Prop 12.2 (`prop:ep-matrix`)
  - `PushforwardHolomorphic.lean` — Lemma 2.A (`l:pushforward`, holomorphy)
  - `CoveringAreaPushforward.lean` — Lemma 2.A (`l:pushforward`, area formula & `L¹` push-forward)
  - `HyperbolicCircumcenter.lean` — Theorem 12.1 (`thm:ep-qr` Part 2, circumcenter & measurability)
  - `Counterexamples.lean` — Remark 12.6 (`rem:ep-twist`), Remark 9.3 (`r:poly`)
- **`Conditional/`** — theorems proved in Lean from explicitly stated classical interfaces:
  - `WolffDenjoy/` (`Interface/`, `Solved/`, `Generic.lean`, `Proof.lean`, `Reductions.lean`) — Theorem 2.1 (`l:record`)
  - `MatrixSpectralRadius.lean` — Matrix Lemma (`l:matrix`)
- **`Audit.lean`** — 91 `#guard_msgs in #print axioms` checks verifying every main theorem across
  `Core/` and `Conditional/` uses only Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
