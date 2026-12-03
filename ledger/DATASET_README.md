---
license: apache-2.0
pretty_name: Thurston Lean 4 Proof Mirror & DAG Ledger
tags:
  - lean4
  - formal-mathematics
  - complex-dynamics
configs:
  - config_name: nodes
    data_files: data/nodes.jsonl
  - config_name: citations
    data_files: data/citations.jsonl
---

# Thurston Lean 4 Proof Mirror & DAG Ledger

Companion Lean 4 formalizations and structured proof-DAG / citation-audit tables (`data/nodes.jsonl`, `data/citations.jsonl`, `ledger/audit_overlay_v22.json`) by Daniel van Strien for S. van Strien, [*Entire, meromorphic and rational Thurston maps: existence and uniqueness of realizations*](https://hexagonmath.org/2612.00333v1) (`hexagon:2612.00333v1`, version 22, 3 December 2026).

This repository is synced from `van-strien/thurston-lean` (`main`) via GitHub Actions + Hugging Face Trusted Publishers (OIDC) and backs the companion interactive Space (`van-strien/thurston-proof-map`).

## Verification scope and AI use

The Lean 4 formalizations, multi-model AI refereeing and citation-checking workflow, and companion Proof Verification Map were developed by Daniel van Strien using AI coding and proving agents:

1. **`Thurston/Core/` — Machine-checked in Lean 4 + Mathlib (zero extra axioms):**
   18 standalone combinatorial, linear-algebraic, metric, measure-theoretic, analytic, and counterexample modules. While AI agents drafted the proof scripts, every audited theorem is independently verified by the Lean 4 kernel.
2. **`Thurston/Conditional/` — Machine-checked from explicitly stated classical interfaces:**
   - `Thurston/Conditional/WolffDenjoy/` — Theorem 2.1 (`l:record`, Wolff–Denjoy extremal-length record theorem) proved from 14 explicit Teichmüller / measured-foliation interface facts, plus a consistency model (`interface_has_model`).
   - `Thurston/Conditional/MatrixSpectralRadius.lean` — Matrix Lemma (`l:matrix`) proved from stated covering / isotopy inputs.
3. **`Thurston/Audit.lean` — Automated axiom gate:**
   91 `#guard_msgs in #print axioms` checks ensuring every audited theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
4. **AI-reviewed results (not formalized in Lean):**
   The full manuscript is not formalized end to end in Lean 4. Parallel multi-model AI referee notes (Gemini, alongside open-weights models [`moonshotai/Kimi-K3.1-Pro`](https://huggingface.co/moonshotai/Kimi-K3.1-Pro), [`deepseek-ai/DeepSeek-V4.1-Flash`](https://huggingface.co/deepseek-ai/DeepSeek-V4.1-Flash), and [`zai-org/GLM-5.3`](https://huggingface.co/zai-org/GLM-5.3) run via [Hugging Face Inference Providers](https://huggingface.co/docs/inference-providers)) and citation checks in `data/nodes.jsonl` and `data/citations.jsonl` serve as an audit aid, not a proof certificate or substitute for human mathematical verification.
