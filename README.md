# Peano Continua Are Not Determined by Their Hausdorff Covering Energies (MathOverflow 144221)

**Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
**License:** Apache-2.0
**Toolchain:** `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2`

## Overview

This repository contains a self-contained, axiom-clean Lean 4 formalization and companion AMS LaTeX paper (`paper/mathoverflow_144221.tex`, `paper/mathoverflow_144221.pdf`) resolving [MathOverflow question 144221](https://mathoverflow.net/questions/144221) (*Can a compact metrizable space be determined by its Hausdorff measures?*, posed by Joseph Van Name on October 7, 2013) in the **negative**.

For a compact metric space $(X, d)$ and a gauge function $h : \mathbb{R} \to \mathbb{R}$, let `coveringEnergy d h ε` denote the infimum of finite sums $\sum_{i=1}^n \max(h(a_i), 0)$ over finite open-ball covers $X = \bigcup_{i=1}^n B_d(x_i, a_i)$ with $0 \le a_i < \varepsilon$, and let `L d h` denote $\sup_{n \in \mathbb{N}} \mathrm{coveringEnergy}(d, h, (n + 1)^{-1}) = \lim_{\varepsilon \downarrow 0} \mathrm{coveringEnergy}(d, h, \varepsilon)$. We prove:

1. **Strengthened bidirectional extension and local incompatibility** (`Mathoverflow144221.exists_peano_spaces_same_coveringEnergy_no_homeomorphic_opens`): There exist two explicit two-dimensional Peano continua $X$ and $Y$ (compact, connected, locally connected metrizable spaces) such that every topologically compatible metric $d$ on $X$ extends isometrically along a continuous embedding $f : X \to Y$, with a continuous $1$-Lipschitz retraction $r : Y \to X$ ($r \circ f = \mathrm{id}_X$), to a topologically compatible metric $d'$ on $Y$ satisfying `L d h = L d' h` for *every* function $h : \mathbb{R} \to \mathbb{R}$ (with no continuity, monotonicity, boundedness, or normalization assumptions on $h$), and symmetrically from $Y$ to $X$, yet no nonempty open subsets $U \subseteq X$ and $V \subseteq Y$ are homeomorphic.
2. **Negative resolution of MathOverflow 144221** (`Mathoverflow144221.mathoverflow_144221`): Two Peano spaces whose topologically compatible metrics have matching covering energies `L(·, h)` across all continuous, monotone, nonnegative gauge functions $h : \mathbb{R} \to \mathbb{R}$ with $h(0) = 0$ need not share any homeomorphic nonempty open subsets (and in particular need not be homeomorphic).

The entire formalization uses only **three** selective Mathlib imports (`Mathlib.Analysis.SpecificLimits.Basic`, `Mathlib.Topology.Connected.LocallyConnected`, and `Mathlib.Topology.Metrizable.Basic`).

## Repository Layout

| Path | Description |
| :--- | :--- |
| `Mathoverflow144221.lean` | Complete self-contained Lean 4 proof (6,791 lines, 3 Mathlib imports) |
| `Challenge.lean` | Pure-Mathlib statement module (86 lines) for independent `comparator` verification |
| `Solution.lean` | Solution entry point importing `Mathoverflow144221` |
| `comparator.json` | Configuration verifying both exported theorems with `propext`, `Classical.choice`, `Quot.sound` |
| `paper/mathoverflow_144221.tex` | Companion AMS LaTeX paper (16 pages) |
| `paper/mathoverflow_144221.pdf` | Compiled PDF of the companion paper |
| `formalization.yaml` | Schema-validated `formalization.yaml` (`v0.4`) metadata |

## Verification

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
```

Both exported theorems depend solely on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero custom axioms, zero computational reflection (`decide` / `native_decide`), and zero `maxHeartbeats` overrides.
