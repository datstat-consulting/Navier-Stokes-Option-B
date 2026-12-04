# Navier–Stokes Option B

Mingshu Wang · Independent Researcher · Noboribetsu, Japan  
[adriel.datstat@gmail.com](mailto:adriel.datstat@gmail.com)

This repository accompanies *Stopping Trees, Heat-Stress Sources, and Phase-Space Closure Criteria for Three-Dimensional Navier–Stokes*. The manuscript presents an argument for global smooth solutions of the unforced periodic equations. Its Lean 4 formalisation by GPT-6.1 Terra is a work in progress: the repository does not yet contain a completed unconditional Lean proof of Option B.

[Manuscript source](paper/Navier_Stokes_Stopping_Tree_FINAL_LASTPASS.tex) · [Manuscript PDF](paper/Navier_Stokes_Stopping_Tree_FINAL_LASTPASS.pdf) · [Clay problem statement](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)

## Option B and the formalisation

For every viscosity $\nu>0$ and every smooth, divergence-free velocity on the unit three-torus, Option B asks for a smooth periodic velocity and pressure on all of $\mathbb T^3\times[0,\infty)$ satisfying the unforced incompressible Navier–Stokes equations and the initial condition. In [OptionB.lean](OptionB.lean), `NavierStokes.OptionB` expresses this assertion for periodic lifts to $\mathbb R^3$. The definition `SolvesOn` specifies smoothness, periodicity of velocity and pressure, the initial data, incompressibility, and the momentum equation. The theorem `optionB_iff_meanZero` reduces the statement to mean-zero data by a Galilean change of variables.

The project includes local existence, velocity uniqueness, and results toward the stopping-tree argument. In [Continuation.lean](Continuation.lean), `optionB_of_stopping_tree_closure` derives `OptionB` assuming `StoppingTreeClosure`; that assumption includes the lacunary and recurrent closure obligations. A conditional theorem and a successful build do not by themselves discharge those obligations.

## Manuscript and dated records

The manuscript develops first-hit stopping trees, tracks localized source terms and energy payments, and proposes a closure argument for the possible finite-time breakdown of a periodic solution. Its proof and the correspondence with the Lean development remain subject to checking.

The author completed a full manuscript in early August 2026. A [file record](precursors/NavierStokesPrecursor3.png) shows `Navier_Stokes_Stopping_Tree_FINAL.pdf` with a modification date of August 7, 2026. An earlier [journal receipt](precursors/NavierStokesPrecursor1.pdf) records a submission to *The Journal of Geometric Analysis* on June 18. After OpenAI's [September 8 announcement](https://openai.com/index/navier-stokes-solution/) concerning a forced Navier–Stokes result, the author submitted the full Option B manuscript; the [Research Square timeline](precursors/NavierStokesPrecursor2.pdf) records that submission on September 8. The file timestamp and receipts document the chronology; they do not independently establish the correctness of the argument or certify the full content of the earlier file.

## Building

The project pins Lean and Mathlib in `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. With the matching dependencies available, run:

```sh
lake build
```

The manuscript source and PDF are in `paper/`. The earlier dated records are in `precursors/`.
