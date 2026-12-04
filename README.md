# Navier–Stokes Option B

*Stopping Trees, Heat-Stress Sources, and Phase-Space Closure Criteria for Three-Dimensional Navier–Stokes*

Mingshu Wang · Independent Researcher · Noboribetsu, Japan · [Contact](mailto:adriel.datstat@gmail.com)

[LASTPASS manuscript (PDF)](paper/Navier_Stokes_Stopping_Tree_FINAL_LASTPASS.pdf) · [LASTPASS source (LaTeX)](paper/Navier_Stokes_Stopping_Tree_FINAL_LASTPASS.tex)

The manuscript presents a stopping-tree argument for global smooth solutions of the unforced three-dimensional Navier–Stokes equations with periodic initial data. The Lean 4 formalisation by GPT-6.1 Terra is a work in progress. It includes local existence, velocity uniqueness, and a reduction of global continuation to two closure estimates.

## Formal statement

Fix any viscosity $\nu>0$ and any smooth, divergence-free initial velocity $u_0$ on the unit three-torus. Option B asserts that there are smooth, spatially periodic fields $u$ and $p$ on $\mathbb{R}^3\times[0,\infty)$ satisfying the unforced momentum equation $\partial_tu+(u\cdot\nabla)u=\nu\Delta u-\nabla p$, incompressibility $\nabla\cdot u=0$, and $u(\cdot,0)=u_0$. Both fields have period one in each spatial coordinate. [Fefferman’s problem statement](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf#page=2)

The Lean statement is `NavierStokes.OptionB`.

```lean
def OptionB : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Space → Space, SmoothPeriodicSolenoidal u₀ →
    ∃ (u : Velocity) (p : Pressure), IsSolution ν u₀ u p
```

Here `Space` is `Fin 3 → ℝ`, and `IsSolution` is `SolvesOn forward`. The latter takes derivatives within the forward time domain, including at the initial time. The theorem `optionB_iff_meanZero` uses a Galilean change of variables to pass between the general and mean-zero statements. [Definitions](OptionB.lean#L66-L98) · [Mean-zero equivalence](OptionB.lean#L219-L235)

## Proof strategy

Section 2 constructs a local solution by truncating the divergence-free Fourier modes and passing to the limit. Positive-time Gevrey smoothing gives regular times at which to restart the high-frequency estimates. Sections 3–5 organize failures of absorption into a tree of first threshold crossings. Each crossing records a frequency scale, a location, and a residence interval. Assigning disjoint parts of those intervals to successive nodes lets the argument charge their dissipation against one Leray energy budget.

The lower bound for a packet’s payment is proportional to the inverse frequency scale. These bounds can sum to a finite amount when the scales grow quickly, so Section 6 follows the sources that regenerate the packets. The manuscript uses backward annular tests to seek fresh dissipation, a later charged descendant, or a compact source channel. The compact channel would yield a nonzero ancient solution with precompact $L^2$ orbit, which the manuscript rules out by dissipation. For the descendant case, it uses positive anti-Wick localization when occupation of relative frequency shells stays bounded and a static soft-union mask when it does not.

## Lean results and remaining hypothesis

| Part of the argument | Lean entry point |
| --- | --- |
| Local Galerkin construction | [`meanZeroLocalExistence`](LocalExistence.lean#L169) |
| Velocity uniqueness and the maximal solution | [`periodic_velocity_uniqueness`](VelocityUniqueness.lean#L165) · [`periodic_maximal_solution_dichotomy`](Continuation.lean#L210) |
| Charged annular intervals and recurrent visits | [`exists_charged_annular_core_scale_chain`](PeriodicCoreStopping.lean#L463) · [`exists_chronological_uniform_recurrent_annular_intervals`](AnnularRecurrentParent.lean#L938) |
| Dissipative rigidity of a compact ancient orbit | [`ancient_zero_of_compact_energy`](AncientRigidity.lean#L17) |
| Reduction from stopping-tree closure to Option B | [`optionB_of_stopping_tree_closure`](Continuation.lean#L213) |

The final implication assumes `StoppingTreeClosure`. It asks for a charged chain at each putative finite terminal time and requires both `LacunaryClosure` and `RecurrentClosure` for that chain. Establishing those conclusions together for the periodic evolution is the remaining formal step. [Closure hypotheses](Continuation.lean#L173-L191)

## Manuscript chronology

- **June 18, 2026.** Springer Nature acknowledged receipt of a precursor manuscript at *The Journal of Geometric Analysis* and recorded that it had entered the initial technical check. [Journal receipt](precursors/NavierStokesPrecursor1.pdf)
- **August 7, 2026.** Wang reports completing the full Option B manuscript in early August. The file record shows an August 7 modification date for that draft, and the PDF metadata for the preserved draft gives the same date. This predates both the September 1 start date OpenAI reports for its project and the September 8 announcement. [August file record](precursors/NavierStokesPrecursor3.png) · [OpenAI announcement](https://openai.com/index/navier-stokes-solution/)
- **September 8, 2026.** After OpenAI announced its forced breakdown results for Options C and D, Wang submitted the full Option B manuscript to *The Journal of Geometric Analysis*. Research Square records the submission on September 8 and the assignment of an editor on September 9. [Submission timeline](precursors/NavierStokesPrecursor2.pdf)

The June receipt dates the precursor submission. The August timestamp dates the earlier full draft according to its file record, while the September timeline independently dates the full manuscript’s journal submission.

## Build

The project pins Lean `v4.29.1` and Mathlib revision `5e932f97dd25535344f80f9dd8da3aab83df0fe6`. With the pinned dependencies available, run `lake build` from the repository root. The default target is `NavierStokes`. If using a shared Mathlib installation, configure Lake’s package overrides first and use `lake env` to check that they resolve to the shared installation. [Toolchain](lean-toolchain) · [Lake configuration](lakefile.toml) · [Dependency lockfile](lake-manifest.json)
