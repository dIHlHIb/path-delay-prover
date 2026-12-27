# Reading and checking the Lean proof

Start in [CircuitExamples.lean](CircuitExamples.lean). The two interval theorems apply to every real parameter vector in the respective boxes. The two run theorems use concrete parameters at the low endpoints. Both examples use the actual transistor equations and the integer tables. See [STATUS.md](../STATUS.md) for the full scope, including the separate conditional results.

## What the statements mean

In [CircuitDelay.lean](CircuitDelay.lean), `Delay.Path.Circuit.fromTable` takes `p.valid = true`, an accepted list of slabs and a vector `q : Params p`. Its conclusion `Guarantee` has two parts.

1. A state trajectory satisfying `Equation` exists through the last slab.
2. For **every** trajectory satisfying that equation, `Outcome` gives a bound on the output's rate of change, a first-touch sequence and its two tick cuts, a real first time and the physical delay interval for q. The theorem also retains the interval for the Cauchy-clock representation.

`fromFile` obtains the same result starting from `check p a b data = true`. The supplied string is the Lean text representation of the controls. The net and the early and late ticks are separate inputs. This interface does not parse a C++ binary certificate or derive the chosen ticks.

Time within slab k is r in [0,1]. A tick timestamp is 100000(k+r). Divide this by 100000m to get the normalized time τ. The code stores the full rise time in fs. A clock numerator represents ps after division by 10000 × 100000 × m. The example endpoints are exact.

| Theorem | m | Early and late ticks | Numerators | Interval in ps |
|---|---:|---|---|---|
| `Decoded.rampCircuit` | 32 | 22012033, 24060472 | 174348957000, 241814160000 | [5.44840490625, 7.5566925] |
| `Decoded.pointCircuit` | 20 | 41230015, 41235697 | 312300150000, 312356970000 | [15.6150075, 15.6178485] |

`Params` ranges over one fixed duration, one total diagonal capacitance per stage and one threshold per device. Voltages and thresholds are scaled by 10¹² per V and capacitances by 10¹² per fF. The state at a given time is indexed by natural numbers. Slot 2i is transformed voltage xᵢ and slot 2i+1 is internal voltage zᵢ. Stage zero carries the input. Unused slots are zero on the modeled interval. The observations are separate, in table order x, y, z, w with missing columns skipped. The optional y and w are computed from the state. The input, the endpoints of each checked slab and the state at the ramp knot are included. The continuation by a constant after the last checked slab only defines subsequent readings.

## How the proof fits together

* [Circuit.lean](Circuit.lean) defines the square-law currents and field. [GridMatrix.lean](GridMatrix.lean) solves the coupled rows with positive pivots. `Circuit.law` verifies the equation. [FieldRead.lean](FieldRead.lean) checks how each observation changes, including cancellation of the series current.
* [Equation.lean](Equation.lean) defines the integral equation. [Integral.lean](Integral.lean) defines arbitrary tagged sums and proves convergence from the local integral estimates. The converse bounds an integrable field by varying one tag, then derives the estimates and finite state bound. [Unique.lean](Unique.lean) proves uniqueness at all modeled times.
* [GridEuler.lean](GridEuler.lean) constructs polygonal paths with a vanishing error per unit time. [GridLimit.lean](GridLimit.lean) proves uniform Cauchy convergence by subdivision and passes to the integral estimates. [Trajectory.lean](Trajectory.lean) joins solutions of a bounded auxiliary field. Existence for the original field follows after containment.
* [Path.lean](Path.lean) defines the checker. [ReplayK.lean](ReplayK.lean) proves equality with the version used for kernel reduction. The `RampChunk` and `PointChunk` files prove single steps on literal controls. [RampTable.lean](RampTable.lean) and [PointTable.lean](PointTable.lean) join them. The decimal files in [data](data/) are separate inputs. [Examples.lean](Examples.lean) computes clock endpoints and states conditional implications for text replay.
* [RealFlux.lean](RealFlux.lean) extends the scaled integer site estimates to real positions and parameters. [RealSolve.lean](RealSolve.lean), [FaceProjection.lean](FaceProjection.lean) and [FaceRates.lean](FaceRates.lean) account for pivots, projections, stored messages and neighboring stages. [FaceLoop.lean](FaceLoop.lean) and [MarginList.lean](MarginList.lean) follow the actual final loops. In [Observations.lean](Observations.lean), `Checked.allEdges` locates the required margin in the returned list and `Checked.atFace` bounds the signed rate there.
* [RealWave.lean](RealWave.lean) represents the solution by exact directed readings. [UniformFace.lean](UniformFace.lean) uses compactness and converging secants to make the estimate uniform even for interior points close to a face. [StepError.lean](StepError.lean) accounts for integer rounding. [RealMargins.lean](RealMargins.lean) derives the local `Majorants` hypothesis with a single positive integer per slab. [FaceProof.lean](FaceProof.lean) and [Trapping.lean](Trapping.lean) propagate containment and remove clipping.
* [RealSpeed.lean](RealSpeed.lean) proves the output speed estimate. [Local.lean](Local.lean) supplies the existing delay result for the sampled waveform. [Contact.lean](Contact.lean) and [RealTouch.lean](RealTouch.lean) relate the samples to actual real positions, including a possible isolated touch. [RealClock.lean](RealClock.lean) converts the first timestamp to ps with the chosen real duration. The distinction between the low and high duration endpoints matters when the hit precedes the input midpoint.

## Rebuild

From the package root run `sh check.sh`. From this directory run `sh ../check.sh` or `python3 check.py`. Use Python 3 and Lean 4.19.0, with Lean on PATH or `LEAN` set to its executable. The script checks the version in a fresh directory containing the toolchain pin, scans sources, copies the text inputs, builds every Lean module serially with one thread and warnings treated as errors, and verifies [AXIOMS.txt](AXIOMS.txt). Each module requests at least one dependency report. Only `propext`, `Classical.choice` and `Quot.sound` are allowed in those reports. The two printed triples are diagnostics from [Examples.lean](Examples.lean).

The proof uses the Lean distribution alone. The arithmetic modules from [GridRing.lean](GridRing.lean) through [GridReals.lean](GridReals.lean) adapt the author's MIT-licensed reliability-roots-high-connectivity construction. The reals are a quotient of Cauchy sequences of rationals with a proof of completeness. The `cring` tactic constructs a kernel proof using the reflection theorem `RelRoots.Refl.sound`. [GridChoice.lean](GridChoice.lean) adapts the subsequence construction in the author's latch-skew package. All required code is included here.

Author dIHlHIb. Code is MIT licensed and this guide is CC BY 4.0. The proofs, code and text were written with heavy use of AI systems. There has been no human expert or journal review.
