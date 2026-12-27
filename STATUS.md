# PARTIAL Lean proof

Lean does not yet prove that circuit solutions exist through the last checked slab for **every parameter vector**, or derive the analytic bounds those solutions must satisfy. In particular, the proof must still connect the complete face loop in `inspect` to the signed increment bounds along each physical trajectory. The [paper](paper.pdf) supplies that argument. Its first-touch, tick-rounding and physical clock conclusions now have Lean proofs under the explicit waveform hypotheses below.

## Claims and theorems

Names without a namespace are in `Delay.Path`. The three example intervals are in ps, measured from the rising input midpoint. A successful integer replay and a conclusion about a physical circuit are separate claims.

| Claim | Theorem | Status |
|---|---|---|
| For every accepted net and every fixed parameter vector, the physical first half-supply delay lies in the returned range | `waveDelay` under the hypotheses below | PARTLY PROVED |
| Existence and continuation of solutions for every parameter vector, with the required readings, output rate and local signed bounds derived from the circuit | — | NOT covered |
| For any accepted Lean control text, a `Wave` with the stated speed, initial state and local bounds has a first touch with exact rounded ticks inside the supplied window and physical clock bounds for all allowed `Rise` values | `waveDelay`, `acceptedFile`, `localDelay` | PROVED |
| Global joins, refinement consistency, mesh signal and compatible output readings from `Wave` and `Wave.Speed` | `Delay.joined`, `Delay.Wave.coherent`, `Delay.Wave.Speed.signal`, `Delay.Wave.Speed.reads` | PROVED |
| Strict face implication for coherent readings with `Majorants`, ordered bands, initial containment and strictly positive returned margins | `Delay.nextSide`, `Delay.interiorTube`, `Delay.faces` | PROVED |
| Strict prefix exclusion, existence and minimality of first touch, and exact tick rounding for the compatible signal under the replay and enclosure assumptions | `Delay.prefixGap`, `Delay.certifiedFirst`, `Delay.First.round`, `Delay.actualHit` | PROVED |
| Rational clock conversion with duration anywhere in range, before, at or after ramp end. Extension to Cauchy times and durations given rounding, validity and rational bounds. | `clock_mono`, `ramp_between`, `scale_clock`, `clockCauchy`, `realBounds` | PROVED |
| Original rational delay implication for any accepted file with a `Models` trace, and a separate linear signal example | `checked_ticks`, `checked_delay`, `Delay.Sample.together` | PROVED |
| Three original text checks, 1,397 chain slabs, 413 point slabs and 241 ramp slabs, with native evaluation | `chain_table`, `point_table`, `ramp_table`, `times_exact` | PROVED |
| Chain [42.550953, 65.3491685] for the physical circuit, conditional on `Models` and the native replay | `chain_delay` | PARTLY PROVED |
| Decoded ramp and point tables pass all slabs, joins and both event tests by kernel reduction | `Decoded.rampTable`, `Decoded.pointTable`, `Decoded.accepted`, `slabEq` | PROVED |
| Ramp [5.44840490625, 7.5566925] for the physical circuit, given the waveform hypotheses for its rows or the older `Models` hypothesis | `Decoded.waveRamp`, `ramp_delay` | PARTLY PROVED |
| Point [15.6150075, 15.6178485] for the physical circuit, under the corresponding conditions | `Decoded.wavePoint`, `point_delay` | PARTLY PROVED |
| Consistency of the waveform hypotheses for both decoded examples via piecewise quadratic interpolants | `Decoded.interpolate`, `Decoded.rampExample`, `Decoded.pointExample` | PROVED |
| Signed diffusion and threshold bounds including reverse flow, 16 gate tiles when needed, chord padding and one- or two-device bounds under the pointwise conditions below | `diffusion`, `endpoint`, `combined`, `chordDeficit`, `bendCost`, `oneCurrent`, `pairCurrent`, `switches` | PROVED |
| Output, internal and paired currents on a supplied site, and clock scaling for a valid net and permitted duration | `Site.outputFlux`, `Site.nodeFlux`, `Site.stackFlux`, `Duration.rate`, `Bias.timed` | PROVED |
| Series-current cancellation, projections, two signed tightening steps and preservation of order under the row, band and face hypotheses | `cancellation`, `project`, `Position.rowFace`, `Position.fromY`, `Position.fromW`, `Position.combinedFace`, `Position.tightened`, `tightenedOrder` | PROVED |
| Two-sided elimination, pivot arrays and signed voltage bounds for supplied row systems with successful pivots and valid source bounds | `Message.twoSided`, `reduceBound`, `Pass.equations`, `RowSystem.Sources.solveSigned`, `Snapshot.voltage` | PROVED |
| Both message arrays at entry to the final face loop and the middle signed bounds, for an aligned snapshot with successful pivots and inspection | `Inspect.forwardPass`, `Inspect.backPass`, `Inspect.checkedMessages` | PROVED |
| Soundness of the complete `inspect` calculation as a source of all local face bounds | `Inspect.checkedMessages` stops at `finish` | PARTLY PROVED |
| Association of every final margin with its face, including selection of adjacent recalculations, and derivation of `Majorants` from that loop | — | NOT covered |
| Text-decoder equality for the transcribed rows, chain replay without native evaluation, C++ checker and proposal, overflow checks, file format and parser equivalence | — | NOT covered |
| Chain spread ≥ 12.6202028 ps, length tests, 30 paths, 267 proofs, 29 misses, sampling estimates and all percentages | — | NOT covered |

## What `waveDelay` assumes

The theorem in [WaveEnd.lean](lean/WaveEnd.lean) takes `check p a b data = true`. This is the Lean checker with unbounded integers. It covers any accepted length and any grid allowed by `Net.valid` for 1–32 stages. Its input is a `Net`, two integer ticks and a string of controls. The theorem has no quantifier over physical parameter vectors.

1. [`Wave`](lean/Wave.lean) supplies ordered lower and upper readings for each observation at every nonnegative rational time t/d in slabs and positive integer precision n, in units 1/(10¹² n) V. They differ by at most one unit. At equal times and refinement by a positive integer c, the new lower reading lies in [c lo,c(lo+1)) and the upper in (c(hi−1),c hi]. `readings` uses precision d². One global time coordinate supplies the joins.
2. `Speed` on the output requires every lower reading at time zero to be zero. With nonnegative L and lower readings u and v at t/d and j/e, at independent positive precisions n and m, it requires (m u − n v − n) d e ≤ L n m abs(t e − j d) for all such choices. This is a rate bound with rounding allowance.
3. `AtKnot` at zero requires the readings to fit `p.initial`, including the prescribed internal-node values.
4. For each list returned by `readRows p.initial data false`, [`localMargins`](lean/Local.lean) restricts the slab function to the row at its actual index. [`Majorants`](lean/Tangent.lean) requires m = p.m > 0 and the following estimate for each ordered row with a returned margin list. There must be an integer L > 0 for that row. For any integers a > 0 and b ≥ 0 with D = a+b ≥ L, assume all observations lie inside at b/D. For each observation and each sign s = ±1, take the corresponding band face f. Let y and y′ be the signed readings (upper or negated lower) at b/D and (b+1)/D. There must be an edge v with `gap f (2*m*s) v` in the returned list and

   ```
   D · 2m (y′ − y) ≤ D ((2a−1) v₁ + (2b+1) v₂ + D) + L (s f.eval(a,b) − y).
   ```

   Here the letters a and b in the estimate are local weights, unrelated to the two event ticks. The estimate is required at interior points as well as on the face. `Delay.faces` derives the escape implication from this estimate and coherence. The proof can refine the denominator and descend to every rational point.

## First touch and clock

Each slab has 100,000 ticks. At resolution n > 0 the signal samples the output lower reading n times per tick with precision n. With B = L+1 from the output speed, `First` selects the earliest nonnegative sample j whose value plus 2B reaches n times the half-supply control. [`FirstTouch`](lean/Moving.lean) makes j(n)/n Cauchy in ticks. The selected voltage approaches half supply from within 2B scaled units below it. For every other sequence reaching or approaching half supply from below or above in the sense of `First.Reaches`, each fixed j(n)/n is eventually no later than the competing times. No sign change or subsequent monotonicity is needed. Acceptance still needs a strict upper exclusion test on the relevant prefixes and a strict lower crossing test at the late tick.

`Round l h` characterizes both integer cuts of the time, with 0 ≤ l ≤ h ≤ l+1. Equality is allowed at a tick. The theorem gives a ≤ l and h ≤ b. [`RealBounds`](lean/ClockTheorem.lean) uses any Cauchy sequence of ramp durations r(n)/n in the allowed closed fs interval. The clock numerators divided by n² converge, are eventually at most the upper numerator and eventually at least the lower numerator minus 1/k for every positive integer k. Divide by 10⁹m for ps. The clock subtracts half the rise time, uses the ramp scaling through normalized time 10 and unit slope afterwards. The endpoint minimum and maximum allow a hit before the input midpoint as well.

## Pointwise circuit results

The current lemmas use integer scales for rational values, legal devices, ordered gate bands, nonnegative gate mixture and slab weights with positive sums and thresholds in the specified intervals. `pairCurrent` shares the gate between two devices with independent thresholds. `transistor` and `switches` require enclosed diffusion values. The current bounds retain reverse conduction. `Site.nodeFlux` needs a stack and `Site.stackFlux` a driving stack. These are pointwise inequalities.

`cancellation` assumes the charge and series equations. `Position` supplies the scaled capacitor row, a positive load in range, nonnegative links and the observation values. The projections require the indicated containing bands and face equalities, plus the paired relation for stack projections and a positive link when dividing by it. `Position.tightened` assumes matching links and load, containment of the voltage and both neighbors, and charge containment when paired. `tightenedOrder` starts from an ordered voltage band.

`RowSystem` supplies the tridiagonal equations and admissible scaled diagonals. A `Snapshot` includes a permitted duration, boundary data, nonnegative weights, positive scale and compatible sites and source equations at every stage. For successful pivots, `Snapshot.voltage` bounds each signed row value. With the gate, output and node boxes matching the unpacked slab and a successful `inspect`, [`Inspect.checkedMessages`](lean/InspectArrays.lean) also identifies both stored arrays, gives the signed middle bounds and shows that `finish` returns the reported list. The correctness of every final face choice remains open. Examples include a three-row solve with nonzero links and a NAND2 snapshot at 0.2366 mA (`RowSystem.Example.atMiddle`, `Snapshot.Example.currents`).

## The original trace hypotheses

A `Trace` stands for one trajectory at fixed parameters. `floor k i a b` and `ceil k i a b` represent observation i at the fraction b/(a+b) of slab k, multiplied by 10¹²(a+b)² and rounded down and up. `hitLo` and `hitHi` represent the first passage time in units of 1/100,000 slab, rounded down and up. `Models p x` is the conjunction of four assumptions about it.

1. `ODEstep` applies to an ordered slab with a returned list of margins and containment at its start. If containment fails at a rational position, some returned pair has a nonpositive combination with nonnegative integer weights of positive sum. This is where the differential equation, parameter box, current bounds and projections enter.
2. `Joined` equates both readings at the end of a slab with those at the start of the next.
3. `Passage` requires a nonnegative lower hit tick. Given containment and an output index in range, the strict upper prefix test advances the lower bound through that prefix if it already reaches the slab start. A successful strict lower test at a tick bounds the upper hit tick by that tick.
4. `AtKnot x 0 p.initial` fixes the initial observations to zero for x, y and w and to 0 or 1 V for an internal node in transformed coordinates.

These are the original `checked_delay` premises. [Interface.lean](lean/Interface.lean) gives the separate signal t/10 with its own exact slope test and a first hit at 5 between 4 and 6. `Delay.Sample.waveExample` exercises the waveform interface on a line. Neither is a gate trajectory. The decoded examples take integer midpoint controls, interpolate quadratically and continue with constant final values. They show the assumptions can hold together. No Lean example establishes that such a waveform satisfies the complete circuit equations.

## Reading the computations

* `Net` holds the ramp range in fs, the gates in signal order with load range, link and threshold offset ranges in the units of the README, the grid m and the choice of paired or voltage-only observations. `Net.valid` states the input limits of the README.
* The controls are integers in units of 10⁻¹² V, in the order x, y, z, w per stage, skipping absent observations. The first control of a slab is the last control of the one before.
* `inspect` models the elimination messages from both sides, the 16-way split when two switches prefer opposite gate ends, the projections and the padding in `src/check.cpp`. On success it returns pairs of endpoint margins. Agreement with the C++ implementation is unproved. The C++ range checks on intermediate values have no counterpart, since Lean's integers cannot overflow.
* `check p a b text` requires a valid net, strictly positive margins on every face in every slab, a positive late tick b with a < b, strict upper prefix tests through a wherever a is later than the slab start, and a strict lower test at b in the slab that ends at or contains b. The replay must reach b. The ticks are supplied and tested.
* `Physical p x l h` bounds the delay in ps between l/(10⁹m) and h/(10⁹m) for every rational tick time t/q between the two rounded hits and every rational duration r/d in range, with q,d > 0. `times_exact` evaluates l and h for the three examples. Grid and slab counts describe the model and certificate size. They do not measure program runtime.
* The netlists in Examples.lean are transcriptions of the three files in [examples](examples/). The control tables in [lean/data](lean/data/) are proposals of `src/propose.cpp` written as decimal numbers. Nothing about their origin is assumed.

[ReplayK.lean](lean/ReplayK.lean) proves equality between the two Lean versions of the slab calculation. The separate decoded blocks use literal controls with checked joins. Matching those literals to the text files is an external check.

## Rebuilding and trust

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to its executable. The script copies the three tables into the temporary build so the relative paths in [Examples.lean](lean/Examples.lean) work. It builds all 151 modules serially and compares all 322 reports byte for byte with [lean/AXIOMS.txt](lean/AXIOMS.txt). No C compiler is needed for this check.

The general delay theorem, the pointwise results and the decoded ramp and point proofs use only dependencies from `propext`, `Classical.choice` and `Quot.sound`. Only the old `Examples.lean` uses `native_decide`. Exactly **`Delay.Path.chain_table`, `Delay.Path.point_table`, `Delay.Path.ramp_table`, `Delay.Path.chain_delay`, `Delay.Path.point_delay` and `Delay.Path.ramp_delay`** additionally depend on `Lean.ofReduceBool`, trusting the Lean compiler and runtime. This includes the chain example. The main conditional claim `waveDelay` has no native dependency.

Proofs, programs and text were written with heavy use of AI systems. No human expert or journal has reviewed this work.
