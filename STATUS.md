# Partial Lean proof

The continuous step is a **hypothesis** in Lean. Every statement below about a delay has the form "if a trajectory satisfies `Models`, then …". `Models` is defined in [Path.lean](lean/Path.lean) and explained below. That the circuit's trajectories satisfy it is the mathematical argument of the [paper](paper.pdf), which is not formalised.

| Claim of the README and paper | Coverage |
|---|---|
| For every accepted file and every fixed parameter vector, the first half-supply delay lies in the returned interval | **PROVED in part**: `checked_delay` proves it for every valid netlist of 1 to 32 stages, every allowed grid and any number of slabs, given the hypotheses |
| Conversion from the common clock to ps, with the ramp duration anywhere in its range and crossings before or after the end of the ramp | **PROVED in full** by `clock_mono`, `ramp_between` and `scale_clock`, for all rational times and durations |
| `examples/chain.net` gives [42.550953, 65.3491685] ps | **PROVED in part**: `chain_delay` in [Examples.lean](lean/Examples.lean), given the hypotheses. The integer replay of its 1,397 slabs is proved outright by `chain_table` |
| `examples/point.net` and `examples/ramp.net` | **PROVED in part**: `point_delay` with [15.6150075, 15.6178485] ps and `ramp_delay` with [5.44840490625, 7.5566925] ps, given the hypotheses. The replays of 413 and 241 slabs are proved outright |
| Circuit equations, charge cancellation, strict face argument, extreme currents, chord padding, elimination, existence and continuation, first hit from continuity | **NOT covered**. This is the content of the hypotheses |
| Spread of at least 12.6202028 ps for the chain, length tests | **NOT covered** |
| The 30-path benchmark, its 267 proofs, the 29 proved misses, sampling estimates and all percentages | **NOT covered** |
| The C++ checker and proposal program, integer overflow, file format and parser | **NOT covered**. Lean has its own version of the checker's formulas on unbounded integers |

## The hypotheses

A `Trace` stands for one trajectory at fixed parameters. `floor k i a b` and `ceil k i a b` are observation i at the fraction b/(a+b) of slab k, multiplied by 10¹²(a+b)² and rounded down and up. `hitLo` and `hitHi` are the first passage time in units of 1/100,000 slab, rounded down and up. `Models p x` is the conjunction of four assumptions about it.

1. `ODEstep`: take any slab whose bands are ordered and contain the trajectory at the start of the slab. If the trajectory leaves the bands during this slab, then for at least one face some weighted average of its two integer endpoint margins is not positive. This is where the differential equation, the parameter box, the current bounds and the projections enter.
2. `Joined`: the values at the end of a slab are the values at the start of the next.
3. `Passage`: if the upper curve of the output stays below half supply over the first part of a slab, there is no hit in that part. If the lower curve is above half supply at a point, the hit is no later.
4. `AtKnot x 0`: the trajectory starts at the prescribed values, zero for x, y and w, and 0 or 1 V for an internal node.

[Interface.lean](lean/Interface.lean) proves that these four assumptions can hold together: the signal t/10 satisfies them for its own exact slope test, and `certificate` then encloses its crossing at t = 5 between 4 and 6. It does not show this for a gate path. No Lean example of a gate trajectory is given, because that would require the differential equation.

## Reading the computations

* `Net` holds the ramp range in fs, the gates in signal order with load range, link and threshold offset ranges in the units of the README, the grid m and the choice of paired or voltage-only observations. `Net.valid` states the input limits of the README.
* The controls are integers in units of 10⁻¹² V, in the order x, y, z, w per stage, skipping absent observations. The first control of a slab is the last control of the one before.
* `inspect` follows `src/check.cpp`: the elimination messages from both sides, the 16-way split when two switches prefer opposite gate ends, the projections and the padding. It returns two margins per face. They are written to follow those of `src/check.cpp`. This agreement is not proved. The C++ range checks on intermediate values have no counterpart, since Lean's integers cannot overflow.
* `check p a b text` requires a valid net, strictly positive margins on every face in every slab, an upper output curve strictly below half supply up to tick a and a lower one strictly above it at tick b. The ticks are supplied with the theorem and tested, not searched for.
* `Physical p x l h` says: for every rational time t/q between the two rounded hits and every rational duration r/d in the ramp range, the delay in ps lies between l and h divided by 10⁹m. `times_exact` evaluates l and h for the three examples.
* The netlists in Examples.lean are transcriptions of the three files in [examples](examples/). The control tables in [lean/data](lean/data/) are proposals of `src/propose.cpp` written as decimal numbers. Nothing about their origin is assumed.

## Rebuilding and trust

`sh check.sh` rejects proof holes and added axioms in the sources, builds serially in a fresh temporary directory and compares the reports with [AXIOMS.txt](lean/AXIOMS.txt). Nothing is downloaded. The Lean files read the tables from `../data/*.txt` in that temporary directory, so use the script to build them.

The general theorems and the example of the hypotheses use only `propext`, `Classical.choice` and `Quot.sound`. The three replays use `native_decide`. Therefore **`Delay.Path.chain_table`, `point_table`, `ramp_table`, `chain_delay`, `point_delay` and `ramp_delay` depend on `Lean.ofReduceBool`** and trust the Lean compiler and runtime. If a C compiler is present as `cc`, the script first compiles the definitions with it to save time, and the tables then trust that compiler too. `LEAN_ONLY=1 sh check.sh` avoids this and uses Lean's interpreter.

As with the paper, the formalization and its review used AI systems extensively. No human expert or journal has reviewed this work.
