# path-delay-prover

**Lean verifies the circuit delay guarantee for accepted Lean tables.** The ramp and point examples have checked delay intervals for every admissible parameter vector in the stated model. The CLI checks a PDP1 binary against a canonical netlist in C++. Lean’s `fromFile` decodes text given a separate network and tick indices. Matching those inputs, units and output to a CLI run is external to Lean. [Lean coverage and limits](STATUS.md).

How long can a signal take to travel through a chain of logic gates? Give this tool the gates and ranges for input rise time, loads and transistor thresholds. It tries to prove a delay range that covers **every combination** in this simplified model. You can use the result to check a timing estimate or show that testing just two extreme settings misses a slower case.

Delay starts at the rising input’s midpoint and ends when the last output **first** reaches half the supply voltage. The tool proposes bounds on the waveforms, then checks them with integer arithmetic. The [paper](paper.pdf) gives the model, proof and results.

## Limits

The result holds for one specified 1 V square-law model of transistor currents. It covers 1–32 inverting stages in series, fixed sensitizing inputs, explicit internal stack nodes and fixed links to adjacent stages. Each uncertain parameter is constant through a run. Every combination in the box is allowed. There is no branching, feedback, simultaneous switching of side inputs, nonlinear capacitance or calibration against silicon. The reader accepts only the grammar below. You must check that it describes the intended circuit.

A proof bounds first passage. It gives no settling guarantee, optimum, manufacturing yield or signoff result. Search may fail, particularly for wide ranges, stiff stacks or strong coupling. Any failure, interruption, rejection or missing final crossing is inconclusive.

## Prior work and contribution

[Horowitz, §5.4.2](https://vlsiweb.stanford.edu/people/alum/pdf/8401_Horowitz_TimingModels.pdf#page=104) used summed charge for MOS waveform bounds. [Coho](https://www.cs.ubc.ca/~mrg/mypapers/hs99.pdf) enclosed nonlinear flows by analyzing faces. [Ahmadi and Najm](https://www.eecg.utoronto.ca/~najm/papers/iccad03-rubil.pdf) analyzed local supply mismatch beyond common settings. [Qian and Platzer](https://arxiv.org/abs/2611.25303) describe separate proof checking for polynomial ODE reachability.

Here the checker combines quadratic voltage bands, a capacitor-row charge band and a second band adding the internal charge of a driving stack. The sum cancels the series switch current. The difference limits the possible internal voltage. We supply this construction, runnable code and a checked benchmark. We make no general priority claim.

[certified-path-delay](https://github.com/dIHlHIb/certified-path-delay) replays fixed eight-stage examples (v2 adds EKV-based paths), while this tool generates and checks certificates for user-specified square-law paths.

## Run the tool

Run in this directory with Python 3.10+ and a C++17 compiler supporting signed `__int128` and `-ftrapv` on a little-endian POSIX system. Python needs only its standard library. The default compiler is `c++`. Set `CXX` to a compiler executable if necessary. No installation or network access is needed.

```sh
python3 -B run.py prove examples/chain.net chain.cert
```

Expected output starts with `Proved first half-supply delay [42.550953, 65.349169] ps`. The exact upper endpoint is 65.3491685 ps. The display rounds out. Choose a new certificate filename. Temporary executables are built from source on each invocation.

| Task | Command |
|---|---|
| Replay a saved proof against a supplied netlist | `python3 -B run.py check examples/chain.net chain.cert` |
| Try two stacks with point parameters | `python3 -B run.py prove examples/point.net point.cert` |
| Check a hit during the ramp | `python3 -B run.py prove examples/ramp.net ramp.cert --grid 32` |
| Check the smallest positive corner margin | `python3 -B run.py compare r29` |
| See the unresolved case | `python3 -B run.py compare r27` |
| Run adversarial and small independent checks | `python3 -B run.py test` |
| Rebuild the tables and check 267 proofs | `python3 -B run.py reproduce` |

To reproduce the full experiment from a clean copy, run `python3 -B run.py reproduce`. One serial run took about 162 seconds. Runtime depends on the machine. It rebuilds the input paths, simulations, searches and certificates, checking one certificate at a time. No archived proof is needed. Add `--save new_directory` to keep the tables, netlists and numerical records. The floating proposal can vary with compiler and platform. A replayed bound is valid independently of whether another system regenerates identical controls. Table verification requires matching certified columns and allows small variation in numerical diagnostics.

## Input

Use whitespace-separated decimal integers. Blank lines and comments starting at `#` are allowed. Use printable ASCII, tabs and ordinary line endings. The reader allows up to 4,096 lines and 8,192 characters per line. Start at stage 1, in signal order.

```text
RAMP 9000 11000
INV   975 1025 80  -30 30 -30 30
NAND2 975 1025 80  -25 30 -30 20 -10 10 -30 30
NOR2  975 1025 60  -30 30 -30 30 -30 30 -30 30
```

* `RAMP` gives the minimum and maximum full rise time in fs, from 1,000 to 30,000. The input rises linearly from 0 to 1 V and then holds. For a positive slope range in V/ps, divide 1,000 by its upper and lower endpoints respectively. Round the shorter duration down and the longer one up to whole fs. Both must fit the allowed range.
* A gate row starts with type, minimum and maximum **total diagonal** capacitance in aF (500–5,000) and the fixed link to the previous stage in aF (0–1,000). The first link goes to the input. The final outgoing link is zero. Add both incident links to a shunt load before entering it. The minimum total must exceed their sum.
* Each following pair gives minimum and maximum signed offset in mV (−100 to 100) added to a 350 mV threshold magnitude. Repeat an endpoint for a fixed quantity. List the path-controlled driver, path-controlled opponent, then the fixed series partner and fixed parallel device if present. Drivers are nMOS on odd stages and pMOS on even stages.
* One input switches. NAND2 ties the other input to 1 V and starts its internal node at 0 V. NOR2 ties the other input to 0 V and starts its internal node at 1 V. Each internal node has a 250 aF shunt. The switching series device is adjacent to the output. The stack drives on odd NAND2 and even NOR2 stages. On the opposite orientations it opposes. There is no syntax for changing the ties.

## What the comparison shows

On 30 synthetic eight-stage paths, we compared two common settings (all parameters high or all low) with a search over mixed settings. The larger of the two simulated delays fell **0.01390%** short of the numerical search result on average. The largest estimated gap was 0.05418%. The Monte Carlo comparison uses **one vector per path**, selected by simulation from 1,000 draws. Its estimated mean gap to the same search was **6.82843%**. These estimates use equal path weights. The true worst delays are unknown.

| Method | Paths with a proved slower point | Mean estimated gap in ps | Mean estimated gap | Proved range for mean gap to true worst |
|---|---:|---:|---:|---:|
| SS/FF, both common vertices | 29/30 | 0.008747 | 0.01390% | 0.00918–7.10407% |
| Opposed pair | 30/30 | 0.068772 | 0.11306% | 0.10063–7.20252% |
| Numerically selected vector, then enclosed (1,000 draws per path) | 30/30 | 4.173817 | 6.82843% | 6.56285–13.70117% |

The search proposes a setting called a witness. On each path, subtract the higher of the two corner upper bounds from the witness’s lower bound. This proves that the two settings miss a slower point on **at least 29 of 30 paths**. The 29 positive lower bounds on the gap range from **0.00020435 to 0.0256306 ps**. On r29 a single change at stage 5 gives 56.823985625 − 56.823781275 = 0.00020435 ps. All 29 witnesses retain the high loads and ramp duration and lower one to four opposing thresholds. On r27 the search returned SS itself. This leaves its worst-case status open. Across the 30 paths, the mean relative excess of the proved upper bounds over the true worst delays is at most 7.680%.

[All 30 paths](comparison.csv) · [Witness choices](witnesses.csv) · [Nine length tests](lengths.csv) · [Experiment and certificate format](DETAILS.md)

### Fairness of the baselines

SS/FF here means synchronizing every threshold magnitude, load and duration at the high or low endpoint. This is a precise shortcut to test on a Cartesian box. Actual [foundry corner models](https://gf180mcu-pdk.readthedocs.io/en/latest/analog/model_parameters/HV/HV_2_4.html) specify device characteristics and can include additional skew cases. The experiment cannot evaluate an industrial corner flow. The opposed pair reverses the thresholds of opposing devices at each common setting. The slow-point search starts at the high setting, its opposed variant and a fixed mixed setting. The methods use different evaluation budgets.

One batch of 1,000 independent-axis uniform pseudorandom vectors is a reproducible budget. It has no calibrated probability model or general tail guarantee. Even under ideal independent sampling, the chance of missing a prescribed set of probability 0.001 is about 37% in 1,000 draws. In these paths the estimated mean gaps at 10, 100 and 1,000 draws were 9.84831%, 8.02140% and 6.82843%. Drawing binary endpoints from the same random words reduced the 1,000-draw estimate to 2.74967%. These additional numerical checks illustrate sensitivity to sample count and distribution. For each batch the checker bounds the true delay of the vector with the largest simulated delay at 12 steps/ps. It does not establish which draw was actually slowest or that the witness beats the true batch maximum.

## Review and license

The proofs, programs and text were written with heavy use of AI systems. Two independent AI reviews of the original paper re-derived the enclosure and comparison arguments. One replayed the certificates and checked selected examples with a second implementation. The other tested the derivations by exhaustive enumeration on small grids. An independent AI reader compared the earlier waveform and checker statements with the text. The generated data chunks were not read one by one. That review did not cover the integral-equation proof. No human expert or journal has reviewed this work.

Author [dIHlHIb](https://github.com/dIHlHIb). Code is MIT licensed. The text, tables and examples are under CC BY 4.0. See [LICENSE](LICENSE).

## Lean proof of the circuit delay bound

For every table accepted by the Lean checker and every fixed choice of real parameters in its ranges, a solution exists through the last slab. It is unique on that interval. The first time the last output reaches half supply gives a delay in the certified interval. A touch counts even without a sign change. Acceptance still requires a strictly above-half lower bound at the supplied late tick. The hit may occur during the ramp, at its end or later.

The [main theorems](lean/CircuitDelay.lean) are `Delay.Path.Circuit.fromTable` for decoded controls and `fromFile` for the Lean text checker. Both use the integral form of the equations in the [paper](paper.pdf). On every subinterval the voltage change equals the integral of the circuit velocity, with the same parameters on both sides of each join. The proof constructs solutions, checks the full face calculation and rules out earlier hits at **all real times**.

| Circuit | Checked slabs | First half-supply delay in ps | Lean theorem in `Delay.Path.Decoded` |
|---|---:|---:|---|
| Ramp | 241 | [5.44840490625, 7.5566925] | `rampCircuit` |
| Point | 413 | [15.6150075, 15.6178485] | `pointCircuit` |

These [examples](lean/CircuitExamples.lean) use the literal decoded rows checked by the kernel. They require no trajectory, speed estimate, simulation accuracy or externally supplied face bound. `rampRun` and `pointRun` exhibit solutions at specific admissible parameters.

The more general waveform theorem [`Delay.Path.waveDelay`](lean/WaveEnd.lean) still applies to consistent, arbitrarily precise readings at rational times with a zero-start output, a rate bound, the prescribed initial observations and signed increment bounds on the decoded slabs. It gives first touch, exact downward and upward tick rounding and physical delay bounds for every represented duration in range. The interpolating examples illustrate consistency of those assumptions. The circuit proof derives them from the device equations, individual current and charge bounds, pivot sweeps, both message arrays and the final face loop.

The three original text replays used native evaluation. The Lean sources now retain the text inputs, exact endpoint computations and conditional implications for a successful text replay and a `Models` trace. The kernel checks the two decoded examples above. The 1,397-slab chain result [42.550953, 65.3491685] ps still needs a verified replay of that table. Agreement with the C++ programs and the 267 benchmark proofs remains outside Lean.

Run `sh check.sh` with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. The serial check builds every module with the Lean distribution alone and compares every printed dependency list with [AXIOMS.txt](lean/AXIOMS.txt). See [STATUS.md](STATUS.md) for the precise scope and the [Lean guide](lean/README.md) for a route through the proof.
