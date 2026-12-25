# Replaying and interpreting the evidence

## Scope of checking

The [paper](paper.pdf) specifies the real-valued equation and the proof. The proposed bands are untrusted. Neither the generator’s convergence test nor any simulated delay enters the face inequalities. Each observation starts at its prescribed value and reuses its preceding end exactly. The checker uses the upper band to rule out early hits and requires the lower band to exceed half supply at a later time. It derives the delay interval itself.

The certificate binds to the complete canonical circuit. The generator and checker share the parser and conventions. Trust still includes the transcription, model, proof argument, checker, compiler and integer execution. This is a mathematical argument supported by executable checks, without formal verification of the C++ implementation.

An invalid file may fail even if its conclusion is true. A rejected proposal supplies no interval. A certificate can be valid for more than one set of parameters if deliberately rebound and checked again. A header binds a replay to the given circuit and provides no proof of provenance.

* `src/propose.cpp` iterates floating endpoint tangents. The paired mode adds normalized row charge and a combined charge for each driving stack. The alternative `--mode voltage` uses only voltage bands. The default tries 20, 32, 40, 64 and 100 steps per normalized time unit on proposal failure. Exit on a checker error. The search caps control data at 64,000,000 bytes.
* `src/check.cpp` performs a separate integer replay, built with `-ftrapv`. It checks every slab through the late event, including strict derivatives on the closed sides at both ends. Controls must lie strictly between −2 and 2 in scaled physical units. Calculated outward quotients have an additional range check. An overflow trap or failed range check yields no acceptance.
* `reference.py` is a slow check for trusted canonical paired examples with valid parameters. It uses unbounded Python integers, enumerates gate and threshold endpoint choices, reconstructs elimination for each voltage face and scans the two event grids. The tests exercise both stack orientations. For the full mixed example, run `python3 -B reference.py examples/chain.net chain.cert` after producing that certificate. Use the C++ checker for arbitrary input.
* `src/sample.cpp` integrates physical drain and internal voltages. It connects transistors by NAND and NOR type, solves the physical negative-off-diagonal matrix and interpolates the first observed threshold crossing. This simulator never supplies certified bounds.
* `tests_local.py` checks mismatched files, wrong gates and explicit ties, integer grammar, truncation, trailing data, a tangent meeting its opposite, a modified header with incompatible controls, fixed parameters, touching boxes and an in-ramp event. A timing interval touching another interval gives no strict separation.

## File contract

The ASCII first line is `PDP1 m mode` terminated by LF, with mode 1 for paired or 0 for voltage. Allowed grids are 5, 10, 16, 20, 25, 32, 40, 50, 64, 80, 100, 125, 160, 200, 250, 400 and 500. Canonical netlist lines follow, normalized to single spaces, integer values without redundant signs or zeros and LF at the end of every line. The checker constructs those bytes from the supplied netlist and compares them exactly.

The rest is a stream of signed 64-bit little-endian controls in units of 10⁻¹². Traverse slabs, stages, then observations x, y, z, w in that order, skipping absent observations. For each observation store lower middle, lower end, upper middle and upper end. Starts are implicit. The input clock and the final delay are never supplied by the file. The checker subdivides the event slabs on a grid of 100,000 parts per slab. Exact integer delay numerators share denominator 10⁹ times m in ps.

## Benchmark construction

Python's random path seed is 8501. Each of the 30 paths starts with a uniform integer duration center in 7,000–13,000 fs. At each of eight stages choose uniformly among INV, NAND2 and NOR2, then a load center in 900–1,200 aF and a link in 0–90 aF, all inclusive. Radii are 1,000 fs, 35 aF and 30 mV for every individual threshold. There are 29–41 independent axes in these instances. No replacements are made.

The separate nine length checks repeat a 1,000 aF inverter with a 100 aF link and fixed 10 ps input, or repeat the eight-stage example with 50 or 80 aF links. Each stage has its own device parameters. Mixed stages have independent 975–1,025 aF loads and the shared ramp is 9–11 ps. These checks do not enter the 30-path means.

The corner rule takes the larger delay of the all-high and all-low vertices. The opposed variant reverses the offset bits for the opponent and for a fixed device if it acts against that stage's transition. Axis order is ramp, then each load followed by the listed offsets. Links stay fixed. In [witnesses.csv](witnesses.csv) 1 means upper, 0 lower. The changed-device column uses one-based stage numbers. Partner changes on r24 and r28 are both in opposing stacks.

For each direction the endpoint search starts at the corresponding common vertex, opposed vertex, and the mixed bit vector whose zero-based bit j is 1 if (17j+3) modulo 7 is below 3. Sweep in axis order at 12 steps/ps, retaining flips that improve the score by more than 10⁻⁸ ps. Stop after five sweeps or one unchanged sweep. Choose the best result of the three starts, then rescore at 100 steps/ps. There is no optimality or equal-cost claim.

For path j starting at 1, use MT19937 seeded with 85000+j. Take consecutive 32-bit words divided by 2³². Each coordinate has a discrete uniform grid including zero and excluding one. Each vector is fixed throughout a run. The numerical RK4 ramp uses the ceiling of duration times steps/ps steps, landing exactly on its knot in the grid definition. Select the largest delay at 12 steps/ps and refine only that vector at 100. The 6 and 12 steps/ps grids picked identical indices in every batch. Their largest observed discrepancy across 30,000 samples was under 0.000316 ps. Agreement is a diagnostic. The Python benchmark reconstructs the selected vector from the seed and index with a second implementation of MT19937. It rounds each exact coordinate down and up to whole netlist units. The checker proves a delay interval for this entire small box. The auxiliary 10 and 100 prefixes use the same selection and refinement, and the vertex experiment thresholds the same words at half scale.

Both corner rules and the Monte Carlo selection use the same slow witness for comparison. The slow search starts from SS and its opposed variant as well as the mixed start. The fast search uses FF and its opposed variant along with the same mixed start. The certified comparisons cover both members of each pair and just the selected uniform vector per path.

Each random row needs eight checks. They cover the box, fast and slow witnesses, two common vertices, two opposed vertices and the selected sample box. Each length row needs only the first three. Thus 30 × 8 + 9 × 3 = 267. The fixed grid choices in `benchmark.py` include refinements chosen to resolve small separations, up to 400 for the slow witness and SS. The whole-box grid is 20 except for r13 at 32. Choosing proof resolution after inspecting preliminary gaps does not alter the two compared vectors.

## Columns and exact arithmetic

Let [L,U] cover the entire box, S be the lower endpoint at a feasible slow point and F the upper endpoint at a feasible fast point. For a candidate's certified interval [a,b], combine pairs by maxima of the two lower and two upper endpoints. With positive delays, S ≤ M ≤ U for the true supremum M.

| Quantity | Formula or meaning |
|---|---|
| `*_margin_ps` | max(0,S−b). Only a positive value proves a strict miss. |
| `*_min_pct`, `*_max_pct` | 100 max(0,1−b/S) and 100(1−a/U). |
| `spread_min_ps`, `width_ratio_cap` | S−F and (U−L)/(S−F). |
| `excess_cap_pct` | 100(U/S−1), a cap on proof excess over M. |
| `search_ps`, `*_est_ps`, `*_est_pct` | Numerical search result R, candidate X, and 100(1−X/R). The excess estimate uses 100(U/R−1). |
| `selected_*` | The exact delay of the numerically chosen vector, enclosed via its integer box, or its refined estimate where marked. |
| `reported_*` | Use the refined MC value X printed in the raw simulation record, before rounding for the CSV. With a=b=X, the bounds compare that number alone with M. They do not enclose integration error. |
| `winner_index`, `grid_change_ps` | Zero-based sample index and largest absolute 6-to-12 grid change on that path. |

Means weight paths equally. Certified limits are rounded outward. The raw decimal simulation records in the optional save directory carry more precision than the displayed estimates. Each named endpoint line contains estimates at 10, 40 and 100 steps/ps and its bit string. The MC line contains the coarse and finer maxima, refined selected value, finer and coarse indices, maximum absolute change, then refined estimates for the two prefixes and the binary vertex experiment.

## More context

[Harkness and Lopresti](https://doi.org/10.1109/43.177402) studied interval uncertainty in RC timing analysis. [Kulshreshtha and colleagues](https://cecs.uci.edu/~papers/compendium94-03/papers/2000/iccad00/pdffiles/08a_3.pdf) used embedded numerical simulation in transistor-level timing analysis. [Q. Y. Tang and C. J. Spanos](https://doi.org/10.1117/12.814262) used interval-valued simulation to estimate statistical performance. Our target is first passage for every parameter vector of the stated nonlinear path, with a separately replayable certificate.

