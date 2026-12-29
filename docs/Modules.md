# Module Architecture

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof entry point](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification and reproduction](Verification.md)

The repository contains **2,631** Lean 4.36.0 `module` files totaling
**228,668** physical lines (longest file:
[`Pairing/SeasonKeyOutput.lean`](../Pairing/SeasonKeyOutput.lean) at `371`
lines; independent specification [`Challenge.lean`](../Challenge.lean) at `228`
lines and `9,868` bytes).

## Library partition by proof layer

Every `.lean` file in the repository belongs to exactly one of the nine layers
below (file and physical-line counts sum exactly to `2,631` files and
`228,668` lines):

| Layer | Files | Physical lines | Namespaces and mathematical role |
| --- | ---: | ---: | --- |
| 1. Specifications and top-level assembly | 14 | 921 | `Challenge`, `Solution`, `AH.Ordered` (`OrderDomain`, `OrderScale`, `OrderAdjacent`, `OrderFields`, `OrderThree`, `OrderTwo`, `OrderJoint`, `OrderOccupation`, `AxisJoint`, `TorqueTwo`, `TorqueThree`, `TorqueResult`) |
| 2. Microscopic fermions, Peierls twists, and electronic energy, density, and 2D upper bounds | 200 | 18,980 | `AH`, `AH.Flux`, `AH.GibbsTrace`, `AH.Spectral`, `AH.Planar`, `AH.Block`, `AH.Rotation`, `AH.Jastrow`, `AH.Paired`, `AH.Walk`, `AH.Cell`, `AH.Strong`, `AH.Effective.*`, `AH.Cluster`, `AH.Second`, `AH.Strict`, `AH.Slow`, `AH.Transport`, `AH.Supply`, `AH.Potential`, `AH.Kraus`, `AH.Mixed`, `AH.Board`, `AH.Tensor`, `AH.Renewal` |
| 3. Opposite-spin decay and gauge polarization | 50 | 4,653 | `AH.Wire.*`, `AH.Polarization`, `AH.Fiber`, `AH.TimeGauge` (linear-step spin-imbalance tracking, site-removal compression, seam polarization, exponential decay of opposite-spin stiffness) |
| 4. Spacetime determinant representation and panel/score bounds | 329 | 26,042 | `AH.Records`, `AH.Split`, `AH.Spread`, `AH.Sweep.*` (pinned two-spin traces, antiperiodic spacetime matrices, cofactor opening, determinant limits, exterior inverse tests, score control) |
| 5. Matched-interval inverse tiles, needles, and local patches | 198 | 15,170 | `AH.Wick.*`, `AH.Copy.*` (quiet and matched-move blocks, one-link needles, weighted inverse decay, local patch closures) |
| 6. Box populations, free walks, contact nets, and reinsertion windows | 1,043 | 86,531 | `AH.Census.*`, `AH.Seed`, `AH.EndPoint`, `AH.Route`, `AH.Swarm`, `AH.Thinning`, `AH.Assigned` (exponential box-occupation moments, path erasure involution, tilted bridge heat bounds, repeated-return collision control, arrival marking) |
| 7. Exact weight factorization, fibre mixtures, and finite-mesh limits | 148 | 8,713 | `AH.Fibre.*` (telescoped determinant-square factorization, contact resampling, nonnegative fibre mixtures, cofinal mesh-limit passage) |
| 8. Labeled assignments, 3D random-path overlap, 2D Gaussian packets, and QXY engine | 407 | 29,084 | `QXY.*` (62 files), `AH.Label.*`, `AH.Roll.*`, `AH.Cubic.*`, `AH.Quotas`, `AH.Detour`, `AH.Park.*`, `AH.Plate.*`, `AH.Risk.*`, `AH.Tie.*`, `AH.Veil.*` (constrained binomial currents, 3D hierarchical random paths, 2D Gaussian-plus-polymer repair, integer-current dipole and winding lower bounds) |
| 9. Season schedules, atlas classification, and planar/cubic/axis stiffness stacks | 242 | 38,574 | `AH.Mosaic.*`, `AH.Stack` (iterative endpoint classification, output-reserve preservation, cubic and planar supply theorems, multi-plane conditional variance stacking) |
| **Total** | **2,631** | **228,668** | **2,567 `Pairing/` + 62 `QXY/` + `Challenge.lean` + `Solution.lean`** |

## Key entry-point modules

| Module | Lines | Key declarations and role |
| --- | ---: | --- |
| [`Challenge.lean`](../Challenge.lean) | 228 | Standalone Mathlib-only specification of the model, `CAR`, `TwistLaw`, `PairBounds`, `FluxBounds`, `Superfluid`, `LowTemperature`, and the three target headers |
| [`Solution.lean`](../Solution.lean) | 15 | Public proof entry point exporting `AH.fermions`, `AH.peierls_response`, and `AH.paired_phases` (no import of `Challenge.lean`) |
| [`Pairing/Model.lean`](../Pairing/Model.lean) | 84 | Solution-side microscopic Fock space, Hamiltonian, thermal averages, torus geometry, `scale`, and `chem` |
| [`Pairing/CAR.lean`](../Pairing/CAR.lean) | 232 | `c_anti`, `c_car`, `hop_up`, `hop_down`, `pair_tensor` |
| [`Pairing/Response.lean`](../Pairing/Response.lean) | 96 | `phases`, `hermitian`, `twisted_trace`, `fluxFree_derivs`, `response_eq`, `diamagnetic` |
| [`Pairing/Questions.lean`](../Pairing/Questions.lean) | 94 | Solution-side statement definitions matching `Challenge.lean` |
| [`Pairing/ModelCheck.lean`](../Pairing/ModelCheck.lean) | 32 | `pairFree_eq`, `helicity_eq`, `canonical` (`AH.fermions`), `physical` (`AH.peierls_response`) |
| [`Pairing/Square.lean`](../Pairing/Square.lean) | 98 | `complete_square`, `H_decomposition`, `electronic_lower` |
| [`Pairing/DuhamelOrder.lean`](../Pairing/DuhamelOrder.lean) | 88 | `evolve_nn`, `trace_comparison` for the site-ordered reference operator |
| [`Pairing/EntropyBound.lean`](../Pairing/EntropyBound.lean) | 110 | `interpolate`, `reference_log` ($\log Z_R(1) \le 1{,}027 V / \tau$) |
| [`Pairing/FreeEnergy.lean`](../Pairing/FreeEnergy.lean) | 69 | `free_energy`, `sharp_budget` ($p \le 4 \nu n_{\mathrm{el}} + 1{,}027 \nu^2$) |
| [`Pairing/Dressing.lean`](../Pairing/Dressing.lean) | 110 | `rotated_odd`, `rotated_kinetic`, `rotated_number`, `dressed_trial` |
| [`Pairing/Planar.lean`](../Pairing/Planar.lean) | 139 | All-temperature 2D Koma–Tasaki bound `power_upper` and `no_order` ($m_L \to 0$) |
| [`Pairing/UpperPlane.lean`](../Pairing/UpperPlane.lean) | 77 | `power_pos`, `planar_upper` (dilute-prefactor 2D power-law upper bound) |
| [`Pairing/SpinResponse.lean`](../Pairing/SpinResponse.lean) | 66 | `spin_response`, `spin_and_pair` ($\lvert \Upsilon_{-, i} \rvert \le 65{,}536 J L^d 2^{-L}$) |
| [`Pairing/DeterminantLimit.lean`](../Pairing/DeterminantLimit.lean) | 59 | `partition_limit`, `correlation_limit`, `stiffness_limit` |
| [`Pairing/Tile.lean`](../Pairing/Tile.lean) | 109 | `Piece.abs_det`, `Piece.inv_bound` (single large block $1/q$ on shortage-excess entries) |
| [`Pairing/Needle.lean`](../Pairing/Needle.lean) | 52 | `needle_back`, `safeBack.bound` (vanishing reverse block for single designated links) |
| [`Pairing/SeasonKeyOutput.lean`](../Pairing/SeasonKeyOutput.lean) | 371 | `key_saved`, `key_output` (longest file; output-reserve and inverse-test preservation) |
| [`Pairing/SeasonCubic.lean`](../Pairing/SeasonCubic.lean) | 49 | `Supply.cubic_lower` (distance-independent 3D pair lower bound) |
| [`Pairing/SeasonSquare.lean`](../Pairing/SeasonSquare.lean) | 86 | `exponent`, `floor2`, `Supply.square_lower` (algebraic 2D pair lower bound) |
| [`Pairing/OrderAdjacent.lean`](../Pairing/OrderAdjacent.lean) | 62 | `cubic_adjacent`, `square_adjacent` (coincident and nearest-neighbor pair coherence) |
| [`Pairing/OrderScale.lean`](../Pairing/OrderScale.lean) | 94 | `span`, `coefficient3`, `coefficient2`, `Small.bound3`, `Small.bound2` |
| [`Pairing/OrderThree.lean`](../Pairing/OrderThree.lean) | 40 | `cubic_pairs` (3D density and ODLRO assembly) |
| [`Pairing/OrderTwo.lean`](../Pairing/OrderTwo.lean) | 42 | `square_pairs` (2D density and two-sided algebraic assembly) |
| [`Pairing/OrderOccupation.lean`](../Pairing/OrderOccupation.lean) | 52 | `linear`, `occupation` ($N_{0, L} \to +\infty$ and $m_L \to 0$ in 2D) |
| [`Pairing/AxisPrice.lean`](../Pairing/AxisPrice.lean) | 97 | `gain`, `lower`, `unit_reward`, `cost`, `small_spin` |
| [`Pairing/AxisResponse.lean`](../Pairing/AxisResponse.lean) | 71 | `Supply.axis_current`, `Supply.response` |
| [`Pairing/EditionResponse.lean`](../Pairing/EditionResponse.lean) | 56 | `current_lower`, `stiffness_lower` |
| [`Pairing/TorqueThree.lean`](../Pairing/TorqueThree.lean) | 46 | `turns3` (3D stiffness across all three axes) |
| [`Pairing/TorqueTwo.lean`](../Pairing/TorqueTwo.lean) | 44 | `turns2` (2D stiffness across both axes) |
| [`Pairing/TorqueResult.lean`](../Pairing/TorqueResult.lean) | 68 | `joined`, `Joint.observables`, `Small.superfluid`, `low_temperature` (`AH.paired_phases`) |
| [`QXY/Soft.lean`](../QXY/Soft.lean) | 111 | `rare = 2^{-520}`, `softness = 2^{-520} / 10^6`, `boltz_smooth` |
| [`QXY/TargetShift.lean`](../QXY/TargetShift.lean) | 121 | `reward`, `shift_cost`, `shifted`, `snap_energy` |

## Upstream module provenance and reachability

- **Exact transitive closure of `Solution` (zero unused proof modules):**
  `Solution.lean` transitively imports **every** proof module in the
  repository: **2,629** local modules (`2,567` in `Pairing/` and `62` in
  `QXY/`), forming a `2,630`-module dependency closure including
  `Solution.lean` (Lake roots: `Challenge` and `Solution` only; all `2,630`
  proof modules and `72,193` local declarations audited under
  `[propext, Classical.choice, Quot.sound]` in
  [`docs/verification/verify.log`](verification/verify.log)).
- **Shared Apache-2.0 infrastructure:** all `62` files in `QXY/` match
  [`takkyu2/quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean)
  (`df28ba81f88ecdfb5dec920e24060fa5fd73487a`) verbatim; six generic utility
  modules in
  `Pairing/{CycleTrace,Pressure,ProductLimit,Shell,SymmetricPart,TraceBoard}.lean`
  adapt corresponding helpers from `quantum-bkt-lean` (with `ProductLimit.lean`
  descending originally from
  [`takkyu2/square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean)); and
  two matrix-exponential / trace-variation modules in
  `Pairing/{Flux,Thermal}.lean` adapt helpers from
  [`takkyu2/cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean).
  All remaining `2,559` modules in `Pairing/` are original to this project.
