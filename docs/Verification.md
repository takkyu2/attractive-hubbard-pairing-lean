# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof entry point](../Solution.lean) · [Proof guide](Proof.md) ·
[Module architecture](Modules.md) · [Compare log](verification/compare.log) ·
[Question export log](verification/question.log) ·
[Single-pass verify log](verification/verify.log) ·
[Input manifest](verification/sources.sha256)

This document records the clean Linux x86-64 verification completed on
2026-12-29 UTC directly on this exact 2,631-file Lean source tree (after
pruning 123 unreachable auxiliary proof files so that Lake builds only the two
roots `Challenge` and `Solution`), together with the static contract and
manifest audits on this standalone repository. These records represent a local
self-assessment and do not imply hosted Palomar certification or independent
peer review.

## 1. Dual-kernel comparison and audit summary

[`comparator.json`](../comparator.json) compares three targets
(`AH.fermions`, `AH.peierls_response`, `AH.paired_phases`) between
[`Challenge.lean`](../Challenge.lean) (which imports only Mathlib and declares
three private question-only axioms `problem₁`, `problem₂`, `problem₃`) and
[`Solution.lean`](../Solution.lean) (which never imports `Challenge.lean`).
The tracked `comparator.json` omits `external_kernels` and allows only
`[propext, Classical.choice, Quot.sound]`.

| Verification run (2026-12-29 UTC) | Log | Exit | Key observed metrics |
| --- | --- | ---: | --- |
| Fresh single-pass build (`VERIFY_JOBS=4`), full-library axiom audit, and three independent Python checks | [`verify.log`](verification/verify.log) | `0` | `1h40m00s` (`5,999.89 s`) cold build wall time (`12,263` Lake jobs); GNU `time -v` max RSS `5,610,436 KiB` (`~5.35 GiB`); all `2,630` proof modules and **`72,193`** local declarations checked via `scripts/axioms.py` (`[propext, Classical.choice, Quot.sound]` only, `0` warnings); `scripts/{electron,records,exact}.py` all passed |
| Dual-kernel Lake Comparator (`con-ron --jobs=2 --verified` + Lean default kernel inside `bubblewrap`) | [`compare.log`](verification/compare.log) | `0` | `2m46.52s` wall time; GNU `time -v` max RSS `1,444,408 KiB` (`~1.38 GiB`); `con-ron` accepted **`67,913`** exported declarations, Lean default kernel accepted the identical export, `Your solution is okay!` |
| Standalone canonical-alias `Challenge.lean` export check | [`question.log`](verification/question.log) | `0` | Direct `lean -o` under canonical alias vs project build on the byte-identical `Challenge.lean`: **`76,259,023`** identical export bytes (SHA-256 `af5dfee7c2c2e973bc31b52eaf2ed25832d111ab81a9341e67275a35ae34e7de`) |

All `2,631` `.lean` files committed in this standalone repository (`228,668`
physical lines, longest file `371` lines; `Solution.lean` transitive closure
`2,630` proof modules, zero unused proof files) are 100% byte-for-byte
identical to the Linux-verified tree recorded in [`verify.log`](verification/verify.log)
and [`compare.log`](verification/compare.log).

## 2. Independent finite-system convention checks (outside `comparator.json`)

These three deterministic Python scripts implement their own independent
matrices and exact arithmetic, read no Lean output, and supply no data to any
Lean proof (recorded in [`verify.log`](verification/verify.log)):

1. **Finite Fock-space Peierls and Kubo check ([`scripts/electron.py`](../scripts/electron.py)):**
   constructs interleaved site-spin Jordan–Wigner annihilators on periodic
   systems of shape `(4,)` (`256` states), `(5,)` (`1,024` states), and
   `(3, 2)` (`4,096` states) at $\nu = 0.32$, $t = 0.5$, $U = 3.25$,
   $\beta = 1.7$ (outside the asymptotic theorem window), checking CAR,
   Hermiticity, full grand-canonical trace over all particle-number sectors,
   seam-vs-distributed twist invariance at $\varphi = 0.73$, and agreement of
   spectral Kubo curvature with five-point finite differences of $F_i(\varphi)$
   within $2 \times 10^{-8}$. A separate two-particle projection test on
   $d \in \lbrace 2, 3 \rbrace$, $L \in \lbrace 4, 5 \rbrace$ verifies the
   second-order pair-hopping scale $J = 2 t^2 / U$, pair phase $2 a$, and band
   minimum $J [-\nu + 2 (1 - \cos(\varphi / L))]$.
2. **Exhaustive spacetime determinant check ([`scripts/records.py`](../scripts/records.py)):**
   enumerates all $2{,}401$ records ($V = 3$, $4$ steps; `1,218` singular) and
   $729$ records ($V = 4$, $3$ steps; `192` singular), verifying exact
   determinant, signed cofactor, complex-step derivative (step $10^{-12}$), and
   two-spin matrix-power identities within tolerance $2 \times 10^{-10}$, as
   well as the entrance/mark factor-of-two inequality (`1.12738951` and
   `1.02064427`).
3. **Exact SymPy rational block-inverse and Schur-complement check ([`scripts/exact.py`](../scripts/exact.py)):**
   verifies `689` matched-interval blocks (including single links of weight
   $10^{12}$ with vanishing reverse block), confirms the control counterexample
   $8 I_2$ outside `safeBack` (reverse entry magnitude `4`), and verifies `125`
   exterior Schur-complement determinant-ratio identities (`45` singular new
   matrices, zero exterior block $D = 0$) under independent row and column
   permutations.

## 3. Source-integrity and release fingerprints

All `2,631` `.lean` files committed in this standalone repository are 100%
byte-for-byte identical to the Linux-verified build recorded in Section 1
(enforced by `CODE_ONLY_LEAN_SHA` in [`scripts/check.py`](../scripts/check.py)
and [`docs/verification/sources.sha256`](verification/sources.sha256)). Every
proof file (`2,567` in `Pairing/`, `62` in `QXY/`, plus `Solution.lean`) lies
inside `Solution.lean`'s transitive import closure (zero unreachable proof
modules).

| Item | Checked value |
| --- | --- |
| Linux verification host | x86-64 Linux, Python `3.12.3` (NumPy, SciPy, SymPy), `bubblewrap` `0.12.0` |
| Lean toolchain | `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Mathlib | `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `9` pinned packages) |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Official Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| `code-only-lean-sha256` (`2,631` `.lean` files, **invariant**) | `9a202782e0b46d375384f321d2a465fe5c3bcd489e0eb99800489bf34d34feef` |
| Verified `lean-sha256` (`2,631` `.lean` files) | `193abd7fe8463dee9f66a8f2c5cf921a12d97365875ef9941b15177dbcc652af` |
| `Challenge.lean` (`228` lines, `9,868` bytes, unchanged) | `fce1aa49c8391c1c17b11c55914c87861c5a07ece55c1c26de97ba154c8325a5` |
| Manifest ([`docs/verification/sources.sha256`](verification/sources.sha256)) | `2,648` verified input digests checked by `python3 -B scripts/check.py --manifest` |

## 4. Reproducing the checks

Offline static contract and manifest verification (no Lean installation
required):

```bash
python3 -B scripts/check.py --manifest
```

Full Linux x86-64 build, full-library axiom audit, independent Python checks,
and dual-kernel Lake Comparator replay (requires Lean `4.36.0`, Mathlib
`v4.36.0` cache, `bubblewrap`, and Palomar's pinned `con-ron` binary):

```bash
set -euo pipefail
lake exe cache get
VERIFY_JOBS=4 python3 -B -u scripts/meter.py scripts/verify.sh
python3 -B -u scripts/meter.py scripts/compare.sh
```

Note that `scripts/meter.py` samples proportional set size (PSS) via Linux
`/proc/<pid>/smaps_rollup` at five-second intervals; point-in-time PSS samples
are local reference measurements rather than hosted-runner cgroup limits.
