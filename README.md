# Finite-Temperature Pair Order and Superfluid Stiffness in the Doped Attractive Fermi–Hubbard Model

[Independent specification](Challenge.lean) · [Proof entry point](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module architecture](docs/Modules.md) ·
[Verification and reproduction](docs/Verification.md) ·
[Palomar metadata](formalization.yaml)

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves
finite-temperature on-site $s$-wave pairing order and volume-uniform positive
pair superfluid stiffness for the standard doped (away from half filling)
attractive nearest-neighbor Fermi–Hubbard model on both two-dimensional square
tori and three-dimensional simple cubic tori of arbitrary integer side length
$L = l + 4 \ge 4$ (odd and even parities alike), in the full
$4^{L^d}$-dimensional grand-canonical Gibbs trace without particle-number or
spin-imbalance restrictions.

In a single dilute, strong-attraction, positive-temperature regime with the
hopping-to-attraction ratio $t / U > 0$ held strictly positive before taking
the thermodynamic limit, the formal proof establishes simultaneously:

1. **Three-dimensional off-diagonal long-range order (ODLRO):** both the
   equal-time on-site pair correlation $G(x, y)$ and the uniform pair mode
   density $m_L$ admit a strictly positive lower bound uniform over all pairs
   of sites and all sufficiently large volumes.
2. **Two-dimensional Berezinskii–Kosterlitz–Thouless (BKT) type algebraic
   correlations:** $G(x, y)$ satisfies explicit two-sided power-law bounds in
   the periodic maximum distance $R(y - x)$, while the occupation of the
   uniform pair mode $N_{0, L} = V m_L$ diverges to $+\infty$ and the
   condensate density $m_L$ vanishes as $L \to \infty$.
3. **Positive superfluid pair stiffness in both dimensions:** at every fixed
   finite inverse temperature $\beta$ in the regime, the normalized curvature
   $\Upsilon_{d, L, i}$ of the finite-volume grand potential under a uniform
   electronic Peierls pair twist satisfies a strictly positive,
   volume-independent lower bound along every coordinate axis $i$.

## Microscopic model and observables

Let $d \in \lbrace 2, 3 \rbrace$, $L = \mathrm{side}(l) = l + 4 \ge 4$
($l \in \mathbb{N}$), $\Lambda_L = (\mathbb{Z} / L\mathbb{Z})^d$, and
$V = L^d$. In [`Challenge.lean`](Challenge.lean#L28-L85), the single-spin
annihilation operators $f_x$ act on the $2^V$-dimensional occupation space
`Bits X` using a fixed site ordering `Fintype.equivFin X`, and the two-spin
fermionic annihilation operators on the full $4^V$-dimensional Fock space
`Fock X = Bits X × Bits X` place all spin-up (`false`) modes ahead of all
spin-down (`true`) modes with the global spin-up parity on spin-down operators:

$$
c_{x\uparrow} = f_x \otimes I, \qquad c_{x\downarrow} = P_\uparrow \otimes f_x,
\qquad b_x = c_{x\downarrow} c_{x\uparrow}, \qquad n_{x\sigma} = c_{x\sigma}^\dagger c_{x\sigma}.
$$

Writing $N = \sum_{x, \sigma} n_{x\sigma}$ and
$D = \sum_x n_{x\uparrow} n_{x\downarrow}$, the attractive nearest-neighbor
Fermi–Hubbard Hamiltonian with hopping $t > 0$, attraction magnitude $U > 0$,
and chemical potential $\mu \in \mathbb{R}$ is

$$
H
  = -t \sum_{x \in \Lambda_L} \sum_{i = 1}^{d} \sum_{\sigma \in \lbrace \uparrow, \downarrow \rbrace}
    \bigl(c_{x + e_i, \sigma}^\dagger c_{x\sigma} + c_{x\sigma}^\dagger c_{x + e_i, \sigma}\bigr)
    - U \sum_{x \in \Lambda_L} n_{x\uparrow} n_{x\downarrow}
    - \mu N.
$$

At physical inverse temperature $\beta = 1 / (k_{\mathrm{B}} T) > 0$, the full
grand-canonical partition function, thermal expectation, electron density,
on-site pair two-point function, and uniform pair mode density are

$$
Z = \mathrm{Tr}\bigl(\mathrm{e}^{-\beta H}\bigr), \qquad
\langle A \rangle = \frac{\mathrm{Tr}\bigl(\mathrm{e}^{-\beta H} A\bigr)}{Z}, \qquad
n_{\mathrm{el}} = \frac{\langle N \rangle}{V},
$$

$$
G(x, y) = \langle b_x^\dagger b_y \rangle, \qquad
m_L = \frac{1}{V^2} \sum_{x, y \in \Lambda_L} G(x, y), \qquad
N_{0, L} = V m_L.
$$

To probe superfluid stiffness along coordinate axis $i$, a total pair twist
angle $\varphi \in \mathbb{R}$ around the torus assigns single-electron Peierls
phase $a = \varphi / (2 L)$ to every positive hop along direction $e_i$ for
**both** spin species (and $-a$ on reverse hops), producing the complex
Hamiltonian $H_i(\varphi)$ (`AH.twisted ... i false (φ / (2 * L))`), the
twisted grand potential
$F_i(\varphi) = -\beta^{-1} \log \mathrm{Re}\,\mathrm{Tr}(\mathrm{e}^{-\beta H_i(\varphi)})$
(`AH.pairFree`), and the finite-volume pair helicity modulus (`AH.helicity`)

$$
\Upsilon_{d, L, i} = \frac{L^2}{V} \left.\frac{\mathrm{d}^2}{\mathrm{d}\varphi^2} F_i(\varphi)\right\vert_{\varphi = 0}.
$$

## Three verified comparison targets

[`comparator.json`](comparator.json) compares three public theorems between
[`Challenge.lean`](Challenge.lean) (which imports only Mathlib) and
[`Solution.lean`](Solution.lean) (which never imports `Challenge.lean`):

| Target | Predicate in [`Challenge.lean`](Challenge.lean) | Proof in [`Solution.lean`](Solution.lean) | Summary |
| --- | --- | --- | --- |
| `AH.fermions` | [`CAR`](Challenge.lean#L146-L149) | [`AH.canonical`](Pairing/ModelCheck.lean#L21-L23) | Both canonical anticommutators $\lbrace c_{xs}, c_{yr} \rbrace = 0$ and $\lbrace c_{xs}, c_{yr}^\dagger \rbrace = \delta_{xy}\delta_{sr}$ on every finite type `X` |
| `AH.peierls_response` | [`TwistLaw`](Challenge.lean#L153-L163) | [`AH.physical`](Pairing/ModelCheck.lean#L25-L30) | For every finite torus and $\beta > 0$: real symmetry of $H$, $Z > 0$, exact equality of `twisted` with single-electron Peierls phases $\mathrm{e}^{\pm \mathrm{i} a}$, Hermiticity and strictly positive real exponential trace at every angle, $F_i'(0) = 0$, and genuine differentiability of $F_i'$ at $0$ |
| `AH.paired_phases` | [`LowTemperature`](Challenge.lean#L204-L212) | [`AH.Ordered.low_temperature`](Pairing/TorqueResult.lean#L54-L66) | Simultaneous dilute density bounds, 3D pair ODLRO, 2D two-sided algebraic bounds and occupation limits, and volume-uniform positive stiffness along every axis in both dimensions |

### Exact statement of `AH.paired_phases`

Define the pair-hopping energy scale, chemical-potential parameterization,
interparticle length scale, density scales, temperature threshold, layer
factor, two-dimensional upper-bound exponent, and opposite-spin remainder
([`Challenge.lean`](Challenge.lean#L84-L181)):

$$
J = \frac{2 t^2}{U}, \qquad
\mu_d = -\frac{U}{2} + \frac{(\nu - 4 d) J}{2}, \qquad
s = \left\lceil \frac{K}{\sqrt{\nu}} \right\rceil,
$$

$$
\rho_3 = \nu, \qquad \rho_2 = \nu \log s, \qquad
D_K = 10^{24} + 128 \cdot 256 (K + 1)^2, \qquad
b_3 = 128 s, \qquad b_2 = 1,
$$

$$
\gamma_{t, U, \beta, K, \nu} = \frac{1}{16{,}000{,}000{,}000 \, (\beta J) \, \rho_2}, \qquad
\mathcal{R}_{t, U, d, L} = 65{,}536 \, J \, L^d \, 2^{-L}.
$$

`AH.paired_phases` proves that for every real $K \ge 10^{25}$ there exist
constants $c_3 > 0$, $c_2 > 0$, $\alpha \in (0, 1)$, and $\nu_0 > 0$ such that
for every $\nu \in (0, \nu_0]$, one has $\rho_2 > 0$ and there exists a common
positive hopping threshold $\varepsilon > 0$ (shared by $d = 2$ and $d = 3$)
such that for every $t > 0$ and $U > 0$ satisfying $t / U < \varepsilon$:

**1. Temperature-uniform finite-volume bounds (`PairBounds` and `FluxBounds`).**
For all sufficiently large integers $L = l + 4$ (with a cutoff independent of
$\beta$) and every $\beta \in \mathbb{R}$ satisfying $\nu (\beta J) \ge D_K$:

*Strict dilution away from half filling* (half filling is $n_{\mathrm{el}} = 1$):

$$
\frac{\rho_d}{1{,}600{,}000} \le n_{\mathrm{el}} \le 525{,}000 \, \rho_d, \qquad
n_{\mathrm{el}} < \frac{1}{2} \qquad (d = 2, 3).
$$

*Three-dimensional on-site pair ODLRO:* for all sites $x, y \in (\mathbb{Z}/L\mathbb{Z})^3$,

$$
G(x, y) \ge c_3 \nu^{3/2}, \qquad m_L \ge c_3 \nu^{3/2}.
$$

*Two-dimensional two-sided algebraic pair correlations:*
$\gamma_{t, U, \beta, K, \nu} > 0$, and for all sites
$x, y \in (\mathbb{Z}/L\mathbb{Z})^2$ at periodic maximum distance
$r = R(y - x)$,

$$
c_2 \nu \, (1 + r)^{-\alpha} \le G(x, y) \le 1{,}200{,}000 \, \rho_2 \, (1 + r)^{-\gamma_{t, U, \beta, K, \nu}}.
$$

*Two-sided pair helicity modulus along every coordinate axis:*

$$
\frac{1}{256 \, b_d \, \beta} - \mathcal{R}_{t, U, d, L}
  \le \Upsilon_{d, L, i}
  \le C_d \, J \, \rho_d,
\qquad C_3 = 160{,}000{,}000, \quad C_2 = 110{,}000{,}000.
$$

**2. Volume-uniform positive stiffness and 2D occupation limits (`Superfluid`).**
For each **fixed** finite $\beta$ satisfying $\nu (\beta J) \ge D_K$,
$(512 \, b_d \, \beta)^{-1} > 0$, and for all sufficiently large $L$ (with the
volume cutoff now allowed to depend on $\beta$ to absorb the exponentially
decaying remainder $\mathcal{R}_{t, U, d, L}$):

$$
\Upsilon_{3, L, i} \ge \frac{1}{512 \, b_3 \, \beta} > 0, \qquad
\Upsilon_{2, L, i} \ge \frac{1}{512 \, \beta} > 0
$$

along every coordinate axis $i$, while in two dimensions

$$
\lim_{L \to \infty} N_{0, L} = +\infty, \qquad \lim_{L \to \infty} m_L = 0.
$$

In [`Pairing/OrderScale.lean`](Pairing/OrderScale.lean#L20-L22),
[`Pairing/SeasonSquare.lean`](Pairing/SeasonSquare.lean#L27-L31), and
[`QXY/Soft.lean`](QXY/Soft.lean#L18-L20), the proof uses the explicit
witnesses $A = 16 (K + 1)$, $\delta = 2^{-520} / 10^6$, and
$q(B) = 2 \exp(-\delta (2 B + 8))$:

$$
c_3 = \min\!\left\lbrace \frac{1}{12{,}800{,}000},\; \frac{1}{17{,}424 \, A^3} \right\rbrace, \qquad
c_2 = \min\!\left\lbrace \frac{1}{12{,}800{,}000},\; \frac{q(192)}{32 \, A^2} \right\rbrace, \qquad
\alpha = 384 \, \delta \in (0, 1).
$$

## Scope and explicit non-claims

- **Fixed finite positive temperature:** the certified stiffness lower bounds
  $(512 \, b_d \, \beta)^{-1}$ scale as $1 / \beta$ and vanish as
  $\beta \to \infty$. Neither a ground-state ($T = 0$) stiffness bound nor a
  temperature-uniform $c J \rho_d$ stiffness bound is claimed.
- **Asymptotic dilute strong-coupling regime:** weak or intermediate coupling
  $U / t$, half-filling charge-density-wave competition, and numerical
  sharpness of the explicit constants are outside the theorem.
- **BKT-type low-temperature phase:** in two dimensions the theorem proves
  two-sided algebraic correlation bounds, diverging uniform-mode occupation
  with vanishing condensate fraction, and strictly positive stiffness in the
  low-temperature window. Critical temperatures, uniqueness of transitions,
  exact decay exponents, and the universal BKT jump $2 / \pi$ are not proved.
- **Finite-volume grand-canonical formulation:** all bounds are proved directly
  on finite periodic tori of arbitrary parity without constructing
  infinite-volume KMS states or interchanging limits.

## Verification summary

Verified cleanly from scratch on an x86-64 Linux host on 2026-12-29 UTC directly
on this exact 2,631-file Lean tree (zero unused proof modules) with Lean
`4.36.0` and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

- **Dual-kernel Lake Comparator acceptance ([`docs/verification/compare.log`](docs/verification/compare.log)):**
  exit code `0` (`2m46.52s` wall time, GNU `time -v` max RSS `1,444,408 KiB`
  [`~1.38 GiB`]). Both `con-ron --jobs=2 --verified` (`67,913` exported
  declarations) and Lean's default kernel accepted all three targets with
  standard axioms `[propext, Classical.choice, Quot.sound]` only, concluding
  with `Your solution is okay!`.
- **Fresh single-pass build, full-library axiom audit, and independent finite-system checks ([`docs/verification/verify.log`](docs/verification/verify.log)):**
  `VERIFY_JOBS=4 ./scripts/verify.sh` rebuilt all `2,631` Lean files (`12,263`
  Lake jobs; `2,630` proof modules in `Solution.lean`'s transitive closure plus
  `Challenge.lean`) cleanly in `1h40m00s` (`5,999.89 s`, GNU `time -v` max RSS
  `5,610,436 KiB` [`~5.35 GiB`]), verified all `2,630` proof modules and
  `72,193` local declarations use only the three standard axioms (zero `sorry`,
  zero `native_decide`), and passed [`scripts/electron.py`](scripts/electron.py),
  [`scripts/records.py`](scripts/records.py), and
  [`scripts/exact.py`](scripts/exact.py) (outside `comparator.json`).
- **Canonical-alias standalone Challenge export ([`docs/verification/question.log`](docs/verification/question.log)):**
  `Challenge.lean` (`228` lines, `9,868` bytes, Mathlib-only imports, byte-identical)
  yields `76,259,023` byte-identical export bytes under direct compilation and
  project compilation.
- **Offline static contract and manifest check (no Lean required):**
  ```bash
  python3 -B scripts/check.py --manifest
  ```

See [docs/Verification.md](docs/Verification.md) for full timings, SHA-256
fingerprints (including byte-identical `code-only-lean-sha256`), and
reproduction instructions.

## License

Released under the [Apache-2.0](LICENSE) license.
