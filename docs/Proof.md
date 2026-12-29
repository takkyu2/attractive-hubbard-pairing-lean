# Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof entry point](../Solution.lean) · [Module architecture](Modules.md) ·
[Verification and reproduction](Verification.md)

This document summarizes the mathematical architecture of the formal proof of
`AH.fermions`, `AH.peierls_response`, and `AH.paired_phases` in Lean 4.36.0.
Every statement and numerical constant below matches the Lean source files
directly.

## 1. Fermionic representation and Peierls response (`AH.fermions`, `AH.peierls_response`)

In [`Pairing/Model.lean`](../Pairing/Model.lean) (duplicated independently in
[`Challenge.lean`](../Challenge.lean)), the single-spin Hilbert space on a
finite vertex set $X$ is the $2^{\lvert X \rvert}$-dimensional real space
indexed by `Bits X := X → Bool`, and the full two-spin Fock space is
`Fock X := Bits X × Bits X` of dimension $4^{\lvert X \rvert}$. Using the fixed
ordering `Fintype.equivFin X`, the single-spin annihilator $f_x$ removes an
occupied bit at $x$ with Jordan–Wigner sign
$\prod_{y < x} (-1)^{a_y}$. The two-spin annihilators are
$c_{x\uparrow} = f_x \otimes I$ and $c_{x\downarrow} = P_\uparrow \otimes f_x$,
where $P_\uparrow$ is the diagonal spin-up parity matrix.

- [`Pairing/CAR.lean`](../Pairing/CAR.lean) proves `c_anti` and `c_car`,
  discharging [`AH.fermions`](../Solution.lean#L10) via
  [`AH.canonical`](../Pairing/ModelCheck.lean#L21-L23), and establishes the
  exact tensor-product identity
  `pair_tensor : pair x y = transfer x y ⊗ₖ transfer x y`, where
  `transfer x y = (f x)ᵀ * f y`.
- [`Pairing/Flux.lean`](../Pairing/Flux.lean),
  [`Pairing/Kubo.lean`](../Pairing/Kubo.lean),
  [`Pairing/Variation.lean`](../Pairing/Variation.lean), and
  [`Pairing/Response.lean`](../Pairing/Response.lean) establish real symmetry
  of $H$, strict positivity $Z > 0$, exact equality of `twisted ... i false a`
  with single-electron Peierls phases $\mathrm{e}^{\pm \mathrm{i} a}$ on both
  spins (`phases`), Hermiticity and strictly positive real exponential trace
  with vanishing imaginary part (`hermitian`, `twisted_trace`), and exact first
  and second derivatives of `pairFree` at $\varphi = 0$ (`fluxFree_derivs`,
  `response_eq`), discharging
  [`AH.peierls_response`](../Solution.lean#L11) via
  [`AH.physical`](../Pairing/ModelCheck.lean#L25-L30). Writing
  $D_i = \sum_\sigma (A_\sigma + A_\sigma^\dagger)$ for the diamagnetic
  operator and
  $W_\pm = (A_\uparrow^{\mathsf{T}} - A_\uparrow) \pm (A_\downarrow^{\mathsf{T}} - A_\downarrow)$
  for the real skew-symmetric equal/opposite-spin current operators, the
  finite-volume response formula is

$$
\Upsilon_{\pm, i}
  = \frac{1}{4 V} \left(\langle D_i \rangle
    + \frac{\beta}{Z} \int_0^1 \mathrm{Tr}\bigl(\mathrm{e}^{-u \beta H} W_\pm \mathrm{e}^{-(1 - u)\beta H} W_\pm\bigr) \, \mathrm{d}u\right),
$$

where the paramagnetic integral is nonpositive (`form_nonpos`), yielding the
diamagnetic upper bound $\Upsilon_{\pm, i} \le \langle D_i \rangle / (4 V)$
(`diamagnetic`).

## 2. Electronic energy, density, short-distance coherence, and 2D upper bounds

Let $J = 2 t^2 / U$, $\lambda = t / U$, and
$\mu_d = -U / 2 + (\nu - 4 d) J / 2$. Decomposing
$H = (U / 2) M - t K_{\mathrm{hop}} + (4 d - \nu)(J / 2) N$ with the unpaired
site count $M = \sum_x (n_{x\uparrow} + n_{x\downarrow} - 2 d_x)$
(`H_decomposition` in [`Pairing/Square.lean`](../Pairing/Square.lean#L65-L68)):

**Unpaired suppression and square completion.** Spectral commutator bounds
control unpaired occupation $\langle M_x \rangle \le (a_d \lambda)^2 n_{\mathrm{el}}$
and hopping $t \lvert \langle c_{x\sigma}^\dagger c_{y\sigma} \rangle \rvert \le a_d J n_{\mathrm{el}}$
with $a_d = 16 + 96 d$. Completing the square at each site
(`complete_square` and `electronic_lower` in
[`Pairing/Square.lean`](../Pairing/Square.lean)) lowers the full electronic
energy onto the pair Dirichlet-plus-repulsion operator
$P = \sum_{\lbrace x, y \rbrace} [(b_x - b_y)^\dagger (b_x - b_y) + 2 d_x d_y]$
up to $O(\lambda) J \langle N \rangle$:

$$
\langle H \rangle \ge J \Bigl(\langle P \rangle - \bigl(\tfrac{\nu}{2} + 8 (2 d)^2 a_d \lambda\bigr) \langle N \rangle\Bigr).
$$

**Reference pressure and sharp pair-energy budget.** Using a site-ordered
basis in which $-R(z) = -(\tau(P_0 + M) + z D)$ ($\tau = 1 / \nu$) has
nonnegative off-diagonal entries, Duhamel monotonicity
([`Pairing/DuhamelOrder.lean`](../Pairing/DuhamelOrder.lean)) and
integration over $z \in [1, \tau]$
([`Pairing/EntropyBound.lean`](../Pairing/EntropyBound.lean)) yield
$\log Z_R(1) \le 1{,}027 V / \tau$ for $L \ge \sqrt{1 / \nu}$. Combining
with the Gibbs variational inequality
([`Pairing/FreeEnergy.lean`](../Pairing/FreeEnergy.lean#L47-L67)) gives

$$
\frac{\beta F}{V} \ge \beta J \left(\frac{p}{2} - 2 \nu n_{\mathrm{el}}\right) - 1{,}027 \nu,
\qquad
p = \frac{\langle P \rangle}{V} \le 4 \nu n_{\mathrm{el}} + 1{,}027 \nu^2.
$$

**Two-sided density bounds and short-distance coherence.** A box-reflection
Poincaré inequality upper-bounds $n_{\mathrm{el}}$ via $p$, giving
$n_{\mathrm{el}} \le 525{,}000 \rho_d$ and $n_{\mathrm{el}} < 1 / 2$
([`Pairing/Density.lean`](../Pairing/Density.lean)). For the lower bound, a
paired variational trial state (hard-core in 3D; logarithmic Jastrow pair
factor in 2D) is unitarily dressed by virtual single-electron hops
$\mathrm{e}^{\lambda S} v$ with $S = \frac{1}{2} \sum_x [M_x, T_x]$
([`Pairing/Dressing.lean`](../Pairing/Dressing.lean#L84-L108)), yielding
$F \le -J V \nu \rho_d / 400{,}000$ and hence
$n_{\mathrm{el}} \ge \rho_d / 1{,}600{,}000$. The pair-energy bound then
controls nearest-neighbor differences $b_x - b_y$ and yields
$G(x, y) \ge \rho_d / 12{,}800{,}000$ whenever $10^{11} r^2 \nu \le 1$,
covering coincident and nearest-neighbor pairs
([`Pairing/OrderAdjacent.lean`](../Pairing/OrderAdjacent.lean)).

**Two-dimensional power-law upper bounds.**
[`Pairing/Planar.lean`](../Pairing/Planar.lean) establishes an all-temperature
finite-volume Koma–Tasaki bound
$G(x, y) \le (1 + R(y - x))^{-1 / (32 (1 + \beta t))}$ for all
$t, \beta \ge 0$ and arbitrary $U, \mu$, from which `Planar.no_order` proves
$\lim_{L \to \infty} m_L = 0$ for all $t, U, \beta \ge 0$. In the dilute
window, [`Pairing/UpperPlane.lean`](../Pairing/UpperPlane.lean#L29-L64) refines
this via box-averaged complex occupation-field conjugation and local
inhomogeneous kinetic bounds to prove

$$
G(x, y) \le 1{,}200{,}000 \, \rho_2 \, (1 + R(y - x))^{-1 / (16{,}000{,}000{,}000 \, \beta J \rho_2)}.
$$

## 3. Opposite-spin decay and the single spacetime determinant ensemble

Subtracting the equal-spin and opposite-spin curvatures cancels the diamagnetic
term and isolates the cross-spin current correlation.

**Exponential decay of the opposite-spin response.** Polarizing the response
onto two seams separated by $\lfloor L / 2 \rfloor$ and tracking unpaired
spin-imbalance paths under linear imaginary-time discretization with
single-site removal compression
([`Pairing/SpinResponse.lean`](../Pairing/SpinResponse.lean#L29-L64)) proves

$$
\lvert \Upsilon_{-, i} \rvert \le 65{,}536 \, J \, L^d \, 2^{-L}.
$$

**Pinned real determinant ensemble.** Discretizing imaginary time into $n$
steps where each step either applies an ordered shear of single-spin hops and
chemical-potential gates or pins one site to occupation $0$ or $1$ with
weight $a = \beta U / (2 n)$, both spin species share the same record $T$
with weight $p(T)$ and identical single-spin trace
$T_0 = \mathrm{Tr}(B_T) = \det M_T$, where $M_T$ is the antiperiodic spacetime
finite-difference matrix with gate-replaced rows.
[`Pairing/DeterminantLimit.lean`](../Pairing/DeterminantLimit.lean#L37-L57)
proves at every fixed finite system that as $n \to \infty$:

$$
Z_n = \sum_T p(T) T_0^2 \to Z, \qquad
\frac{P_n(x, y)}{Z_n} \to G(x, y), \qquad
\frac{\beta}{V Z_n} \sum_T p(T) \dot{T}_0^2 \to \Upsilon_{+, i} - \Upsilon_{-, i}.
$$

Writing $s(T) = \dot{T}_0 / T_0$ when $T_0 \ne 0$ and $0$ otherwise, dropping
singular records only lowers the third numerator:
$\sum_T p(T) T_0^2 s(T)^2 \le \sum_T p(T) \dot{T}_0^2$.

## 4. Matched-interval inverses, local Schur complements, and path supply

On a fixed fine mesh, consecutive pins at a site partition time into quiet
intervals (square blocks of determinant $\pm 1$) and transitions $0 \to 1$
(one excess row) or $1 \to 0$ (one shortage row). Pairing opposite transitions
through their hopping block $C \ge 0$ with $q = \sum_{i, j} C_{i j} > 0$
produces a matched block $T_*$ satisfying
$\det T_* = q$ and $(T_*^{-1})_{\mathrm{right}, \mathrm{left}} = q^{-1} \mathbf{1}\mathbf{1}^{\mathsf{T}}$,
while all other internal inverse entries are bounded by $1$ whenever either
$q \le 1$ or $C$ is supported on a single designated link of arbitrary strength
([`Pairing/Tile.lean`](../Pairing/Tile.lean),
[`Pairing/Needle.lean`](../Pairing/Needle.lean),
[`Pairing/BoundaryPort.lean`](../Pairing/BoundaryPort.lean)).

Separating interior rows and columns from the exterior gives the exact
Schur-complement identity (valid even when the exterior block $D$ is singular)
$\det^2 M' / \det^2 M = (\det^2 A' / \det^2 A) \det^2 [I + (L_A - L_{A'}) G_e]$.
Sending designated single-link weights to $+\infty$ forces arbitrary subsets
of rows and columns without inverting the exterior. Probabilistic controls on
pin-reading windows, separated exceptional inverse contacts, exponential
box-occupation moments $\langle \mathrm{e}^{\pm N_S} \rangle$, and
collision-free reinsertion bridges supply at least $H$ usable short arrivals
per good coarse cell of width $4 w$ ($w = 16 s$), certified even after
reinsertion on accepted outputs
([`Pairing/SeasonKeyRows.lean`](../Pairing/SeasonKeyRows.lean),
[`Pairing/SeasonKeyReserve.lean`](../Pairing/SeasonKeyReserve.lean),
[`Pairing/SeasonKeyOutput.lean`](../Pairing/SeasonKeyOutput.lean),
[`Pairing/SeasonClassify.lean`](../Pairing/SeasonClassify.lean),
[`Pairing/SeasonAcross.lean`](../Pairing/SeasonAcross.lean)).

## 5. Exact weight factorization, integer-current comparisons, and 3D/2D lower bounds

For each fixed exterior key, telescoping the log-determinant difference
$V(I) - V(\varnothing)$ of the exact electronic weight $D_I$ against
single-path weights $W_i$ and pairwise exclusion factors $Q_{ij}$ converts the
exact electronic sum into a nonnegative mixture of independent single-path
tables subject only to the endpoint bijection, without exponentiating local
errors over the volume. Allocating private, cell, reserve, and edge labels
reduces each mixture component to a constrained integer-current binomial sum
$\sum_{\partial t = D_a - \Delta} \prod_e \binom{N_e}{t_e}$ with divergence
shift $\Delta = 0$ (closed) or $\delta_{p_z} - \delta_{p_{1 - z}}$ (opened).

- **Three dimensions ([`Pairing/SeasonCubic.lean`](../Pairing/SeasonCubic.lean),
  [`Pairing/OrderThree.lean`](../Pairing/OrderThree.lean)):** a hierarchical
  random-path family in $\mathbb{Z}^3$ has a uniformly bounded exponential
  overlap moment $\mathbf{E} \exp(\epsilon_* \sum_{x \in A, y \in A'} 2^{-\lfloor d_\infty(x, y) / 32 \rfloor}) \le 2$.
  Second-moment comparison gives $Z_c \le 2{,}178 (O_1 + O_0)$, yielding
  $G_3(x, y) \ge 1 / (17{,}424 \sigma^3)$ at nonadjacent sites and hence
  $G_3(x, y) \ge c_3 \nu^{3/2}$ and $m_L \ge c_3 \nu^{3/2}$ for all sites.
- **Two dimensions ([`Pairing/SeasonSquare.lean`](../Pairing/SeasonSquare.lean),
  [`Pairing/OrderTwo.lean`](../Pairing/OrderTwo.lean),
  [`QXY/TargetShift.lean`](../QXY/TargetShift.lean)):** decomposing binomial
  weights into tilted Gaussian centers plus finite polymer remainders passes
  the exact current sum to the multiscale integer-current shift engine in
  `QXY/`, giving both the dipole opening lower bound
  $O_1 + O_0 \ge \frac{1}{4} q(192) (1 + R)^{-384 \delta} Z_c$ (hence
  $G_2(x, y) \ge c_2 \nu (1 + r)^{-\alpha}$ at all pairs, and
  $N_{0, L} \ge c_2 \nu L \to +\infty$ via
  [`Pairing/OrderOccupation.lean`](../Pairing/OrderOccupation.lean#L20-L50))
  and the shifted winding variance bound
  $\mathbf{E}_c [(a_j + \mathrm{crossings}_i(t))^2] \ge q(8) / 32$.

## 6. Real score control, planar stack variance, and simultaneous assembly

For any two accepted closed records in the same class, gauge-seam translation
in the Schur-complement derivative controls the real logarithmic derivative
$W(T) = \beta s(T) / L$ up to an error $B_L = 1 / (16 L)$ relative to the
lifted mobile-path displacement $D_i(T) / L$.

Foliating the torus along the tested coordinate axis $i$ into $M = 1$ plane in
$d = 2$ and $M = \lfloor L / (4 w) \rfloor$ parallel planes of coarse cells in
$d = 3$, fixing the exterior and label list makes the current sum factor across
planes. Centering each plane's crossing count by its conditional mean cancels
cross-plane terms and sums the planar winding lower bounds to give
$\mathbf{E}_c [W^2] \ge M [q(8) / 64 - 2 B_L^2] \ge M / 128$
([`Pairing/AxisPrice.lean`](../Pairing/AxisPrice.lean),
[`Pairing/AxisVolume.lean`](../Pairing/AxisVolume.lean),
[`Pairing/AxisResponse.lean`](../Pairing/AxisResponse.lean)).
Because $V \le M b_d L^2$ with $b_2 = 1$ and $b_3 = 128 s$ (accounting for the
enlarged remainder cell), passing through the cofinal fine-mesh limit
([`Pairing/EditionResponse.lean`](../Pairing/EditionResponse.lean)) and
subtracting the opposite-spin remainder yields

$$
\Upsilon_{d, L, i} \ge \frac{1}{256 \, b_d \, \beta} - 65{,}536 \, J \, L^d \, 2^{-L}.
$$

Finally, [`Pairing/TorqueTwo.lean`](../Pairing/TorqueTwo.lean),
[`Pairing/TorqueThree.lean`](../Pairing/TorqueThree.lean), and
[`Pairing/TorqueResult.lean`](../Pairing/TorqueResult.lean) intersect the
finite family of $\nu$-neighborhoods, common positive hopping intervals
$t / U < \varepsilon$, and temperature-independent volume cutoffs across both
dimensions and all axes, and then absorb the exponential remainder
$\mathcal{R}_{t, U, d, L}$ at each fixed allowed $\beta$ to establish
`Superfluid` and discharge [`AH.paired_phases`](../Solution.lean#L12).
