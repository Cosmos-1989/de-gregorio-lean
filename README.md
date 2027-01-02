# Global regularity for the periodic De Gregorio equation

[![Lean and Comparator](https://github.com/Cosmos-1989/de-gregorio-lean/actions/workflows/check.yml/badge.svg)](https://github.com/Cosmos-1989/de-gregorio-lean/actions/workflows/check.yml)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2027-01-02-000095.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-02-000095)

This Lean 4 library proves Theorem 1.1 of [Zhenyu Sun, *Global regularity
for the periodic De Gregorio equation*, v1](https://doi.org/10.5281/zenodo.25487125).
Palomar records `DeGregorio.global_regularity` from
[commit `a5096b5`](https://github.com/Cosmos-1989/de-gregorio-lean/tree/a5096b5a0e32828fd7a2cc1496609cb3351bb800)
as [PALOMAR-2027-01-02-000095 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-02-000095&version=1).

**Every smooth real $2\pi$-periodic datum generates a unique global smooth
solution** of
$$
w_t+uw_x=u_xw,\qquad u_x=Hw,\qquad \int_0^{2\pi}u(t,x)\,dx=0 .
$$
The mean of the datum is arbitrary. Zeros may accumulate or fill intervals.
For every $T>0$, the proof also bounds
$$
\sup_{|s|\le T}\|w(s)\|_{H^3}
+\int_{-T}^{T}\|Hw(s)\|_\infty\,ds .
$$

In the [scalar formulation](DeGregorio/VorticityStatement.lean),
**vorticity is the only unknown**. The Hilbert transform is a convergent
symmetric integral on the real lift. Its primitive, with the mean subtracted,
recovers the velocity. Equivalently one can compare solutions whose
velocities are only $C^1$ in space on each time slice. The equation and
the normalization then imply joint smoothness of the velocity.

The [global characteristic lift](DeGregorio/CharacteristicStatement.lean)
has a jointly smooth inverse. The mean is conserved, zeros travel with
the flow and the slope at each zero is unchanged. The same theorem
bounds the accumulated strain on any finite collection of paths.

## The periodic problem

The question is whether a smooth solution can lose regularity in finite
time on the circle. The displayed equation has transport coefficient one
and no dissipation. The [zero mode](DeGregorio/Equation.lean) of the
Hilbert transform vanishes. A constant initial vorticity of any size is
therefore allowed. The zero-mean condition is on the velocity alone.

[Global extension](DeGregorio/ExtensionStatement.lean) compares the solution
with every smooth periodic pair defined on an open time interval containing
zero. In the same velocity gauge they coincide there. If a competing
velocity has spatial mean $M(t)$, the corresponding vorticity is
$w(t,x-\int_0^t M(s)\,ds)$. One can also set the velocity to zero at
any fixed spatial point. In this gauge there is again a unique smooth
extension to all real times. This addresses the finite-lifespan question
even when the competing functions have no regularity outside their
time interval.

### Scope and earlier results

* [Jia, Stewart and Šverák, §1 and Theorem 1.1](https://arxiv.org/pdf/1710.02737)
  describe the numerical evidence and prove stability for perturbations
  of sinusoidal equilibria. The theorem here allows arbitrary smooth data.
  It gives no convergence to equilibrium as $t$ tends to infinity.
* [Lei, Liu and Ren, Theorem 1.1 and Remarks 1.2–1.4](https://arxiv.org/pdf/1811.09754)
  use a conserved quantity for data of one sign with a Sobolev condition
  on the square root. When the sign changes at a simple zero, the
  corresponding Fisher integral diverges logarithmically. The
  [finite part](DeGregorio/FisherStatement.lean) subtracts the divergence
  by using slopes that are conserved along the flow.
* [Chen, Theorems 1–3](https://arxiv.org/pdf/2107.04777) studies odd
  vorticity of one sign on a half-period, including interior zeros.
  [Hou, Qin and Song, Theorem 1.4](https://arxiv.org/pdf/2611.36523)
  give a related result for the generalized equation with conditions at
  the origin and interior zeros. The present theorem imposes neither
  symmetry nor sign conditions. Its smoothness hypothesis is essential
  to the proof. It makes no general claim for data of finite regularity.
* [Chen, Hou and Huang, Theorem 1](https://arxiv.org/abs/1905.06387)
  construct smooth compactly supported data giving blowup on the line.
  [Chen](https://arxiv.org/abs/2107.04777) also gives periodic blowup
  from Hölder data singular at one point. For the generalized equation
  [Hou, Qin and Song, Theorem 1.1](https://arxiv.org/pdf/2611.36523)
  obtain periodic blowup for $0<a<1$ with smooth examples. The respective
  changes of domain, regularity and transport coefficient matter here.

[Sun's finite-zero preprint](https://doi.org/10.5281/zenodo.25485200)
allows isolated zeros of infinite order. Its estimates depend on the
number and separation of zeros. Passing directly to data with accumulating
zeros would lose these bounds. The [present source](https://doi.org/10.5281/zenodo.25487125)
controls a neighborhood of every flat label by pressure curvature.
Only finitely many labels need the simultaneous estimate. Their selection
depends on the solution. We obtain no bound for their number in terms of
the initial $H^3$ norm alone.

The [oscillatory example](DeGregorio/OscillationStatement.lean) tests
this distinction on the exact initial datum from §1. Its simple zeros
$\pi-2\arctan(n\pi)$ for positive integers $n$ converge to zero.
At every time their images under the flow converge to a flat zero.

The [PDEAtlas model](https://github.com/lean-dojo/PDEAtlas/blob/214af299c1321427e04441c92d96e1a242f38920/PDE/Fluid/DeGregorio/Model.lean)
specifies the generalized equation on the real line using a spectral
$L^2$ Hilbert pair. This project develops the periodic problem directly
over Mathlib. It imports no earlier De Gregorio formalization. Priority
and novelty have not been established.

## Inspect the statement

* [Challenge.lean](Challenge.lean) states the theorem using only Mathlib.
  It fixes the Hilbert multiplier at every integer, including zero.
  Uniqueness quantifies over all normalized smooth solutions.
* [Main.lean](DeGregorio/Main.lean) proves this statement as
  `DeGregorio.global_regularity`. The equivalent bundled theorem
  `DeGregorio.periodic_de_gregorio` uses the definitions in
  [Equation.lean](DeGregorio/Equation.lean).
* [VorticityStatement.lean](DeGregorio/VorticityStatement.lean) gives
  `DeGregorio.vorticity_regularity`, `DeGregorio.classical_regularity`
  and the smoothness theorem for both operators. The three independent
  statements are in [AuxiliaryChallenge.lean](AuxiliaryChallenge.lean),
  together with `DeGregorio.global_extension` and
  `DeGregorio.oscillatory_solution`.
* [COVERAGE.md](COVERAGE.md) links each numbered result to the proof
  and describes the changes of formulation. [PROOF.md](PROOF.md)
  follows the estimates through the development.
  [formalization.yaml](formalization.yaml) lists all independent statements.

```lean
import DeGregorio.Main

#check DeGregorio.global_regularity
#print axioms DeGregorio.global_regularity
```

## Proof structure

1. [Fourier approximation](DeGregorio/LocalStatement.lean),
   [uniqueness](DeGregorio/Uniqueness.lean) and
   [continuation](DeGregorio/EndpointContinuation.lean) reduce the problem
   to excluding a finite endpoint. [Gluing](DeGregorio/Gluing.lean)
   handles both time directions.
2. [Pressure curvature](DeGregorio/SmoothPressure.lean) bounds expansion
   [near a flat label](DeGregorio/FlatStatement.lean). Only a
   [finite set](DeGregorio/FiniteReduction.lean) of isolated zeros
   can support unbounded growth.
3. [Ordered pairs](DeGregorio/OrderedEstimate.lean),
   [the Fisher identity](DeGregorio/FisherPairStatement.lean) and
   [signed moments](DeGregorio/StrictMoment.lean) control the mass and
   [same-sign interactions](DeGregorio/SublinearStatement.lean).
4. [Disjoint assignment](DeGregorio/AssignedStatement.lean) gives a
   positive lower bound for the coefficient of the Fisher finite part.
   [The source estimate](DeGregorio/PrincipalEstimate.lean) and the
   [simultaneous comparison](DeGregorio/MultiStatement.lean) bound the
   corrected derivative. [StaticReduction](DeGregorio/StaticReduction.lean)
   and [LocalClosure](DeGregorio/LocalClosure.lean) exclude the finite endpoint.

## Reproduce

With [elan](https://github.com/leanprover/elan), Python 3 and Git installed,
run the following from a fresh checkout. Lean and Mathlib are pinned to 4.37.0.

```sh
./scripts/audit.sh --cache --shared
```

This command retrieves the required Mathlib cache, builds the project,
[compares](scripts/interface.sh) each public statement with its proof,
[replays](scripts/shared-replay.sh) the proof modules in dependency order
and inspects the axiom dependencies of every project declaration, including
private helpers. Only `propext`, `Classical.choice` and `Quot.sound` are
allowed. Omit `--cache` after the first build. Omit `--shared` to run
leanchecker on each module separately.

## Independent comparisons

The proof library contains no placeholders and imports no statement module.
The 123 deliberate `by sorry` markers are confined to the independent
Mathlib-only specifications used by Comparator. Each comparison uses a clean
checkout. The default [configuration](comparator.json) selects just Theorem 1.1.
The remaining comparisons check intermediate results and applications.

| Specification | Configuration | Subject |
|---|---|---|
| [Challenge](Challenge.lean) | [default](comparator.json) | The full global regularity theorem |
| [Estimates](EstimatesChallenge.lean) | [estimates](comparator/estimates.json) | Weighted curvature, multipliers, quadratic forms, continuation |
| [Dynamics](DynamicsChallenge.lean) | [dynamics](comparator/dynamics.json) | Uniqueness, expansion, ordered pairs, the Hilbert transform |
| [Ray](RayChallenge.lean) | [ray](comparator/ray.json) | Ray energies and principal values |
| [Fisher](FisherChallenge.lean) | [fisher](comparator/fisher.json) | Root slopes, Fisher information and Hardy bounds |
| [Moment](MomentChallenge.lean) | [moment](comparator/moment.json) | Signed moments, spectral gap and simultaneous comparison |
| [Distortion](DistortionChallenge.lean) | [distortion](comparator/distortion.json) | Pressure, mass, averaging and same-sign interactions |
| [Sobolev](SobolevChallenge.lean) | [sobolev](comparator/sobolev.json) | Local existence, flow, continuation and crossing estimates |
| [Auxiliary](AuxiliaryChallenge.lean) | [auxiliary](comparator/auxiliary.json) | Flux, mass, characteristics, the scalar equation, extension in two gauges and accumulating zeros |
| [Switching](SwitchingChallenge.lean) | [switching](comparator/switching.json) | Dyadic transfer, profile changes and improved modulus |
| [Active](ActiveChallenge.lean) | [active](comparator/active.json) | Active zeros, height and strain |
| [Localization](LocalizationChallenge.lean) | [localization](comparator/localization.json) | Full source bounds, time budgets and data of one sign |
| [Geometry](GeometryChallenge.lean) | [geometry](comparator/geometry.json) | Disjoint assignment, moving endpoints and exterior work |

On Linux with bubblewrap and unprivileged user namespaces, use a **fresh
checkout without a .lake directory** for each run.

```sh
./scripts/compare.sh
# In another fresh checkout, for example
./scripts/compare.sh comparator/geometry.json
```

[CI](.github/workflows/check.yml) extracts clean archives of the commit
and runs the sandboxed comparisons with Lean, NanoDa and con-ron.
The [Palomar submission guide](https://palomar-registry.org/how-to-submit)
describes the role of these checks. They verify Lean statements.
Fidelity to the informal paper requires mathematical review.

## Credits

Zhenyu Sun supplied the paper and directed the project. OpenAI Codex
(GPT-6) wrote the Lean proofs, statements, documentation and checks.
No independent human review of the formalization is claimed.
The code has an [MIT license](LICENSE). The manuscript retains its
[CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/).
