# Global regularity for the periodic De Gregorio equation

[![Lean and Comparator](https://github.com/Cosmos-1989/de-gregorio-lean/actions/workflows/check.yml/badge.svg)](https://github.com/Cosmos-1989/de-gregorio-lean/actions/workflows/check.yml)

A partial Lean 4 formalization of [Zhenyu Sun, *Global regularity for the periodic
De Gregorio equation*, v1](https://doi.org/10.5281/zenodo.25487125).
The target is Theorem 1.1 for **every smooth real periodic datum**, including
arbitrary mean, accumulating zeros and zero intervals.
**The global regularity theorem remains open in this development.**

## The first estimate

Near a zero of infinite order, a power bound on particle expansion would
suffice to bound the transported vorticity. The Schwarzian equation in §3
contains a positive term. Its weighted coefficient must end up strictly
below one half to obtain such a power bound. The following statements use
ordinary real functions and interval integrals in Mathlib.

| Paper | Lean proof | Content |
| --- | --- | --- |
| §3, estimate for the primitive | [radial_poincare](DeGregorio/Radial.lean) | The integral of $rA^2$ is bounded by $Z^2/4$ times that of $r(A')^2$, with $A(Z)=0$. |
| (3.2) | [ground_state](DeGregorio/GroundState.lean) | The weighted comparison includes its square remainder. The logarithmic slope satisfies an explicit Riccati inequality. |
| (3.3) | [particle_curvature](DeGregorio/Particle.lean) | The reverse particle equations and pointwise pressure bounds give the weighted curvature estimate with the original constants. |

Here $A'=a$, $U=\int_0^Z ra^2$, $D=\int_0^Z r\Lambda$ and
$B=\int_0^Z rb^2$. The conclusion of the last theorem is

$$
\frac{U}{2}\le \frac{100}{239}A(0)^2+\frac{500}{717}D+\frac{B}{478}.
$$

[Weighted](DeGregorio/Weighted.lean) combines the two boundary terms
before integration. [Particle](DeGregorio/Particle.lean) constructs the
logarithmic derivative of the cosine-corrected comparison function from
the equations in reverse particle time. [Radial](DeGregorio/Radial.lean)
uses a rational multiplier in place of the logarithmic estimate in the paper.
Its denominator stays positive on the entire interval. These proofs
include zero initial vorticity.

## Scope

The hypotheses in [Challenge.lean](Challenge.lean) specify the particle
equations and pointwise curvature bound explicitly. The solution has to be
smooth enough for two-sided derivatives at both endpoints. The translation
from a smooth periodic flow to these data remains to be proved. See the
[statement map](formalization.yaml) for the exact scope of each result.

Work still needed for the paper includes the local theory and continuation
criterion, the pressure identities, the rest of the flat-label argument,
the reduction to a finite exceptional set, singular integral limits, Fisher
and moment estimates, the mixed comparison and the final continuation step.
No project axiom supplies any missing result.

## Reproduce

Use [elan](https://github.com/leanprover/elan). Lean and Mathlib are pinned
to 4.37.0. From the repository root run

```sh
./scripts/audit.sh --cache
lake build Challenge
```

The first command retrieves the required Mathlib cache, builds
[Solution.lean](Solution.lean), replays proof modules with leanchecker and
checks the project declarations, including private helpers. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
Omit `--cache` on subsequent runs.

The [Palomar](https://palomar-registry.org/how-to-submit) statement file
imports only Mathlib. Its three deliberate `sorry` markers are confined to
the independent statements. The proof library has none and imports no
Challenge module. On Linux with bubblewrap, user namespaces and Python 3,
run Comparator from a clean checkout with no pre-existing `.lake` directory.

```sh
./scripts/compare.sh
```

The [configuration](comparator.json) selects all three statements.
The script retrieves the pinned Mathlib imports and invokes the bundled
Lean checker, NanoDa and con-ron. [CI](.github/workflows/check.yml) runs
the comparison on a clean archive of the pushed commit. A passing check
concerns precisely these Lean statements. It does not certify fidelity to
the paper or constitute registry acceptance.

## Credits

Zhenyu Sun supplied the paper and directed the project. OpenAI Codex
(GPT-6) wrote the Lean proofs, statements, documentation and build checks.
Independent human review of the formalization is unconfirmed. The code has
an [MIT license](LICENSE). The cited manuscript retains its
[CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/).
