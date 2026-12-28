# Reading the Lean proof against the paper

The numbering follows [Zhenyu Sun, *Global regularity for the periodic
De Gregorio equation*, v1](https://doi.org/10.5281/zenodo.25487125).
[Main.lean](DeGregorio/Main.lean) proves the unrestricted statement.
The table covers all ten numbered results. Some intermediate lemmas
are split across files or proved in a formulation tailored to their
use in the global argument. The [proof guide](PROOF.md) gives details.

## Conventions

* A function on the circle is a real $2\pi$-periodic lift. Space and time
  smoothness mean joint smoothness of the uncurried map. Time ranges over
  all reals in the conclusion. On closed intervals the local proofs use
  smooth representatives with an extension across the endpoints.
* The strain is the spatial derivative of the mean-zero velocity. Its
  Fourier multiplier is $-i$ on positive frequencies, $i$ on negative
  frequencies and zero on constants. Smooth Fourier inversion and
  [the periodic integral formula](DeGregorio/PeriodicHilbert.lean) connect
  this formulation to the principal value on the real lift.
* [VorticityStatement](DeGregorio/VorticityStatement.lean) also gives
  a formulation with only $w$ as unknown. Joint smoothness of the
  normalized velocity follows from that of $w$. When comparing two
  pairs, it suffices that a competing velocity be $C^1$ on each
  spatial slice. The [operator proof](PROOF.md#the-equation-in-vorticity-alone)
  does not require an evolution equation.
* The Sobolev norm in the conclusion uses the sum of squared derivatives
  through order three on a period with Lebesgue measure. The supremum
  in space uses the compact interval $[0,2\pi]$. The time integral includes
  an explicit integrability assertion. A single constant bounds the sum
  for every time in $[-T,T]$.
* The [independent specification](Challenge.lean) spells out every
  assumption of the global theorem. The [statement map](formalization.yaml)
  lists the additional public checks and their configurations. In
  particular, the intermediate results may assume a regular time interval
  or analytic bounds which are supplied in the application.

## Two statements from the introduction

* [ExtensionStatement](DeGregorio/ExtensionStatement.lean) compares a
  solution on an arbitrary open time interval containing zero with the
  global solution. It gives the formula for a time-dependent translation
  and proves unique extension in the mean-zero gauge and the gauge fixing
  any chosen point. Smoothness of a competing pair is required only on
  its own time interval.
* [OscillationStatement](DeGregorio/OscillationStatement.lean) formalizes
  the example before §1's discussion of exceptional labels. It also proves
  that the accumulating zeros stay simple, with their individual slopes
  preserved, and that their limit stays flat.

## Numbered results

| Paper | Where to inspect | Formulation in Lean |
|---|---|---|
| Theorem 1.1 | [Main](DeGregorio/Main.lean), [VorticityStatement](DeGregorio/VorticityStatement.lean), [Equation](DeGregorio/Equation.lean), [Strip](DeGregorio/Strip.lean), [CharacteristicStatement](DeGregorio/CharacteristicStatement.lean) | Global existence, uniqueness and both strip bounds for arbitrary smooth periodic data. The trajectory estimate holds for arbitrary continuous paths. |
| Lemma 2.1 | [SmoothPressure](DeGregorio/SmoothPressure.lean), [FourierPressure](DeGregorio/FourierPressure.lean) | The curvature and pressure slope inequalities use constants $1/3$ and $2/3$. A Gram calculation on frequency cells yields the pointwise bounds. |
| Lemma 3.1 | [FlatStatement](DeGregorio/FlatStatement.lean), [GroundState](DeGregorio/GroundState.lean), [ArcEstimate](DeGregorio/ArcEstimate.lean) | The flat point can lie anywhere in the closed interval. Only the boundary trajectories have the strong strain assumption. The exponents are $-50$ and $250$. |
| Lemma 4.1 | [FiniteReduction](DeGregorio/FiniteReduction.lean), [Retained](DeGregorio/Retained.lean) | Finite selection on one period with periodic lifts. The omitted arcs have a common bound up to the open terminal time. |
| Lemma 5.1 | [OrderedPart](DeGregorio/OrderedPart.lean), [OrderedDerivative](DeGregorio/OrderedDerivative.lean), [OrderedEstimate](DeGregorio/OrderedEstimate.lean), [MassCoercivity](DeGregorio/MassCoercivity.lean) | The finite part, its transport derivative, the signed dissipation inequality with independent source, and the cubic mass bound are separate results. |
| Lemma 6.1 | [FisherStatement](DeGregorio/FisherStatement.lean), [BudgetEstimate](DeGregorio/BudgetEstimate.lean), [FlowBudgetStatement](DeGregorio/FlowBudgetStatement.lean) | Absolute summability over the arcs, the estimates at a root and uniform control along a flow. A cap replaces separate deletions at the endpoints. |
| Lemma 6.2 | [StrictRadiusStatement](DeGregorio/StrictRadiusStatement.lean), [MaterialBand](DeGregorio/MaterialBand.lean), [DyadicRadius](DeGregorio/DyadicRadius.lean) | The original $\log(5/4)$ hypothesis implies the $h/200$ bound with strict tests. The main proof uses a first-contact argument and closed bands for the same application. |
| Lemma 6.3 | [ActiveStatement](DeGregorio/ActiveStatement.lean), [MassStatement](DeGregorio/MassStatement.lean), [HeightStatement](DeGregorio/HeightStatement.lean) | One auxiliary profile works over a regular interval. The proofs separate the two-fifths estimate from the mass and logarithmic height estimates with exponents $1/5$ and $17/30$. |
| Lemma 7.1 | [FisherPairStatement](DeGregorio/FisherPairStatement.lean), [MomentStatement](DeGregorio/MomentStatement.lean), [StrictMoment](DeGregorio/StrictMoment.lean) | Both derivative identities and the strict signed inequality at an arbitrary zero. The proof distinguishes inner principal values and outer integrability. |
| Lemma 10.1 | [MultiStatement](DeGregorio/MultiStatement.lean), [ComparisonScales](DeGregorio/ComparisonScales.lean), [MixedControl](DeGregorio/MixedControl.lean) | The comparison includes all directed gaps and the diagonal at $c=99/100$. The coefficient of the local energy is $151/(100\pi)$. |

## Links between the numbered results

**Section 8.** [SublinearStatement](DeGregorio/SublinearStatement.lean)
gives a strict power saving on the same-sign interaction.
[SimultaneousStatement](DeGregorio/SimultaneousStatement.lean)
gives a common majorant for the finite set of active centers.

**Section 9.** [AssignedStatement](DeGregorio/AssignedStatement.lean)
uses disjointness to retain coefficient one in the localized Hardy bound.
[AssignedRate](DeGregorio/AssignedRate.lean) differentiates the corrected
functional. [PrincipalBudget](DeGregorio/PrincipalBudget.lean) bounds
the ordered interaction. [DiscardStatement](DeGregorio/DiscardStatement.lean)
bounds the discarded work. [PrincipalStatement](DeGregorio/PrincipalStatement.lean)
isolates the pole. [PrincipalEstimate](DeGregorio/PrincipalEstimate.lean)
supplies the lower bound on each remaining ray.

**Section 11.** [SliceReduction](DeGregorio/SliceReduction.lean) uses
actual time slices of the regular solution. [RemainderIntegral](DeGregorio/RemainderIntegral.lean)
controls the accumulated comparison error. [StaticReduction](DeGregorio/StaticReduction.lean)
constructs the terminal interval and applies the resulting estimates to
exclude it. [Gluing](DeGregorio/Gluing.lean) turns existence on finite
forward intervals into the global conclusion.
