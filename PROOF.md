# Guide to the proof

[Main theorem](DeGregorio/Main.lean) · [Paper-to-code index](COVERAGE.md) · [Reproduction](README.md#reproduce)

## The equation and the pressure

[Equation](DeGregorio/Equation.lean) specifies the goal as the proposition
`DeGregorio.GlobalRegularity`. The real lifts are smooth in both variables.
The relation between vorticity and strain uses the Fourier multiplier
at **all** integer frequencies, including zero, and the velocity has
integral zero. Uniqueness quantifies over all smooth solutions.

* [Fields](DeGregorio/Fields.lean) proves the material derivative
  commutator and the slope equation by symmetry of second derivatives.
  [Flow](DeGregorio/Flow.lean) proves (1.2) from the PDE and the flow
  equation on a regular interval. It proves positivity of the Jacobian
  before using it to transport vorticity. The signed slope is conserved
  at every zero.
* [Strip](DeGregorio/Strip.lean) proves the compact-time estimates for
  given smooth fields, including integrability of the maximum strain
  and the bound on finitely many trajectories.
* [SmoothPressure](DeGregorio/SmoothPressure.lean) proves Lemma 2.1
  directly for smooth real periodic velocity and vorticity satisfying
  the Hilbert multiplier relation. Write
  $\Lambda=P_{xx}+(q_x^2+w_x^2)/2$. Then

$$
P\ge0,\qquad q^2/3\le\Lambda,\qquad P_x^2\le (2/3)P\Lambda.
$$

[FourierSeries](DeGregorio/FourierSeries.lean) derives weighted absolute
summability and inversion. [AffineTail](DeGregorio/AffineTail.lean) and
[FourierPressure](DeGregorio/FourierPressure.lean) encode the integral of
an affine square on each frequency cell by a positive Gram form. The first
cell yields the trace bound. [SeriesLimit](DeGregorio/SeriesLimit.lean)
passes to rectangular sums. [PressureTails](DeGregorio/PressureTails.lean)
justifies the change of order in the odd-weight formula.
[PressureDerivatives](DeGregorio/PressureDerivatives.lean) uses a common
summable majorant for both spatial derivatives.

[Evolution](DeGregorio/Evolution.lean) derives conservation of the signed
mean and the strain equation (2.1) from the periodic equation. The two
Fourier product identities in [HilbertSquare](DeGregorio/HilbertSquare.lean)
and [Advection](DeGregorio/Advection.lean) account for the zero mode and
the pressure. [Lagrangian](DeGregorio/Lagrangian.lean) derives the
inverse-cube equation for the reciprocal square root of the Jacobian.

## The equation in vorticity alone

The paper specifies a smooth vorticity. Why is the corresponding
mean-zero velocity smooth in **both** variables? For a smooth periodic
family $w$ set

$$
q(t,x)=\frac1\pi\lim_{b\to\infty}
  \int_0^b\frac{w(t,x-r)-w(t,x+r)}r\,dr .
$$

The [periodic integral formula](DeGregorio/PeriodicHilbert.lean)
gives the multiplier on each slice. To see how the slices fit together,
[HilbertContinuity](DeGregorio/HilbertContinuity.lean) applies the
pointwise transform bound to the difference $w(t)-w(s)$. Its value
and first spatial derivative converge uniformly to zero on a period
as $t$ tends to $s$. This proves joint continuity of $q$.

For time differentiation, [HilbertPartial](DeGregorio/HilbertPartial.lean)
starts with the integral of the proposed derivative,
$A(t,x)=\int_0^t H(w_s(s,\cdot))(x)\,ds$. The time derivative of each
Fourier coefficient of $A$ is the multiplier times the corresponding
coefficient of $w_t$. Consequently $A(t)$ and $q(t)-q(0)$ have the
same Fourier coefficients. Both are continuous and periodic, so
they agree pointwise. The fundamental theorem of calculus now gives
$q_t=H w_t$. Applying this argument to spatial translates gives
$q_x=H w_x$. [HilbertSmooth](DeGregorio/HilbertSmooth.lean) combines
the two continuous partials into a joint derivative and iterates the
argument over the differentiability order.

[NormalizedVelocity](DeGregorio/NormalizedVelocity.lean) integrates
$q$ from zero to $x$ and subtracts the mean. The vanishing zero mode
makes the primitive periodic. Every normalized, spatially $C^1$
velocity with the prescribed multiplier equals this primitive.
[VelocitySmooth](DeGregorio/VelocitySmooth.lean) writes the integral
over a fixed interval to recover joint smoothness. Thus
[VorticityStatement](DeGregorio/VorticityStatement.lean) can assert
uniqueness among scalar solutions with no regularity assumptions on
an auxiliary velocity. The scalar statement also makes integrability
of every squared spatial derivative through order three explicit.

## Restriction to an open time interval

The local existence argument uses global smooth representatives whose
equations hold on an open interval. A reader starting instead with
fields defined only on the interval $J$ may ask whether a smooth branch
can end there. [ExtensionStatement](DeGregorio/ExtensionStatement.lean)
allows arbitrary values off $J$. It requires joint smoothness and the PDE
only on $J\times\mathbb R$, where $J$ is open, connected and contains
time zero.

Fix $t\in J$. [OpenStrip](DeGregorio/OpenStrip.lean) constructs a smooth
map into $J$ equal to the identity on a neighborhood of the closed
segment joining $0$ to $t$. Composing in time gives global representatives
of the fields on this segment. At its endpoints even the two-sided time
derivatives are unchanged. This is enough to use the energy estimate.

For a local pair $(v,r)$, write $M(s)$ for the spatial mean of $r(s)$
and $d(t)=\int_0^t M(s)\,ds$. [MovingFrame](DeGregorio/MovingFrame.lean)
translates $x$ to $x+d(t)$ and subtracts $d'(t)$ from the velocity.
The two Fourier coefficients in the strain relation acquire the same
phase. The extra term in the time derivative cancels the velocity
correction in the transport term.
[GaugeAgreement](DeGregorio/GaugeAgreement.lean) applies uniqueness
to the translated pair. In terms of the global mean-zero solution
$(w,u)$ this gives

$$
v(t,x)=w(t,x-d(t)),\qquad r(t,x)=u(t,x-d(t))+M(t).
$$

If the local velocity has zero mean, the formula gives direct agreement
on $J$. If $r(t,a)=0$ at a fixed point $a$, then $a-d(t)$ is a
characteristic through $a$. [PinnedGauge](DeGregorio/PinnedGauge.lean)
identifies it by ODE uniqueness with $X(t,a)$. Translating by $X(t,a)-a$
therefore supplies a global smooth extension in that gauge. An arbitrary
unnormalized velocity can itself have a singular time-dependent mean.
The unrestricted comparison only asserts the displayed identities on $J$.

## The oscillatory example

Put $A(x)=1-\cos x$ and $\theta(x)=\cot(x/2)$. Off the zeros of $A$,
one has $\theta'=-1/A$. For a polynomial $P$ and constant $c$ write

$$
B_{P,c}(x)=P(1/A)e^{-1/A}\sin(\theta+c)
$$

and set the value to zero at each pole. With $X$ the polynomial
variable, [FlatOscillation](DeGregorio/FlatOscillation.lean) proves

$$
B_{P,c}'=\sin x\, B_{X^2(P-P'),c} - B_{XP,c+\pi/2}.
$$

At a pole the difference quotient is bounded in absolute value by
that of the envelope, which tends to zero by Mathlib's smooth gluing
lemma. Thus the recurrence holds everywhere. Induction on the
differentiability order, simultaneously for all polynomials and phases,
shows that $(2+\sin x)B_{1,0}$ is smooth.

[AccumulatingZeros](DeGregorio/AccumulatingZeros.lean) uses
$z_n=\pi-2\arctan(n\pi)$ for $n\ge1$. The phase is $n\pi$ and its
derivative is nonzero, so each root is simple. The sequence decreases
to zero. [Isolation](DeGregorio/Isolation.lean) gives flatness there
by repeated applications of Rolle's theorem. The same argument applies
at each later or earlier time to $X(t,z_n)$, since $X(t,\cdot)$ is
continuous and strictly increasing. [OscillationStatement](DeGregorio/OscillationStatement.lean)
also records preservation of the individual slopes.

## Existence and uniqueness

[Energy](DeGregorio/Energy.lean) proves the Hilbert contraction and the
Poincaré inequality for the normalized velocity. [EnergyRate](DeGregorio/EnergyRate.lean)
controls the squared distance of two solutions by a differential inequality.
[Uniqueness](DeGregorio/Uniqueness.lean) proves agreement between time
zero and any common time, in either time direction.

[Gluing](DeGregorio/Gluing.lean) proves
`GlobalRegularity ↔ FiniteForwardExistence`. For each smooth datum and
each finite forward interval it suffices to construct a smooth solution
patch extending beyond both endpoints. Uniqueness identifies overlapping
patches. Time reversal supplies the negative half-line.

[TravellingWave](DeGregorio/TravellingWave.lean) constructs global
solutions with vorticity $m+A\cos(nx+\theta-mt)$ and velocity
$-(A/n)\cos(nx+\theta-mt)$, for every positive integer $n$.

## The endpoint Sobolev estimate

Write $E=\|w\|_2^2+\|w'''\|_2^2$ and bound $|w|,|q|$ by $M$.
[ThirdJet](DeGregorio/ThirdJet.lean) gives the identity

$$
D_t w'''=w q'''+2 w' q''-2 q w'''.
$$

[Interpolation](DeGregorio/Interpolation.lean) handles the middle term.
For arbitrary smooth periodic $f,g$ bounded by $M>0$, it gives

$$
\|f'g''\|_2^2\le100M^2(\|f'''\|_2^2+\|g'''\|_2^2).
$$

The proof combines two integrations by parts into the derivative of
$2f(f')^5+250M^3 f'f''|f''|$. The signed square has derivative zero
at the origin. [InterpolationPoint](DeGregorio/InterpolationPoint.lean)
completes the squares before integration. Thus the only operator
bound needed for this step is the Hilbert contraction on $L^2$.

[SobolevStatement](DeGregorio/SobolevStatement.lean) proves
$|E'|\le 62ME$ and, with $W=\|w\|_\infty$,

$$
\log(1+\log(1+E(T)))\le\log(1+\log(1+E(0)))+
2232\left(T+\int_0^T W(t)\,dt\right).
$$

This applies to any smooth solution on the interval. Both statements
include the zero solution. They require no information about the zeros.

## Fourier approximations

[GalerkinStatement](DeGregorio/GalerkinStatement.lean) constructs
real smooth fields for every truncation $|n|\le N$. If $E(0)\le B$
for the original datum, every projection satisfies the projected equation
and $E(t)\le 2(1+B)$ on the same interval

$$
|t|\le \frac{1}{496(1+B)}.
$$

[ModeSystem](DeGregorio/ModeSystem.lean) identifies the polynomial
vector field and proves propagation of conjugate symmetry. A smooth
cutoff gives the finite-dimensional ODE a bounded right hand side.
[ProjectionRate](DeGregorio/ProjectionRate.lean) removes the projection
from each energy pairing by Parseval. The reciprocal $(1+E)^{-1}$ then
has derivative bounded by $248$ in absolute value, even in the presence
of the cutoff. [CommonTime](DeGregorio/CommonTime.lean) uses this bound
to prove that the cutoff equals one throughout the displayed interval.

## Local existence for all smooth data

[LocalStatement](DeGregorio/LocalStatement.lean) gives smooth fields
solving the equation on $|t|\le1/[992(1+B)]$ for **every** smooth
real periodic datum with $E(0)\le B$. No restriction on zeros or
mean is used.

* [JetProduct](DeGregorio/JetProduct.lean) differentiates the transport
  equation. At order $k$ the material derivative is a sum of products
  with $k$ derivatives shared between $q$ and $w$. For $k\ge4$ one
  factor has at most $k-2$ derivatives. [ProductBound](DeGregorio/ProductBound.lean)
  controls that factor pointwise by lower energies. Induction gives
  [uniform bounds](DeGregorio/UniformSpaceJets.lean) for every spatial
  derivative. The projected equation, the normalized velocity and the
  product rule then give [every mixed derivative](DeGregorio/UniformJets.lean).
* [JetCompact](DeGregorio/JetCompact.lean) takes a single ultrafilter
  refining the limit $N\to\infty$. Boundedness gives simultaneous
  pointwise limits. The next derivative bounds give local uniform
  convergence. [SmoothLimit](DeGregorio/SmoothLimit.lean) passes the
  full derivative to the limit on the open strip.
* [FourierLimit](DeGregorio/FourierLimit.lean) proves convergence of
  each coefficient. Each fixed mode eventually lies in the band, so
  [LimitEquation](DeGregorio/LimitEquation.lean) recovers the PDE,
  initial data, normalization and multiplier relation by Fourier uniqueness.
  A smooth change of the time variable supplies global extensions
  agreeing on the smaller closed interval.

[EndpointContinuation](DeGregorio/EndpointContinuation.lean) proves
extension past $T$ as soon as $E$ stays bounded along a sequence of
times approaching $T$ from below. [Recenter](DeGregorio/Recenter.lean)
and [Splice](DeGregorio/Splice.lean) use uniqueness on overlaps to
join two solutions smoothly. [TerminalInterval](DeGregorio/TerminalInterval.lean)
shows that failure of global regularity would produce a finite maximal
forward interval. At every time in such an interval,

$$
(T-t)(1+E(t))\ge\frac{1}{992}.
$$

## Characteristics and a global case

[MotionStatement](DeGregorio/MotionStatement.lean) constructs the smooth
lift for every smooth periodic velocity on every finite forward interval.
The label difference factors as the initial difference times the
exponential of an integral of the average strain between the two paths.
[JointDerivative](DeGregorio/JointDerivative.lean) uses this factorization
and the time increment to obtain the full derivative. Averaging on a
fixed interval proves smooth dependence on both variables.
[CompatibleFlow](DeGregorio/CompatibleFlow.lean) uses trajectory
uniqueness to identify the flows on overlapping intervals.

[FlatGlobalStatement](DeGregorio/FlatGlobalStatement.lean) proves all
conclusions of Theorem 1.1 for data such that

$$
f(x)=0\ \Longrightarrow\ f^{(j)}(x)=0\quad\text{for every } j\ge0.
$$

The condition includes nowhere-zero data, flat isolated zeros and
arbitrary closed zero sets without isolated points. The last inclusion
uses repeated Rolle's theorem. The proof works in both time directions.

Indeed, [LateInterval](DeGregorio/LateInterval.lean) restarts a
hypothetical finite-time obstruction close enough to its endpoint
to apply the flat-label estimate. The logarithmic continuation bound
forces unbounded vorticity on this interval. By compactness, some label
is exceptional. Every exceptional label is a nonflat zero.
[FlatTransport](DeGregorio/FlatTransport.lean) transports flatness
through the exact identity $w(t,X(t,a))=w(0,a)X_a(t,a)$ with $X_a>0$.
Thus [the obstruction](DeGregorio/FlatGlobal.lean) would already
require a nonflat zero of the original datum.

[GlobalMotion](DeGregorio/GlobalMotion.lean) glues solutions of the
characteristic equation on symmetric intervals. Uniqueness on the
intersection gives agreement in a neighborhood of every time.
[GlobalTransport](DeGregorio/GlobalTransport.lean) integrates the
vorticity and Jacobian equations in either time direction.
[CharacteristicStatement](DeGregorio/CharacteristicStatement.lean)
combines these identities with global existence and the finite trajectory
estimate.

## Expansion near a flat label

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

[Oscillator](DeGregorio/Oscillator.lean) tests the Schwarzian equation
against the sine propagator, including frequency zero. Under the explicit
lower bound on curvature and upper bound on the initial forcing, the
coefficient of the squared label gradient in the estimate on the
Schwarzian is $100/239$. Adding one half gives a coefficient below $0.93$.

Starting with the corresponding differential inequality for $F=\log J$,
[Tilt](DeGregorio/Tilt.lean) proves convexity of the corrected negative
power. [Expansion](DeGregorio/Expansion.lean) contracts the whole label
interval toward a test point and proves the exponent 50.
[Variation](DeGregorio/Variation.lean) splits the interval at a minimizer
of the convex function and proves (3.4) with exponent 99.

### Propagation from the endpoints

[Lemma 3.1](DeGregorio/FlatStatement.lean) is proved for a smooth flow on
a regular time interval. Fix its initial vorticity and strain. The radius
and constant can be chosen simultaneously for all flat labels, all
short arcs containing one of them, and all times up to the stated horizon.
If the strain at both endpoints stays above $2K$, the strain throughout
the arc stays above $K$ and
$$
\ell^{50} J \le B,\qquad |w(t,X(t,\alpha))|\le B\ell^{250}.
$$

* [LabelJets](DeGregorio/LabelJets.lean), [JetRates](DeGregorio/JetRates.lean)
  and [ParticleForcing](DeGregorio/ParticleForcing.lean) derive the
  forced oscillator from spatial derivatives at fixed physical time.
  [ReverseClock](DeGregorio/ReverseClock.lean) constructs a differentiable
  inverse clock including the endpoints. [PhysicalSchwarz](DeGregorio/PhysicalSchwarz.lean)
  applies the weighted comparison. The length bound follows from
  [uniqueness of trajectories and the winding of the lift](DeGregorio/Lift.lean).
* [GradientBarrier](DeGregorio/GradientBarrier.lean) retains the negative
  energy term. [Correction](DeGregorio/Correction.lean) differentiates
  the squared error multiplied by $1-t$ to control both its components.
  [ThetaCost](DeGregorio/ThetaCost.lean) bounds the integrated physical
  error by a constant times $\ell^{451}$.
* [HeightBarrier](DeGregorio/HeightBarrier.lean) chooses the endpoint for
  comparison from the sign of the corrected slope.
  [FlatData](DeGregorio/FlatData.lean) iterates the mean value theorem to
  order 300, and [EndpointPropagation](DeGregorio/EndpointPropagation.lean)
  rules out first contact with either bootstrap threshold.

## Reduction to finitely many expanding zeros

[Lemma 4.1](DeGregorio/FiniteReduction.lean) is proved on a short **half-open**
time interval. On each closed initial segment the fields have smooth
representatives. The bounds for the full interval do not require any
control of the norms of those representatives as the segment grows.

* [HighStrain](DeGregorio/HighStrain.lean) differentiates the energy
  $(q^2+w^2+m^2)/J$. Its derivative is $-2qP/J$, hence nonpositive
  during the phase of positive strain. [Passage](DeGregorio/Passage.lean)
  controls later amplification after the strain first drops to $2K$.
  [PastStrain](DeGregorio/PastStrain.lean) compares the earlier strain
  with a rational function of its terminal value.
* [Exceptional](DeGregorio/Exceptional.lean) excludes nonzero and flat
  labels from the exceptional set. [Isolation](DeGregorio/Isolation.lean)
  uses Rolle's theorem to show that every remaining zero is isolated.
  [Omitted](DeGregorio/Omitted.lean) proves that the closure of the
  omitted arcs misses all exceptional labels. Compactness supplies one
  bound for those arcs, including the case of infinitely many arcs.
* [PrincipalArcs](DeGregorio/PrincipalArcs.lean) bounds the number of
  principal arcs by twice the number of active labels.
  [Orientations](DeGregorio/Orientations.lean) proves the telescoping
  identity on the lift and [Retained](DeGregorio/Retained.lean) proves
  alternation and separation.

## Ordered pairs and the logarithmic subtraction

[ZeroSlopes](DeGregorio/ZeroSlopes.lean) charges a finite selection
of root slopes to disjoint intervals by Rolle's theorem. The resulting
sum bound holds for an arbitrary zero set. A downward slope contributes
once per half-open period, even at its left endpoint.

[CrossingStatement](DeGregorio/CrossingStatement.lean) proves the weighted
cubic expansion with an explicit fourth-order error. For a derivative
with Lipschitz constant $B$, separate slopes larger than $Br$ at distance
$r$. The [window estimate](DeGregorio/WindowApproximation.lean) includes
the part of each window that crosses the seam. All remaining pairs and
the tail of the squared slopes contribute to the error.

[OrderedPart](DeGregorio/OrderedPart.lean) justifies Fubini at every
positive cutoff. Subtracting the logarithm with coefficient
$\sum_a \gamma_a^2/6$ gives a finite limit with error bounded by a
constant times the cutoff. [BoundaryFlux](DeGregorio/BoundaryFlux.lean)
takes the limit of the boundary term with the full velocity difference.

[Interior](DeGregorio/Interior.lean) proves absolute integrability on
the product space for any bounded half-Hölder strain. The error from
discarding separations up to $\eta$ is $O(\sqrt{\eta})$.

[OrderedDerivative](DeGregorio/OrderedDerivative.lean) gives the time
derivative and integrated identity for a transported scalar independent
of the choice of velocity. The proof works in Eulerian coordinates.
[SmoothParts](DeGregorio/SmoothParts.lean) controls the loss of homogeneity
when both signs are smoothed. [RowBalance](DeGregorio/RowBalance.lean)
uses periodic integration by parts. First remove the smoothing on a
fixed band, then let its two endpoints tend to zero and infinity.
[OrderedChange](DeGregorio/OrderedChange.lean) proves uniform convergence
in time and deduces conservation of the logarithmic coefficient.

## Fisher information

[ThreeZeros](DeGregorio/ThreeZeros.lean) proves the repeated-node
divided difference with the factor $1/6$. Charging a finite set of roots
to the consecutive gaps gives [both slope sums](DeGregorio/SlopeEntropy.lean).
For a sign arc $(l,r)$, write $s_z=|w'(z)|$ and let $B>0$ bound the
Lipschitz constant of $w'$. [FisherRemainder](DeGregorio/FisherRemainder.lean)
proves the uniform estimate

$$
\left|\frac{w'(x)^2}{|w(x)|}-\frac{s_l}{x-l}-\frac{s_r}{r-x}\right|
\le 4B \qquad(l<x<r).
$$

After integrating the remainder one adds $(s_l+s_r)\log(r-l)$.
[FisherLimit](DeGregorio/FisherLimit.lean) identifies the result with
the limit for independent endpoint deletions, including the symmetric
prescription of the paper. [FisherSum](DeGregorio/FisherSum.lean)
proves absolute summability. [ArcPartition](DeGregorio/ArcPartition.lean)
splits the integral of any integrable function vanishing on the zero
set into a sum over the arcs when the period starts at a zero.
The zero set may have positive measure.

[BudgetEstimate](DeGregorio/BudgetEstimate.lean) proves both groups of
estimates in Lemma 6.1 when there is a root. Cap the density at $4B$ and
the two poles at $8B$. Integrating a capped pole costs its finite part
plus $s(1-\log s+\log(8B))$. If the density exceeds its cap, a descent
step reaches a root with slope at least half the current absolute
derivative. This proves the [gradient bounds](DeGregorio/CappedGradient.lean).
Take $B=1+3\|w\|_{H^3}$ with just orders zero and three in the norm,
and choose the logarithmic coefficient from the endpoint entropy and
a bound for root slopes. The [resulting level](DeGregorio/FisherLevel.lean)
controls linear growth and the local energy around any zero.

For the strain we start from its Fourier multiplier identity.
[InnerBand](DeGregorio/InnerBand.lean) bounds symmetric differences by
the local energy. At distance $r$ from a zero, the difference of the
outer integrands is bounded, up to a fixed multiple, by
$rY/((r+t)(1+t))$, where $t$ is distance from the rightmost center.
[OuterModulus](DeGregorio/OuterModulus.lean) integrates this majorant
on a common window. This gives the logarithmic modulus at the zero.
A [separate split](DeGregorio/LogarithmicStrain.lean) at radius $R^{-2}$
gives the global strain estimate.

[FlowArcs](DeGregorio/FlowArcs.lean) proves that transport gives a
bijection of sign arcs and preserves the endpoint entropy.
[FlowMaximum](DeGregorio/FlowMaximum.lean) uses the resulting coefficients
throughout a regular interval and proves continuity and monotonicity
of the running maximum.

## Material derivative of the Fisher information

Write $J=X_\alpha$, $G=(\log J)_\alpha$ and $S=G_\alpha-G^2/2$.
On a material sign arc [the change of density](DeGregorio/FisherSchwarzian.lean) is

$$
\frac{w_x(t,X)^2}{|w(t,X)|}J-\frac{(w_0')^2}{|w_0|}
=2\partial_\alpha(|w_0|G)-2|w_0|S.
$$

The primitive in the first term vanishes at both ends.
[ArcIncrement](DeGregorio/ArcIncrement.lean) takes the limits of the
physical cut widths divided by the initial ones. Each side contributes
$s_z\log J_z$. [RootSum](DeGregorio/RootSum.lean) accounts for both
half-open periods, and [FisherChange](DeGregorio/FisherChange.lean)
sums the resulting identity. Since $\partial_tS=J^2 q_{xx}(t,X)$,
[the time derivative](DeGregorio/FisherDerivative.lean) is

$$
\mathcal F'=2\sum_z s_zq_z-2\int_{\mathbb T}|w|q_{xx}.
$$

Both terms are continuous on the closed time interval. The derivative
is relative to the interval at its endpoints. The cut moves with any
chosen root.

The spatial term also has a formula in terms of $p=w_+$ and $n=w_-$.
[OddCorrelation](DeGregorio/OddCorrelation.lean) puts both derivatives
on the smooth factor in $A(r)=\int |w(x)|(w(x+r)-w(x-r))\,dx$.
Periodicity gives $A(r)=2\int (n(x)p(x+r)-p(x)n(x+r))\,dx$.
Each order has [finite absolute integral](DeGregorio/PairCubic.lean)
against $dr/r^3$. The primitive $A'/r+A/r^2$ has derivative
$A''/r-2A/r^3$ and vanishes at both ends. With the periodic multiplier
this proves the [directed identity](DeGregorio/FisherPairStatement.lean)

$$
-2\int_{\mathbb T}|w|q_{xx}=
\frac{8}{\pi}\int_{\mathbb T}\int_0^\infty
\frac{n(x)p(x+r)-p(x)n(x+r)}{r^3}\,dr\,dx.
$$

## Signed moment at a material zero

For $f(r)=\varepsilon w(b+\varepsilon r)$ with $\varepsilon=\pm1$,
[subtract](DeGregorio/MomentPart.lean) $f(0)$ everywhere and $rf'(0)$
up to radius one. The constants cancel between the two orientations.
Their slopes agree, so the [full-line subtraction](DeGregorio/MomentValue.lean)
is $2w_x(b)\log(1/\eta)$, including its sign.

The relative velocity $U(r)=\varepsilon(u(b+\varepsilon r)-u(b))$
vanishes at zero. In the moving frame $\dot f=U'f-Uf'$ has both
value and derivative zero at the origin. [Integration by parts](DeGregorio/MomentTransport.lean)
uses the primitive $Uf/r^2$, whose limit at zero is $w_x(b)q_b$.
[Combining the two rays](DeGregorio/MomentStatement.lean) gives

$$
B_b'=2w_x(b)q_b+2\int_{\mathbb R}\frac{\operatorname{sgn}(x)w(b+x)}{x^2}
\left(q(b+x)-\frac{u(b+x)-u(b)}x\right)\,dx.
$$

This last integral converges absolutely, also at a flat zero.

## Quadratic forms on a ray

[RayForms](DeGregorio/RayForms.lean) defines the logarithmic energy
$\mathcal D$ and the ordered dissipation as nonnegative extended integrals.
[RayPart](DeGregorio/RayPart.lean) calculates the finite part with the
physical cutoff $|e^t-e^v|>\eta$. The row remainder after subtracting
$2e^t/\eta$ is bounded by $2\min(1,\eta e^{-t})$. Polarizing the
truncated form and passing to the limit gives $-\mathcal D(F)$.

[TranslationEnergy](DeGregorio/TranslationEnergy.lean) proves both
translation estimates by integration over moving windows. The
[displacement formula](DeGregorio/ShiftFormula.lean) gives an explicit
bound by the first Sobolev norm in [RayBound](DeGregorio/RayBound.lean).
[RayClasses](DeGregorio/RayClasses.lean) proves finiteness of the
one-sided energy and of both ordered profiles wherever the outer
weight is positive.

[MassCoercivity](DeGregorio/MassCoercivity.lean) proves the cubic
mass estimate in Lemma 5.1 for a continuous periodic scalar with bounded
mean and finite dissipation. Two disjoint windows in the incoming
profile already suffice. The proof of finiteness for smooth data is below.

### Two logarithmic identities

[DensityIdentities](DeGregorio/DensityIdentities.lean) proves absolute
integrability on the positive quadrant and evaluates the symmetric forms
as $-\mathcal D(F)$ and $-2\mathcal D(F)$, respectively. The exponent
in the definition of $F$ is $m+1/2$ for $m=1,2$.

In the logarithmic variable the profile satisfies $F'=X-(m+1/2)F$.
Differentiating the [autocorrelation](DeGregorio/CorrelationODE.lean)
twice puts just one derivative on each factor. The two
[corrected logarithms](DeGregorio/CorrectedKernel.lean) solve the same
first-order system with different coefficients.
[RayCurrent](DeGregorio/RayCurrent.lean) combines these identities into
a total derivative. Its boundary terms vanish at zero and infinity.
This calculation works even when the original density has corners.

### The order of integration

[IteratedPV](DeGregorio/IteratedPV.lean) now identifies the corresponding
**iterated principal values**. In each row the deletion is $|s-r|\le\eta$.
With $h=\log(s/r)$, [both directed kernels](DeGregorio/RawKernel.lean)
have the same odd part to subtract, $1/(2\sinh(h/2))$. The two sides
of the deleted interval in $h$ have unequal lengths. For
$0<\eta/r\le 1/2$, [the residual integral](DeGregorio/PhysicalCut.lean)
of the pole is bounded by $4\eta/r$.

Subtracting the value at the pole gives a
[common integrable bound](DeGregorio/RegularRows.lean) for all rows.
This yields continuity on the open ray and justifies Fubini after
subtraction. [Reflection](DeGregorio/RowPairing.lean) then recovers
the symmetric form. For the ordered pair the gap may depend on the
outer point $y$. This proof concerns fixed $y$.

### The one-sided strain identity

For a compact Lipschitz source $n$ extended by zero on the negative
ray, [OneSidedIdentity](DeGregorio/OneSidedIdentity.lean) constructs
the continuous principal value $g=H_{\mathbb R}(-n)$ and proves

$$
2\pi\int_0^\infty \frac{n(x)}{x^2}
\left(g(x)-\frac{1}{x}\int_0^x g(b)\,db\right)\,dx
= -\mathcal D(F).
$$

At finite cutoff the primitive of the truncated reciprocal is the
logarithm held constant on the deleted interval.
[CompactPotential](DeGregorio/CompactPotential.lean) justifies the
limit in the primitive by two separate estimates. The error in
the transform is bounded by twice the Lipschitz constant times the
cutoff, and the logarithmic potentials converge by domination.

### Removing the outer support hypothesis

For bounded Lipschitz data vanishing at the origin, the transformed
value $X(t)=e^{-t/2}n(e^t)$ can oscillate rapidly at the right end.
[BoundedRays](DeGregorio/BoundedRays.lean) proves
$|X(t+h)-X(t)|\le 2P\sqrt{|h|}+P|h|$. This is enough for
[absolute integrability after subtraction](DeGregorio/RootPole.lean).
[MomentBridge](DeGregorio/MomentBridge.lean) keeps the cutoff of the
pole and the cap of its primitive in the same window. Only a compact
piece of the logarithm needs to be restored. The tails of the
difference can be integrated separately on each ray.

For $n(r)=w(z+r)$ and $g(s)=-w(z-s)$, write $F,G$ for their
profiles at exponent $3/2$. The [result](DeGregorio/MomentExpansion.lean)
for the periodic strain is

$$
\pi J_z^{\rm m}=\mathcal D(F)+\mathcal D(G)+
2\iint n(r)g(s)(K(r,s)+K(s,r))\,dr\,ds.
$$

The two terms involving $K$ and the cubic interaction each converge
absolutely. The [same majorant](DeGregorio/DensityKernels.lean)
works at every nonnegative offset between the centers.

### The periodic Hilbert transform

[PeriodicHilbert](DeGregorio/PeriodicHilbert.lean) proves the real-line
formula for the unique continuous periodic function $g$ with Fourier
coefficients $-i\operatorname{sgn}(n)\widehat f(n)$. For a periodic
Lipschitz function $f$,

$$
\pi g(x)=\lim_{B\to\infty}\int_0^B\frac{f(x-t)-f(x+t)}{t}\,dt .
$$

The error is at most $8\pi P/B$ when $|f|\le P$. A periodic primitive
controls the tail uniformly. Splitting the integral at distances
$\sqrt d$ and $1/\sqrt d$ gives half-Hölder continuity.
[BandFrequency](DeGregorio/BandFrequency.lean) computes the multiplier
before taking the limit. Its normalization comes from
[Dirichlet's integral](DeGregorio/SineLimit.lean), proved by introducing
a Laplace parameter on finite intervals.

### The ordered differential inequality

[OrderedEstimate](DeGregorio/OrderedEstimate.lean) proves the
differential inequality in Lemma 5.1, including the case where the
transported scalar $v$ differs from the source $w$ of the velocity.
The boundary term uses the full strain. The error in the interior
uses $H(w-v)$ with the same Fourier normalization.

For fixed $y$ with $v(y)<0$, write $s=y-z$ for the source coordinate.
A [finite-cutoff sign estimate](DeGregorio/BracketSign.lean) removes
both the exterior $s<0$ and the deleted strip around $s=r$.
[SourceComparison](DeGregorio/SourceComparison.lean) first enlarges
the source interval, then shrinks the pole deletion. The pairing in
$r$ gives a negative energy for this fixed $y$.

[EndpointShift](DeGregorio/EndpointShift.lean) proves integrability
after the change from the left to the right endpoint.
[IntegratedCost](DeGregorio/IntegratedCost.lean) bounds the integral
of the energy in $y$ by that of the full bracket. The gap around
each $y$ may shrink arbitrarily. Reflection gives the second direction.
Both nonnegative integrals are finite before their sum enters the
real-valued inequality with coefficient $2/\pi$.

## Mass near a center

[TraceStatement](DeGregorio/TraceStatement.lean) recovers the pressure
trace on the real line, including its value at zero, from the same
odd-weight series that defines $P$. For any interval of length $\ell>0$,

$$
\left|\int_a^{a+\ell} L_x(t)\,dt\right|^2
\le 2P(x)\ell^2\left(1+2\log(1+2/\ell)\right).
$$

[TraceSum](DeGregorio/TraceSum.lean) justifies the exchange of frequency
cells and modes using one frequency weight.
[TraceLog](DeGregorio/TraceLog.lean) telescopes first differences of
$\log(1+2/(k\ell))$ for $k>0$. The real-variable proof of the average
bound does not use a complex extension. Under $|w(s)|\le R|s-x|$,
[TraceSlope](DeGregorio/TraceSlope.lean) gives a $2R$ Lipschitz bound
on the imaginary part. Averaging on length $1/R$ recovers a bound for
the [signed primitive](DeGregorio/PressureMass.lean) at all radii.

The other estimate uses $\mathcal D$.
[WindowLower](DeGregorio/WindowLower.lean) controls the difference of
means on adjacent intervals. [WindowChain](DeGregorio/WindowChain.lean)
moves a unit interval toward the left and halves a second one with
fixed right endpoint. At radius $y$, at most $1+2\log(1+R\sqrt y)$
steps of each type suffice. [CenterStatement](DeGregorio/CenterStatement.lean)
gives both absolute mass estimates. It only requires finitely many
sign intervals covering the points above the omitted bound.

### The Hardy bound

Fix any root $z$ and put $s=|f'(z)|$. On a ray from $z$, set
$V(t)=\int_0^t |f'(z+r)|\,dr$. If $B$ bounds the Lipschitz constant
of $f'$, then for almost every $t\ge s/B$ we have

$$\frac{|f(z+t)|}{t^2}+2\left(\frac{V(t)}{t}\right)'
\le \min\left(\frac{|f'(z+t)|^2}{|f(z+t)|},4B\right).$$

This [differential inequality](DeGregorio/HardyWindow.lean) retains
coefficient one on the right. It uses $|f|\le V$ along the ray.
The possible exceptional simple zeros form a null set. For a flat
root [the boundary term vanishes](DeGregorio/HardyEndpoint.lean).
The [inner strip](DeGregorio/HardyPole.lean) gives the logarithmic
subtraction with its sign. The two rays use just one period of capped
density in total. With $\mathcal H=K_0+\|f\|_3$ and
$k=\mathcal H^{-4}\min(1,s)$, [the result](DeGregorio/HardyStatement.lean) is

$$\max\left\{|B_z|,\int_{|x|>k}\frac{|f(z+x)|}{x^2}\,dx\right\}
\le (7+2S^2+68S)Y,$$

where $S$ bounds the absolute slopes at the zeros. The proof includes
the existence of the signed limit and absolute integrability even for $k=0$.

### Testing a crossing

Suppose $v(z+\sigma r)\ge\gamma r$ and $v(z-\sigma r)\le-\gamma r$
for $0\le r\le4a$ with $\sigma=\pm1$. A strip between $2a$ and
$3a$ sees no opposite mass up to distance $a$. The
[sliding window argument](DeGregorio/TubeTest.lean) bounds the mass
visible at distance $2\ell$ by the square root of its ray energy.
[TubeStrip](DeGregorio/TubeStrip.lean) then integrates over a
translated strip on the circle. [TubeMass](DeGregorio/TubeMass.lean)
does this for both directions with the actual ordered dissipation
$\mathcal B(v)$.

[TubeTransfer](DeGregorio/TubeTransfer.lean) permits insertions which
reinforce sign and losses controlled pointwise by $K|x-z|/R$. For the
positive contribution to the strain, the signed primitive
$\int_0^s(w(z-t)-w(z+t))\,dt$ is bounded above by the two tested masses.
An [integration by parts](DeGregorio/TubeBand.lean) and the periodic
tail bound $4M/b$ allow a direct choice $b=4M/Q$. Under the stated
lower bounds on $Q$ and on the gap length,
[TubeStatement](DeGregorio/TubeStatement.lean) gives

$$\gamma Q^7\le 256 K^2 R^2 M^3\mathcal B(v).$$

### A common choice of material intervals

[StrictRadiusStatement](DeGregorio/StrictRadiusStatement.lean) gives the
physical test of Lemma 6.2. If the accumulated difference of strains is
at most $\log(5/4)$ for every label ending within distance $h$, the Jacobian
ratio of every such label stays between $4/5$ and $5/4$. The secant formula
shows that the final interval contains the image of the label band of
radius $h/(2J)$. Thus every candidate of radius at most $h/(100J)$ passes
both tests strictly at every earlier time. The least accepted halving
index gives $d\ge h/200$. The following construction works in label space
with closed bands so that an endpoint can belong to two time intervals.

[Stretching](DeGregorio/Stretching.lean) bounds the central Jacobian by
$J(T)\ge Q(T)^2/(2Q(0)^2)$ and gives
$J(t)(1+(T-t)Q(T)/2)^2\le 2J(T)$. Expand the initial label interval
until the maximum of $J(t,y)-2J(t,z)$ over the label band and the
whole past first reaches zero. [ExpandBand](DeGregorio/ExpandBand.lean)
rules this out if the strain variation integrates to at most $1/8$.
[CoarseDistortion](DeGregorio/CoarseDistortion.lean) checks this condition
directly with the modulus from the running level.

[MaterialStatement](DeGregorio/MaterialStatement.lean) selects the
largest admissible dyadic radius. Its index is nondecreasing with
finite range. At each time the physical scale $d$ satisfies
$Q/(CR(1+\log R)^2)\le 64d$, and the image contains the interval
of radius $16d$. Both Jacobian bounds hold throughout the past.

For the true vorticity, a slope of magnitude $s\ge1/R$ supplies
a [linear strip](DeGregorio/SimpleCore.lean) of slope $s/8$ at
sufficiently high strain. [SimpleStrain](DeGregorio/SimpleStrain.lean)
therefore controls $sQ^7$. If $s<1/R$, use $Q^+\le48R$ directly.
[PriceStatement](DeGregorio/PriceStatement.lean) bounds the sum
of $s^2Q^+$ by a multiple of the two-fifths scale and an arbitrarily
small multiple of $M^3+\mathcal B(w)$. This argument includes
infinitely many simple zeros. A degenerate zero has zero weight
in this sum. Testing there still requires a separate argument.

### Cancellation at a contracting crossing

At a downward crossing of slope magnitude $s$, set
$\rho=b\min(1,s)\exp\int_0^t\min(q_z,0)$ with $b=R^{-10}$.
The Jacobian at any earlier time multiplied by the exponential
is at most the final Jacobian. [FineBand](DeGregorio/FineBand.lean)
therefore gives an error proportional to $\sqrt{r/\rho}$ at every
$r\le\rho$, including at crossings whose strain changes sign.

[TipFamily](DeGregorio/TipFamily.lean) integrates disjoint triangular
minorants at any finite set of labels across the periodic seam.
[TipKernel](DeGregorio/TipKernel.lean) retains
$\log(\rho/\eta)-2$ even when the deletion radius $\eta$ exceeds
$\rho$. [TipLower](DeGregorio/TipLower.lean) first passes to the
whole family, then to the limit in the deletion radius.
[ContractionStatement](DeGregorio/ContractionStatement.lean)
applies to a profile carried by the given velocity and retains
exactly the integral of the negative flux with coefficient $s^2/6$.

### Two-fifths bound for the true vorticity

[TrueBalance](DeGregorio/TrueBalance.lean) subtracts this term from
the boundary series and absorbs the positive part. The continuous
production majorizes the actual ordered dissipation.
[MovingDissipation](DeGregorio/MovingDissipation.lean) proves joint
measurability of the ray integrals. A period of [long pairs](DeGregorio/FarPairs.lean)
controls the square of the mass with the mean term included.
For a short flow interval with the rootwise bounds from the running
maximum, [MassStatement](DeGregorio/MassStatement.lean) proves

$$
\sup_{s\le t} M(s)^2,\quad
\int_0^t (1+\mathcal B(w(s))+M(s)^3)\,ds
\ \le\ C R^{2/5}(1+\log R)^3 .
$$

The same constant works at every sufficiently large level and
every terminal time, with the initial datum and the initial strain
bound fixed. This part uses the unmodified solution for all zero
sets. The extra strips for testing across degenerate zeros require
a further dissipation estimate.

### Testing a degenerate label

[PushForward](DeGregorio/PushForward.lean) constructs the smooth
transport of any independent smooth periodic profile by the true
velocity. [InsertStatement](DeGregorio/InsertStatement.lean) uses
one such profile per isolated degenerate label. A rising segment
between two empty intervals works for a contact and also for a
higher order crossing. The new profile agrees with the original
outside the modified interval. After transport, the core has slope
bound $1/4$ and the lost true vorticity is bounded by
$K|x-X(t,z)|/R$ on the test range.

[InsertFlux](DeGregorio/InsertFlux.lean) proves that the downward
weights agree pointwise. [InsertTips](DeGregorio/InsertTips.lean)
recovers the negative flux uniformly in the insertion radius,
even when that radius is smaller than the cutoff used to estimate
the finite part. Only Taylor bounds near downward crossings enter.

### Changes of the auxiliary profile

[ShortStatement](DeGregorio/ShortStatement.lean) bounds the mass
of ordered pairs at separation $r$ by a constant times $r^3$.
The proof uses a linear bound on each sign interval with a
summable coefficient. [JumpStatement](DeGregorio/JumpStatement.lean)
compares successive radii $2\ell$ and $\ell$. Within a distance
$J\ell/2$, a pair affected by the change cannot occur in the new
order. For the other pairs we integrate the gain of each sign
separately. The increase costs at most $17160 M(4096 B\ell)$,
where $M$ is a linear bound from the moving zero and $B$ bounds
the initial curvature. The constant applies to every positive
cutoff and to the ordered finite part.

[InsertAccuracy](DeGregorio/InsertAccuracy.lean) proves the
amplitude, half-Hölder and cubic pair bounds at a fixed radius
from the distortion and Fisher estimates. [ErrorStatement](DeGregorio/ErrorStatement.lean)
and [ErrorRate](DeGregorio/ErrorRate.lean) bound the error and
the rate of the ordered finite part. For differences of the
transformed correction we use a quarter power. This suffices
with $\epsilon=R^{-20}$, since $R^3\epsilon^{1/4}\le1$.

[PiecewiseGrowth](DeGregorio/PiecewiseGrowth.lean) proves the
scalar integration step. The index is monotone and may skip
arbitrarily many integers at the same instant. A last-contact
argument avoids any differentiability assumption on the selected
radius.

### One field for all test radii

[ReserveRate](DeGregorio/ReserveRate.lean) adds the remaining
geometric cost of future halvings to the finite part and subtracts
the accumulated negative flux. The resulting quantity decreases
at each update. Between updates it controls the source error.
[SwitchCost](DeGregorio/SwitchCost.lean) proves integrability of
the selected dissipation even when we only know measurability
of the separate dissipation functions.

[ActiveStatement](DeGregorio/ActiveStatement.lean) fixes the
constants before choosing the flow, its duration or the running
level $R$. At a simple or isolated multiple zero with strain
$Q\ge 1$ the same field $v$ works for the entire interval.
Its ordered dissipation $D$ satisfies
$\int_0^T D(t)\,dt\le C R^{2/5}(1+\log R)^3$.
Write $K=B(1+\log R)^3$. Whenever $Q\ge4\max(M,K)$ we have
$\gamma Q^7\le256K^2R^2M^3D$ with $\gamma>0$ fixed by the datum
at this label.

[OrderedBudget](DeGregorio/OrderedBudget.lean) also bounds the
retained ordered integral at cutoff $R^{-10}$ at every time.
The differential estimate uses the smaller cutoff $R^{-20}$.

### Two consequences of the time budget

For the logarithmic Sobolev norm, [HeightDensity](DeGregorio/HeightDensity.lean)
uses $y\le1+y^6$ with $y=\sqrt{RM}/R^{17/30}$. Its sixth power is
$M^3/R^{2/5}$, whose integral is bounded by a cubic logarithm.
[HeightStatement](DeGregorio/HeightStatement.lean) bounds the logarithmic
norm and the time integral of the spatial suprema of vorticity and strain by
$C R^{17/30}(1+\log R)^4$. The reference zero can have any order.
The mass is at most $C R^{1/5}(1+\log R)^2$.

At an isolated expanding zero, [StrainMoment](DeGregorio/StrainMoment.lean)
controls $\int Q^{7/2}$ at power $7/5$. Splitting at $Q=R^{2/5}$ gives
powers $2/5$ and $4/5$ for the first and second moments. In
[PaymentStatement](DeGregorio/PaymentStatement.lean) these three
estimates carry a common factor $(1+\log R)^{12}$.

### Averaging at the strain time scale

[StrainTime](DeGregorio/StrainTime.lean) obtains
$Q'=(Q^2+m^2)/2-P$ from the solution along a zero. For $Q\ge 1$
let $y=1/Q$. One continuous quantity suffices for all lookback lengths
$\ell\ge y(s)$,

$$H(s)=1+\int_0^s\frac{V(v)}{y(s)+s-v}\,dv.$$

Every such average of the zero extension is at most $2(H(s)-1)$.
At fixed $v$ the key [differentiation](DeGregorio/StrainKernel.lean) is

$$\frac{(1+P(s))y(s)^2}{y(s)+s-v}
\le \frac{d}{ds}\log(y(s)+s-v)+2+m^2.$$

[Fubini on the time triangle](DeGregorio/StrainAverage.lean) now
bounds the integral of $(1+P)H/Q^2$ with a single logarithmic loss.
This replaces the counting of time cells in §8.

Write $R=X^{135}$, absorbing constants and logarithms into $C$.
A convenient [inverse radius](DeGregorio/StrainScale.lean) before
logarithmic factors is
$N=1+X^{162}/Q^2+X^{30}H/Q^2+X^{120}/Q$.
In particular $N^3 Q^4\ge R^2H$ by multiplying the third summand
by the square of the fourth. With the specified time budgets
[the two pressure costs](DeGregorio/StrainPayment.lean) for $R/Q$
and $N$ have powers $189$ and $174$ in $X$.
[StrainGain](DeGregorio/StrainGain.lean) assumes the corresponding
spatial inequality with a free splitting parameter $b$. Using $b=X^{45}$
and $b=X^{40}$ yields powers $144$ and $134$ in $X$, or $16/15$ and
$134/135$ in $R$. The improved estimate requires the rough bound on
the integral of $V$.

### Which sign pays for a pair?

For a positive pair the tested mass is on the left. For a negative
pair it is on the right. [ShellSigns](DeGregorio/ShellSigns.lean)
recovers the positive part of the signed product by exchanging the
variables in the second integral. For nonnegative continuous $f,g$
with primitives $F,G$ vanishing at zero, [ShellCubic](DeGregorio/ShellCubic.lean)
uses the identity

$$\frac1{\max(r,s)^3}=\int_{\max(r,s)}^\infty\frac{3}{t^4}\,dt.$$

The integral with denominator $(r+s)^3$ is at most
$3\int_0^\infty F(t)G(t)t^{-4}\,dt$. We prove integrability and
[split this bound](DeGregorio/ShellBounds.lean) at any radius $a>0$.
The near bound on $FG$ has order $t^4+t^{7/2}$ and the far bound
has order $t^2$. Taking $a=b/N$ yields precisely the two terms
$(1+P)N/b$ and $b^2 D$ needed by the time argument, up to constants.

[ShellStatement](DeGregorio/ShellStatement.lean) applies both gains
to the physical interaction along a material zero. It uses a finite
cover on the unit interval in each direction, global and local linear
growth bounds, the tested mass estimate and the time budgets. The
pressure is obtained from the periodic velocity. [ShellFlow](DeGregorio/ShellFlow.lean)
also proves measurability and time integrability of the moving interaction.

### The first estimate at an exceptional label

[PrincipalCover](DeGregorio/PrincipalCover.lean) counts a finite
family of sign arcs on the label interval $[z-8\pi,z+8\pi]$.
The flow maps the endpoints to $X(t,z)\pm8\pi$. At each regular
time we intersect the transported intervals with the two oriented
rays. The same count suffices for every test radius up to $8\pi$
and all times before the open endpoint. The omitted part has a
single bound by the reduction in §4.

[RoughStatement](DeGregorio/RoughStatement.lean) now gives
$\int_0^t A_z(s)\,ds\le C R(t)^{16/15}(1+\log R(t))^{18}$
for the physical same-sign integral at each exceptional label,
once $R(t)$ exceeds a fixed threshold. No cover or time budget
appears as an assumption in this result.

### The three-quarter estimate at a zero

Suppose $V$ dominates the instantaneous Fisher level and each of the
two logarithmic ray energies at $z$. [RayAmplitude](DeGregorio/RayAmplitude.lean)
bounds the absolute mass out to distance $r$ by $H r^{3/2}$, with
$H=C(1+\log R)\sqrt V$. The [variation estimate](DeGregorio/ThreeQuarter.lean)
then gives $|w(x)|\le A|x-z|^{3/4}$ and $|w(x)|\le 4A$, with
$A=\sqrt{HR}+4S$ and $S$ a bound on slopes at zeros.

For $r=|x-z|\le 1/4$, we cap the distance from below at $r$.
The resulting linear bound has coefficient $A/r^{1/4}$, so the
[outer kernel estimate](DeGregorio/CappedHolder.lean) costs at most
$256Ar^{3/4}|\log r|$. For $r\ge R^{-4}$ it remains to integrate
over two inner intervals, splitting each at $R^{-4}$. Below that scale
we can use the derivative energy of $q$ directly. This yields

$$|q(x)-q(z)|\le 1056 A r^{3/4}\log R + 16/R.$$

[BoostModulus](DeGregorio/BoostModulus.lean) applies this estimate
along the flow with a uniform constant. This version of the argument
dispenses with the additional $\sqrt{rV}$ term in the paper.

### Enlarging the interval

At a fixed terminal time $s$ let $N$ and $H$ be the inverse scale
and the history defined above. We test a physical radius $b=1/(Nk^2)$
with $k=C(1+\log R)^3$. Write $\ell=1/Q(s)+s-v$. Under the temporary
distortion bound, the distance $r$ at time $v$ satisfies
$r\le4b/(1+(s-v)Q(s)/2)^2$. [SpeedCost](DeGregorio/SpeedCost.lean)
uses $R^2H\le N^3Q(s)^4$ to get

$$\sqrt{R\sqrt{V(v)}}\,r^{3/4}
 \le \frac8k\left(\frac1\ell+\frac{V(v)}{\ell H}\right).$$

The two integrals on the right cost at most $49(1+\log R)$ and one.
[FineDistortion](DeGregorio/FineDistortion.lean) closes the temporary
bound. [AdaptiveStrip](DeGregorio/AdaptiveStrip.lean) proves
$b\le512d_z(s)$ for the very same dyadic strip used in the first
estimate. The cost of the test is now at most $C(1+\log R)^7N$.

[GainStatement](DeGregorio/GainStatement.lean) gives an estimate uniform
over all continuous majorants $V$ of the level and both oriented
ray energies. If $\int_0^t V\le B R^{16/15}(1+\log R)^{18}$, then
$\int_0^t A_z\le C R^{134/135}(1+\log R)^{50}$. The constant can
depend on $B$ and the initial data. The next argument supplies this $V$.

### Recovering the full source from large values

At separation $r$, a point on a sign arc that sees the opposite sign
must be within $r$ of an endpoint. [EdgeSum](DeGregorio/EdgeSum.lean)
uses the summable linear bounds on the arcs to control
$\min\{[-w(x)w(x+r)]_+,W|w(x)|\}$ and its reverse. After division by
$r^3$ the bound is $16K_1 YW\,Y/(1+Yr)$. Integrating to $\pi$ costs
$64K_1 YW(1+\log Y)$. This logarithmic loss fits the time integral
in the continuation estimate.

[QuadrantSlices](DeGregorio/QuadrantSlices.lean) converts pairs across
a center into windows $z-r<x<z$ at fixed separation. The contribution of
larger separations is bounded by the square of one period of mass.
For the positive order of opposite signs it suffices to cover each
large pair at least once. Each extra negative contribution of a centered
form comes from equal signs. Such a large pair straddles an active label.
[MoveWindows](DeGregorio/MoveWindows.lean) constructs both covers using
a fixed finite collection of labels, allowing periodic copies.
[WindowStatement](DeGregorio/WindowStatement.lean) states the resulting
one-sided comparison. Multiplicity in this argument is harmless for the
full moments. The localized argument needs a separate disjoint assignment.

### Closing the estimate for equal signs

[FullSignal](DeGregorio/FullSignal.lean) subtracts the signed central
interaction from the time derivative of the full moment, with the
coefficients of the strict two-ray inequality. Division by the positive
gap gives a continuous upper bound for both ray energies. Summing these
upper bounds with the level gives one function of time. Its integral is
controlled by the initial and final moments, the integral of the global
interaction and the cost of the large pairs of equal signs.

[BootstrapGain](DeGregorio/BootstrapGain.lean) first uses the rough
bound for these pairs. This gives a majorant for a single active label
and proves the improved estimate
[without a majorant hypothesis](DeGregorio/SublinearStatement.lean).
Using the new estimate in the same integral inequality gives a
[simultaneous majorant](DeGregorio/SimultaneousStatement.lean) on
any finite family of active labels. The internal theorem also allows
retained centers. The cost is $C R(1+\log R)^{50}$.

## Comparing many profiles

[MixedDerivative](DeGregorio/MixedDerivative.lean) differentiates both
orders of the logarithmic kernel in §9. [LogKernel](DeGregorio/LogKernel.lean)
computes the mixed logarithmic derivative of the comparison kernel.
[Kernel](DeGregorio/Kernel.lean) proves the strict pointwise comparison
(10.2), including zero shift, via the [positive remainder](DeGregorio/Majorant.lean).

[Transfer](DeGregorio/Transfer.lean) applies integration by parts to
$X=F'+\alpha F$ on each ray. With $\alpha=3/2$ it passes from
the densities to the primitives. With $\alpha=0$ it moves both
derivatives back onto the profiles. Every kernel at the intermediate
stage is bounded in the logarithmic variables. In particular, at
zero separation [the difference](DeGregorio/MixedTransfer.lean)
between the two kernels on primitives is exactly $(3c-9/4)W$.
It vanishes for $c=3/4$, where the densities can have either sign.
For $c=99/100$ we use the pointwise inequality against nonnegative
primitives, before passing to their derivatives.

The comparison for signed derivatives counts each diagonal only once. The proof uses three facts.

1. [Cuts](DeGregorio/Cuts.lean) and [Circle](DeGregorio/Circle.lean)
   prove positivity of the exponential distance matrix. Fold the centers
   onto a semicircle and cut between consecutive folded coordinates.
   Each cut acts by a nonnegative combination of the previous quadratic
   form and its conjugate by a diagonal sign matrix.
2. [Laplace](DeGregorio/Laplace.lean) evaluates the kernel for every
   positive real power. [LaplaceExchange](DeGregorio/LaplaceExchange.lean)
   proves absolute integrability of the joint integrand and justifies
   Fubini for measurable integrable profiles in the logarithmic variable.
3. [ProfileComparison](DeGregorio/ProfileComparison.lean) bounds the
   sum over all short directed pairs by the two same-sign costs, each
   with factor one half. Absolute values are taken after transformation.
   Every diagonal entry returns to the original bilinear form.

For distinct centers [the estimate](DeGregorio/OffDiagonal.lean)
has the explicit constant $44$. Indeed $(3/2-\partial_y)W$ equals
$W(1+s/(r+s+h))$ for $y=\log s$. Hence replacing $|F'|$ by the
transformed nonnegative density inside the first-power pairing
costs at most $5/2$ on either side. Since $W^3\le W/4$, the combined
constant is $(5/2)^2(8/4+9-4\cdot 99/100)=44$. This gives the
integral bound in §10 before summation over spatial scales.

### Spectral comparison and the signed gap

The same logarithmic kernel occurs twice, at different coefficients.
[EnergyFourier](DeGregorio/EnergyFourier.lean) represents $\mathcal D$
by the symbol $2\pi z\tanh(\pi z)$, with angular frequency $z=2\pi\xi$.
[OddLattice](DeGregorio/OddLattice.lean) sums the half-integer resolvents
by taking imaginary parts in the cotangent expansion. The factor
$1-\cos(zh)$ makes the kernel integrable at zero before summation.

With $S(h)=1/\cosh(h/2)$ the diagonal kernel is
$S^3+(9-4c)S/2$. [SechTransform](DeGregorio/SechTransform.lean) evaluates
the transform of $S$ by the beta integral. Two derivatives give the
[cubic term](DeGregorio/DiagonalTransform.lean).
[DiagonalPair](DeGregorio/DiagonalPair.lean) inverts the kernel against
the cross-correlation of the two signed derivatives.

[Multipliers](DeGregorio/Multipliers.lean) and [SpectralEstimate](DeGregorio/SpectralEstimate.lean)
now give the bound for the pairing. At $c=3/4$ the
[signed estimate](DeGregorio/StrictMoment.lean) in Lemma 7.1 follows for
every zero of a smooth periodic field with Hilbert-related strain.

$$
I_z-\tfrac34 J_z^{\rm m}
\le -\frac1\pi\left(\frac34-\frac7{4\pi}\right)
\big(\mathcal D(F)+\mathcal D(G)\big).
$$

At $c=99/100$ [half of the diagonal pairing](DeGregorio/SpectrumStatement.lean)
costs at most $151\mathcal D(F)/(100\pi)$.

### The simultaneous estimate

[MultiStatement](DeGregorio/MultiStatement.lean) proves the estimate of
Lemma 10.1 for two finite families at the same $N$ centers, given the
mass and separation bounds from §§8–9. Write $m_v(t)=\int_0^t v(r)\,dr$.
For support radius $T$, assume $m_v(t)\le\min(Rt^2,Bt^{3/2})$ up to
$T$. Let $A$ bound the same-sign inverse cube integral for each pair
of distinct indices. Then, for $0<a\le T$ and $0<\tau\le1$,

$$
\begin{aligned}
\mathcal C &\le \frac{151}{100\pi}D_{\rm loc}+44N(N-1)E,\\
E&=\frac{4A}{\tau^2}+8R^2\tau a+
6 B^2\sqrt{\tau}\left(1+\frac32\log\frac{T}{a}\right).
\end{aligned}
$$

[TotalCharge](DeGregorio/TotalCharge.lean) accounts for every diagonal
exactly once. [ScaleSplit](DeGregorio/ScaleSplit.lean) treats $r\le\tau(s+h)$
and $s\le\tau(r+h)$ separately. On the first region, integration over $r$
uses the [weighted mass bound](DeGregorio/WeightedMass.lean)
$\int_0^t v(r)/r\,dr\le\min(2Rt,3B\sqrt{t})$.
The [outer integral](DeGregorio/ThinEnvelope.lean) uses the first estimate
below $a$ and the second above it. The remaining region gives the
inverse cube term. [ComparisonScales](DeGregorio/ComparisonScales.lean)
substitutes $\tau=X^{-1/1000}$ and $a=X^{-4}$ for a running bound $X\ge1$.

### Realizing the comparison on the circle

[ArcAssignment](DeGregorio/ArcAssignment.lean) starts a period at
a downward transition. Each upward transition owns the two adjacent
intervals. Every principal arc belongs, with both its endpoints, to
exactly one of these pairs. [ArcMask](DeGregorio/ArcMask.lean) shows
that deleting a collection of whole arcs preserves any increasing
modulus of continuity. The proof uses a zero between a retained point
and a deleted point. [MovedPartition](DeGregorio/MovedPartition.lean)
transports the assignment and bounds the complementary part.

For two distinct parallel rays choose the copy of the second center
nearest the first, allowing either direction across the period cut.
The distance of the two points is at most the sum of their radii and
the shorter distance of their centers. An active label lies between
them whenever both values are nonzero. [CrossingSheet](DeGregorio/CrossingSheet.lean)
pulls the kernel back to a quadrant, once for each order.
[GeometryStatement](DeGregorio/GeometryStatement.lean) bounds each
off-diagonal integral by twice the sum of the corresponding active
interactions on a fixed finite set of lifts.

[RealizedFamily](DeGregorio/RealizedFamily.lean) supplies both mass
bounds for all the physical profiles. [MixedFlow](DeGregorio/MixedFlow.lean)
bounds the excess of the mixed form over $99/100$ of the dissipation
on every regular prefix. Its error has the integrated bound below.

## Scalar continuation

[Continuation](DeGregorio/Continuation.lean) absorbs the term with
power 1999/2000 in (11.1) for any nonnegative real power of the logarithm.
[Osgood](DeGregorio/Osgood.lean) differentiates an integral majorant.
It requires only continuity of the running quantity on each compact
subinterval. The resulting double exponential bound is uniform up to the
finite endpoint. [OpenScale](DeGregorio/OpenScale.lean) applies this
argument on each regular prefix of the actual solution.
[TerminalSaving](DeGregorio/TerminalSaving.lean) proves that (11.1)
above a fixed threshold suffices to rule out a finite obstruction.
[PeakBound](DeGregorio/PeakBound.lean) takes the maximum at an actual
time on the closed prefix and compares the two cumulative integrals.
[FisherSaving](DeGregorio/FisherSaving.lean) reduces (11.1) to the upper
bound for the Fisher finite part by applying the height and mass estimates.

[QuietStatement](DeGregorio/QuietStatement.lean) proves continuation if
there is some fixed $W$ such that no point with $w(x)<-W$ is followed
within $\pi$ by a point with $w(y)>W$. The hypothesis only concerns
the short terminal interval. [QuietPairs](DeGregorio/QuietPairs.lean)
proves it whenever the retained set is empty.
[OneSignStatement](DeGregorio/OneSignStatement.lean) gives global
existence and uniqueness for smooth data of either sign, with no
restriction on their zero set. The proof uses the ordered pair
criterion in both time directions.

For general data [RemainderIntegral](DeGregorio/RemainderIntegral.lean)
uses the factor $R^{2/1000}$ on the sum of active interactions and the
squared mass, and $R^{-1/2000}$ on the common majorant. Both weights
may include $(1+\log R)^8$. The resulting time integral costs at most
$C R^{1999/2000}(1+\log R)^{100}$.
[LocalClosure](DeGregorio/LocalClosure.lean) proves the implication from
the localized Hardy and differential inequalities to a contradiction.
The disjoint assignment and the source estimates below supply both hypotheses.

## Disjoint assignment and the source terms

The [statement map](formalization.yaml) distinguishes the intermediate
estimates from their applications to the periodic equation. For the flow
estimates the fields are smooth extensions and the Hilbert and flow
relations hold near the endpoints. This permits two-sided derivatives.

### One copy of the Fisher integral

[AssignedStatement](DeGregorio/AssignedStatement.lean) bounds the
one-sided finite part by the integral of $\min(f'^2/|f|,4B)$ up to
the next transition, plus $14|f'(0)|$. The slope in the subtraction
is the actual limit of $v(r)/r$. It can vanish when the first arc
was removed. At a degenerate center the inner strip is empty.

The left and right integrals join across each center. The resulting
open intervals are disjoint, so [their sum](DeGregorio/DisjointCaps.lean)
uses the cap at most once. [AssignedTime](DeGregorio/AssignedTime.lean)
therefore gives $B_{\rm loc}\le\mathcal F+C\log(K_0+\|w\|_{H^3})$
on every regular prefix with the same labels and constant.

### Moving the cutoff

In [RayIncrement](DeGregorio/RayIncrement.lean), let $\phi$ be
the map of radii and $J=\phi'$. If $v_t(\phi(r))=v_0(r)J(r)$, both
rays have the same slope $s$ at zero. Comparing the physical cutoff
$\phi(\eta)$ with the initial cutoff $\eta$ gives

$$
B(v_t)-B(v_0)=s\log J(0)+
\int_0^{2\pi}v_0(r)\left(\frac{J(r)^2}{\phi(r)^2}-\frac1{r^2}\right)dr .
$$

[CarriedArm](DeGregorio/CarriedArm.lean) proves the transport law
even when whole arcs have been removed. The derivative of the
integrand is bounded on each compact time interval. The cancellation
uses one power of the radius from $v_t$ and another from
$U'_t(r)-U_t(r)/r$. [MovingStatement](DeGregorio/MovingStatement.lean)
proves the formula with boundary flux $s u_x(t,b(t))$, including
one-sided time derivatives at the two endpoints.

[StaticReduction](DeGregorio/StaticReduction.lean) reduces the main theorem
to the spatial upper bound for the corrected derivative.

### Complete rectangles at short directed gaps

For a negative point $x$ followed at distance $d\le 1$ by a positive
point, [DirectedFaces](DeGregorio/DirectedFaces.lean) identifies
the two centers and the possible shift by one period. In the two
radii the distance is $d=r+s+h_{ij}$. [ShiftedSlices](DeGregorio/ShiftedSlices.lean)
integrates first along each line of fixed distance, including $h_{ii}=0$.
Extending the line integral to the full profiles costs no multiplicity.

[RectangleStatement](DeGregorio/RectangleStatement.lean) gives the
ordered bound with the clipped integral and a mass error.
[PrincipalBudget](DeGregorio/PrincipalBudget.lean) pays for both from
the instantaneous level and the comparison remainder. The exact
identity in [MixedRows](DeGregorio/MixedRows.lean) combines the cubic
term and both shifted logarithmic kernels. The work on one assigned ray
splits into two parts according to the source of the velocity.

[OmittedStrain](DeGregorio/OmittedStrain.lean) controls the discarded
strain by a logarithm of the instantaneous Fisher level. Near the
endpoint its oscillation gains a fourth root of the radius. Together
with the one-sided Hardy estimate this bounds the absolute work of the
discarded source in [DiscardStatement](DeGregorio/DiscardStatement.lean).
[PrincipalAction](DeGregorio/PrincipalAction.lean) reduces the general
theorem to a lower bound on each ray for the retained source.

[PrincipalStatement](DeGregorio/PrincipalStatement.lean) isolates the
pole at the observation radius. The integral of the remainder is
absolutely convergent for each fixed radius. [ExternalComparison](DeGregorio/ExternalComparison.lean)
uses the compact principal value identity before integrating in that
radius. Only a minorant for the remaining integral needs to be
integrable on the quadrant.

[IncomingRay](DeGregorio/IncomingRay.lean) identifies the lift belonging
to each source point and proves its uniqueness within a period.
[IncomingRow](DeGregorio/IncomingRow.lean) recovers the full row of
shifted logarithmic kernels, without truncating either profile.
[WorkLower](DeGregorio/WorkLower.lean) leaves just the cost of exterior
sources of the same sign, on each side of the center.

### The work of exterior sources

Let $r>0$ lie on the observation interval. For a same-sign source at
$s>r$ on the forward ray, [ExteriorPole](DeGregorio/ExteriorPole.lean)
gives
$$
0\le \frac{r/(s-r)+\log((s-r)/s)}{r^3}
\le \frac{1}{rs(s-r)} .
$$
The other ray has kernel $K(r,s)\le 1/(rs(r+s))$.
With $\eta=1$ on the forward ray and $\eta=-1$ on the opposite
ray, [SameKernel](DeGregorio/SameKernel.lean) bounds either kernel by
$$
\frac{1}{|r-\eta s|^3}+\frac{3}{rs(r+s)}.
$$

For $s\le 8\pi$, a source outside the assigned half-interval is
separated from the observation point by a marked zero. This controls
the first term in [ExteriorSeparation](DeGregorio/ExteriorSeparation.lean).
The second term uses the same separation for comparable radii. On
the other two regions [PairCap](DeGregorio/PairCap.lean) uses the
two primitive mass bounds from the comparison of profiles.
The cutoff at $8\pi$ is continuous because it falls on a periodic
copy of the zero at the center.

For $s>8\pi$, we have $s>2r$. The bound $2/(rs^2)$ separates
the two integrations. [FarSourceCost](DeGregorio/FarSourceCost.lean)
bounds their product by a constant times the same error used for the
near region. [PrincipalEstimate](DeGregorio/PrincipalEstimate.lean)
inserts the two bounds in the per-ray estimate.

### From the comparison to global existence

[SliceReduction](DeGregorio/SliceReduction.lean) combines the ordered
interaction and the source estimate. [StaticReduction](DeGregorio/StaticReduction.lean)
applies the resulting spatial inequality on every closed subinterval
of a hypothetical finite interval of existence. The time estimate and
the lower bound on the corrected Fisher functional give a contradiction
in [LocalClosure](DeGregorio/LocalClosure.lean). This proves
[Theorem 1.1](DeGregorio/Main.lean) for arbitrary smooth real periodic data.
