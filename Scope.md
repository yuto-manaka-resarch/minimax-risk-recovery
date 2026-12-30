# Risk and recovery in a sequential experiment

**Claim for comparison** — `PaperMain.theorem_two_three`. The source is Yuto Manaka, [*What a single minimax risk reveals about a sequential experiment*](https://hexagonmath.org/2612.11781v1), hexagon:2612.11781v1, Theorem 2.3 on page 5. Definitions 2.1 and 2.2 specify the models and the two recovery tasks. The coefficient is given in equation (5.4).

An inspector can use the full measurements to decide when to stop. Suppose we judge the design only by how well one can estimate the probability of failing a standard. What does that tell us about the records a second investigator can generate? Attaining the optimal worst-case risk determines the entire **distribution of the sample size**. Under a further condition on the model, a small excess risk guarantees a high probability of simulating the reference experiment exactly, including the ordered measurements. Success has the same probability under every admissible law.

## Setting and quantifiers

Let $E$ be a measurable space and $A$ a measurable event. The observations are independent with common law $P$ in a nonempty family $M$. The target is $p=P(A)$. The line condition in `LineModel.Model` requires that each $P$ admit endpoints $P_0,P_1$ with $P_0(A)=0$, $P_1(A)=1$ such that

$$
P=(1-p)P_0+pP_1,\qquad (1-t)P_0+tP_1\in M \quad(0\le t\le 1).
$$

The endpoints can vary with $P$. An independent random seed of fixed distribution and each full prefix determine a measurable decision to continue. The record retains the seed, length $L$ and ordered observations. Stopping at zero is allowed. For every $P$ the mean length is at most the given finite budget $B>0$. There is no deterministic upper bound on $L$ in the assumptions.

Write $m=\lceil B\rceil$, $r=m-1$ and $w=B-r$. The reference design draws its sample size $L_*$ independently of the observations with probabilities $\omega_r=1-w$ and $\omega_m=w$. The comparison experiment $D_*$ returns the length and the sample. At an integer budget $L_*=B$ almost surely.

The risk $R(D)$ is the infimum, over measurable estimators taking values in $[0,1]$ on the stopped record, of the supremum over $P$ of the expected squared error in estimating $p$. Write $V_B$ for the reference risk and $\varepsilon=R(D)-V_B$. The theorem quantifies over a budget and a model, then supplies a calibration $c$ before the seed law and design are chosen. The equations below determine $c$ and $V_B$ from the budget alone.

## Conclusions under the line condition

The reference design is feasible. If $0<B\le 1/2$, then $c=0$ and $V_B=(1-B)/4$. For $B>1/2$, the equation on the left has a unique positive solution $c$, and the risk is given on the right. Expectations in this display are over $L_*$.

$$
\mathbb E\!\left[\frac{c^2-L_*}{(L_*+c)^2}\right]=0,
\qquad
V_B=\frac14\mathbb E\!\left[\frac{L_*}{(L_*+c)^2}\right].
$$

For every feasible design, $R(D)\ge V_B$. Equality holds precisely when **under every** $P\in M$ the distribution of $L$ equals $\omega$. The stopping rule itself need not be unique.

An extraction kernel reports success or failure. For failure probability $t$, its output measure on success must equal $(1-t)D_*(P)$ for every $P$. A single kernel must work for the whole model. Write $t_{\mathrm{ext}}$ for the infimum of feasible failure probabilities. Even before the additional hypothesis below, the declaration gives

$$
\varepsilon\le (1/4-V_B)t_{\mathrm{ext}}.
$$

## Further conclusions under saturation

The hypothesis `Bridge.Saturated` says that if $P\in M$ and a probability $Q$ is absolutely continuous with respect to $P$, then $Q\in M$. This holds for both full models of the paper, all probability laws with points on each side of the event and all laws dominated by a fixed probability assigning positive mass to both sides. The declaration uses saturation together with the line condition. It makes no converse claim that saturation is necessary.

A decomposition at failure probability $t$ is a reversible simulation of an observed two-branch experiment. The success branch has law $D_*(P)$ and weight $1-t$. The residual branch has weight $t$ and a law that can depend on $P$. It has a common measurable nonnegative cost with mean at most $B$ under each residual law. The branch is observable. Both the forward and return Markov kernels are common to all $P$. The return kernel restores the distribution of the original stopped record. Write $t_{\mathrm{dec}}$ for the infimum of feasible decomposition failure probabilities.

Under saturation, equality of risks is equivalent to each of the following four statements.

1. The stopped and reference experiments can simulate one another exactly.
2. Some extraction kernel has failure zero.
3. $t_{\mathrm{ext}}=0$.
4. $t_{\mathrm{dec}}=0$.

Moreover, for $q=\min\{1,K_B\varepsilon\}$, a decomposition **at** $q$ exists and

$$
t_{\mathrm{ext}}\le t_{\mathrm{dec}}\le q.
$$

Membership of $q$ in the feasible set is a separate conclusion from the infimum bound. When $q=1$ the guarantee gives no positive success probability. All simulations concern probability laws at termination. They do not reproduce the process online or identify particular unobserved outcomes.

## Reading the coefficient

In `PaperMain.K` the bound uses

$$
K_B=2H_B\max_{\ell:\,\omega_\ell>0}\frac{A_\ell}{\omega_\ell},
\qquad A_0=1,\qquad
A_\ell=\frac{1}{\ell!}\sum_{j=1}^{\ell}\binom{\ell}{j}j^\ell\quad(\ell>0).
$$

For $c=0$, $H_B=4$. Otherwise, with $(x)_k$ the rising factorial and $\rho=c/(1+c)$,

$$
H_B=\frac{2(r+c)(m+c)(m+1+c)}{\rho}\,N_r,\qquad
N_{2k}=\left(1+\frac{2k}{c+2}\right)\frac{(c+2)_k}{k!},\qquad
N_{2k+1}=2\frac{(c+3)_k}{k!}.
$$

These are equations (2.4), (4.2) and (5.4). The formal maximum runs over both $r,m$. At an integer budget the term with zero weight evaluates to zero by Lean's convention for real division, leaving the positive term at $m$. This is an explicit upper bound. Optimal coefficients for the various budget regimes are separate claims.

## Exact correspondence and limits

| Formal definition | Interpretation and scope |
|---|---|
| `LineExperiment.spend`, `LineModel.Within` | Each finite tail sum $\sum_{j=1}^N P(L\ge j)$ is bounded by $B$. The nonnegative sums increase to the mean. The finite-prefix formulation avoids a choice of an infinite sample path space. |
| `Bridge.stopped`, `Postprocess.reference` | The stopped law retains the seed. The comparison law drops the reference coin, which is determined by its length. Rows are stored newest first. Reversing each finite row is a measurable relabelling. |
| `LineModel.risk`, `Postprocess.value` | The formal infimum uses a common upper bound for the squared errors and deterministic bounded estimators. The reference risk uses the coin model. The paper also permits fresh estimator randomization. Clipping and averaging conditional on the input recover a bounded deterministic action with no greater risk. The original supplement states this reduction separately as `Postprocess.randomized_risk`. |
| `Postprocess.DecomposeOn`, `Postprocess.decompositions` | A measurable encoding and decoder distinguish success from the residual law. The residual cost can take extended nonnegative real values, has bounded expectation and need not be an online stopping time. The formal infimum uses carriers in the maximum of the seed and observation universes. |
| `NikGap.calibrated`, `PaperMain.K` | The risk uses the probability scale. The factor $1/4$ converts the auxiliary signed scale. In particular, $B=1/2$ uses the endpoint branch without evaluating the positive-root formula. |

Only the declaration named at the top is the mathematical target of this comparison. Separate reductions, full-model instantiations, sharpness results, computational certificates and the remainder of the manuscript are outside the advertised claim. The scope of verification is determined by the precise statement compared and the recorded checks.
