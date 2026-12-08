---
title: "Functions as Processes"
description: "Analysis › Functions as Processes: Reification: a function as a coefficient process; The calculus of formal series: sum, convolution, ring; The formal derivative and the Leibniz rule; Composition of series and the chain rule; The exponential and the logarithm of series; The number e as a process; The process exponential: Mertens' theorem; Tannery's theorem and the logarithm equation; The ladder of reification: number, function, functional."
translationOf: "math/analysis/functions-as-processes.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/analysis/index|Analysis]]: 9 subtopics. The text is assembled from sections of chapters 8.2, 16.1, 16.2, 16.3, 16.4, 16.5 and 16.6 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#reification-a-function-as-a-coefficient-process" data-router-ignore data-no-popover="true">Reification: a function as a coefficient process</a><a href="#the-calculus-of-formal-series-sum-convolution-ring" data-router-ignore data-no-popover="true">The calculus of formal series: sum, convolution, ring</a><a href="#the-formal-derivative-and-the-leibniz-rule" data-router-ignore data-no-popover="true">The formal derivative and the Leibniz rule</a><a href="#composition-of-series-and-the-chain-rule" data-router-ignore data-no-popover="true">Composition of series and the chain rule</a><a href="#the-exponential-and-the-logarithm-of-series" data-router-ignore data-no-popover="true">The exponential and the logarithm of series</a><a href="#the-number-e-as-a-process" data-router-ignore data-no-popover="true">The number e as a process</a><a href="#the-process-exponential-mertens-theorem" data-router-ignore data-no-popover="true">The process exponential: Mertens' theorem</a><a href="#tannerys-theorem-and-the-logarithm-equation" data-router-ignore data-no-popover="true">Tannery's theorem and the logarithm equation</a><a href="#the-ladder-of-reification-number-function-functional" data-router-ignore data-no-popover="true">The ladder of reification: number, function, functional</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Reification: a function as a coefficient process

### The Ontological Asymmetry: Numbers Are Reified, Functions Are Not

*From the volume — [chapter 16.1, this section](<math/Volume/16 Function as Process/01 Finitization Boundary at the Level of Functions.md#the-ontological-asymmetry-numbers-are-reified-functions-are-not>).*

Let us return to what was done with *number*. In Part IV the real number ceased to be a completed point of the line and became a *process*: `RealProcess` is $ℕ \to ℚ$—a sequence of rational approximations, finite at every stage and never completed in the limit. The number *is* this process (more precisely, a class of equivalent processes). The irrational number is not given as an object; it *unfolds* as a mode of being of the finitely actual (P4).

Now let us see what happens with *function* in our construction. Here we discover an asymmetry. All the analysis of the volume quantifies over $f$ as over an *external map*: $f\colon ℚ \to ℚ$ or $f\colon \texttt{CauchySeq} \to \texttt{CauchySeq}$—a meta-level object, a Rocq function that the theory *uses* but does not *build* as an object-in-the-theory. Continuity, the derivative, the integral—all these are properties attached to an ambient $f$ from outside. The number is reified; the function is not.

This is an *ontological incompleteness*. The system says: “a process is the mode of being of the finitely actual”—and carries this through to the end for numbers. But its own functions do not have this mode of being: they live one storey higher, as meta-maps not reduced to the process ontology. As long as this is so, the claim “everything in our mathematics is a process” remains incomplete: it is true of numbers and false of functions.

And this is the same finitization boundary as in Part IV, only about an *object of another level*. At the level of numbers it distinguished the rational (Element) from the irrational (role-limit). At the level of functions it is natural for it to distinguish the *polynomial* (Element) from the *nonpolynomial series* (role-limit). But for the boundary to be able to *run* through functions, the function must first become an object along which there is something to draw—that is, a process. This is what the next section turns to.

### Reification: The Function as a Coefficient Process

*From the volume — [chapter 16.1, this section](<math/Volume/16 Function as Process/01 Finitization Boundary at the Level of Functions.md#reification-the-function-as-a-coefficient-process>).*

Reification repeats the move of Part IV exactly one rung higher. There a number became the process of its rational approximations. Here *a function becomes the process of its coefficients*.

Let us write an analytic function $f$ as a power series:

$$
f(x) = \sum_{n=0}^{\infty} c_n  x^n .
$$

The function *is* the sequence of its Taylor coefficients $c_0, c_1, c_2, …$—that is, a process $ℕ \to ℚ$ that assigns to each index $n$ its coefficient. This is reification: a formal power series whose carrier is a *coefficient process*.[^1]

```coq
Definition FPS := nat -> Q.
```

The resemblance to the number-process is exact, and it is worth spelling out. `RealProcess` was $ℕ \to ℚ$—the $n$-th stage gave a rational *approximation* to the number. `FPS` is also $ℕ \to ℚ$—but the $n$-th stage gives a rational *coefficient* of the function. In both cases there is a finite rational datum at every stage (P4, the Element side), while the function itself is a potentially unending process of these data. The only difference is *what* indexes the process: for a number, the precision of approximation; for a function, the power of $x$.

In this language the basic functions of analysis are concrete coefficient processes:[^2]

- the geometric function $\dfrac{1}{1-x} = \sum_n x^n$ is the process with constant coefficient $c_n = 1$;
- the exponential $e^x = \sum_n \dfrac{x^n}{n!}$ is the process $c_n = 1/n!$;
- the logarithm $-\ln(1-x) = \sum_{m\ge 1} \dfrac{x^m}{m}$ is the process $c_0 = 0$, $c_m = 1/m$.

Each of them is a *rule* that yields the $n$-th coefficient in a finite number of steps, not a completed object. Already here it is worth noting a difference to which the chapter will return: the geometric $1/(1-x)$ is a *rational* function (its series is infinite, but the function itself is a ratio of polynomials), whereas the exponential and the logarithm are classical *transcendental* functions. All three are nonpolynomial; transcendence is a finer cut *within* the nonpolynomial layer. The function has become what the number became in Part IV: a process.

### The Element/Role-Limit Boundary on Functions

*From the volume — [chapter 16.1, this section](<math/Volume/16 Function as Process/01 Finitization Boundary at the Level of Functions.md#the-elementrole-limit-boundary-on-functions>).*

Having reified the function, we obtain an object along which the finitization boundary can run. And it runs exactly where it does for numbers: along whether the process *breaks off*.

A process function is an *Element* if its coefficient process *terminates*: from some index $N$ on, all coefficients are zero. This is exactly a *polynomial*—a finite sum of powers. In our system it is written as follows:

```coq
Definition is_polynomial (f : FPS) : Prop :=
  exists N, forall n, (N <= n)%nat -> f n == 0.
```

A polynomial *terminates* in the same sense in which a rational number and a halting algorithm terminate: after a finite amount of data nothing new arises, and the tail of the process is identically zero. A constant function, the identity, any polynomial—all are on the Element side.[^3]

A process function is a *role-limit* if its coefficient process does *not* terminate: whatever threshold $N$ we take, a nonzero coefficient will be found beyond it. This is exactly a *nonpolynomial* formal series: the coefficient process has no zero tail (transcendence is a stronger property and does not coincide with being nonpolynomial: the geometric function is nonpolynomial but rational). And this status is proved directly: the geometric function and the exponential are *not* polynomials.[^4] All the coefficients of the geometric function equal one; those of the exponential equal $1/n!$, and neither ever vanishes. There is no zero tail—the process does not break off—the function is a role-limit.

It is worth seeing how much this is *the very same* boundary as in Part IV. There a number was an Element if and only if its process of approximations stabilized on a finite fraction (the rational), and a role-limit when the approximations went on without end (the irrational). Here a function is an Element if and only if its process of coefficients stabilizes at zero (the polynomial), and a role-limit when the coefficients go on without end (the nonpolynomial series). *One cut*—whether the process breaks off or not—applied to objects of different levels.

And just as the irrational number was a process rather than a hole (Part IV), so the nonpolynomial function here is a full-fledged process object rather than an unfinished polynomial. That this is a *working* object and not an empty name is visible already now: the defining equation of the geometric function $(1-x)\cdot
\frac{1}{1-x} = 1$ is checked *at the level of coefficients*—the convolution of the processes $(1,-1,0,…)$ and $(1,1,1,…)$ gives $(1,0,0,…)$.[^5]

**Formalization of the subtopic:** [[math/db/src/FormalPowerSeries.v.md|FormalPowerSeries.v]]

## The calculus of formal series: sum, convolution, ring

### Addition, Scaling, and Convolution

*From the volume — [chapter 16.2, this section](<math/Volume/16 Function as Process/02 Calculus of Process Functions.md#addition-scaling-and-convolution>).*

Two operations on coefficient processes are pointwise and therefore trivially Element. *Addition* adds the coefficients; *scaling* multiplies them by a constant:

$$
(a+b)_n = a_n + b_n, \quad (c\cdot a)_n = c  a_n .
$$

Each stage $n$ is one rational addition or multiplication.[^6]

Multiplication of functions is *not* pointwise. The coefficient of the product $f\cdot g$ is the *Cauchy convolution*—the finite sum of all products of coefficients whose indices add up to $n$:

$$
(f\cdot g)_n \;=\; \sum_{i+j=n} f_i  g_j \;=\; \sum_{i=0}^{n} f_i  g_{n-i}.
$$

This is the *only* law under which coefficient processes multiply as functions, not an arbitrary choice: this is exactly how the series $\bigl(\sum_i a_i x^i\bigr)\bigl(\sum_j b_j x^j\bigr)$ multiply. And—key for P4—each $(f\cdot g)_n$ is a *finite* sum: for a given $n$ there are finitely many indices $i+j=n$. Multiplication of process functions is a role-*convolution*: a rule that assembles a third coefficient process from two, and assembles it in a finite number of steps.[^7]

```coq
Definition fps_mul (f g : FPS) : FPS := conv f g.   (* (f*g)_n = sum_{i+j=n} f_i*g_j *)
```

### The Ring Structure: Commutativity, Associativity, Unit

*From the volume — [chapter 16.2, this section](<math/Volume/16 Function as Process/02 Calculus of Process Functions.md#the-ring-structure-commutativity-associativity-unit>).*

Convolution endows coefficient processes with the structure of a *commutative ring with unit*—and each ring law is checked on coefficients.

*Commutativity*: $f\cdot g = g\cdot f$. At the level of coefficients this is the symmetry of the sum $\sum_{i+j=n}
f_i g_j$ under the swap $i \leftrightarrow j$.[^8]

*Unit*: the series $\texttt{fps\_one} = (1,0,0,…)$ (coefficient $1$ at $x^0$, zeros after it) is the neutral element: $\texttt{fps\_one}\cdot f = f$.[^9]

*Associativity*: $(f\cdot g)\cdot h = f\cdot(g\cdot h)$—the most substantive law. Both sides equal one *triple* Cauchy sum $\sum_{i+j+k=n} f_i g_j h_k$; to reduce the left and right groupings to it, one must regroup the triangle of indices $\{(i,j): j\le i\le n\}$ by column. This *triangular Fubini swap* of finite sums had to be proved separately—the earlier library did not have it; associativity rests on it.[^10]

Together these laws mean: under convolution, formal series form a *commutative monoid* with unit $\texttt{fps\_one}$, and together with pointwise addition and scaling, a ring structure over $ℚ$. What is machine-confirmed is precisely the *multiplicative* laws of convolution (commutativity, associativity, unit) and their coordination with the derivative (below); the distributivity of convolution over pointwise addition and the laws of the additive group are routine and are not singled out as separate lemmas.[^11]
The reified functions have acquired an algebra. Its first nontrivial fact was already met in Chapter 16.1: the defining equation of the geometric function $(1-x)\cdot\frac{1}{1-x} = 1$ is exactly the statement that $\texttt{geom\_fps}$ is the *inverse* of $(1-x)$ in this ring. What in Chapter 16.1 was the first evidence that “the process function works” is now seen as an equality in the ring of process functions.

**Formalization of the subtopic:** [[math/db/src/FormalPowerSeries.v.md|FormalPowerSeries.v]]

## The formal derivative and the Leibniz rule

### The Formal Derivative: Differentiation without a Limit

*From the volume — [chapter 16.2, this section](<math/Volume/16 Function as Process/02 Calculus of Process Functions.md#the-formal-derivative-differentiation-without-a-limit>).*

The derivative on a coefficient process is given by one rule: the coefficient at $x^n$ of $f'$ is $(n+1) c_{n+1}$—a shift of the index by one and multiplication by the index:

$$
(f')_n = (n+1)  c_{n+1},
  \quad\text{since}\quad
  \frac{d}{dx}\sum_n c_n x^n = \sum_n (n+1) c_{n+1} x^n .
$$

```coq
Definition fps_deriv (f : FPS) : FPS := fun n => inject_Z (Z.of_nat (S n)) * f (S n).
```

And here is the observation for the sake of which reification was undertaken. *Classically* the derivative is the *limit* of a difference quotient—an object of the role-limit side, $\varepsilon$-$\delta$, an infinite process of approximation. But for a function *reified as a coefficient process*, the derivative is *finite arithmetic*: a shift of the sequence by one step and multiplication of the $n$-th term by $(n+1)$. Neither limit nor analysis. The differentiation of a process function is an *Element* operation: it is *computed*, not *taken as a limit*. What classically lives on the role-limit side passes, on the reified function, to the Element side—exactly as multiplication reduced to a finite convolution.

And the reified basic functions satisfy their defining identities *at the level of coefficients*—in the formal sense, as equalities of coefficient processes, without any convergence. The formal exponential is a *fixed point* of the formal derivative: $(e^x)' = e^x$, because $(n+1)\cdot\frac{1}{(n+1)!} = \frac{1}{n!}$. And the series $-\ln(1-x)$—which is exactly $\texttt{log1m\_fps}$ (with coefficients $c_0 = 0$, $c_{k+1} = 1/(k{+}1)$)—gives the geometric function: $\bigl(-\ln(1-x)\bigr)' =
\frac{1}{1-x}$, because $(n+1)\cdot\frac{1}{n+1} = 1$ is the constant coefficient of the geometric function. Both identities are finite equalities of coefficients, not passages to the limit.[^12]

### The Leibniz Rule and the Power Rule

*From the volume — [chapter 16.2, this section](<math/Volume/16 Function as Process/02 Calculus of Process Functions.md#the-leibniz-rule-and-the-power-rule>).*

The derivative is coordinated with ring multiplication through the Leibniz rule:

$$
(f\cdot g)' = f'\cdot g + f\cdot g'.
$$

At the level of coefficients this is an equality of convolutions, and it is proved by a *convolution recurrence*—the factorial form of Vandermonde’s identity, without any binomial coefficients.[^13]

From Leibniz, induction gives the *power rule*. The power of a series is defined by the usual recursion—$g^0 = \texttt{fps\_one}$, $g^{k+1} = g\cdot g^k$—and for it

$$
\bigl(g^{k+1}\bigr)' = (k+1)  g^{k}  g' .
$$

The proof is an induction on $k$ on top of the Leibniz rule, with one application of associativity ($g\cdot(g^k\cdot g') = (g\cdot g^k)\cdot g' = g^{k+1}\cdot g'$) and of commutativity to collect the terms. The ring of § 16.2.3 works here at full strength.[^14]

These two rules are the last piece of the calculus before composition. Having the derivative, Leibniz, and the power rule, Chapter 16.3 will build the *chain rule* $(f\circ g)' = (f'\circ g)\cdot g'$—and through it obtain the formal heart $e^{-\ln(1-x)} = 1/(1-x)$.

**Formalization of the subtopic:** [[math/db/src/FormalPowerSeries.v.md|FormalPowerSeries.v]]

## Composition of series and the chain rule

### The Composition of Series

*From the volume — [chapter 16.3, this section](<math/Volume/16 Function as Process/03 Composition Chain Rule and the Formal Heart E L.md#the-composition-of-series>).*

To substitute one series into another means to compute $f(g(x))$ coefficient by coefficient. If $f = \sum_k f_k y^k$, then $f(g(x)) = \sum_k f_k  g(x)^k$, and the coefficient at $x^n$ is assembled from all the powers $g^k$ (with the convention $g^0 = \texttt{fps\_one}$, the unit series):

$$
(f\circ g)_n \;=\; \sum_{k=0}^{n} f_k  (g^k)_n .
$$

```coq
Definition fps_compose (f g : FPS) : FPS :=
  fun n => partial_sum (fun k => f k * fps_pow g k n) n.
```

There is a subtlety here, and ToS resolves it by *finiteness*. An infinite substitution $\sum_k f_k g^k$ would threaten an infinite sum at every coefficient. But under the *condition* $g(0)=0$—$g$ has no constant term—the power $g^k$ has *order* at least $k$: its first $k$ coefficients are zero.[^15]
Hence for $k>n$ the term $f_k(g^k)_n$ vanishes, and the sum over $k$ is *truncated* to $k\le n$: every $(f\circ g)_n$ is a *finite* sum. The condition $g(0)=0$ is exactly what makes composition a well-defined operation on coefficient processes, not a technical restriction: the substitution of a series without a constant term is computed in a finite number of steps. And at zero the composition behaves as it should: $(f\circ g)(0) =
f(0)$.[^16]

### The Chain Rule

*From the volume — [chapter 16.3, this section](<math/Volume/16 Function as Process/03 Composition Chain Rule and the Formal Heart E L.md#the-chain-rule>).*

Composition is coordinated with the formal derivative by the usual chain rule—under the same condition $g(0)=0$:

$$
(f\circ g)' = (f'\circ g)\cdot g' .
$$

[^17]

At the level of coefficients this is an equality of convolutions, and it is proved by the same geometric device as associativity in § 16.2.3: the double sum over the triangle $(i,k)$ can be rewritten as a square and the order of summation exchanged, while the vanishing of high powers ($(g^k)_i=0$ for $k>i$) cuts off the excess. This *square–triangle swap* with vanishing is the core of the chain rule.[^18] The classical chain rule, usually derived through limits of difference quotients, is here a finite identity of coefficients.

**Formalization of the subtopic:** [[math/db/src/FormalPowerSeries.v.md|FormalPowerSeries.v]]

## The exponential and the logarithm of series

### The Structural Heart: The ODE of the Geometric Function

*From the volume — [chapter 16.3, this section](<math/Volume/16 Function as Process/03 Composition Chain Rule and the Formal Heart E L.md#the-structural-heart-the-ode-of-the-geometric-function>).*

Before assembling the identity, we need one structural fact: that the geometric function is *uniquely* determined by a simple differential equation.

The series `geom` itself satisfies the equation $\texttt{geom}' = \texttt{geom}\cdot\texttt{geom}$—that is, $h' = h\cdot\texttt{geom}$ for $h = \texttt{geom}$ (equivalently, $(1-x)h' = h$).[^19] And—this is the key—*no other* process function with the condition $h(0)=1$ satisfies the equation $h' = h\cdot\texttt{geom}$:

$$
h' = h\cdot\texttt{geom}\quad\text{and}\quad h(0)=1
  \quad\Longrightarrow\quad
  h = \texttt{geom}.
$$

[^20]

Why uniqueness is so transparent on coefficients. Since `geom` is a series of ones only, convolution with it is simply a *partial sum*: $(h\cdot\texttt{geom})_n = \sum_{i\le n} h_i$.[^21] Therefore the equation $h' = h\cdot\texttt{geom}$ on coefficients is the recurrence

$$
(n+1) h_{n+1} = \sum_{i=0}^{n} h_i .
$$

With the initial condition $h_0 = 1$ it unwinds uniquely: $h_1 = h_0 = 1$; $2h_2 = h_0+h_1 = 2$, that is, $h_2 = 1$; and by induction—if $h_0,…,h_n$ are all ones, then $\sum_{i\le n} h_i = n+1$, and hence $(n+1)h_{n+1} = n+1$, whence $h_{n+1}=1$. All the coefficients equal one—this is exactly `geom`. The differential equation *pins down* the geometric function as its unique normalized process function, and does so by finite induction.

### The Formal Heart: $e^{-\ln(1-x)} = 1/(1-x)$

*From the volume — [chapter 16.3, this section](<math/Volume/16 Function as Process/03 Composition Chain Rule and the Formal Heart E L.md#the-formal-heart-e-ln1-x--11-x>).*

Now we assemble the summit. Consider the composition $h := \exp\circ(-\ln(1-x))$—that is, the substitution of the series $-\ln(1-x)$ into the exponential. (Here $\texttt{log1m\_fps}$ denotes precisely the series $-\ln(1-x) = \sum_{n\ge1}
x^n/n$—the *positive* logarithmic series, not $\ln(1-x)$; the sign is chosen so that the derivative is $+ \texttt{geom}$.) The substitution is well defined: $-\ln(1-x)$ has no constant term, $\bigl(-\ln(1-x)
\bigr)(0)=0$, so § 16.3.2 applies.

Let us show that $h$ satisfies that very ODE. By the *chain rule* (§ 16.3.3):

$$
h' = \bigl(\exp'\circ(-\ln(1-x))\bigr)\cdot\bigl(-\ln(1-x)\bigr)'.
$$

But both derivatives are known from § 16.2.4: the exponential is its own derivative, $\exp' = \exp$; and the derivative of $-\ln(1-x)$ is the geometric series, $\bigl(-\ln(1-x)\bigr)' = \texttt{geom}$. Substituting:

$$
h' = \bigl(\exp\circ(-\ln(1-x))\bigr)\cdot\texttt{geom} = h\cdot\texttt{geom}.
$$

And the initial condition: $h(0) = \exp\bigl((-\ln(1-x))(0)\bigr) = \exp(0) = 1$. So $h' = h\cdot\texttt{geom}$ and $h(0)=1$—and by the structural heart of § 16.3.4 such an $h$ is unique and equals `geom`. Hence

$$
\boxed{ e^{-\ln(1-x)} = \frac{1}{1-x} }
$$

*at the level of coefficient processes*: all the coefficients of the formal series $e^{-\ln(1-x)}$ equal one, that is, it is the geometric series.[^22]

This is the meaning of this result for our program. The inversion identity—the very one that *resisted* while the function was an external map—has become a *finite process recurrence* $c_n = 1$ and has been proved by machine induction without a single axiom. The obstacle *fell away*: it was not a wall but a function that had not yet become a process. Reification gave it the being of a process—and the identity, previously invisible, became checkable.

**Formalization of the subtopic:** [[math/db/src/FormalPowerSeries.v.md|FormalPowerSeries.v]]

## The number e as a process

### The Sequence $(1+1/N)^N$ as a Process toward $e$

*From the volume — [chapter 8.2, this section](<math/Volume/08 Ordinary Differential Equations/02 Euler Method Solution on a Grid.md#the-sequence-11nn-as-a-process-toward-e>).*

The exponential regime deserves a separate word, because in it the process ontology of the volume is seen with particular sharpness. The sequence $(1+1/N)^N$ is *not* the completed number $e$ with a “tail of approximations” but the process itself, whose stages are the rational numbers $2, 9/4, 64/27, 625/256, …$ Each stage is finite and presentable; none equals $e$; and convergence is a property of the process (monotone growth, boundedness above), not a finished object at its end.

This is exactly the same device as for the $e$-process as the solution of $y' = y$ (Chapter 8.5): the sequence there, $(1+1/(N{+}1))^{N+1}$, is the same ladder of rational stages, and it is proved that it *is* the Euler trajectory of the equation $y' = y$ at $t = 1$ and is bounded below by two *for all* $N$ (by Bernoulli’s inequality); the growth is checked at concrete stages.[^23] Full monotonicity for all $N$ and the bound $< 3$ for all $N$ (via the binomial theorem) are not proved in our formalization: this is the honest boundary of the present layer; the explicit number $e$ as a completed transcendental is a role-limit. What is proved is concrete: individual rational stages, the lower bound ${}\ge 2$ for all $N$, and checkable upper bounds for the stages shown; the completed $e$ is not built.

*The number $e$ is not a completed object to which a convergent sequence is “glued” but the role-limit of a rational process. To ask “what does $e$ equal” is to ask “what process sets it”; the answer is the Euler trajectory of the equation $y' = y$, the ladder $(1+1/N)^N$ of rational stages. The stage is actual; $e$ is a direction.*

**Formalization of the subtopic:** [[math/db/src/analysis/EulerTrajectoryGeneral.v.md|EulerTrajectoryGeneral.v]] · [[math/db/src/analysis/PicardLindelof.v.md|PicardLindelof.v]] · [[math/db/src/ExpFunctionalEquation.v.md|ExpFunctionalEquation.v]] · [[math/db/src/foundation/EulerProcessRoleLimit.v.md|EulerProcessRoleLimit.v]] · [[math/db/src/PowerSeries.v.md|PowerSeries.v]] · [[math/db/src/process/ProcessExpLadder.v.md|ProcessExpLadder.v]] · [[math/db/src/process/ProcessExpProcess.v.md|ProcessExpProcess.v]] · [[math/db/src/ProcessExp.v.md|ProcessExp.v]]

## The process exponential: Mertens' theorem

### The Engine: Mertens’ Theorem

*From the volume — [chapter 16.4, this section](<math/Volume/16 Function as Process/04 Process Exponential Exp R.md#the-engine-mertens-theorem>).*

For the exponential to be *multiplicative*—$\exp(u+v) = \exp(u)\exp(v)$—one must be able to multiply series as limits. Mertens’ general principle: the *Cauchy product* of two convergent series, at least one of which converges absolutely, converges to the product of their limits,

$$
\Bigl(\sum_i a_i\Bigr)\Bigl(\sum_j b_j\Bigr) = \sum_n \Bigl(\sum_{i+j=n} a_i b_j\Bigr).
$$

In the formalization we prove a form *sufficient* for our purpose rather than its most general form: a specialized rational version in which *both* series converge absolutely—their absolute partial sums are uniformly bounded—which is exactly the case of exponential series. This version suffices for all the multiplicativity that follows.

In our system it is built *constructively over $ℚ$*—without recourse to the Rocq library type of real numbers, as an equality of processes. “Constructively over $ℚ$” here means that the estimates themselves and the finite algebraic identities are carried out over rational thresholds and partial sums; the passage from them to an equality of Cauchy processes already uses L3. The substantive step is a difference identity that turns the unmanageable off-diagonal part $A_n B_n - C_n$ into a block sum that can be estimated by Cauchy tails; the capstone is an $\varepsilon/2$ argument over two thresholds. The library *did not have* this engine—the auxiliary splitting of the partial sum had once been left unproved by the author; here it is revived and carried through to a full theorem.[^24]

### The Rational Exponential: Addition and the Group Homomorphism

*From the volume — [chapter 16.4, this section](<math/Volume/16 Function as Process/04 Process Exponential Exp R.md#the-rational-exponential-addition-and-the-group-homomorphism>).*

The first application of Mertens is the *addition theorem* of the exponential on a rational argument:

$$
\exp(u+v) \;\sim\; \exp(u)\cdot\exp(v)
$$

(here $\sim$ is the equality of number-processes). The proof reduces *all* the analysis to one coefficientwise identity: the convolution of the exponential series at the points $u$ and $v$ is the exponential series at the point $u+v$. And that identity is pure finite algebra: the *convolution recurrence* $(n+1) c_{n+1} = (u+v) c_n$, that is, the factorial form of the binomial identity *without* the binomial coefficients themselves.[^25]

With two companions the addition theorem turns the exponential into a *group homomorphism*. Unit: $\exp(0) \sim 1$. Invertibility: $\exp(-u)$ is the inverse of $\exp(u)$, since $\exp(u)\cdot\exp(-u) \sim
1$.[^26] The three process equalities together,

$$
\exp(u+v)\sim\exp(u)\cdot\exp(v),\quad \exp(0)\sim 1,\quad \exp(u)\cdot\exp(-u)\sim 1,
$$

say that the exponential behaves as a *homomorphism* from the additive group of the rationals $(ℚ,+,0,-)$ into the *multiplicative group of invertible Cauchy processes* (these are the positive reals $ℝ^{+}$ as a process structure)—addition passes into multiplication, zero into one, negation into inversion. This is the very canonical homomorphism that Part XI (algebra) knows abstractly; here it is built explicitly, over processes—as a set of proved group identities (we do not introduce a separate carrier $ℝ^{+}$ for this).

### The Exponential of a Process: $\exp_{ℝ}$

*From the volume — [chapter 16.4, this section](<math/Volume/16 Function as Process/04 Process Exponential Exp R.md#the-exponential-of-a-process-exp_ℝ>).*

So far the exponential takes a *rational* number as its argument. But a real number in our system is a *process* $P\colonℕ\toℚ$ (Part IV). To take the exponential of a real, we need $\exp_{ℝ}$, whose argument is a whole process.

It is built by a *diagonal*. Each rational approximation $P n$ gives a number-process $\exp(P n)$; the result is a sequence of processes, and its diagonal

$$
\exp_{ℝ}(P) \;:=\; \operatorname{diag}_n \exp(P n)
$$

is again a single Cauchy process—provided that the sequence of processes is *meta-Cauchy*.

```coq
Definition exp_R (P : CauchySeq) : CauchySeq :=
  diagonal_limit (fun n => exp_limit (P n)) (exp_meta_cauchy P).
```

Meta-Cauchy rests on two *uniform* pillars (the process $P$ is bounded by a number $B$). The first is the *uniform tail* of the exponential series: for all arguments of modulus $\le B$ the tail of the series is uniformly small. The second is *Lipschitz continuity in the argument*: close arguments give close partial sums, because $|a^{k} - b^{k}| \le k B^{k-1} |a-b|$ (telescoping of powers). The analytic core of these estimates is *axiom-free*.[^27] This is the real exponential that the system did not have: the earlier $\exp$ could take only a rational argument. *The image of P4*: each $\exp(P n)$ is already a number-process, and $\exp_{ℝ}(P)$ takes the diagonal limit over these processes—that is, a role-limit of a *sequence* of role-limits (a process of processes), reduced by completeness to a single Cauchy process.

### The Homomorphism and Injectivity

*From the volume — [chapter 16.4, this section](<math/Volume/16 Function as Process/04 Process Exponential Exp R.md#the-homomorphism-and-injectivity>).*

The real exponential inherits the structure of the rational one—and adds injectivity to it.

The *addition theorem* holds on processes as well: $\exp_{ℝ}(P+R) \sim \exp_{ℝ}(P)\cdot
\exp_{ℝ}(R)$. It cannot be proved “by a product of diagonals”: on the completion there is no continuity of multiplication. The device is different—the *diagonal Mertens*: on the diagonal $n$ the difference $\Sigma\exp(P_n)\cdot
\Sigma\exp(R_n) - \Sigma\exp(P_n{+}R_n)$ *is* a Mertens block, bounded by uniform dominating functions. Together with unit and invertibility, this gives the full group homomorphism already on the reals.[^28]

*Injectivity*: $\exp_{ℝ}(A) \sim \exp_{ℝ}(B) \Rightarrow A \sim B$. Here there is a constructive subtlety: the partial sums of the exponential of a *negative* argument are not monotone, and the naive estimate does not go through. The device is *regime-free*: everything reduces to the kernel $\exp_{ℝ}(D)\sim 1 \Rightarrow D\sim 0$, and the kernel is settled without a quadratic tail—from $\exp_{ℝ}(D)\sim 1$ one also derives $\exp_{ℝ}(-D)\sim 1$ (via invertibility), then a sign splitting of $D$ with the *monotone lower bound* $1+t \le
\sum\exp\text{-term} t$ (for $t\ge 0$), applied to $D$ and to $-D$.[^29]

Injectivity is the last lever toward Chapter 16.5: it is precisely what will allow us to conclude the equality of the arguments from the equality of the exponentials, closing the functional equation of the logarithm.

**Formalization of the subtopic:** [[math/db/src/CauchyProduct.v.md|CauchyProduct.v]] · [[math/db/src/ExpFunctionalEquation.v.md|ExpFunctionalEquation.v]] · [[math/db/src/ProcessExp.v.md|ProcessExp.v]]

## Tannery's theorem and the logarithm equation

### The Evaluation Bridge: $\mathrm{eval}$ as a Homomorphism

*From the volume — [chapter 16.5, this section](<math/Volume/16 Function as Process/05 Analytic Bridge Eval and Tannery Theorem Closing the Logarithm Equation.md#the-evaluation-bridge-mathrmeval-as-a-homomorphism>).*

A formal series is a coefficient process (Chapter 16.1). Fix a point $x$, $0\le x<1$. The partial sums $\sum a_n x^n$ form a Cauchy process—the *value* of the series at the point:

$$
\mathrm{eval} a x \;:=\; \operatorname{series\_limit}\Bigl(\textstyle\sum_n a_n x^n\Bigr).
$$

This evaluation is a *homomorphism* from the formal calculus of Chapter 16.2 into number-processes:

$$
\mathrm{eval}(a + b) x \sim \mathrm{eval} a x + \mathrm{eval} b x, \quad
  \mathrm{eval}(a \cdot b) x \sim \mathrm{eval} a x \cdot \mathrm{eval} b x, \quad
  \mathrm{eval}(a^{k}) x \sim (\mathrm{eval} a x)^{k},
$$

where on the left $\cdot$ is the convolution of series and on the right the product of processes. And it *identifies* the named series with their classical values:

$$
\mathrm{eval} \texttt{exp\_fps} t \sim \exp(t), \quad
  \mathrm{eval} \texttt{log1m\_fps} x \sim L(x).
$$

Here $L$ is, throughout the chapter, the *positive* logarithm process $L(x) = -\ln(1-x) = \sum_{n\ge1}
x^n/n$; accordingly, `log1m_fps` is read as the series for $-\ln(1-x)$, *not* for $\ln(1-x)$. That is, $\mathrm{eval}$ plays the role of a *functor* “formal $\to$ analytic” (in a categorical reading; in the formalization itself it is an *evaluation homomorphism*, without a separate categorical layer): it carries the coefficient algebra of Chapter 16.2 over into equalities of *numbers* and fixes the two heroes—the exponential and the logarithm—to their analytic meaning.[^30]

### The Formal Heart, Evaluated

*From the volume — [chapter 16.5, this section](<math/Volume/16 Function as Process/05 Analytic Bridge Eval and Tannery Theorem Closing the Logarithm Equation.md#the-formal-heart-evaluated>).*

The formal heart of Chapter 16.3 was the equality of series $E\circ L = \texttt{geom}$. Let us apply $\mathrm{eval}$ at the point $x$:

$$
\mathrm{eval} (\texttt{exp\_fps} \circ \texttt{log1m\_fps}) x \;\sim\; \frac{1}{1-x}.
$$

The identity that lived on coefficients now holds as an equality of *number*-processes—at every point $0\le x<1$. Under the hood, the evaluation of the composition requires a finite Fubini interchange—at stage $n$, swapping the order of summation in $\mathrm{eval}(f\circ g)$—which is legitimate when $g(0)=0$ and is itself *axiom-free*. Thus the bridge carries the formal heart over to the other side—at a finite price.[^31]

### Tannery’s Theorem: The Analytic Glue

*From the volume — [chapter 16.5, this section](<math/Volume/16 Function as Process/05 Analytic Bridge Eval and Tannery Theorem Closing the Logarithm Equation.md#tannerys-theorem-the-analytic-glue>).*

A gap remains. $\exp_{ℝ}(L(x))$—by the construction of Chapter 16.4—is a *diagonal*: $\exp_{ℝ}(P) = \operatorname{diag}_n \exp(P_n)$; the exponential is taken of the rational approximations of the process $P = L(x)$ and then diagonalized. The value $\mathrm{eval}(E\circ L) x$, by contrast, is one series summed at once. To prove their equality, one must interchange two passages to the limit: the diagonal over $n$ (the approximation of $L(x)$) and the infinite sum over the series of the exponential. A naive interchange of a limit and an infinite sum is illegitimate. Tannery’s theorem gives the license.

Let us state it. Let a double sequence $a(k,n)\ge 0$ be dominated termwise by a summable dominating sequence $a(k,n)\le M(k)$ (with convergent $\sum_k M(k)$), and for each fixed $k$ let the column $a(k,n)\to 0$ as $n\to\infty$. Then the diagonal partial sum tends to zero:

$$
\sum_{k<n} a(k,n) \;\xrightarrow[n\to\infty]{}\; 0.
$$

We use precisely this *specialized tail* form of Tannery—the vanishing of the diagonal error—rather than the general passage $\lim_n\sum_k = \sum_k\lim_n$: it is sufficient for our interchange. Two details make it a *needed* and at the same time *honest* tool:

- The dominating sequence here is supplied by the decay $n z^n \to 0$: the $k$-th block is bounded by $\sigma^k$ with summable $\sigma<1$—exactly Tannery’s $M(k)$.
- Tannery’s theorem in our system is *axiom-free*—“Closed under the global context”—and so are the decay $n z^n\to0$ and the finite Fubini. The analytic glue that licenses the interchange is fully constructive; L3 is carried only by the framing constructions of the real equalities (`series_limit`, $\exp_{ℝ}$).

The result is the key junction lemma:

$$
\exp_{ℝ}(L(z)) \;\sim\; \mathrm{eval} (E\circ L) z.
$$

The diagonal exponential of the logarithm process equals the one-step evaluation of the formal composition.[^32]

### The Key, the Multiplicative Lock, and the Closure

*From the volume — [chapter 16.5, this section](<math/Volume/16 Function as Process/05 Analytic Bridge Eval and Tannery Theorem Closing the Logarithm Equation.md#the-key-the-multiplicative-lock-and-the-closure>).*

Let us chain the junction with the evaluated heart:

$$
\exp_{ℝ}(L(z)) \;\sim\; \mathrm{eval} (E\circ L) z \;\sim\; \frac{1}{1-z}.
$$

This is the *key*: the real exponential of the logarithm process *is* the geometric process representing $1/(1-z)$. The formal heart of Chapter 16.3, raised by the exponential of Chapter 16.4 and the bridge of Chapter 16.5, becomes a statement about genuine real numbers.

The geometric process has its own group arithmetic:

- it is the inverse of $(1-z)$: $(1-z)\cdot \dfrac{1}{1-z} \sim 1$;
- products multiply by the law of *complementary* factors, 
$$
\frac{1}{1-x}\cdot\frac{1}{1-y} \;\sim\; \frac{1}{1-(x\oplus y)}, \quad x\oplus y = x+y-xy.
$$

The strange argument $x\oplus y$ is no accident: it is exactly what makes the *complements* multiply, $(1-x)(1-y) = 1-(x\oplus y)$. From here also comes the *domain*: for $0\le x<1$ and $0\le y<1$ we have $1-(x\oplus y) = (1-x)(1-y) > 0$, so that $0\le x\oplus y<1$—and $L(x\oplus y)$ is defined (exactly the hypotheses on which the formalized equation rests).

Now everything is in place to close the equation. Let us read the chain:

$$
\exp_{ℝ}\bigl(L(x)+L(y)\bigr)
  \;\sim\; \exp_{ℝ}(L(x))\cdot\exp_{ℝ}(L(y))
  \;\sim\; \frac{1}{1-x}\cdot\frac{1}{1-y}
  \;\sim\; \frac{1}{1-(x\oplus y)}
  \;\sim\; \exp_{ℝ}\bigl(L(x\oplus y)\bigr),
$$

where the first step is the addition theorem of Chapter 16.4, the middle ones are the key and the $\oplus$ law, and the last is the key in reverse. Both ends are $\exp_{ℝ}$ of something; by the *injectivity* of $\exp_{ℝ}$ (Chapter 16.4)

$$
L(x) + L(y) \;\sim\; L(x\oplus y), \quad\text{that is}\quad L(x)+L(y)\sim L(x+y-xy).
$$

This is exactly `ln_mul_closed`. A statement that the system previously carried only as a *horizon*—written out as a Prop and deliberately *not* faked via Admitted—is now a proved theorem.[^33]

**Formalization of the subtopic:** [[math/db/src/FPSEval.v.md|FPSEval.v]] · [[math/db/src/LnMulClosed.v.md|LnMulClosed.v]] · [[math/db/src/LnMulReduction.v.md|LnMulReduction.v]] · [[math/db/src/Log2FunctionalEq.v.md|Log2FunctionalEq.v]] · [[math/db/src/PolyTimesGeom.v.md|PolyTimesGeom.v]] · [[math/db/src/Tannery.v.md|Tannery.v]]

## The ladder of reification: number, function, functional

### The Reification Ladder: Number $\to$ Function $\to$ Functional

*From the volume — [chapter 16.1, this section](<math/Volume/16 Function as Process/01 Finitization Boundary at the Level of Functions.md#the-reification-ladder-number-to-function-to-functional>).*

What has been done in this chapter takes its place in a common series. The process program of the volume proceeds along a *ladder of objects*, and the Element/role-limit boundary runs through each of its rungs in the same way—along whether the process breaks off or not.

| level of the object | Element (terminates) | role-limit (does not break off) |
|---|---|---|
| number | rational | irrational |
| function | polynomial | nonpolynomial series |
| functional | *(finitary)* | *(general)—horizon* |

The first row is Part IV (and, in algorithmic form, Part XV). The second is this part; and within its role-limit layer the nonpolynomial series are further divided into rational, algebraic, and transcendental—a finer classification to which the part will return. The third is the *horizon*: functionals (maps of functions to numbers or to functions) await their reification just as functions awaited it before this part; in our system this rung has not yet been built, and we honestly hold it as a direction, not as a ready storey.

What matters is that this is *one* boundary rising through the levels, not three different boundaries. The same P4 triad: at every rung the Element side is the finitely actual, computable in a finite number of steps; the role-limit side is a process not reducible to a completed object. The reification of the function is the *ontological completion* of the program at the next rung, not a separate trick: after numbers, functions too become processes.

Honestly about the *status* of this observation. The distinction polynomial / nonpolynomial series is classical, and the series themselves are a classical object. What is new here is the *framing*, not the mathematical content: the function introduced as a process-in-the-theory (rather than as an external map), and the reading of the boundary as the same Element/role-limit cut one rung higher. The level of the result is *synthesis and observation* (as with the finitization boundary itself), not a new theorem. But this framing *works*: on it, as the part will show, the calculus of process functions is built and a concrete inverse-function identity is closed.

### The Ladder Climbed in Five Chapters

*From the volume — [chapter 16.6, this section](<math/Volume/16 Function as Process/06 Reification Ladder Number Function Functional.md#the-ladder-climbed-in-five-chapters>).*

This part has built *one ladder* rather than proved five separate results. Let us gather its rungs into one ascent.

- **16.1.** The function is *reified* as a process—the coefficient process $\texttt{FPS} = ℕ\toℚ$. And the boundary shows through at once: a polynomial has finitely many nonzero coefficients, its tail breaks off (Element); a nonpolynomial series is a coefficient process without a zero tail (role-limit).
- **16.2.** On this carrier, a full calculus: the convolution ring, the derivative, Leibniz, powers.
- **16.3.** Composition and the chain rule give the *formal heart* $E\circ L = \texttt{geom}$, $e^{-\ln(1-x)} = 1/(1-x)$—as the recurrence $c_n = 1$, with 0 axioms.
- **16.4.** The real exponential of a process, $\exp_{ℝ}$: the group homomorphism and injectivity.
- **16.5.** The bridge $\mathrm{eval}$ and Tannery’s theorem close the functional equation $L(x)+L(y) \sim L(x\oplus y)$, $x\oplus y = x+y-xy$.

Each rung rests on the previous one; together they form a single ascent from the reification of the function to a genuine functional equation over number-processes. A caveat about the word: in this part “function” means above all a function reified as a formal power series (a coefficient process); a general function in Bishop’s sense—approximations with a modulus of continuity—is outlined below as a horizon.

| chapter | rung | tier |
|---|---|---|
| 16.1 | function $=$ coefficient process; boundary finite/infinite support | 0 axioms |
| 16.2 | calculus of process functions (convolution ring, derivative) | 0 axioms |
| 16.3 | composition $+$ formal heart $E\circ L$ | 0 axioms |
| 16.4 | real $\exp_{ℝ}$ (Mertens, homomorphism, injectivity) | only L3 |
| 16.5 | bridge $\mathrm{eval}$ $+$ Tannery $\to$ closure of the $\ln$-equation | only L3 |
| 16.6 | ladder number $\to$ function $\to$ functional (synthesis) | observation |

### One Boundary, Raised by a Rung

*From the volume — [chapter 16.6, this section](<math/Volume/16 Function as Process/06 Reification Ladder Number Function Functional.md#one-boundary-raised-by-a-rung>).*

The organizing boundary of the whole Volume is Element / role-limit, the boundary of *finitization*. At the level of *numbers* (Parts IV–V) it reads as follows: the rational is a process that reduces to finite data (it stabilizes in a finite description); the irrational is a process that genuinely does *not* close. This is the frontier between Element (reduces to finite actuality) and role-limit (a process that does not close).

Part XVI shows: *the same boundary*, one rung higher. Among functions the Element is the *polynomial*: finitely many nonzero coefficients, the coefficient process terminates (tail $\equiv 0$); the role-limit relative to the polynomial layer is the *nonpolynomial* series: a coefficient process without a zero tail. Transcendental functions are a finer sublayer of this infinite side (the geometric $1/(1-x)$ is already nonpolynomial but *rational*, not transcendental), and they do not coincide with it. The witnesses are explicit and *0-axiom*: neither the geometric function nor the exponential is a polynomial, and the predicate “to be a polynomial” catches exactly the breaking-off tail.[^34]

The level of this is—honestly—*synthesis and observation*, *not a new theorem*: the same status as thesis H1, raised by a rung. The value is ontological: the finitization boundary is a *structural feature* of mathematics-as-process, recurring at every level of the hierarchy of objects, not a fact about numbers.

### Why Reification Removes Walls

*From the volume — [chapter 16.6, this section](<math/Volume/16 Function as Process/06 Reification Ladder Number Function Functional.md#why-reification-removes-walls>).*

A methodological reading. Twice in this part a “wall” turned out to be a rung.

*The formal heart $E\circ L$* (16.3): the obstruction was an *object that had not been built*—a function taken as a ready thing rather than as a process—not a theorem that could not be proved. Reified as a coefficient process, the identity $e^{-\ln(1-x)} = 1/(1-x)$ became the simple recurrence $c_n = 1$, with 0 axioms.

*The horizon of $\ln$-multiplication* (16.5) closed exactly when the exponential became a real *operator* on processes and $\mathrm{eval}$ carried the formal identity over to the other side.

The law here is P4 (Finite Actuality): a process is *potential*, it is never a completed whole. A “wall” between objects is often a category mistake: a process taken for a closed object. Reify the object as a process—and the wall becomes a step. That is why the program advances by *reification*, not by force.

### The Third Rung: The Functional

*From the volume — [chapter 16.6, this section](<math/Volume/16 Function as Process/06 Reification Ladder Number Function Functional.md#the-third-rung-the-functional>).*

The ladder has a visible next rung. A *functional* is a map that takes a function and returns a number. We have already built one: $\mathrm{eval}$ (16.5) takes a function—a coefficient process—and a point, and returns a number—a Cauchy process. Hence $\mathrm{eval}$ is the *first functional* of the ladder

$$
\text{number} \;\to\; \text{function} \;\to\; \text{functional},
$$

where each rung reifies the next object as a process (or as a process-respecting map). *Number*: a real is a process $ℕ\toℚ$. *Function*: a function is a coefficient process. *Functional*: $\mathrm{eval}$ is a map functions $\to$ numbers, consistent with the process structure.

The general rung is a *horizon*, mathematically: the next step of the hierarchy, and nothing more. A general theory of functionals-as-processes; the *Bishop* form of an arbitrary function (a sequence of approximations with a modulus of continuity) as a process form beyond the analytic / FPS case; a calculus of such functionals. They are named here as the next ascent of the system—not as something done.

### The Part as One System; Its Place in the Volume

*From the volume — [chapter 16.6, this section](<math/Volume/16 Function as Process/06 Reification Ladder Number Function Functional.md#the-part-as-one-system-its-place-in-the-volume>).*

| component of the Part | role in the system | E/R/R layer |
|---|---|---|
| coefficients, partial sums, finite blocks (stage $n$) | bearers, finite | Element (P4) |
| function-as-process (FPS) | reified object | Role |
| $\exp_{ℝ}$ (operator), $\mathrm{eval}$ (bridge functional) | carry the structure across | Role / Rule |
| boundary finite/infinite support | witness diagnostics | Rule, 0 ax |
| Mertens, Tannery | analytic rules of transfer | Rule, L3 |

**The tier of the whole Part, honestly.** Chapters 16.1–16.3 (function-as-process, the calculus, the formal heart) have *0 axioms*. Chapters 16.4–16.5 (the real $\exp_{ℝ}$, the bridge $\mathrm{eval}$, the closure of the equation) use *only L3* (the Law of Excluded Middle), and with axiom-free analytic cores. No other axioms—neither choice nor functional extensionality.[^35]

**Place in the Volume.** Part XV studied computation and the finitization boundary; Part XVI is this same boundary *one rung higher*, among functions. The thread to H1 and to the general thesis of the Volume: the Element / role-limit boundary is the *backbone* of process mathematics, not a local observation about one class of objects. Next, Part XVII turns to the discrete—as the next synthesis after the functional layer.

**Conclusion.** The reification program now has two rungs climbed—*number* (IV–V) and *function* (XVI)—and a third in view. This is the ontological backbone of the whole enterprise: mathematics done as processes, where the former walls between completed objects show through as *rungs* of a single ladder—and the next step arises where the next object is reified as a process.

**Formalization of the subtopic:** [[math/db/src/FormalPowerSeries.v.md|FormalPowerSeries.v]]

## Formalization of the Topic

16 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/functions-as-processes|formalization database]].

[[math/db/src/analysis/EulerTrajectoryGeneral.v.md|EulerTrajectoryGeneral.v]] · [[math/db/src/analysis/PicardLindelof.v.md|PicardLindelof.v]] · [[math/db/src/CauchyProduct.v.md|CauchyProduct.v]] · [[math/db/src/ExpFunctionalEquation.v.md|ExpFunctionalEquation.v]] · [[math/db/src/FormalPowerSeries.v.md|FormalPowerSeries.v]] · [[math/db/src/foundation/EulerProcessRoleLimit.v.md|EulerProcessRoleLimit.v]] · [[math/db/src/FPSEval.v.md|FPSEval.v]] · [[math/db/src/LnMulClosed.v.md|LnMulClosed.v]] · [[math/db/src/LnMulReduction.v.md|LnMulReduction.v]] · [[math/db/src/Log2FunctionalEq.v.md|Log2FunctionalEq.v]] · [[math/db/src/PolyTimesGeom.v.md|PolyTimesGeom.v]] · [[math/db/src/PowerSeries.v.md|PowerSeries.v]] · [[math/db/src/process/ProcessExpLadder.v.md|ProcessExpLadder.v]] · [[math/db/src/process/ProcessExpProcess.v.md|ProcessExpProcess.v]] · [[math/db/src/ProcessExp.v.md|ProcessExp.v]] · [[math/db/src/Tannery.v.md|Tannery.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: `src/FormalPowerSeries.v` (37 Qed, 0 Admitted, **0 axioms**): `Definition FPS := nat -> Q`. The reification of a function as the process of its coefficients; the name `FPS` stands for formal power series.
[^2]: Ibid., `src/FormalPowerSeries.v`: `geom_fps := fun _ => 1` (the geometric $1/(1-x)$, all $c_n = 1$); `exp_fps := fun n => / Qfact n` (the exponential, $c_n = 1/n!$); `log1m_fps` ($-\ln(1-x)$, $c_0 = 0$, $c_{k+1} = 1/(k{+}1)$). Machine-checked, 0 axioms.
[^3]: `src/FormalPowerSeries.v`: `fps_one_polynomial` (one is a polynomial), `fps_X_polynomial` (the monomial $x$ is a polynomial). Machine-checked, 0 axioms.
[^4]: Ibid.: `geom_not_polynomial` ($1/(1-x)$ is not a polynomial—all $c_n = 1 \neq 0$) and `exp_fps_not_polynomial` ($e^x$ is not a polynomial—$1/n! \neq 0$ for every $n$). Machine-checked, 0 axioms.
[^5]: `src/FormalPowerSeries.v`: `geom_inverse_fps`—$(1-X)\cdot\texttt{geom} = \texttt{1}$ on coefficients. Machine-checked, 0 axioms. This is already the calculus of process functions—Chapter 16.2 turns to it.
[^6]: `src/FormalPowerSeries.v` (37 Qed, 0 Admitted, **0 axioms**): `fps_add`, `fps_neg`, `fps_sub`, `fps_scale`—all pointwise in the coefficients.
[^7]: Ibid.: `fps_mul := conv`—multiplication of FPS is the Cauchy convolution `conv`. Machine-checked, 0 axioms.
[^8]: `src/FormalPowerSeries.v`: `conv_comm` (reindexing $i \mapsto n-i$). Machine-checked, 0 axioms.
[^9]: Ibid.: `conv_one_l`, `conv_one_r`. Machine-checked, 0 axioms.
[^10]: Ibid.: `conv_assoc` via `partial_sum_triangle_swap` (regrouping of a triangular double sum). Machine-checked, 0 axioms.
[^11]: Ibid.: `fps_mul_comm`, `fps_mul_assoc`, `fps_mul_one_l`, `fps_mul_one_r`—the multiplicative laws of convolution (a commutative monoid over `conv`). Machine-checked, 0 axioms.
[^12]: `src/FormalPowerSeries.v`: `exp_fps_deriv` ($\texttt{fps\_deriv} \texttt{exp\_fps} = \texttt{exp\_fps}$) and `log1m_deriv` ($\texttt{fps\_deriv} \texttt{log1m\_fps} = \texttt{geom\_fps}$). Machine-checked, 0 axioms.
[^13]: `src/FormalPowerSeries.v`: `fps_deriv_mul`—the Leibniz rule on coefficients. Machine-checked, 0 axioms.
[^14]: Ibid.: `fps_pow` (the power of a series), `fps_pow_deriv`, and `fps_pow_deriv_eq`—the power rule. Machine-checked, 0 axioms.
[^15]: `src/FormalPowerSeries.v` (37 Qed, 0 Admitted, **0 axioms**): `fps_pow_low_order`—if $g(0)=0$, then $(g^k)_i = 0$ for $i<k$. Machine-checked, 0 axioms.
[^16]: Ibid.: `fps_compose_zero`. Machine-checked, 0 axioms.
[^17]: `src/FormalPowerSeries.v`: `fps_chain_rule` (under $g(0)=0$). Machine-checked, 0 axioms.
[^18]: Ibid.: `conv_compose_swap`—the basis of the chain rule (`partial_sum_swap` ${+}$ `fps_pow_low_order`). Machine-checked, 0 axioms.
[^19]: `src/FormalPowerSeries.v`: `geom_satisfies_ode`—$\texttt{fps\_deriv} \texttt{geom} = \texttt{fps\_mul} \texttt{geom} \texttt{geom}$. Machine-checked, 0 axioms.
[^20]: Ibid.: `ode_geom_unique`. Machine-checked, 0 axioms.
[^21]: Ibid.: `conv_ones`—$\texttt{conv} a \texttt{geom} n = \texttt{partial\_sum} a n$.
[^22]: `src/FormalPowerSeries.v`: `compose_exp_log1m_is_geom`—$\texttt{fps\_compose}\ \texttt{exp\_fps}\ \texttt{log1m\_fps} = \texttt{geom\_fps}$. Machine-checked, **0 axioms**.
[^23]: `exp1_is_euler` (the identity “$e$-process ${}={}$ Euler trajectory for $y'=y$ at $t=1$”) and `exp1_lower` ($e$-process ${}\ge 2$ *for all* $N$, via Bernoulli) are general; `exp1_climb` (growth at the first stages) and the stages $2, 9/4, 64/27$ (`exp1_0`, `_1`, `_2`) are concrete. All in `ProcessExpProcess.v` (Chapter 8.5, batch C), 0 axioms (checked with `Print Assumptions`).
[^24]: `src/CauchyProduct.v` (19 Qed, 0 Admitted): `mertens_cauchy_product`—no new axioms, only L3 (the difference identity `mertens_diff_eq` and the finite Fubini `partial_sum_conv_swap` are axiom-free). Machine-checked.
[^25]: `src/ExpFunctionalEquation.v` (17 Qed, 0 Admitted): `exp_add` (the addition theorem) via `exp_conv_rec` (the recurrence $(n+1)c_{n+1} = (u+v)c_n$). No new axioms, only L3. Machine-checked.
[^26]: Ibid.: `exp_limit_zero` ($\exp 0 \sim 1$), `exp_neg` ($\exp(u)\cdot \exp(-u)\sim 1$). No new axioms, only L3.
[^27]: `src/ProcessExp.v` (21 Qed, 0 Admitted): the core lemmas `Qpow_diff_bound` (the Lipschitz bound for powers), `exp_partial_lipschitz`, and `exp_partial_tail_bound` are *axiom-free*; the assembly `exp_meta_cauchy` and `exp_R` itself use no new axioms, only L3. Machine-checked.
[^28]: `src/ProcessExp.v`: `exp_R_add` (the diagonal Mertens), `exp_R_zero`, `exp_R_neg`, `exp_R_wd` (well-definedness on classes). No new axioms, only L3.
[^29]: Ibid.: `exp_R_inj` via `exp_R_inj_kernel` ($\exp_{ℝ}(D)\sim 1\Rightarrow D\sim 0$) and the monotone bound `exp_lower_bound`. No new axioms, only L3.
[^30]: `src/FPSEval.v` (32 Qed, 0 Admitted): `eval_add` is *axiom-free*; `eval_mul`, `eval_pow`, `eval_exp` ($\mathrm{eval} \texttt{exp\_fps} t \sim \texttt{exp\_limit} t$), `eval_log1m` ($\mathrm{eval} \texttt{log1m\_fps} x \sim \texttt{ln\_proc} x$) use no new axioms, only L3. Machine-checked.
[^31]: `src/FPSEval.v`: `eval_compose_exp_log1m_geom` ($\mathrm{eval}(E\circ L) x \sim \texttt{geometric\_limit} x$)—no new axioms, only L3; its support `eval_compose_swap` (the finite Fubini under $g(0)=0$) is *axiom-free*.
[^32]: `src/Tannery.v` (4 Qed, 0 Admitted): `tannery` is *axiom-free*. `src/PolyTimesGeom.v` (2 Qed): `n_times_pow_limit` ($n z^n\to0$) is *axiom-free*. The junction `boss` (`src/LnMulClosed.v`) uses no new axioms, only L3. Machine-checked.
[^33]: `src/LnMulReduction.v` (6 Qed, 0 Admitted): `geom_inv`, `geom_mul` (the $\oplus$ law), `ln_mul_from_key` (“key $\Rightarrow$ equation”). `src/LnMulClosed.v` (11 Qed, 0 Admitted): `exp_R_ln_proc_is_geom` (the key), `ln_mul_closed` (the closure). No new axioms, only L3. The Prop formulation itself, `ln_mul_functional_equation`, lives in `src/Log2FunctionalEq.v` (7 Qed, 0 Admitted) as a horizon—here that horizon is removed. Machine-checked.
[^34]: `src/FormalPowerSeries.v`: `geom_not_polynomial`, `exp_fps_not_polynomial` (direct witnesses of the role-limit), `is_polynomial` (breaking-off tail $=$ Element)—all “Closed under the global context,” 0 axioms. Machine-checked.
[^35]: In summary, machine-checked across Chapters 16.1–16.5: the 0-axiom formal layer (`FormalPowerSeries.v`) and the L3 analytic layer (`exp_R`, `eval`, `ln_mul_closed`)—`Print Assumptions` gives either “Closed under the global context” or exactly `Classical_Prop.classic`.
