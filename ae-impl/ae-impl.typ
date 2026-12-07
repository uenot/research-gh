#import "toby.typ": scratch
#import "@preview/mannot:0.4.0": markhl
#import "@preview/curryst:0.6.0": rule, prooftree, rule-set
#import "@preview/prooflists:0.1.0": prooflist
#import "@preview/cetz:0.5.3": canvas, draw, tree
#import "@preview/ctheorems:2.0.0": *
#import "@preview/drafting:0.2.2": *
#import "@preview/fletcher:0.6.0": diagram, node, edge
#show: thm-rules
#import thm-themes.ams: *

#set document(title: [
  Implementing Asynchronous Effects
])

// general formatting
#let grey(x) = markhl(x, color: gray)
#show smallcaps: set text(font: "Latin Modern Roman")
#let punct(x) = text(fill: rgb("#0080ff"), $sans(#x)$)
#let _case-block(label, title, body, bar: gray) = block(
  width: 100%,
  inset: (left: 1em),
  stroke: (left: 0.5pt + bar),
  {
    set par(hanging-indent: 1em)
    [#label #title. #body]
  },
)

#let case(title, body) = _case-block([*Case*], smallcaps(title), body)
#let subcase(title, body) = _case-block([_Subcase_], title, body, bar: luma(180))

// theorem level limits
#let theorem = theorem.with(base-level: 2)
#let lemma = lemma.with(base-level: 2)
#let definition = definition.with(base-level: 2)

// math macros
#let angle(x) = $chevron.l #x chevron.r$
#let onerule(..args) = {
  let kwargs = args.named()
  if "name" in kwargs {
    kwargs.name = smallcaps(kwargs.name)
  }
  prooftree(rule(..kwargs, ..args.pos()))
}
#let coprooftree(gap: 1.5pt, ..args) = {
  show line: it => move(
    dy: 0.125em,
    rect(
      width: it.length,
      height: gap,
      stroke: (top: it.stroke, bottom: it.stroke, left: none, right: none),
    )
  )
  prooftree(..args)
}
#let trans(x) = $bracket.l.stroked #x bracket.r.stroked$

// language macros
#let elet(x, m, n) = $punct("let") #x <- #m punct("in") #n$
#let ecase(v, x, m, y, n) = $
  punct("case") #v med {punct("inl") #x => #m | punct("inr") #y => #n}$
#let easync(x, m, n) = $punct("async") #x <- #m punct("in") #n$
#let eprom(op, x, m, p, n) = $
  punct("promise") (sans(#op) #x mapsto #m) punct("as") #p punct("in") #n$
#let epromst(op, x, m, v, p, n) = $
  punct("promise") (sans(#op) #x mapsto #m) med punct("@") med #v punct("as") #p punct("in") #n$
#let einter(op, v, m) = $
  punct("with") med sans(#op)(#v) med punct("interrupt") med #m$
#let eawait(x, v, n) = $punct("await") #x <- #v punct("in") #n$

#let s0 = text(fill: rgb("#0080ff"), $cal(S)_0$)
#let s0l(l) = text(fill: rgb("#0080ff"),
  $cal(S)_0^(text(fill: #black, #l)) med$)
#let reset0(x) = $punct(chevron.l) #x punct(chevron.r)_punct(0)$
#let reset0l(l, x) = $punct(chevron.l) #x punct(chevron.r)^(#l)_punct(0)$
#let bang = $med ! med$

#show math.tack: math.scripts

#show: scratch

= Sequential Fragment <seq>

Ahman and Pretnar's original calculus $lambda_æ$
contains a _sequential_ fragment (for single computations)
and a _parallel_ fragment (for multiple computations in parallel).
Following their lead, I first focus on
the sequential fragment, which I believe contains
the interesting elements of the calculus. We shall revisit
the parallel fragment in @par.

== $lambda_æ$, "Put Simply" <lambda-ae-simply>

We re-present Ahman and Pretnar's $lambda_æ$
with a "streamlined" syntax, semantics, and type system.
We temporarily isolate the sequential fragment
and elide their higher-order extensions.
For brevity, we also elide features from $lambda_æ$
which are orthogonal to the core of asynchronous effects
(namely products, sums, and absurdity).

=== Syntax

*Term-Level*.
We present the calculus in fine-grain call-by-value style.

$
  "Values" V, W &::= x | () | lambda x.M | punct("now") V \
  "Computations" M, N &::= punct("val") V | elet(x, M, N)
  | V med W | punct("await") V \
& | eprom("op", x, M, p, N)
  | einter("op", V, M) \
  "Evalutation Contexts " cal(E) &::=
  [.] | elet(x, cal(E), N) | eprom("op", x, M, p, cal(E)) \
  &| einter("op", V, cal(E))\
  "Promise Contexts " cal(P) &::=
  [.] | eprom("op", x, M, p, cal(P)) \
  "Pure Contexts " cal(F) &::=
  [.] | elet(x, cal(F), N) \
$$
  "Variables" x, y, p, q in sans("Var")
  #h(2em)
  "Operation names" sans("op") in Sigma
$

*Values.* Standard values include variables $x$,
the unit value $()$, and functions $lambda x.M$.
The only non-standard value is the
_fulfilled promise_, $punct("now") V$, which denotes that
some previously-made promise has been fulfilled with value $V$.

*Computations*. The standard FGCBV constructs let us
lift values $V$ to computations via $punct("val") V$
and sequence computations $M$ and $N$ via $elet(x, M, N)$.
As usual, we apply functions via $V med W$.

The defining feature of asynchronous effects is
the ability to _promise to handle incoming operations_,
via form $eprom("op", x, M, p, N)$.
On receiving an operation with matching name $sans("op")$, we bind the
payload value to $x$ in $M$ and immediately begin evaluating $M$.
The result of $M$ will be bound to $p$ in $N$.
The semantics of promise handlers is _non-blocking_, i.e.
$N$ can evaluate even if we have not yet handled $sans("op")$.
$N$ may contain free occurences of $p$, so to use $p$ safely,
we must explicitly _await_ its value via $punct("await") V$,
which blocks until $V$ is a fulfilled promise.

Finally, runtime-only computation $einter("op", V, M)$ represents
the reception of a signal $sans("op")$ with payload $V$
in computation $M$. This signal may _interrupt_ the normal
evaluation of $M$ by reacting with a promise handler, hence
the name of the construct.

We defer discussion of contexts ($cal(E)$, $cal(P)$, and $cal(F)$)
to @seq-opsem, the operational semantics subsection.

*Type-Level.*

$
  "Term Types" A, B ::= 1 | A ->^E B | circle A
  #h(2em)
  "Type Context" Gamma ::= emptyset | Gamma, x: A \
  "Effect Types" E, F ::= emptyset | E, sans("op") : F
  #h(2em)
  "Effect Signature" Sigma ::= emptyset | Sigma, sans("op"): A \
$

*Term Types.* As a base type, we include the unit type $1$.
Function types $A ->^E B$ are annotated with the _effect_ $E$ of the function.
We also have the type $circle A$, read "later $A$", which denotes a term
of type $A$ that will become available _later_, due to a promise being
fulfilled.

*Effect Types.* If a computation has effect $E$, it is prepared to receive
any of the operations in $sans("dom")(E)$.
In contrast to ordinary effect systems,
we must also account for when the body of a promise handler
installs additional promise handers.
Once receiving an operation $sans("op"): F in E$, the computation
may now receive any operations in $F$ _and_
other operations in $E$.

We stipulate that well-formed effect types have no duplicates in their domains
(and are composed only of other well-formed effect types).
Effect types are _unordered_.

Our effect types map operations to _further_ effect types.
They are thus structured as _trees_ (in contrast to ordinary effect
systems, which analogously form _lists_).

*Effect Signature.* We have a global signature $Sigma$ which
statically defines the _payload type_ of every operation.
In a purely sequential system, these payloads can have any type,
i.e. we do not yet need to restrict ourselves to ground types
as do Ahman and Pretnar.

=== Operational Semantics <seq-opsem>

We present a context-based
semantics, which elides or shortcuts many of the "administrative reductions"
of the original.
We restrict our explanation to the semantics here presented,
and leave detailed design considerations to @seq-consid.

#align(center, rule-set(
  onerule(
    name: "E-Ctx",
    $M arrow.squiggly N$,
    $cal(E)[M] arrow.squiggly cal(E)[N]$
  )
))

$
  elet(x, cal(P)[punct("val") V], M)
  &arrow.squiggly
  cal(P)[M[V\/x]] & #smallcaps("E-Val")\
  (lambda x.M) med V &arrow.squiggly M[V\/x] & #smallcaps("E-App")\
  punct("await now") V &arrow.squiggly punct("val") V & #smallcaps("E-Await")\
  einter("op", W, punct("val") V)
  &arrow.squiggly
  punct("val") V
  & #smallcaps("E-Disc")
  $$
  &einter("op", V, cal(F)[eprom("op", x, M, p, N)])
  & quad #smallcaps("E-Prom") \
  &arrow.squiggly
  elet(p, M[V\/x], einter("op", V, cal(F)[N])) \
  &einter("op", V, cal(F)[eprom("op'", x, M, p, N)])
  & quad #smallcaps("E-Fwd") \
  &arrow.squiggly
  eprom("op'", x, M, p, einter("op", V, cal(F)[N]))
  &quad ("where" sans("op") eq.not sans("op'")) \
$

*Evaluation Contexts.*
The rule #smallcaps("E-Ctx") is of standard form, but the syntax
of evaluation contexts $cal(E)$ is not:
they allow reduction
under $punct("promise")$s and $punct("interrupt")$s
alongside $punct("let")$s.

The ability to evaluate under promises,
in conjunction with promise-lifting via #smallcaps("E-Val"),
gives us our non-blocking semantics:
a computation $M$ can freely evaluate
_underneath_ a promise handler.
Furthermore, if that promise handler binds variable $p$,
we may evaluate $M$ _with $p$ free_ until we $punct("await") p$!
Of course, we ought not to be able to _use_ unbound variable
$p$ until it resolves to a value, which we enforce with types.

*Promise Contexts.* The rule #smallcaps("E-Val") is non-standard
for an FGCBV system due to the presence of a _promise context_
$cal(P)$ around the value $V$. A promise context is simply
a stack of promise handlers.
In rule #smallcaps("E-Val"), we "lift" this context from the value
onto the continuation $M$. Intuitively, the ordinary rule is insufficient
because promise handlers should not block a pure computation.
This point is discussed further in @seq-consid.

*Other Rules.*
Rule #smallcaps("E-App") is standard.
Rule #smallcaps("E-Await") unwraps a fulfilled promise,
with the side effect of _blocking_ until the promise is fulfilled.
Rule #smallcaps[E-Disc] says that we can discard an $punct("interrupt")$ once it
has reached the trivial computation $punct("val") V$.

The most interesting rules, #smallcaps[E-Prom] and #smallcaps[E-Fwd],
concern promise handlers.
On the left-hand side of each, we have an $punct("interrupt")$
around a $punct("promise")$, with some intermediate pure context $cal(F)$,
which is merely a stack of $punct("let")$-bindings.
(The restriction to _pure_ contexts, as opposed to the broader category
of evaluation contexts, ensures that $punct("interrupt")$s
and $punct("promise")$s do not "pass" each other: we want
the "innermost" $punct("interrupt")$ to react with the "outermost"
$punct("promise")$.)

If the operation names in the interrupt and handler match, we apply
#smallcaps[E-Prom] to rewrite the $punct("promise")$ clause
as a $punct("let")$-binding.
For a promise handler $eprom("op", x, M, p, N)$,
this may "interrupt" the evaluation of $N$ with the evaluation of
$M$. We then follow the standard $punct("let")$-semantics:
once $M$ has evaluated, we bind its result to $p$
and continue evaluating $N$.
We also propagate the interrupt into the continuation $N$, a pattern we name
_deep interrupts_ in reference to deep handlers.
(Shallow interrupts are discussed in @seq-consid.)

If the operation names do _not_ match, we perform an "explicit forward"
via #smallcaps[E-Fwd]: we pull the $punct("promise")$
_outside_ of the interrupt. Doing so opens two possibilities for interaction:
the $punct("promise")$ may now interact with the next-innermost
$punct("interrupt")$, while the $punct("interrupt")$
may now interact with the next-outermost $punct("promise")$.

=== Type System

We begin by reasoning about effect types.
We define a _join_ on effects as follows,
recalling that effects are freely reorderable:

$
  E union.sq emptyset &eq.delta E \
  E union.sq (F, sans("op"): F') &eq.delta (E union.sq F), sans("op"): F'
  & quad (sans("op") in.not sans("dom")(E)) \
  (E, sans("op"): E') union.sq (F, sans("op"): F')
  &eq.delta (E union.sq F), sans("op"): (E' union.sq F')
$

Following Ahman and Pretnar, this operation gives rise to
a _join-semilattice_ structure (bounded by the
identity element $emptyset$). In particular,
operator $union.sq$ is _associative_, _commutative_, and _idempotent_.
#footnote[
  We can induce a partial order on a join-semilattice by defining
  $E subset.eq.sq F$ whenever $E union.sq F = F$.
  For our $union.sq$, this order is precisely the one I go on
  to define, but I write it out explicitly for clarity.
]

We also have a _partial order_ $E subset.eq.sq F$ on effect types,
defined as follows:
#align(center, rule-set(
  onerule(
    $emptyset subset.eq.sq E$
  ),
  onerule(
    $E subset.eq.sq F$,
    $sans("op") in.not sans("dom")(E)$,
    $E subset.eq.sq F, sans("op"): F'$
  ),
  onerule(
    $E subset.eq.sq F$,
    $E' subset.eq.sq F'$,
    $E, sans("op"): E' subset.eq.sq F, sans("op"): F'$
  )
))

We now proceed to our typing rules.
We have judgments $Gamma tack V: A$ for values and $Gamma tack M: A bang E$
for computations. All judgments are parameterized by a fixed signature $Sigma$.

#align(center, rule-set(
  onerule(
    name: "TV-Var",
    $x: A in Gamma$,
    $Gamma tack x: A$
  ),
  onerule(
    name: "TV-Unit",
    $Gamma tack (): 1$
  ),
  onerule(
    name: "TV-Lam",
    $Gamma, x: A tack M: B bang E$,
    pad(top: 0.33em)[$Gamma tack lambda x.M: A ->^E B$]
  ),
  onerule(
    name: "TV-Now",
    $Gamma tack V: A$,
    $Gamma tack punct("now") V: circle A$
  ),
  onerule(
    name: "TC-Val",
    $Gamma tack V: A$,
    $Gamma tack punct("val") V: A bang E$
  ),
  onerule(
    name: "TC-Let",
    $Gamma tack M: A bang E$,
    $Gamma, x: A tack N: B bang E$,
    $Gamma tack elet(x, M, N): B bang E$
  ),
  onerule(
    name: "TC-App",
    $Gamma tack V: A ->^E B$,
    $Gamma tack W: A$,
    $Gamma tack V med W: B bang E$
  ),
  onerule(
    name: "TC-Await",
    $Gamma tack V: circle A$,
    $Gamma tack punct("await") V: A bang E$
  ),
  onerule(
    name: "TC-Inter",
    $Gamma tack V: Sigma[sans("op")]$,
    $Gamma tack M: A bang E, sans("op"): F$,
    $Gamma tack einter("op", V, M): A bang E union.sq F$
  ),
  onerule(
    name: "TC-Prom",
    $Gamma, x: Sigma[sans("op")] tack M: circle A bang E[sans("op")]$,
    $Gamma, p: circle A tack N: B bang E$,
    $Gamma tack eprom("op", x, M, p, N): B bang E$
  ),
  onerule(
    name: "TC-Sub",
    $Gamma tack M : A bang E$,
    $E subset.eq.sq F$,
    $Gamma tack M : A bang F$
  )
))

All value rules are standard except for #smallcaps[TV-Now],
which merely introduces the "later modality" $circle$.

Computation rules #smallcaps[TC-Val], #smallcaps[TC-Let],
and #smallcaps[TC-App]
are standard for effectful FGCBV. We allow the trivial computation
$punct("val")$ to have any effect, and we say the
subcomputations of $punct("let")$s should have the same effect type.
Similarly to #smallcaps[TC-Val], rule #smallcaps[TC-Await]
assigns an arbitrary effect type.

In #smallcaps[TC-Prom], the premises ensure $M$
has the same type as $p$, and that this type is guarded
by the $circle$ modality (which must be eliminated with an
$punct("await")$).
When typing $M$, we appeal to the signature $Sigma$
for the type of the interrupt payload, bound to $x$.
$M$ has the effect $E[sans("op")]$, so that the rule can be read
top-down as a "rolling" of $E[sans("op")]$ into $E$.

Conversely, #smallcaps[TC-Inter] can be read top-down
as an "unrolling" of $E[sans("op")]$.
We check that the payload $V$ has type according to the signature
$Sigma$. The interrupted computation $M$ retains its type.
Finally, rule #smallcaps[TC-Sub] integrates the aforementioned
subeffecting judgment into our type-and-effect system.


=== Metatheory <aesimple-meta>

*Result Forms.* We begin by considering what the _result forms_
of our calculus are, which differ slightly from
Ahman and Pretnar's.

We distinguish two sorts of result forms: _responsive values_
and _blocked computations_. Intuitively,
blocked computations are explicitly $punct("await")$ing
the resolution of some promise to continue reducing,
whereas responsive values have fully reduced to a value
(but may still handle interrupts).

The form of responsive values is simply $cal(P)[punct("val") V]$.
Defining blocked computations is more involved.
We first write $p hourglass M$ to say that computation
$M$ is waiting on variable $p$, defined as follows:

#align(center)[#rule-set(
  onerule(name: "W-Await", $p hourglass punct("await") p$),
  onerule(
    name: "W-Let",
    $p hourglass M$,
    $p hourglass elet(x, M, N)$
  ),
  onerule(
    name: "W-Inter",
    $p hourglass M$,
    $p hourglass einter("op", V, M)$
  )
)]

We can then define judgment "$Psi "blocks" M$"
as follows, where $Psi$ is a set of variables:

#align(center)[#rule-set(
  onerule(
    name: "B-Wait",
    $p in Psi$,
    $p hourglass M$,
    $Psi "blocks" M$
  ),
  onerule(
    name: "B-Let",
    $Psi "blocks" M$,
    $Psi "blocks" elet(x, M, N)$
  ),
  onerule(
    name: "B-Prom",
    $Psi, p "blocks" N$,
    $Psi "blocks" eprom("op", x, M, p, N)$
  )
)]

Neither of these result forms can reduce:

#lemma[Finality][
  If $M equiv cal(P)[punct("val") V]$ or
  $Psi "blocks" M$, then there is no $N$
  such that $M ~> N$.
]

We also want a couple of lemmas which explicitly relate blocked
computations to pure evaluation contexts:

#lemma[Waiting composition][
  If $p hourglass M$, then $p hourglass cal(F)[M]$.
] <aesimple-waitcomp>

#lemma[Blocking decomposition][
  If $Psi "blocks" M$, then we have that $M equiv cal(F)[N]$
  where either $N equiv eprom("op", x, M', p, N')$
  or $p hourglass N$ for some $p in Psi$.
] <aesimple-blockdecomp>


*Open Reduction.* Since we can reduce underneath promise-binders,
we must consider open terms in more detail than usual
in order to state progress.

Let $Gamma°$ denote a type context where all types
are of form $circle A$,
that is, $Gamma° ::= emptyset | Gamma°, x: circle A$.

We have the following generalized canonical forms lemma,
which degenerates to a more standard one
when $Gamma° = emptyset$. The form of $Gamma°$
restricts the cases where a variable can occur.

#lemma[Canonical forms][
  If $Gamma° tack V : A$, then:
  - if $A equiv 1$, then $V equiv ()$.
  - if $A equiv B ->^E C$, then $V equiv lambda x.M$.
  - if $A equiv circle B$, then either $V equiv punct("now") W$
    or $V equiv x$ for some $x in sans("dom") Gamma°$.
] <aesimple-canon>

*Progress.*
With our result forms and canonical forms lemma,
we are now prepared to state and prove progress.
Our statement must generalize over type contexts $circle Gamma$
because of the $punct("promise")$ evaluation-context case.

#theorem[Progress][
  If $Gamma° tack M : A bang E$, then either $M ~> N$,
  $M equiv cal(P)[punct("val") V]$,
  or $sans("dom")(Gamma°) "blocks" M$.
] <aesimple-prog>

#proof[
  By induction on the  typing derivation, as usual.

  #case[TC-Val][
    We have
    #align(center, rule-set(onerule(
      name: "TC-Val",
      $Gamma° tack V: A$,
      $Gamma° tack punct("val") V: A bang E$
    )))
    Our computation $punct("val") V$ is of the form
    $cal(P)[punct("val") V]$ (where $cal(P)=[.]$), so we are done.
  ]

  #case[TC-Let][
    We have
    #align(center, rule-set(prooftree(
      rule(
        name: smallcaps[TC-Let],
        rule($(1)$, $Gamma° tack M: A bang E$),
        $Gamma°, x: A tack N: B bang E$,
        $Gamma° tack elet(x, M, N): B bang E$
      )
    )))

    - By inductive hypothesis on (1), we have three subcases:
    #subcase[$M ~> M'$][
      We can rederive a step via evaluation context
      $elet(x, [.], N)$ as follows:
      #align(center, rule-set(onerule(
        name: "E-Ctx",
        $M ~> M'$,
        $elet(x, M, N) ~> elet(x, M', N)$
      )))
    ]

    #subcase[$M equiv cal(P)[punct("val") V]$][
      Rule #smallcaps[E-Val] gives us
      $elet(x, cal(P)[punct("val") V], N)
      ~> cal(P)[N[V\/x]]$.
    ]

    #subcase[$sans("dom") Gamma° "blocks" M$][
      We show that the $punct("let")$-statement is also blocked:

      #align(center, rule-set(onerule(
        name: "B-Let",
        $sans("dom") Gamma° "blocks" M$,
        $sans("dom") Gamma° "blocks" elet(x, M, N)$
      )))
    ]

    In any subcase, we satisfy one of the conclusions, so the case holds.
  ]

  #case[TC-App][
    We have
    #align(center, rule-set(prooftree(
      rule(
        name: smallcaps[TC-Let],
        rule($(1)$, pad(0.3em)[$Gamma° tack V: A ->^E B$]),
        $Gamma° tack W: A$,
        $Gamma° tack V med W: B bang E$
      )
    )))
    - By @aesimple-canon (canonical forms) on (1),
      $V equiv lambda x.M$.
    - Rule #smallcaps[E-App] gives us
      $(lambda x.M) med W ~> M[W\/x]$,
      satisfying the first conclusion.
  ]

  #case[TC-Await][
    We have
    #align(center, rule-set(prooftree(
      rule(
        name: smallcaps[TC-Await],
        rule($(1)$, $Gamma° tack V: circle A$),
        $Gamma° tack punct("await") V: A bang E$
      )
    )))
    - By @aesimple-canon (canonical forms) on (1),
      we have two subcases:
    #subcase[$V equiv punct("now") W$][
      Rule #smallcaps[TC-Await] gives us the step
      $punct("await now") W ~> punct("val") W$.
    ]
    #subcase[$V equiv p "for" p in sans("dom")(Gamma°)$][
      We show our computation is blocked as follows:
      #align(center, rule-set(prooftree(
        rule(
          name: smallcaps[B-Wait],
          rule($p in sans("dom") Gamma°$),
          rule(
            name: smallcaps[W-Await],
            $p hourglass punct("await") p$
          ),
          $sans("dom") Gamma° "blocks" punct("await") p$
        )
      )))
    ]

    In any subcase, we satisfy one of the conclusions, so the case holds.
  ]

  #case[TC-Inter][
    We have
    #align(center, rule-set(prooftree(
      rule(
        name: smallcaps[TC-Inter],
        $Gamma° tack V: Sigma[sans("op")]$,
        rule($(1)$, $Gamma° tack M: A bang E, sans("op"): F$),
        $Gamma° tack einter("op", V, M): A bang E union.sq F$
      )
    )))
    By inductive hypothesis on (1), we have three subcases:

    #subcase[$M ~> N$][
      We rederive a step via evaluation context
      $einter("op", V, [.])$ as follows:
      #align(center, rule-set(onerule(
        name: "E-Ctx",
        $M ~> N$,
        $einter("op", V, M) ~> einter("op", V, N)$
      )))
    ]

    #subcase[$M equiv cal(P)[punct("val") W]$][
      We further subcase on the structure of $cal(P)$:
      #subcase[$[.]$][
        Rule #smallcaps[E-Disc] gives us
        $einter("op", V, punct("val") W) ~> punct("val") W$.
      ]
      #subcase[$eprom("op'", x, N, p, cal(P))$][
        If $sans("op") = sans("op'")$, then
        rule #smallcaps[E-Prom] gives us a step:
        $
          &einter("op", V, eprom("op", x, N, p, cal(P)[punct("val") W])) \
          ~>& elet(p, N[V\/x], einter("op", V, cal(P)[punct("val") W]))
        $
        If $sans("op") eq.not sans("op'")$, then
        rule #smallcaps[E-Fwd] also gives us a step:

        $
          &einter("op", V, eprom("op'", x, N, p, cal(P)[punct("val") W])) \
          ~>& eprom("op'", x, N, p, einter("op", V, cal(P)[punct("val") W]))
        $
      ]
    ]

    #subcase[$sans("dom") Gamma° "blocks" M$][
      By @aesimple-blockdecomp (blocking decomposition),
      we have that $M equiv cal(F)[N]$ with two further
      subcases on $N$:
      #subcase[$N equiv eprom("op'", x, M', p, N')$][
        If $sans("op") = sans("op'")$, then
        rule #smallcaps[E-Prom] gives us:
        $
          &einter("op", V, cal(F)[eprom("op", x, M', p, N')]) \
          ~>& elet(p, M'[V\/x], einter("op", V, cal(F)[N']))
        $
        If $sans("op") eq.not sans("op'")$, then
        rule #smallcaps[E-Fwd] gives us:
        $
          &einter("op", V, cal(F)[eprom("op'", x, M', p, N')]) \
          ~>& eprom("op'", x, M', p, einter("op", V, cal(F)[N']))
        $
      ]

      #subcase[$p hourglass N$ for $p in sans("dom") Gamma°$][
        By @aesimple-waitcomp (waiting composition),
        we have $p hourglass cal(F)[N]$.
        We conclude the computation is blocked:
        #align(center, rule-set(prooftree(
          rule(
            name: smallcaps[B-Inter],
            rule(
              name: smallcaps[B-Wait],
              $p in sans("dom") Gamma°$,
              $p hourglass cal(F)[N]$,
              $sans("dom") Gamma° "blocks" cal(F)[N]$
            ),
            $sans("dom") Gamma° "blocks" einter("op", V, cal(F)[N])$
          )
        )))
      ]
    ]
    Thus, in any subcase, the computation either steps
    or is blocked.
  ]

  #case[TC-Prom][
    We have
    #align(center, rule-set(prooftree(
      rule(
        name: smallcaps[TC-Prom],
        $Gamma°, x: Sigma[sans("op")] tack M: circle A bang E[sans("op")]$,
        rule($(1)$, $Gamma°, p: circle A tack N: B bang E$),
        $Gamma° tack eprom("op", x, M, p, N): B bang E$
        ),
      )
    ))
    By inductive hypothesis on (1), we have three subcases:

    #subcase[$N ~> N'$][
      We rederive a step via context
      $cal(E) = eprom("op", x, M, p, [.])$ as follows:
      #align(center, rule-set(onerule(
        name: "E-Ctx",
        $N ~> N'$,
        $eprom("op", x, M, p, N) ~> eprom("op", x, M, p, N')$
      )))
    ]

    #subcase[$N equiv cal(P)'[punct("val") V]$][
      Choose our $cal(P)=eprom("op", x, M, p, cal(P)')$.
      Our term is therefore a responsive value,
      of form $cal(P)[punct("val") V]$.
    ]

    #subcase[$sans("dom") Gamma°, p  "blocks" N$][
      We derive that the overall term is still blocked as follows:

      #align(center, rule-set(onerule(
        name: "B-Prom",
        $sans("dom") Gamma°, p  "blocks" N$,
        $sans("dom") Gamma° "blocks" eprom("op", x, M, p, N)$
      )))

    ]
  ]
  #case[TC-Sub][
    The result follows directly by inductive hypothesis.
  ]
]

*Inversion.*
We now begin building towards preservation.
Since our rules are _not_ syntax-directed (due to rule #smallcaps[TC-Sub]),
we also require a (slightly) non-standard inversion lemma on computations
which takes into account the subeffecting which may result
from applications of #smallcaps[TC-Sub].

#lemma[Computation inversion][
  #set enum(numbering: "a)")
  If $Gamma tack M_0: A bang E$, then:
  + if $M_0 equiv punct("val") V$, then $Gamma tack V: A$.
  + if $M_0 equiv elet(x, M, N)$,
    then $Gamma tack M: B bang F$ and $Gamma, x: B tack N: A bang F$
    for some $B$ and $F subset.eq.sq E$.
  + if $M_0 equiv V med W$,
    then $Gamma tack V : B ->^F A$ and $Gamma tack W : B$
    for some $B$ and $F subset.eq.sq E$.
  + if $M_0 equiv punct("await") V$,
    then $Gamma tack V: circle A$.
  + if $M_0 equiv einter("op", V, M)$,
    then $Gamma tack V: Sigma[sans("op")]$
    and $Gamma tack M: A bang E', sans("op"): F$
    for some $E', F$ with $E' union.sq F subset.eq.sq E$.
  + if $M_0 equiv eprom("op", x, M, p, N)$,
    then $Gamma, x: Sigma[sans("op")] tack M: circle B bang F[sans("op")]$
    and $Gamma, p: circle B tack N : A bang F$
    for some $B$ and $F subset.eq.sq E$.
]<aesimple-inv>

*Context Typing*. It is helpful
to define typing judgments for our various contexts.
Since promise contexts $cal(P)$ and pure contexts $cal(F)$
are _subsets_ of evaluation contexts $cal(E)$,
we present typing rules for $cal(E)$
with the expectation that they can also be used to type
the more specific contexts.

We judge a context $cal(E)$ to be well-typed
via $Gamma tack cal(E): A bang E => B bang F tack.l Gamma°$.
The rules are as follows:

#align(center, rule-set(
  onerule(
    name: "TE-Hole",
    $Gamma tack [.] : A bang E => A bang E tack.l emptyset$
  ),
  onerule(
    name: "TE-Sub",
    $Gamma tack [.] : A bang E => B bang F tack.l Gamma°$,
    $F subset.eq.sq G$,
    $Gamma tack [.] : A bang E => B bang G tack.l Gamma°$
  ),
  onerule(
    name: "TE-Let",
    $Gamma tack cal(E) : A bang E => B bang F tack.l Gamma°$,
    $Gamma, x: B tack N: C bang F$,
    $Gamma tack elet(x, cal(E), N): A bang E => C bang F tack.l Gamma°$
  ),
  onerule(
    name: "TE-Inter",
    $Gamma tack V: Sigma[sans("op")]$,
    $Gamma tack cal(E): A bang E => B bang F, sans("op"): G tack.l Gamma° $,
    $Gamma tack einter("op", V, cal(E)):
    A bang E => B bang (F union.sq G) tack.l Gamma°$
  ),
  onerule(
    name: "TE-Prom",
    $Gamma, x: Sigma[sans("op")] tack M: circle C bang F[sans("op")]$,
    $Gamma, p: circle C tack cal(E): A bang E => B bang F tack.l Gamma°$,
    $Gamma tack eprom("op", x, M, p, cal(E)) :
    A bang E => B bang F tack.l Gamma°, p: circle C$
  ),
))

// #lemma[Context inversion][
//   If $Gamma tack cal(E) : A bang E => B bang F tack.l Gamma°$, then:
//   #set enum(numbering: "a)")
//   + if $cal(E) equiv [.]$, then $E subset.eq.sq F$ and $A = B$
//     and $Gamma° = emptyset$.
//   + if $cal(E) equiv elet(x, cal(E)', N)$, then $G subset.eq.sq F$ and
//     - $Gamma tack cal(E)': A bang E => C bang G tack.l Gamma°$ and
//     - $Gamma, x: C tack N: B bang G$.
//   + if $cal(E) equiv einter("op", V, cal(E)')$, then
//     $E' union.sq F' subset.eq.sq F$ and
//     - $Gamma tack V: Sigma[sans("op")]$ and
//     - $Gamma tack cal(E)': A bang E => C bang E', sans("op"): F' tack.l Gamma°$
//   + if $cal(E) equiv eprom("op", x, N, p, cal(E)')$, then $G subset.eq.sq F$
//     and $Gamma° = Gamma°', p: circle C$ and
//     - $Gamma, p: circle C tack cal(E)': A bang E => B bang G tack.l Gamma°'$
//       and
//     - $Gamma, x: Sigma[sans("op")] tack N: circle C bang G$.
// ]

The rules are designed to satisfy the following "plugging lemma",
which also ought to serve as the reading of the context typing judgment.

#lemma[Evaluation context plugging][
  If $Gamma tack cal(E) : A bang E => B bang F tack.l Gamma°$
  and $Gamma, Gamma° tack M: A bang E$,
  then $Gamma tack cal(E)[M]: B bang F$.
] <aesimple-eplug>

We also have a decomposition lemma:

#lemma[Evaluation context decomposition][
  If $Gamma tack cal(E)[M]: B bang G$,
  then there exist some $A$, $Gamma°$, $E$, and $F subset.eq.sq G$ such that
  $Gamma tack cal(E): A bang E => B bang F tack.l Gamma°$
  and $Gamma, Gamma° tack M: A bang E$.
] <aesimple-edecomp>

From these rules, we can derive more specific typing judgments
for more specific contexts.
For promise contexts, we have the following:

#lemma[Promise context typing][
  If $Gamma tack cal(P) : A bang E => B bang F tack.l Gamma°$,
  then $A equiv B$ and $E subset.eq.sq F$.
]

We thus write $Gamma tack cal(P) : E tack.l Gamma°$
to abbreviate $Gamma tack cal(P) : A bang F => A bang E tack.l Gamma°$.
We have the expected decomposition
and plugging lemmas as corollaries of
@aesimple-edecomp and @aesimple-eplug, respectively:

#lemma[Promise context decomposition][
  If $Gamma tack cal(P)[M]: A bang F$,
  then there exist some $Gamma°$ and $E subset.eq.sq F$ such that
  $Gamma tack cal(P): E tack.l Gamma°$
  and $Gamma, Gamma° tack M: A bang F$.
] <aesimple-pdecomp>

#lemma[Promise context plugging][
  If $Gamma tack cal(P) : E tack.l Gamma°$
  and $Gamma, Gamma° tack M: A bang F$
  and $E subset.eq.sq F$,
  then $Gamma tack cal(P)[M]: A bang F$.
] <aesimple-pplug>

We have similar lemmas for pure contexts:
#lemma[Pure context typing][
  If $Gamma tack cal(F) : A bang E => B bang F tack.l Gamma°$,
  then $Gamma° equiv emptyset$ and $E subset.eq.sq F$.
]

We write $Gamma tack cal(F): A => B bang E$
to abbreviate $Gamma tack cal(F) : A bang F => B bang E tack.l emptyset$.

#lemma[Pure context decomposition][
  If $Gamma tack cal(F)[M]: B bang F$,
  then there exist some $A$ and $E subset.eq.sq F$ such that
  $Gamma tack cal(F): A => B bang F$
  and $Gamma tack M: A bang E$.
] <aesimple-fdecomp>

#lemma[Pure context plugging][
  If $Gamma tack cal(F): A => B bang F$
  and $Gamma tack M: A bang E$
  and $E subset.eq.sq F$,
  then $Gamma tack cal(F)[M]: B bang F$.
] <aesimple-fplug>

*Preservation*.
We are now ready to state and prove preservation:

#theorem[Preservation][
  If $Gamma tack M : A bang E$ and $M ~> N$, then $Gamma tack N : A bang E$.
] <aesimple-prez>

#proof[
  By induction on the derivation of $M ~> N$, as usual.

  #case[$cal(E)[M] ~> cal(E)[N]$][
    - We are given (1) that $M ~> N$.
    - By @aesimple-edecomp (decomposition) on the typing premise,
      we have some $B$, $F$, and $Gamma°$ such that
      (2) $Gamma tack cal(E): B bang F => A bang E tack.l Gamma°$,
      and (3) $Gamma, Gamma° tack M: B bang F$
    - By inductive hypothesis on (1) and (3),
      we get (4) that $Gamma, Gamma° tack N: B bang F$.
    - By @aesimple-eplug (plugging) on (2) and (4),
      we get that $Gamma tack cal(E)[N]: A bang E$
      and we are done.
  ]

  #case[$elet(x, cal(P)[punct("val") V], M) ~> cal(P)[M[V\/x]]$][
    We start with the following,
    using @aesimple-inv (inversion)
    and @aesimple-pdecomp (decomposition),
    and with some $F, G$ such that $G subset.eq.sq F subset.eq.sq E$:
    #align(center, rule-set(
      prooftree(
        rule(
          name: [@aesimple-inv[](b)],
          rule(
            name: [@aesimple-pdecomp[]],
            rule($(1)$, $Gamma tack cal(P): G tack.l Gamma°$),
            rule(
              name: [@aesimple-inv[](a)],
              rule($(2)$, $Gamma, Gamma° tack V: A$),
              $Gamma, Gamma° tack punct("val") V: A bang F$
            ),
            $Gamma tack cal(P)[punct("val") V] : A bang F$
          ),
          rule($(3)$, $Gamma, x: A tack M : B bang F$),
          $Gamma tack elet(x, cal(P)[punct("val") V], M) : B bang E$
        )
      )
    ))
    - By substitution & weakening on (2) and (3),
      we get (4) that
      $Gamma, Gamma° tack M[V\/x]: B bang F$.
    - By @aesimple-pplug (plugging) on (1) and (4)
      and the fact that $G subset.eq.sq F$,
      we get (5) that $Gamma tack cal(P)[M[V\/x]]: B bang F$.
    - We conclude via the fact that $F subset.eq.sq E$:
      #align(center, prooftree(rule(
        name: smallcaps[TC-Sub],
        rule($(5)$, $Gamma tack cal(P)[M[V\/x]]: B bang F$),
        $F subset.eq.sq E$,
        $Gamma tack cal(P)[M[V\/x]]: B bang E$
      )))
  ]

  #case[$(lambda x.M) med V ~> M[V\/x]$][
    We start with the following, using @aesimple-inv(c) (app-inversion):
    #align(center, rule-set(
      prooftree(
        rule(
          name: smallcaps[@aesimple-inv[](c)],
          rule(
            name: smallcaps[TV-Lam],
            rule($(1)$, $Gamma, x : B tack M: A bang F$),
            pad(top: 0.3em)[$Gamma tack lambda x.M: B ->^F A$]
          ),
          rule($(2)$, $Gamma tack V : B$),
          rule($(3)$, $F subset.eq.sq E$),
          $Gamma tack (lambda x.M) med V: A bang E$
        )
      )
    ))
    - By substitution on (1) and (2), we get (4) $Gamma tack M[V\/x]: A bang F$.
    - We conclude as follows:
      #align(center, prooftree(rule(
        name: smallcaps[TC-Sub],
        rule($(4)$, $Gamma tack M[V\/x]: B bang F$),
        rule($(3)$, $F subset.eq.sq E$),
        $Gamma tack cal(P)[M[V\/x]]: B bang E$
      )))
  ]

  #case[$punct("await now") V ~> punct("val") V$][
    We start with the derivation on the left
    and conclude on the right:

    #align(center, rule-set(
      prooftree(
        rule(
          name: [@aesimple-inv[](d)],
          rule(
            name: smallcaps[TV-Now],
            rule($(1)$, $Gamma tack V : A$),
            $Gamma tack punct("now") V: circle A$
          ),
          $Gamma tack punct("await now") V: A bang E$
        )
      ),
      onerule(
        name: "TC-Val",
        rule(name: $(1)$, $Gamma tack V: A$),
        $Gamma tack punct("val") V : A bang E$
      )
    ))
  ]

  #case[$einter("op", V, cal(F)[eprom("op", x, M, p, N)])$\ $
  ~>elet(p, M[V\/x], einter("op", V, cal(F)[N]))$][
    We start with the following:

    $
      (1) F union.sq G subset.eq.sq E quad (2) E' subset.eq.sq F, sans("op"): G
      quad (3) F' subset.eq.sq E'
    $

    #align(center, rule-set(
      prooftree(
        rule(
          name: [@aesimple-inv[](f)],
          rule($(4)$, $Gamma, x: Sigma[sans("op")] tack
            M: circle C bang F'[sans("op")]$),
          rule($(5)$, $Gamma, p: circle C tack N: B bang F'$),
          $(3)$,
          $(6) quad Gamma tack eprom("op", x, M, p, N):
          B bang E'$
        )
      ),
      prooftree(
        rule(
          name: [@aesimple-inv[](e)],
          rule($(7)$, $Gamma tack V: Sigma[sans("op")]$),
          rule(
            name: [@aesimple-fdecomp[]],
            rule($(8)$, $Gamma tack cal(F): B => A bang F, sans("op"): G$),
            $(6)$,
            $(2)$,
            $Gamma tack cal(F)[eprom("op", x, M, p, N)]:
              A bang F, sans("op"): G$
          ),
          $(1)$,
          $Gamma tack einter("op", V, cal(F)[eprom("op", x, M, p, N)]):
          A bang E$
        )
      )
    ))
    - By substitution on (4) and (7),
      we have (9) $Gamma tack M[V\/x]: circle C bang F'[sans("op")]$.
    - We want to apply @aesimple-fplug (plugging) to (5) and (8):
      - Weakening (8) gets us
        $Gamma, p: circle C tack cal(F): B => A bang F, sans("op"): G$.
      - (2) and (3) tell us that $F' subset.eq.sq F, sans("op"): G$.
      - We can now apply @aesimple-fplug to get (10) that
        $Gamma, p: circle C tack cal(F)[N]: A bang F, sans("op"): G$.
    - Weakening (7) gives us (11) that
      $Gamma, p: circle C tack V: Sigma[sans("op")]$.
    - By (2), (3), and various properties of $subset.eq.sq$,
      we have (12) $F'[sans("op")] subset.eq.sq F union.sq G$.
    - We derive the conclusion as follows:
    #align(center, rule-set(
      prooftree(
        rule(
          name: smallcaps[TC-Inter],
          rule(
            name: $(11)$,
            $Gamma, p: circle C tack V: Sigma[sans("op")]$
          ),
          rule(
            name: $(10)$,
            $Gamma, p: circle C tack cal(F)[N] : A bang F, sans("op"): G$
          ),
          $(13) quad Gamma, p: circle C tack einter("op", V, cal(F)[N]):
          A bang F union.sq G$
        ),
      ),
      scale(90%, reflow: true,
        prooftree(
          rule(name: smallcaps[TC-Sub],
            rule(
              name: smallcaps[TC-Let],
              rule(
                name: smallcaps[TC-Sub],
                rule(
                  name: $(9)$,
                  $Gamma tack M[V\/x]: circle C bang F'[sans("op")]$
                ),
                rule(name: $(12)$, $F'[sans("op")] subset.eq.sq F union.sq G$),
                $Gamma tack M[V\/x]: circle C bang F union.sq G$
              ),
              $(13)$,
              $Gamma tack elet(p, M[V\/x], einter("op", V, cal(F)[N])):
              A bang F union.sq G$
            ),
            rule(name: $(1)$, $F union.sq G subset.eq.sq E$),
            $Gamma tack elet(p, M[V\/x], einter("op", V, cal(F)[N])):
            A bang E$
          )
        )
      )
    ))
  ]

  #case[$einter("op", V, cal(F)[eprom("op'", x, M, p, N)])$\ $
  ~>eprom("op'", x, M, p, einter("op", V, cal(F)[N]))$][
    We start with the following:

    $
      (1) F union.sq G subset.eq.sq E quad (2) E' subset.eq.sq F, sans("op"): G
      quad (3) F' subset.eq.sq E'
    $

    #align(center, rule-set(
      prooftree(
        rule(
          name: [@aesimple-inv[](f)],
          rule($(4)$, $Gamma, x: Sigma[sans("op'")] tack
            M: circle C bang F'[sans("op'")]$),
          rule($(5)$, $Gamma, p: circle C tack N: B bang F'$),
          $(3)$,
          $(6) quad Gamma tack eprom("op'", x, M, p, N):
          B bang E'$
        )
      ),
      prooftree(
        rule(
          name: [@aesimple-inv[](e)],
          rule($(7)$, $Gamma tack V: Sigma[sans("op")]$),
          rule(
            name: [@aesimple-fdecomp[]],
            rule($(8)$, $Gamma tack cal(F): B => A bang F, sans("op"): G$),
            $(6)$,
            $(2)$,
            $Gamma tack cal(F)[eprom("op'", x, M, p, N)]:
              A bang F, sans("op"): G$
          ),
          $(1)$,
          $Gamma tack einter("op", V, cal(F)[eprom("op'", x, M, p, N)]):
          A bang E$
        )
      )
    ))

    - We want to apply @aesimple-fplug (plugging) to (5) and (8):
      - Weakening (8) gets us
        $Gamma, p: circle C tack cal(F): B => A bang F, sans("op"): G$.
      - (2) and (3) tell us that $F' subset.eq.sq F, sans("op"): G$.
      - We can now apply @aesimple-fplug to get (9) that
        $Gamma, p: circle C tack cal(F)[N]: A bang F, sans("op"): G$.
    - By (2), (3), and various properties of $subset.eq.sq$, we have (10) that
      $F'[sans("op'")] subset.eq.sq (F union.sq G)[sans("op'")]$.
    - Weakening (7) gives us (11)
      $Gamma, p: circle C tack V: Sigma[sans("op")]$.
    - We derive the conclusion as follows:
    #align(center, rule-set(
      prooftree(
        rule(
          name: smallcaps[TC-Inter],
          rule(
            name: $(11)$,
            $Gamma, p: circle C tack V: Sigma[sans("op")]$
          ),
          rule(
            name: $(9)$,
            $Gamma, p: circle C tack cal(F)[N]: E, sans("op"): F$
          ),
          $(12) quad Gamma, p: circle C tack einter("op", V, cal(F)[N]):
            A bang E union.sq F$
        ),
      ),
      scale(82.5%, reflow: true,
        prooftree(
          rule(name: smallcaps[TC-Sub],
            rule(
              name: smallcaps[TC-Prom],
              rule(
                name: smallcaps[TC-Sub],
                rule(
                  name: $(4)$,
                  $Gamma, x: Sigma[sans("op'")] tack M: circle C bang
                  F'[sans("op'")]$
                ),
                rule(
                  name: $(10)$,
                  $F'[sans("op'")] subset.eq.sq (F union.sq G)[sans("op'")]$
                ),
                $Gamma, x: Sigma[sans("op'")] tack M: circle C bang
                  (F union.sq G)[sans("op'")]$
              ),
              $(12)$,
              $Gamma tack eprom("op'", x, M, p, einter("op", V, cal(F)[N])):
              A bang F union.sq G$
            ),
            rule(name: $(1)$, $F union.sq G subset.eq.sq E$),
            $Gamma tack eprom("op'", x, M, p, einter("op", V, cal(F)[N])):
            A bang E$
          )
        )
      )
    ))
  ]
]

=== Design Considerations <seq-consid>

*Promise Contexts*. The rule #smallcaps("E-Val") is non-standard
for an FGCBV system due to the presence of a promise context
$cal(P)$ around the value $V$.
In #smallcaps("E-Val"), we "lift" this context from the value
onto the continuation $M$.

To illustrate the careful design of this rule, we give two examples
of _incorrect_ rules. First consider the standard value rule:
$
  elet(x, punct("val") V, M)
  &arrow.squiggly
  M[V\/x] quad #smallcaps("E-Val")^*\
$

With this rule alone, the following computation will be blocked
until receiving an interrupt:
$
  elet(x, (eprom("op", x, M, p, punct("val") V)), N)
$
We consider this behavior incorrect since only $punct("await")$
should block: we want to continue with reducing $N$.
To circumvent this issue, we generalize our rule over an arbitrary
stack of promises $cal(P)$ (which reduces to the ordinary rule
when $cal(P) = [.]$, i.e. no promise handlers are installed).

Now consider a second alternative which implements this fix:

$
  elet(x, cal("P")[punct("val") V], M)
  &arrow.squiggly
  M[V\/x] quad #smallcaps("E-Val")^(**)\
$

By _discarding_ the promise context $cal("P")$, we plainly introduce scoping errors, as in the following example:

$
  elet(x, (eprom("op", x, M, p, punct("val") p)), N)
  arrow.squiggly
  N[p\/x]
$

Even if the left-hand side is closed, the reduction has $p$ free,
since we have thrown away its binder. We therefore must _maintain_
any promise handlers in the continuation, since the let-bound value
may reference their (promise-bound) variables.

This leads us to the proper rule #smallcaps("E-Val"), whereby the previous example term reduces as follows
(choosing $cal(P) = eprom("op", x, M, p, [.])$):

$
  elet(x, (eprom("op", x, M, p, punct("val") p)), N)
  arrow.squiggly
  eprom("op", x, M, p, N[p\/x])
$

*Let-Algebraicity.* The "bubbling" in Ahman and Pretnar's system
primarily stems from the following "let-algebraicity" step rule:
$
  elet(x, eprom("op", y, M, p, N_1), N_2)
  ~>
  eprom("op", y, M, p, elet(x, N_1, N_2))
$
We eliminate this via syntactic contexts in two key rules.
The first is the aforementioned #smallcaps[E-Val]:
they use the standard rule, where the first computation
must be _exactly_ $punct("val") V$.
One step via our rule is equivalent to some (possibly zero)
let-algebraicity steps, plus one of their #smallcaps[E-Val] steps.

The other significant change from Ahman and Pretnar's semantics to ours
is the presence of pure contexts $cal(F)$ in the promise rules
#smallcaps[E-Prom] and #smallcaps[E-Fwd].
Their versions require that the $punct("interrupt")$ and $punct("promise")$ are _directly_ "next to" each other.
Our #smallcaps[E-Prom] is equivalent to some (possibly zero)
let-algebraicity steps, plus one of their #smallcaps[E-Prom] steps,
and likewise for #smallcaps[E-Fwd].

In these two rules, we must restrict ourselves to abstracting over
only pure contexts. Otherwise, we risk breaking the properties
of the original system: namely, interrupts should not "pass" one another,
and similarly for promises.

Finally, our result forms are identical to Ahman and Pretnar's
_modulo let-algebraicity_. That is, a result in our system will take
some (possibly zero) let-algebraicity steps in Ahman and Pretnar's system,
and once it cannot reduce further,
it will be in Ahman and Pretnar's result form.

*Deep vs. Shallow.*
In #smallcaps("E-Prom"), we _propagate the interrupt_
further into the continuation $cal(F)[N]$,
following the design choice of Ahman and Pretnar.
They note that this behavior mirrors that
of standard _deep handlers_.
Like with handlers, we might consider an alternative "shallow" rule
which does not propagate the interrupt:

$
  &einter("op", V, cal(F)[eprom("op", x, M, p, N)])
  & #h(1em) #smallcaps("E-Prom")^* \
  &arrow.squiggly
  elet(p, M[V\/x], cal(F)[N]) \
$

We defer to later
a more detailed discussion of the situations in which
deep or shallow interrupts might be preferred.

_Sheep_ handlers are more natural in the setting with nontrivial
continuations (explained later),
but we can formulate them here given products,
roughly as follows:

$
  &einter("op", V, cal(F)[eprom("op", x, M, p, N)])
  & #h(1em) #smallcaps("E-Prom")^(**) \
  &arrow.squiggly
  elet((p, y), M[V\/x], einter("op", y, cal(F)[N])) \
$

*Subeffecting.* Subeffecting seems to be necessary to prove preservation.
(We certainly need some notion of union for our effect types,
and as previously mentioned, subeffecting follows quite naturally.)

We could have formulated our typing rules for trivial computations
#smallcaps[TC-Val] and #smallcaps[TC-Await] to have the empty effect,
and upcasted to an arbitrary effect via subeffecting.
We choose to immediately assign an arbitrary effect as a shortcut in our proofs.
(Of course, this arbitrary effect can be the empty effect,
so we lose no generality by doing so.)

*Modality Introduction.* In #smallcaps[TC-Prom],
we stipulate that promise handler clause bodies
(i.e. $M$ in $eprom("op", x, M, p, N)$) should have type $circle A$.
We could have simply made this type $A$ and moved the $circle$ to
the semantics, as follows:

#align(center, rule-set(onerule(
  name: "TC-Prom",
  $Gamma, x: Sigma[sans("op")] tack M: A bang E[sans("op")]$,
  $Gamma, p: circle A tack N: B bang E$,
  $Gamma tack eprom("op", x, M, p, N): B bang E$
)))
$
  &einter("op", V, cal(F)[eprom("op", x, M, p, N)])
  & #h(1em) #smallcaps("E-Prom")^* \
  &arrow.squiggly
  elet(y, M[V\/x], elet(p, punct("val now") y, einter("op", V, cal(F)[N]))) \
$

Although convenient in some cases, this loses some generality.
We can no longer directly return a promise variable (from a handler inside $M$),
as with $p$ in the following example:
$
  eprom("first", x, eprom("second", y, punct("val now") y, p, punct("val") p),
  q, N)
$
(Technically this is typeable, but $p$ will have type $circle circle A$
and will have to be awaited twice in $N$, which is annoying.)

*Implicit Subeffecting*.
It is often metatheoretically easier to have an explicit $punct("coerce") M$
term in our syntax to witness subeffecting. In this language, it is not as
straightforward for the following reasons:
- the $punct("coerce") M$ term pollutes our evaluation contexts;
  - if we _exclude_ $punct("coerce") M$ from evaluation contexts,
    then we certainly need to allow our preservation theorem
    to step to an arbitrary subeffect, a fact which is currently
    implicit in the type system (which I like more:
    better to have the mess in the proofs rather than the statements);
- it is not obvious whether we should include $punct("coerce")$
  in our promise contexts and/or pure contexts;
  - and if the answer is "we should", then the metatheory for those
    gets polluted as well;
- the $punct("coerce")$ term also pollutes our value forms
  and blocking judgments, slightly impeding our metatheory for progress:
  - if we take the obvious rule $punct("coerce val") V ~> punct("val") V$,
    then we cannot discard $punct("coerce")$ at values of form
    $cal(P)[punct("val") V]$, and
  - how exactly to account for values of this form in the semantics
    is not obvious.
I highly suspect there are solutions to all the above issues,
but taken together, this means there is no "standard" elaboration
from an implicit-coercion semantics to an explicit-coercion semantics.
We want this elaboration to be standard, since otherwise we would need
to compare metatheories between the two languages,
which defeats my goal of avoiding doing implicit-coercion metatheory.

== Extended Handlers <aehext>

We consider the extension of $lambda_æ$ with
_stateful_ and _reinstallable_ interrupt handlers.
To avoid repetition, we only discuss
the changes made to the language of @lambda-ae-simply.

=== Promise Handlers

We extend the form of promise handlers to the following:
$
  epromst("op", x med r med s, M, V, p, N)
$
Handling now binds two additional variables in $M$.
We can _reinstall_ the promise handler via $r$,
and $s$ represents the _state_ of the handler.
The initial state is given by $V$.

(We also extend the grammar of evaluation and promise contexts
accordingly.)

The semantics for handling a promise is extended to bind these
two additional variables:

$
  &einter("op", V, cal(F)[epromst("op", x med r med s, M, W, p, N)]) \
  ~>
  &elet(p, M[V\/x, V_r\/r, W\/s], einter("op", V, cal(F)[N])) \
  &(V_r eq.delta lambda y.epromst("op", x med r med s, M, y, p, punct("val") p))
$

The reinstaller $r$ is realized as a function which takes an updated state value as argument, recreates the original promise handler
with the new state, and returns the corresponding promise variable.
The _current_ state value $W$ is simply bound to $s$ in $M$.

We can type these extended handlers via the following rule:

#align(center, rule-set(onerule(
  name: "E-PromRS",
  $Gamma tack V: A$,
  $E' subset.eq.sq E[sans("op")]$,
  $Gamma, x: Sigma[sans("op")],
  r: A -->^(sans("op"): E') circle C, s: A tack
  M: circle C bang E'$,
  $Gamma, p: circle C tack N: B bang E$,
  $Gamma tack epromst("op", x med r med s, M, V, p, N):
  B bang E$
)))

We require an explicit appeal to subeffecting in the rule to prove preservation
because, as Ahman and Pretnar point out, the effect $E'$ will appear
covariantly _and_ contravariantly in a derivation for $M$, and so
cannot simply be increased by rule #smallcaps[TC-Sub].

=== Recursive Types <aehext-rec>

Consider the handler (with trivial state) which always reinstalls itself:
$
  eprom("op", x med r, r (), p, N)
$
This should have the effect type
$[sans("op") mapsto [sans("op") mapsto [sans("op") mapsto ...]]]$,
ad infinitum.

Ahman and Pretnar model these infinite
effect types via the greatest fixed point of a set functor.
To work in a DSL of effect types, we must explicitly
consider recursion in our language. We want to write the above type as
$mu X . [sans("op") mapsto X]$.

We redefine our effect types as follows.

$
  E &::= {rho} | X | mu X . {rho} \
  rho &::= emptyset | rho, sans("op"): E \
  X &in sans("EVar")
$

Rows $rho$ are inductively defined records of effects, as before.
Effects can be literal rows ${rho}$, but we may also introduce recursion
via $mu X. {rho}$ or use effect variables $X$
as usual for recursive types.

We forbid _non-contractive_ types of form e.g. $mu X . X$
by syntactically stipulating that the continuation-effect $E$ of $mu X. E$
should be a row, which is our only structure.
Well-formed effects simply have no free variables, defined as expected.

*Operations on Effects.*
For the purposes of our operations $union.sq$ and $subset.eq.sq$
on effect types, we take an _equirecursive_ approach,
i.e. $mu X.{rho}$ is equal to
${rho}[mu X. {rho}\/X]$. (Substitution is standard.)

We start with subeffecting, as it is the most "standard".
(This problem is isomorphic to the problem of record
subtyping with recursive types.)
We define the notion of _effect simulations_.

Let $sans("Eff")$ be the set of all well-formed effect types given
by the above grammar.
Define $"unfold": sans("Eff") -> sans("Eff")$ as follows:
$
  "unfold"(mu X . {rho}) &= {rho}[(mu X . {rho})\/X] \
  "unfold"({rho}) &= {rho}
$

#definition[Effect simulation][
  A relation $R subset.eq sans("Eff") times sans("Eff")$
  is an _effect simulation_ if, whenever $(E, F) in R$, then
  $"unfold"(E) = {rho_1}$ and $"unfold"(F) = {rho_2}$, and
  for all $sans("op") in sans("dom")(rho_1)$,
  we have $(rho_1[sans("op")], rho_2[sans("op")]) in R$.
]

#definition[Subeffecting][
  Let $subset.eq.sq$ be the union of all effect simulations.
  Equivalently, say $E subset.eq.sq F$ (read "$E$ is a subeffect of $F$")
  if there exists _some_ effect simulation $R$ with $(E, F) in R$.
]

$subset.eq.sq$ is a _preorder_, but not a _partial order_.
In particular, $subset.eq.sq$
is not antisymmetric: for instance,
$E = mu X. {sans("op"): X}$ and its unfolding
$F = {sans("op"): mu X. {sans("op"): X}}$ are not syntactically equal,
but $E subset.eq.sq F$ and $F subset.eq.sq E$.

We define _bisimulation_ $E approx F$ to hold
when $E subset.eq.sq F$ and $F subset.eq.sq E$.
($subset.eq.sq$ is then a partial order up to $approx$.)

We can now proceed to a similarly coinductive characterization of _joins_:

#definition[Join bisimulation][
  A relation $R subset.eq sans("Eff") times sans("Eff") times sans("Eff")$
  is a _join bisimulation_ if, whenever $(E, F, G) in R$, then:
  - $"unfold"(E) = {rho_1}$ and $"unfold"(F) = {rho_2}$ and
    $"unfold"(G) = {rho_3}$,
  - for all $sans("op") in sans("dom")(rho_1) inter sans("dom")(rho_2)$,
    we have $(rho_1[sans("op")], rho_2[sans("op")], rho_3[sans("op")]) in R$,
  - for all $sans("op") in sans("dom")(rho_1) \\ sans("dom")(rho_2)$,
    we have $rho_1[sans("op")] approx rho_3[sans("op")]$, and
  - for all $sans("op") in sans("dom")(rho_2) \\ sans("dom")(rho_1)$,
    we have $rho_2[sans("op")] approx rho_3[sans("op")]$.
]

#definition[Joins][
  Let $union.sq$ be the union of all join bisimulations.
  Equivalently, say $E union.sq F = G$
  if there exists _some_ join bisimulation $R$ with $(E, F, G) in R$.
]

We write $E union.sq F$ to abbreviate some
$G$ for which $E union.sq F = G$.
We justify this notation via the following lemma:

#lemma[Join functionality up to $approx$][
  If $E union.sq F = G_1$ and $E union.sq F = G_2$,
  then $G_1 approx G_2$.
]

We retain a semblance of the _join-semilattice_ structure of before:

#lemma[
  $angle(sans("Eff")\, union.sq)$
  is a _join-semilattice up to_ $approx$.
  More specifically, we have:
  - Associativity:
    $(E union.sq F) union.sq G approx E union.sq (F union.sq G)$.
  - Commutativity:
    $E union.sq F approx F union.sq E$.
  - Idempotency:
    $E union.sq E approx E$.
]

All of these developments can be given an algorithm
(following Gay & Hole, in the Pierce/Sangiorgi style)
and proved sound and complete. I do not dwell on this for now.
#margin-note[might be good to do for an "implementation" paper?]

=== Metatheory

*Type Safety.*
None of our lemmas change significantly from @aesimple-meta.
(Notably, this includes our context-typing judgments/lemmas.)
We explicate how the extensions change our proofs
of progress and preservation:

#theorem[Progress][
  If $Gamma° tack M : A bang E$, then either $M ~> N$,
  $M equiv cal(P)[punct("val") V]$,
  or $sans("dom")(Gamma°) "blocks" M$.
]

#proof[
  We only work through the cases
  which involve the extended promise handlers;
  the rest are identical to @aesimple-prog.

  #case[TC-PromRS][
    We start with the following:
    #align(center, rule-set(prooftree(
      rule(
        name: smallcaps[E-PromRS],
        $...$,
        rule($(1)$, $Gamma, p: circle C tack N: B bang E$),
        $Gamma tack epromst("op", x med r med s, M, V, p, N):
        B bang E$
      )
    )))
    By inductive hypothesis on (1), we have three subcases:

    #subcase[$N ~> N'$][
      We rederive a step via context
      $cal(E) = epromst("op", x med r med s, M, V, p, [.])$ as follows:
      #align(center, rule-set(onerule(
        name: "E-Ctx",
        $N ~> N'$,
        $epromst("op", x med r med s, M, V, p, N)
        ~> epromst("op", x med r med s, M, V, p, N')$
      )))
    ]

    #subcase[$N equiv cal(P)'[punct("val") V]$][
      Choose our $cal(P)=epromst("op", x med r med s, M, V, p, cal(P)')$.
      Our term is therefore a responsive value,
      of form $cal(P)[punct("val") V]$.
    ]

    #subcase[$sans("dom") Gamma°, p  "blocks" N$][
      We derive that the overall term is still blocked as follows:

      #align(center, rule-set(onerule(
        name: "B-Prom",
        $sans("dom") Gamma°, p "blocks" N$,
        $sans("dom") Gamma° "blocks"
        epromst("op", x med r med s, M, V, p, N)$
      )))

    ]
  ]

  #case[TC-Inter][
    We have
    #align(center, rule-set(prooftree(
      rule(
        name: smallcaps[TC-Inter],
        $Gamma° tack V: Sigma[sans("op")]$,
        rule($(1)$, $Gamma° tack M: A bang E, sans("op"): F$),
        $Gamma° tack einter("op", V, M): A bang E union.sq F$
      )
    )))
    By inductive hypothesis on (1), we have three subcases:

    #subcase[$M ~> N$][
      We rederive a step via evaluation context
      $einter("op", V, [.])$ as follows:
      #align(center, rule-set(onerule(
        name: "E-Ctx",
        $M ~> N$,
        $einter("op", V, M) ~> einter("op", V, N)$
      )))
    ]

    #subcase[$M equiv cal(P)[punct("val") W]$][
      We further subcase on the structure of $cal(P)$:
      #subcase[$[.]$][
        Rule #smallcaps[E-Disc] gives us
        $einter("op", V, punct("val") W) ~> punct("val") W$.
      ]
      #subcase[$epromst("op'", x, N, V', p, cal(P))$][
        If $sans("op") = sans("op'")$, then
        rule #smallcaps[E-Prom] gives us a step
        (for an elided substitution $gamma$):
        $
          &einter("op", V, epromst("op", x, N, V', p, cal(P)[punct("val") W])) \
          ~>& elet(p, N[gamma], einter("op", V, cal(P)[punct("val") W]))
        $
        If $sans("op") eq.not sans("op'")$, then
        rule #smallcaps[E-Fwd] also gives us a step:

        $
          &einter("op", V, epromst("op'", x, N, V', p, cal(P)[punct("val") V])) \
          ~>& epromst("op'", x, N, V', p, einter("op", V, cal(P)[punct("val") V]))
        $
      ]
    ]

    #subcase[$sans("dom") Gamma° "blocks" M$][
      By @aesimple-blockdecomp (blocking decomposition),
      we have that $M equiv cal(F)[N]$ with two further
      subcases on $N$:
      #subcase[$N equiv epromst("op'", x, M', W, p, N')$][
        If $sans("op") = sans("op'")$, then
        rule #smallcaps[E-Prom] gives us the following
        (for an elided substitution $gamma$):
        $
          &einter("op", V, cal(F)[epromst("op", x, M', W, p, N')]) \
          ~>& elet(p, M'[gamma], einter("op", V, cal(F)[N']))
        $
        If $sans("op") eq.not sans("op'")$, then
        rule #smallcaps[E-Fwd] gives us:
        $
          &einter("op", V, cal(F)[epromst("op'", x, M', W, p, N')]) \
          ~>& epromst("op'", x, M', W, p, einter("op", V, cal(F)[N']))
        $
      ]

      #subcase[$p hourglass N$ for $p in sans("dom") Gamma°$][
        By @aesimple-waitcomp (waiting composition),
        we have $p hourglass cal(F)[N]$.
        We conclude the computation is blocked:
        #align(center, rule-set(prooftree(
          rule(
            name: smallcaps[B-Inter],
            rule(
              name: smallcaps[B-Wait],
              $p in sans("dom") Gamma°$,
              $p hourglass cal(F)[N]$,
              $sans("dom") Gamma° "blocks" cal(F)[N]$
            ),
            $sans("dom") Gamma° "blocks" einter("op", V, cal(F)[N])$
          )
        )))
      ]
    ]
    Thus, in any subcase, the computation either steps
    or is blocked.
  ]
]

More interesting are the alterations to preservation:

#theorem[Preservation][
  If $Gamma tack M : A bang E$ and $M ~> N$, then $Gamma tack N : A bang E$.
]

#proof[
  Again, we work through only those cases which involve our extended
  promise handlers: the rest are identical to @aesimple-prez.
  Throughout, we implicitly appeal to a modified inversion lemma which
  accounts for subeffecting.

  #case[$einter("op", V, cal(F)[
    epromst("op", x med r med s, M, W, p, N)])$\ $
  ~>elet(p, M[V\/x, V_r\/r, W\/s], einter("op", V, cal(F)[N]))$\
    (#text(features: (smcp: 0))[where]
    $V_r = (lambda y.
      epromst("op", x med r med s, M, y, p, punct("val") p))$][
    We start with the following:

    $
      (1) F union.sq G subset.eq.sq E
      quad (2) E' subset.eq.sq F, sans("op"): G
      quad (3) F' subset.eq.sq E'
      quad (4) G' subset.eq.sq F'[sans("op")]\
      (5) Gamma, x: Sigma[sans("op")],
      r: S -->^(sans("op"): G') circle C, s: S tack M: circle C bang G'
    $

    #align(center, rule-set(
      prooftree(
        rule(
          name: smallcaps[TC-PromRS],
          rule($(6)$, $Gamma tack W: S$),
          $(3)-(5)$,
          rule($(7)$, $Gamma, p: circle C tack N: B bang F'$),
          $(8) quad Gamma tack epromst("op", x med r med s, M, W, p, N):
          B bang E'$
        )
      ),
      scale(90%, reflow: true,
        prooftree(
          rule(
            name: smallcaps[TC-Inter],
            rule($(9)$, $Gamma tack V: Sigma[sans("op")]$),
            rule(
              name: [@aesimple-fdecomp[]],
              rule($(10)$, $Gamma tack cal(F): B => A bang F, sans("op"): G$),
              $(8)$,
              $(2)$,
              $Gamma tack cal(F)[epromst("op", x med r med s, M, W, p, N)]:
                A bang F, sans("op"): G$
            ),
            $(1)$,
            $Gamma tack einter("op", V,
              cal(F)[epromst("op", x med r med s, M, W, p, N)]):
            A bang E$
          )
        )
      )
    ))
    - We first derive the type of $V_r$ as follows:
    #align(center, scale(85%, reflow: true,
      prooftree(
        rule(name: smallcaps[TV-Lam],
          rule(name: smallcaps[TV-PromRS],
            rule(name: smallcaps[TV-Var],
              $Gamma, y: S tack y: S$
            ),
            $sans("op"): G' subset.eq.sq sans("op"): G'$,
            $(5)$,
            rule(name: smallcaps[TC-Val],
              rule(name: smallcaps[TV-Var],
                $Gamma, y: S, p: circle C tack p: circle C$
              ),
              $Gamma, y: S, p: circle C tack punct("val") p:
              circle C bang sans("op"): G'$
            ),
            $Gamma, y: S tack
            epromst("op", x med r med s, M, y, p, punct("val") p):
            circle C bang sans("op"): G'$
          ),
          pad(top: 0.4em)[
            $(11) quad Gamma tack V_r: S ->^(sans("op"): G') circle C$
          ]
        )
      )
    ))
    - By substitution on (5) using (6), (9), and (11),
      we have (12) $Gamma tack M[V\/x, V_r\/r, W\/s]: circle C bang G'$.
    - By @aesimple-fplug (plugging) on (7) and (10),
      we get (13)
      $Gamma, p: circle C tack cal(F)[N]: A bang F, sans("op"): G$.
    - Weakening (9) gives us (14)
      $Gamma, p: circle C tack V: Sigma[sans("op")]$.
    - From (2)-(4) and various properties of $subset.eq.sq$ and $union.sq$,
      we get that $G' subset.eq.sq G subset.eq.sq F union.sq G$.
    - We derive the conclusion as follows:
    #align(center, rule-set(
      prooftree(
        rule(
          name: smallcaps[TC-Inter],
          rule(
            name: $(11)$,
            $Gamma, p: circle C tack V: Sigma[sans("op")]$
          ),
          rule(
            name: $(10)$,
            $Gamma, p: circle C tack cal(F)[N] : A bang F, sans("op"): G$
          ),
          $(13) quad Gamma, p: circle C tack einter("op", V, cal(F)[N]):
          A bang F union.sq G$
        ),
      ),
      scale(85%, reflow: true,
        prooftree(
          rule(name: smallcaps[TC-Sub],
            rule(
              name: smallcaps[TC-Let],
              rule(
                name: smallcaps[TC-Sub],
                rule(
                  name: $(9)$,
                  $Gamma tack M[V\/x,V_r\/r,W\/s]: circle C bang G'$
                ),
                rule(name: $(12)$, $G' subset.eq.sq F union.sq G$),
                $Gamma tack M[V\/x]: circle C bang F union.sq G$
              ),
              $(13)$,
              $Gamma tack elet(p, M[V\/x, V_r\/r, W\/s],
              einter("op", V, cal(F)[N])):
              A bang F union.sq G$
            ),
            $(1)$,
            $Gamma tack elet(p, M[V\/x, V_r\/r, W\/s],
            einter("op", V, cal(F)[N])):
            A bang E$
          )
        )
      )
    ))
  ]

  #case[$einter("op", V, cal(F)[epromst("op'", x, M, W, p, N)])$\ $
  ~>epromst("op'", x, M, W, p, einter("op", V, cal(F)[N]))$][
    We start with the following:

    $
      (1) F union.sq G subset.eq.sq E
      quad (2) E' subset.eq.sq F, sans("op"): G
      quad (3) F' subset.eq.sq E'
      quad (4) G' subset.eq.sq F'[sans("op'")]\
      (5) Gamma, x: Sigma[sans("op'")],
      r: S -->^(sans("op'"): G') circle C, s: S tack M: circle C bang G'
    $

    #align(center, rule-set(
      prooftree(
        rule(
          name: smallcaps[TC-PromRS],
          rule($(6)$, $Gamma tack W: S$),
          $(3)-(5)$,
          rule($(7)$, $Gamma, p: circle C tack N: B bang F'$),
          $(8) quad Gamma tack epromst("op'", x med r med s, M, W, p, N):
          B bang E'$
        )
      ),
      scale(90%, reflow: true,
        prooftree(
          rule(
            name: smallcaps[TC-Inter],
            rule($(9)$, $Gamma tack V: Sigma[sans("op")]$),
            rule(
              name: [@aesimple-fdecomp[]],
              rule($(10)$, $Gamma tack cal(F): B => A bang F, sans("op"): G$),
              $(8)$,
              $(2)$,
              $Gamma tack cal(F)[epromst("op'", x med r med s, M, W, p, N)]:
                A bang F, sans("op"): G$
            ),
            $(1)$,
            $Gamma tack einter("op", V,
              cal(F)[epromst("op'", x med r med s, M, W, p, N)]):
            A bang E$
          )
        )
      )
    ))
    - By @aesimple-fplug (plugging) on (7) and (10),
      alongside weakening on (10),
      we obtain (11) that
      $Gamma, p: circle C tack cal(F)[N]: A bang F, sans("op"): G$.
    - From (2)-(4) and various properties of $subset.eq.sq$ and $union.sq$,
      we get (12) that
      $G' subset.eq.sq F[sans("op'")] subset.eq.sq (F union.sq G)[sans("op'")]$.
    - Weakening (9) gives us (13)
      $Gamma, p: circle C tack V: Sigma[sans("op")]$.
    - We derive the conclusion as follows:
    #align(center, rule-set(
      prooftree(
        rule(
          name: smallcaps[TC-Inter],
          rule(
            name: $(13)$,
            $Gamma, p: circle C tack V: Sigma[sans("op")]$
          ),
          rule(
            name: $(11)$,
            $Gamma, p: circle C tack cal(F)[N]: F, sans("op"): G$
          ),
          $(14) quad Gamma, p: circle C tack einter("op", V, cal(F)[N]):
            A bang F union.sq G$
        ),
      ),
      scale(90%, reflow: true,
        prooftree(
          rule(
            name: smallcaps[TC-Sub],
            $(1)$,
            rule(
              name: smallcaps[TC-PromRS],
              $(5)$,
              $(6)$,
              rule(name: $(13)$,
                $G' subset.eq.sq (F union.sq G)[sans("op'")] $
              ),
              $(14)$,
              $Gamma tack
              epromst("op'", x med r med s, M, W, p, einter("op", V, cal(F)[N])):
              A bang F union.sq G$
            ),
            $Gamma tack
            epromst("op'", x med r med s, M, W, p, einter("op", V, cal(F)[N])):
            A bang E$
          )
        )
      )
    ))
  ]
]

== Effect Semantics

A question from @aehext-rec lingers: how do we know our
subeffecting relationship is "correct"?

Our proof of type safety does nothing to demonstrate its correctness.
We could have used any relation (including the universal relation)
in place of our $subset.eq.sq$ to prove preservation,
and effect types (unlike term types) play no role in proving progress.

Ahman and Pretnar's work also gives us no hints in this direction.
Their effect annotations do not _do anything_, so to speak.

We therefore pursue a _semantic notion of effect types_,
and we seek to show that our syntactic characterization
is sound with respect to this semantic notion.

=== Why is this necessary?

For a typical effect handler calculus, this issue
poses no real challenge. A typical progress theorem goes:
#margin-note[
  point to syntax explanation
]

#theorem[
  If $emptyset tack M : A bang E$, then either
  $M ~> N$, $M equiv punct("val") V$,
  or $M equiv cal(E)[punct("perform") sans("op")(V)]$
  for some $sans("op") in sans("dom")(E)$.
]

This final disjunctive clause gives us our "link" between
effect typing and semantics.
The typing rule for $punct("perform")$ will
_guarantee_ that $sans("op")$ is in the effect
type $E$, and an arbitrary subeffecting relationship
would violate this guarantee, prohibiting us
from proving progress.

A naive solution might attempt to associate operation labels
with their promise variables in the judgment $Psi "blocks" M$,
thus letting us compare those operation labels with our effect type.
Indeed, our judgment "$Psi "blocks" M$"
is analogous to the syntactic
form $cal(E)[punct("perform") sans("op")(V)]$,
but the link between blocking forms
and effect types is not as obvious.
Progress is defined on open terms
(with possible conclusion $sans("dom")(Gamma°) "blocks" M$),
and in principle, the free variables $p in sans("dom")(Gamma°)$
are bound by _external_ promise handlers,
about which our effect type need not say anything.

To illustrate this, consider the open term
$p: circle A tack punct("await") p: A bang E$,
which is clearly blocked by ${p}$.
Now ask: what interrupt must this computation receive
to be able to progress?
(_No_ interrupt will do the trick! And, in fact,
this should be obvious since $E$ can be any effect type,
including $emptyset$.)

This question never arises with standard effect handlers
because the operation label is guaranteed
to be local to the blocking site. When we decouple
the label and the blocking site, we run into issues.

At this stage, it is easiest to ask what our effect type
_should mean_. For standard effect handlers,
the effect type represents the set of unhandled operations:
if we are blocked at an operation $sans("op")$, we know that
$sans("op")$ is in the effect type.
(Conversely, and importantly, if the set is empty then
we will never get blocked at an operation.)

Analogously, our effect type should represent the set of
installed promise handlers, _or_ the set of operations which will
"interrupt" our computation.
(Our converse is that, if we have an empty effect type,
then our computation will not change in response to an interrupt.)
This notion is what we go on to define semantically,
and then we relate it back to our syntactic effect type.

=== Instrumented Operational Semantics

As a precursor to the bulk of the metatheory,
we define an _instrumented semantics_ for our language.
Our goal, in short, is to track specific interrupts
as they move through a computation.

*Syntax.*
We tag _all_ interrupts with binary "flags" $phi$:
$
  "Flag" phi ::=& natural | arrow.zigzag \
  "Computations" M ::=& ... | einter("op"^phi, V, M)
$

Flag $natural$ is the "default" or "internal" flag,
while $arrow.zigzag$ is the "distinguished" or "external" flag.
We extend the grammar of evaluation contexts $cal(E)$
in the obvious way to incorporate flagged interrupts.

We expect that _all_ interrupts in a user-level computation
have the $natural$ default flag.
This gives us the following translation $arrow.t trans(.)$,
from the standard syntax of @aehext to the
instrumented syntax:
$
  arrow.t trans(einter("op", V, M)) eq.delta
  einter("op"^natural, arrow.t trans(V), arrow.t trans(M))
$
and the homomorphic extension in all other cases.

The translation $arrow.b trans(.)$ from the instrumented syntax back to the
standard syntax consists in "flag erasure",
which is the homomorphic extension of:
$
  arrow.b trans(einter("op"^phi, V, M)) &eq.delta
  einter("op", arrow.b trans(V), arrow.b trans(M))
$

We have that $arrow.b trans(.)$ is a _left inverse_ of $arrow.t trans(.)$,
that is, $arrow.b trans(arrow.t trans(M)) = M$.

*Semantics.*
For brevity, we start with the handlers of @lambda-ae-simply,
although the same approach is applicable for
the extended handlers of @aehext.
We define a new _flag-instrumented_ step $~>^phi$
with three key changes from the original rules:

+ We extend the handling rule #smallcaps[E-Prom] to
  track the handled interrupt's flag.
  Specifically, we have:
  $
    &einter("op"^phi, V, cal(F)[
      eprom("op", x, M, p, N)]) \
    ~>^phi
    &elet(p, M[V\/x], einter("op"^phi, V, cal(F)[N]))
  $
  (This is the only possible "source" of a $arrow.zigzag$-step.)
+ Every "axiomatic" rule (aside from #smallcaps[E-Prom])
  receives the $natural$ flag.
  For instance, the application rule #smallcaps[E-App] becomes
  $(lambda x.M) med V ~>^natural M[V\/x]$.
+ The evaluation context rule #smallcaps[E-Ctx] is a congruence
  with respect to the flag, i.e. we have:
  #align(center, onerule(
    name: "E-Ctx",
    $M ~>^phi N$, pad(top: 0.3em)[$cal(E)[M] ~>^phi cal(E)[N]$]
  ))

This semantics is the same as our original, in the following sense:
#theorem[Semantic equivalence][
  - (Non-instrumented to instrumented.)
    If $M ~> N$, then $arrow.t trans(M) ~>^natural arrow.t trans(N)$.
  - (Instrumented to non-instrumented.)
    If $M ~>^phi N$, then $arrow.b trans(M) ~> arrow.b trans(N)$.
]<aeinstr-semeq>

=== Soundness of Effect Typing

We can now define what it means for a computation to
be "interruptable":

#definition[Semantic interruption.][
  Say $sans("op") arrow.zigzag M$,
  read "$sans("op")$ (semantically) interrupts $M$",
  iff there exists some step sequence
  $einter("op"^arrow.zigzag, V, arrow.t trans(M))
  attach(~>, t: natural, tr: *) N
  ~>^arrow.zigzag N'$.
]

Above, $M$ is a non-instrumented computation, which we instrument via
the $arrow.t trans(.)$ translation in the definition.

#definition[Semantic effect typing.][
  Call $theta={overline(sans("op"))}$ a _semantic effect type_.
  Say $theta arrow.zigzag M$ iff,
  for all $sans("op") in theta$,
  $sans("op") arrow.zigzag M$.
]

In other words, the set of operations which can change the behavior of $M$
is precisely its semantic effect type.
We crucially relate the syntactic effect type to the semantic one
via the following theorem:

#theorem[Effect soundness][
  If $Gamma tack M : A bang E$ and $theta arrow.zigzag M$,
  then $theta subset.eq sans("dom")(E)$.
]

#proof[
  Consider an arbitrary $sans("op") in theta$.
  We seek to show that $sans("op") in sans("dom")(E)$.

  By the semantic premise, we have that $sans("op") arrow.zigzag M$,
  i.e. $einter("op"^arrow.zigzag, V, arrow.t trans(M))
  attach(~>, t: natural, tr: *) M_1
  ~>^arrow.zigzag M_2$. We proceed by induction on the
  length $n$ of the step sequence $attach(~>, t: natural, tr: *)$.

  #case[$n=0$][
    We have that $einter("op"^arrow.zigzag, V, arrow.t trans(M))
      ~>^arrow.zigzag M'$.
    - By inspection of the rules which can yield $~>^arrow.zigzag$-steps,
      this step originates from #smallcaps[E-Ctx]
      or #smallcaps[E-Prom].
      - By definition of instrumentation, $arrow.t trans(M)$
        contains no $arrow.zigzag$ flags, so #smallcaps[E-Ctx] cannot apply
        and we must have a step from #smallcaps[E-Prom].
    - Therefore, $arrow.t trans(M) equiv
      cal(F)[eprom("op", x, N'_1, p, N'_2)]$.
    - It follows that $M equiv cal(F)[eprom("op", x, N_1, p, N_2)]$.
    - By the typing premise, we have the following:
      #align(center, scale(85%, reflow: true, prooftree(
        rule(
          name: [@aesimple-fdecomp[]],
          $Gamma tack cal(F): B => A bang E$,
          rule($(1)$, $F subset.eq.sq E$),
          rule(
            name: [@aesimple-inv[](f)],
            rule($(2)$, $G subset.eq.sq F$),
            rule($(3)$,
              $Gamma, x: Sigma[sans("op")]
              tack N_1: circle C bang G[sans("op")]$
            ),
            $Gamma, p: circle C tack N_2: B bang G$,
            $Gamma tack cal(F)[eprom("op", x, N_1, p, N_2)]: B bang F$
          ),
          $Gamma tack cal(F)[eprom("op", x, N_1, p, N_2)]: A bang E$
        )
      )))
    - $(3)$ tells us that $sans("op") in sans("dom")(G)$.
      By $(1)$ and $(2)$, we get that $sans("op") in sans("dom")(E)$
      and we are done.
  ]

  #case[$n > 0$][
    We have that
    $einter("op"^arrow.zigzag, V, arrow.t trans(M)) ~>^natural M_1
    attach(~>, t: natural, tr: *) M_2 ~>^arrow.zigzag M_3$.
    We case-analyze on the derivation of the single $~>^natural$ step;
    since the outermost construct is an $punct("interrupt")$,
    we consider only four possibilities:

    #subcase[#smallcaps[E-Prom]][
      Impossible. Since our interrupt is flagged with $arrow.zigzag$,
      rule #smallcaps[E-Prom] can only take a $arrow.zigzag$ step,
      which contradicts our assumption of a $~>^natural$ step.
    ]

    #subcase[#smallcaps[E-Disc]][
      Impossible. We get from #smallcaps[E-Disc] that
      $einter("op"^arrow.zigzag, V, punct("val") W) ~>^natural punct("val") W$,
      but $punct("val") W$ cannot step, which contradicts our assumption
      that $M_1 attach(~>, t: natural, tr: *) M_2 ~>^arrow.zigzag M_3$.
    ]

    #subcase[#smallcaps[E-Ctx]][
      We have:
      #align(center, prooftree(
        rule(
          rule($(1)$, $arrow.t trans(M) ~>^natural N$),
          $einter("op"^arrow.zigzag, V, arrow.t trans(M))
          ~>^natural
          einter("op"^arrow.zigzag, V, N)$
        )
      ))
      - By @aeinstr-semeq (semantic equivalence) on (1), we have (2) that
        $M ~> arrow.b trans(N)$.
      - By @aesimple-prez (preservation) on (2) and the typing premise,
        we have that $Gamma tack arrow.b trans(N): A bang E$.
      - By assumption, we have that $einter("op"^arrow.zigzag, V, N)
        attach(~>, t: natural, tr: *) M_2 ~>^arrow.zigzag M_3$.
        Then by inductive hypothesis, we have that $sans("op") in E$
        and we are done.
    ]

    #subcase[#smallcaps[E-Fwd]][
      We have that
      $
        &einter("op"^arrow.zigzag, V, cal(F)[eprom("op'", x, N'_1, p, N'_2)])\
        ~>^natural
        &eprom("op'", x, N'_1, p, einter("op"^arrow.zigzag, V, cal(F)[N'_2]))
      $
      - From the form of the left-hand side, we have $arrow.t trans(M) equiv
        cal(F)[eprom("op'", x, N'_1, p, N'_2)]$.
      - It follows that $M equiv cal(F)[eprom("op'", x, N_1, p, N_2)]$.
      - By the typing premise, we have the following:
        #align(center, scale(82.5%, reflow: true, prooftree(
          rule(
            name: [@aesimple-fdecomp[]],
            rule($(1)$, $Gamma tack cal(F): B => A bang E$),
            rule($(2)$, $F subset.eq.sq E$),
            rule(
              name: [@aesimple-inv[](f)],
              rule($(3)$, $G subset.eq.sq F$),
              $Gamma, x: Sigma[sans("op")]
              tack N_1: circle C bang G[sans("op")]$,
              rule($(4)$,
                $Gamma, p: circle C tack N_2: B bang G$,
              ),
              $Gamma tack cal(F)[eprom("op'", x, N_1, p, N_2)]: B bang F$
            ),
            $Gamma tack cal(F)[eprom("op'", x, N_1, p, N_2)]: A bang E$
          )
        )))
      - By @aesimple-fplug (plugging) on (1) and (4), noting that
        $G subset.eq.sq F subset.eq.sq E$ by (2) and (3), we have
        (5) $Gamma, p: circle C tack cal(F)[N_2]: A bang E$.
      - By analysis of the semantics, the only way the right-hand side can step
        is via #smallcaps[E-Ctx] with $cal(E)=eprom("op'", x, N'_1, p, [.])$,
        so to satisfy the assumption that
        $M_1 attach(~>, t: natural, tr: *) M_2 ~>^arrow.zigzag M_3$,
        we must have (6) $einter("op"^arrow.zigzag, V, cal(F)[N'_2])
          attach(~>, t: natural, tr: *) M_4 ~>^arrow.zigzag M_5
        $.
      - By inductive hypothesis on (5) and (6), we have
        $sans("op") in E$ and we are done.
    ]
  ]
]

// Sam Notes 17/11
// - where are shallow interrupts _needed_?
// - what are sheep interrupts?
// - fix outbound-asynchrony
// - implement pre-emptive concurrency (in e.g. OCaml EH)
// - cambria (jack)?
// - semantics for await
//   - bubble-in prompts
//   - explicit concurrency
// - combine effect-handlers with one special effect
//   (nondeterminism?)
//   - how do you get the interrupting behavior?
//   -

= Continuations <cont>

= Parallel Fragment <par>

= Asynchrony & Inbound Effects <inbound>

We study the languages and relationships in the following diagram,
where the arrows represent translations:

#align(center, diagram(
  node((0,0), $lambda^k_æ$),
  edge("<..>", [IoC]),
  node((3,0), $lambda^(arrow.t)_æ$),
  node((0,2), $lambda^+_"dc"$),
  edge("<..>", [IoC]),
  node((3,2), $lambda_"eff"$),
  edge((0, 2), (0, 0), "..>", [async]),
  edge((3, 2), (3, 0), "..>", [async], label-side: right),

  node(
    enclose: ((0, 0), (0, 3)),
    align(bottom)[Inbound],
    stroke: gray, inset: 1.75em, corner-radius: 3pt,
  ),
  node(
    enclose: ((3, 0), (3, 3)),
    align(bottom)[Outbound],
    stroke: gray, inset: 1.75em, corner-radius: 3pt,
  ),
))

*Languages.* We start with two previously-studied languages:
- $lambda^k_æ$ is the language of @cont: Ahman and Pretnar's
  $lambda_æ$ extended with continuations.
- $lambda_"eff"$ is a simple calculus of ordinary effect handlers.

To fill in the other corners of this diagram, we propose the following
two additional languages:
- $lambda^+_"dc"$ is a specific generalization of _delimited control_.
  More precisely, we start with Danvy and Filinski's `shift0`/`reset0`,
  and add (a) statically labeled `reset`s and (b) reset payloads.
- $lambda^(arrow.t)_æ$ is the asynchronous calculus of effect handlers.
  Performing an operation is non-blocking, and their results
  must be explicitly awaited.

*Translations: Asynchrony.*
Two of the translations (from $lambda^+_"dc"$ to $lambda^k_æ$,
and from $lambda_"eff"$ to $lambda^(arrow.t)_æ$)
merely introduce some notion of _asynchrony_ to their source languages.
In either case, some construct
(respectively, handling or performing an operation)
becomes _non-blocking_ by default,
and an $punct("await")$ construct is introduced
to explicitly block and retrieve the value of a non-blocking computation.

The asynchronous calculi are _more expressive_ than their synchronous
counterparts.
The diagram's arrows denote that there are
macro-translations from the synchronous calculi
to their asynchronous extensions, but not vice-versa.
(In an asynchronous calculus, we simulate a synchronous one
by immediately awaiting the result of a non-blocking construct.)

*Handler Terminology.*
We identify and distinguish two properties of handlers
which happen to coincide in standard effect handler calculi
(e.g. $lambda_"eff"$), but which we will use distinctly:
- Handlers _carry an additional computation_ $M$ as a subterm.
  When the handler "activates" (in an informal sense), $M$ is run.
- Handlers _delimit_ their continuation computation $N$.
  They endow this computation with extra semantic capabilites,
  and (specifically for deep handlers),
  insofar as they "move" through a computation,
  they move _inwards_.
We use the name "handler" to refer specifically to the _former_ property
above, that of computation-carrying.
We consider the semantics of handlers separately,
and qualify the names of such constructs appropriately.

We have an analogous distinction for effects/operations:
- Effects _carry a value_ as a subterm.
  When the operation "activates", this value is bound
  in some other computation.
- Effects _shift_ through their enclosing computation,
  i.e. they move _outwards_.
We likewise use the name "effect" to refer specifically
to the property of value-carrying,
and consider/qualify their semantics separately.

For an example of where these distinctions matter:
in Ahman and Pretnar's paper, they call their $punct("promise")$
constructs "interrupt handlers," but are careful to explain that
$punct("promise")$s "behave like algebraic _operation calls_."
Under our terminology, $punct("promise")$s would rightly be called
handlers.

*Outbound vs. Inbound.*
The distinction drawn above leaves the question:
how should we distinguish the semantic behavior of effects and handlers?
To do so, we qualify the effect behavior
as either _outbound_ or _inbound_. The handler behavior is implicitly
dual.

_Outbound_ effects behave like "standard" operations:
they bubble _outwards_ from inside a computation
to meet a delimiting handler.
_Inbound_ effects, conversely, behave like delimiters:
semantically, handlers bubble outwards to meet them.

In the diagram, the left-hand languages
(most notably $lambda^k_æ$) use inbound effects.
The right-hand languages (most notably $lambda_"eff"$)
use outbound effects.

*Inversion of Control.*
Inbound and outbound effects are _equally expressive_.
The diagram's arrows denote that there exist macro-translations
from an inbound calculus (synchronous or asynchronous)
to its outbound counterpart _and vice-versa_.
We refer to these translations as _inversions of control_ (IoC)
because they _invert_ whether the inbound or outbound construct
"gains control" (executes a subcomputation) after
reacting with an effect.

These translations are _not_, however, abstraction-preserving,
and the reason concerns the fundamental difference between
inbound and outbound effects. For instance, for outbound effects,
the surrounding context gains control after an operation is performed:
and that context gets to _choose_ whether to yield control back
to the operation, or throw it away, or yield multiple times, etc.
Our translation relies on _cooperation_
between effects and their handlers,
and so abstraction is only preserved for translations of
_pure_ computations (including those which may use effects internally).

= Inbound Effects are Delimited Control <dc>

= Non-Deterministic Concurrency <ndc>

= Peeling Back the Layers

Starting with Ahman and Pretnar's asynchronous effects,
we progressively strip away inessential features to reach
the core operational insight _beyond_ asynchrony: the _inversion of effect flow_.

== The Sequential Fragment <async-inbound>

The interesting behavior in the above calculus concerns the relationship between _interrupts_ and _handlers_.
The method of _issuing interrupts_ is entirely orthogonal.
Here, we isolate the sequential fragment
and then show how alternative signalling systems fit
neatly onto the sequential core.

=== Core Syntax & Semantics

We simply remove _signals_ and _processes_ from the language of
@lambda-ae-simply. The sequential fragment of the semantics
remains exactly the same.
There is no longer a "concurrent semantics".

For convenience, we recap the syntax of the resulting language:

$
  "Values" V, W &::= x | () | lambda x.M | (V, W) | punct("now") V \
  "Computations" M, N &::= punct("val") V | elet(x, M, N)
  | V med W | punct("fst") V | punct("snd") V \
& | eprom("op", x, M, p, N)
  | punct("await")(V) \
& | einter("op", V, M) \
  grey("Promise Contexts " cal(P)) &::=
  [.] | eprom("op", x, M, p, cal(P)) \
  grey("Evalutation Contexts " cal(E)) &::=
  [.] | elet(x, cal(E), N) | eprom("op", x, M, p, cal(E)) \
  &| einter("op", V, cal(E))\
  "Variables" x, y, p, q &in sans("Var") \
  "Operation names" sans("op") &in Sigma
$

In this setting, whether operations ought to be programmer-level
or runtime-only syntax is a matter of taste.
In the former interpretation, the programmer themselves
may "inject" values into their computations by
writing operation calls.
In the latter interpretation, we treat operations as events
induced by the outside world which the programmer can receive.

Again, the sequential semantics are identical to @lambda-ae-simply
(recall that we had no rule concerning signals
in the sequential fragment):

#align(center, rule-set(
  onerule(
    name: "E-Ctx",
    $M arrow.squiggly N$,
    $cal(E)[M] arrow.squiggly cal(E)[N]$
  )
))


$
  elet(x, cal(P)[punct("val") V], M)
  &arrow.squiggly
  cal(P)[M[V\/x]] & #smallcaps("E-Val")\
  (lambda x.M) med V &arrow.squiggly M[V\/x] & #smallcaps("E-App")\
  punct("fst") (V, W) &arrow.squiggly punct("val") V & #smallcaps("E-Fst")\
  punct("snd") (V, W) &arrow.squiggly punct("val") W & #smallcaps("E-Snd")\
  punct("await now") V &arrow.squiggly punct("val") V & #smallcaps("E-Await")\
  einter("op", W, cal(P)[punct("val") V])
  &arrow.squiggly
  cal(P)[punct("val") V]
  & #smallcaps("E-Disc") \
  && ("where" sans("op") in.not cal(P))
  $$
  &einter("op", V, cal(E)[eprom("op", x, M, p, N)])
  & #h(1em) #smallcaps("E-Prom") \
  &arrow.squiggly
  elet(p, M[V\/x], einter("op", V, cal(E)[N]))
  &("where" sans("op") in.not cal(E)) \
$

=== Primitive Reactivity

Inspired by the semantics of my
$lambda^sans("react")_sans("hook")$,
we simulate event reception as a primitive semantic rule.

We introduce a new "top-level" step judgment,
$attach(arrow.squiggly, tr: top)$,
which _subsumes_ the standard step $arrow.squiggly$
via rule #smallcaps("ET-Lift").
This ensures that we do not introduce events
underneath an evaluation context.

We have one new rule, #smallcaps("ET-Event"),
which interrupts the current computation with
_some_ operation and payload.

#align(center, rule-set(
  onerule(
    name: "ET-Lift",
    $M arrow.squiggly N$,
    $M attach(arrow.squiggly, tr: top) N$
  ),
  onerule(
    name: "ET-Event",
    $M attach(arrow.squiggly, tr: top)
    einter("op", V, M)$
  ),
))

This paradigm is useful for reasoning about single processes
which can react to events.

Consider an "accumulator" program which sums the
number of $sans("put")$ operations it receives
before a $sans("get")$ operation.
We can write this program as follows, allowing ourselves
access to general ML-style references:

$
  &punct("let") t o t a l <- punct("ref") 0 punct("in") \
  &eprom("put", x med r,
    t o t a l := !t o t a l + x \; r (), p,\
    &eprom("get", \_, punct("val now") !t o t a l, q,\
      &punct("await") q
    )
  )
$

The $sans("put")$ handler updates the $t o t a l$ reference and
reinstalls itself forever. The $sans("get")$ handler only
activates once, wherein we get the current $t o t a l$.
By $punct("await")$ing the associated promise $q$, the computation
will reduce to a snapshot of the total
at the time of the first $sans("get")$.
(The $sans("put")$ handler will continue to update $t o t a l$;
we could optimize this by only reinstalling if $sans("get")$
has not yet been received.)

To reason about this program, we technically need not assume
#smallcaps("ET-Event") only creates $sans("put")$ and $sans("get")$
operations (although doing so would be convenient), since
any orthogonal operations will be ignored.
We do require the operation payloads to be well-typed
with respect to the operation names.

=== Actor-Style Direct Messaging

An alternative concurrent semantics
based on Erlang-style actors.

We extend the language syntax as follows:

$
  "Values" V, W &::= ... | grey(alpha) \
  "Computations" M, N &::= ... | punct("spawn")(M) | punct("signal") sans("op")(V) punct("to") W \
  grey("Processes" med P\, Q) &::= alpha angle(M) | P || Q | nu alpha. P \
  "Process IDs" alpha, beta &in sans("PID") \
$

We add one new value, _process identifiers_,
which are dynamically generated at runtime.
These are created by the $punct("spawn")(M)$
construct, which runs $M$ in a new process
and returns the newly-generated process ID.

Signalling an operation is now _process-targeted_.
The new construct $punct("signal") sans("op")(V) punct("to") W$ sends operation $sans("op")$
and payload $V$ to the process identified by $W$.

Our process syntax for lifting computations, $alpha angle(M)$,
now associates every computation
$M$ with a process ID $alpha$.
Process composition $P || Q$ and restriction
$nu alpha. P$ are standard.

*Structural Congruence.* Structural congruence $equiv$ on processes is given by the usual rules (alongside reflexivity and transitivity):

$
  P || Q &equiv Q || P \
  P_1 || (P_2 || P_3) &equiv (P_1 || P_2) || P_3 \
  nu alpha . nu beta . P &equiv nu beta . nu alpha . P \
  nu alpha . (P || Q) &equiv P || nu alpha. Q
  quad ("if" alpha in.not f n(P) )
$

where $f n(P)$ denotes the set of free process IDs in $P$, defined standardly as follows:

$
  f n(alpha angle(M)) &= {alpha} \
  f n(P || Q) &= f n(P) union f n(Q) \
  f n(nu alpha. P) &= f n(P) \\ {alpha}
$

*Semantics.* The _sequential_ fragment
of the semantics remains identical to before:
our new computations _have_ no parallel semantics.

We define a semantics on _processes_ via the rules below:

#align(center, rule-set(
  onerule(
    name: "P-Lift",
    $M arrow.squiggly N$,
    $alpha angle(M) arrow.squiggly alpha angle(N)$
  ),
  onerule(
    name: "P-Par",
    $P arrow.squiggly P'$,
    $P || Q arrow.squiggly P' || Q$
  ),
  onerule(
    name: "P-Nu",
    $P arrow.squiggly Q$,
    $nu alpha. P arrow.squiggly nu alpha. Q$
  ),
  onerule(
    name: "P-Cong",
    $P equiv P'$,
    $P' arrow.squiggly Q'$,
    $Q' equiv Q$,
    $P arrow.squiggly Q$
  )
))

$
  alpha angle(cal(E)[punct("spawn")(M)])
  &arrow.squiggly
  nu beta. (
  alpha angle(cal(E)[punct("val") beta]) || beta angle(M)
  )
  quad (beta "fresh")
  quad& #smallcaps("P-Spawn") \

  alpha angle(cal(E)[punct("signal") sans("op")(V) punct("to") beta]) || beta angle(M)
  &arrow.squiggly
  alpha angle(cal(E)[punct("val") ()]) || beta angle(einter("op", V, M))
  quad& #smallcaps("P-Sig") \
$

The first four rules are fairly standard.
#smallcaps("P-Lift") lets us lift
computation reduction to process reduction.
#smallcaps("P-Par") and #smallcaps("P-Nu")
let us reduce processes underneath parallel
composition and restriction, respectively.
#smallcaps("P-Cong") uses the aforementioned
strucutral congruence relation to allow us to
reduce _congruent_ trees.
(For instance, say we have $P || Q$ and we know that $Q arrow.squiggly Q'$. Ordinarily, #smallcaps("P-Par") only reduces the left-hand side of a parallel composition, so $P || Q$ cannot step. However, we know $P || Q equiv Q || P$, so we may "swap" $Q$ to the left-hand side via #smallcaps("P-Cong").)

Rule #smallcaps("P-Spawn") dynamically spawns a new process. If process $alpha$ evaluates
to a $punct("spawn")(M)$ construct, we pull
that $M$ into its own process with freshly generated ID $beta$. Locally in process $alpha$,
$punct("spawn")(M)$ evaluates to the generated ID $beta$,
thereby allowing process $alpha$ to $punct("signal")$ operations to $beta$.
We also wrap the resulting parallel composition
in a $nu$-binder for $beta$, denoting the scope of $beta$.

(*Note*: $nu$-binding seems unnecessary given that the generated names are sufficiently
(i.e. globally) fresh. Since we have no static names, all $nu$-binders can trivially be pulled all the way to the outside of the configuration, at which point they are seemingly pointless.)

Finally, rule #smallcaps("P-Sig") captures
the signalling of an operation.
Say process $alpha$ evaluates to the
construct $punct("signal") sans("op")(V) punct("to") beta$, and is in parallel with a process
$beta$ running _arbitrary_ computation $M$.
Locally in $alpha$, the $punct("signal")$ construct simply evaluates to the unit value.
Crucially, in process $beta$, we
_interrupt_ the current computation $M$ by
stepping to $einter(sans("op"), V, M)$.

== Inbound Effects <sync-inbound>

The _asynchrony_ of asynchronous effects is only one of (what I claim are) the two core developments of Ahman and Pretnar.
The second novel design choice is the
_inversion of effect flow_: the effects of Ahman and Pretnar flow _inwards_ towards the center of a computation, whereas standard effects flow _outwards_.
I call the former kind _outbound_ effects, and the latter _inbound_ effects.
Here, I show that inbound effects form a coherent language in a _fully synchronous setting_.

=== Syntax

$
  "Values" V, W &::= x | () | lambda x.M | (V, W) \
  "Computations" M, N &::= sans("val") V | elet(x, M, N)
  | V med W | punct("fst") V | punct("snd") V \
  &| punct("handle") (sans("op") x mapsto M)
  | grey(punct("inject") med sans("op")(V) med punct("into") med M) \
  grey("Evalutation Contexts" med cal(E)) &::= [.] | elet(x, cal(E), N)
  | punct("inject") sans("op")(V) punct("into") cal(E) \
  "Variables" x, y &in sans("Var") \
  "Operation names" sans("op") &in Sigma
$

All values in the language are standard,
as are the first five computations.
(Previously, the only non-standard value stood
for promises, which are asynchrony-specific.)

The first novel computation is
$punct("handle") (sans("op") x mapsto M)$,
which states that we block until receiving
an operation $sans("op")(V)$, and then
resume continuation $M$ with $V$ bound to $x$.

The construct $punct("inject") sans("op")(V) punct("into") M$ is analogous to the previously-seen $einter("op", V, M)$, but renamed since, conceptually, the construct
no longer interrupts computation.
Instead, $punct("inject") sans("op")(V) punct("into") M$ means that any handlers for $sans("op")$ inside $M$ should be continued with parameter value $V$.

Evaluation contexts $cal(E)$ still include
operation injections, but in contrast to before,
there is no context form for handlers, reflecting that handlers are synchronous computations. We no longer need promise contexts,
which are necessary to bind the variables
introduced by asynchronous operations.


*On Runtime Syntax.* Whether operations ought to be programmer-level or runtime-only
syntax is a matter of taste.
In the former interpretation, the programmer themselves
may "inject" values into their computations by
writing operation calls.
In the latter interpretation, we treat operations as events
induced by the outside world which the programmer can receive.

=== Semantics <sync-inbound-sem>

#align(center, rule-set(
  onerule(
    name: "E-Ctx",
    $M arrow.squiggly N$,
    $cal(E)[M] arrow.squiggly cal(E)[N]$
  )
))

$
  elet(x, sans("val") V, M)
  &arrow.squiggly
  M[V\/x]
  quad& #smallcaps("E-Val") \

  (lambda x.M) #h(4pt) V
  &arrow.squiggly
  M[V\/x]
  quad& #smallcaps("E-App") \

  punct("fst") (V, W)
  &arrow.squiggly
  punct("val") V
  quad& #smallcaps("E-Fst") \

  punct("snd") (V, W)
  &arrow.squiggly
  punct("val") W
  quad& #smallcaps("E-Snd") \

  punct("inject") sans("op")(V) punct("into val") W
  &arrow.squiggly
  punct("val") W
  quad& #smallcaps("E-Disc") \
$$
  &punct("inject") sans("op")(V) punct("into")
  cal(E)[punct("handle") (sans("op") x mapsto M)] \
  arrow.squiggly&
  elet(y, M[V\/x], punct("inject") sans("op")(V) punct("into")
  cal(E)[punct("val") y])
  quad& #smallcaps("E-Hdl") \
  &(y "fresh and" sans("op") in.not cal(E))
$

The first five rules are standard.
Rule #smallcaps("E-Val") is simplified from
the asynchronous calculus in that there is no
longer mention of a promise context.
Since this calculus is synchronous,
there are no longer free promise variables to worry about, and the value $V$ will be closed (for well-typed programs).

Rule #smallcaps("E-Disc") discards injections
into trivial computations of form $punct("val") V$.
The rule is simplified compared to the asynchronous version, since as before, there is no need for mention of promise contexts.

Rule #smallcaps("E-Hdl") codifies the
handling of inbound effects. The handler
may be underneath an arbitrary evaluation context $cal(E)$ so long as judgment $sans("op") in.not cal(E)$ holds (defined as we have seen previously).
_However_, in contrast to the previous definitions of
$sans("op") in.not cal(E)$, since handlers do not form an evaluation context, this judgment simply means that this injection is "innermost" for operation $sans("op")$.
(There is no need to stipulate that the handler is "outermost".)

When an operation matches a handler, we evaluate
$M$ with $V$ substituted for $x$. We $punct("let")$-bind the result of $M$ to fresh variable $y$, and _resume_ the previous context via computation $cal(E)[punct("val") y]$.
In the "deep" style, we re-inject $sans("op")(V)$
into this resumption.

*The let-binding is necessary.*
One may assume that we can remove the let-binding, simplifying this rule as follows:

$
  punct("inject") sans("op")(V) punct("into")
  cal(E)[punct("handle") (sans("op") x mapsto M)]
  &arrow.squiggly
  punct("inject") sans("op")(V) punct("into")
  cal(E)[M[V\/x]]
  quad& #smallcaps("E-Hdl")^* \
  &(y "fresh and" sans("op") in.not cal(E))
$

But this rule is _inequivalent_ to the prior version, and does _not_ model the behavior we want
(or, at least, that I think we want).
Consider the following term:

$
  punct("inject") sans("op")(1) punct("into")
  punct("handle") (sans("op") x mapsto (
    punct("handle") (sans("op") z mapsto x + z)
  ))
$

The key point of this term is that the outermost handler for $sans("op")$
_reinstalls_ a second handler for $sans("op")$.
Under the correct rule #smallcaps("E-Hdl"),
this term evaluates as follows:

$
  &punct("inject") sans("op")(1) punct("into")
  punct("handle") (sans("op") x mapsto (
    punct("handle") (sans("op") z mapsto x + z)
  )) \
  arrow.squiggly&
  elet(y, punct("handle") (sans("op") z mapsto 1 + z), punct("inject") sans("op")(1) punct("into") punct("val") y) \
  arrow.squiggly&
  elet(y, punct("handle") (sans("op") z mapsto 1 + z), punct("val") y)
$

We first handle the operation via the outermost handler, and then discard the remaining injection. Note that we are still blocked on
$sans("op")$, due to the inner handler.

The incorrect rule $#smallcaps("E-Hdl")^*$
evaluates as follows:

$
  &punct("inject") sans("op")(1) punct("into")
  punct("handle") (sans("op") x mapsto (
    punct("handle") (sans("op") z mapsto x + z)
  )) \
  arrow.squiggly&
  punct("inject") sans("op")(1) punct("into")
    punct("handle") (sans("op") z mapsto 1 + z)
  ) \
  arrow.squiggly&
  punct("inject") sans("op")(1) punct("into")
    1 + 1
  ) \
  arrow.squiggly&
  punct("val") 2
$

Here, the injection has been received by both the outer _and_ inner handlers.
I argue that this behavior is "wrong" for two (admittedly nebulous) reasons:
- The evaluation of handler bodies _outside_ of the injection context corresponds to how standard outbound effects work. In that setting, if a handler body reraises an operation, it will not be handled by the handler itself, but by a further-outwards handler. (This point is raised by Ahman and Pretnar.)
- Ahman and Pretnar raise useful examples for
  _reinstallable_ handlers, which are inexpressible if
  the reinstalled handler receives the same injection. For instance, a server which responds to requests-as-operations ought to be able to respond to multiple different requests!

This dilemma is still relevant when considering
_shallow_ effects, which have either of the following handling rules:

$
  punct("inject") sans("op")(V) punct("into")
  cal(E)[punct("handle") (sans("op") x mapsto M)]
  &arrow.squiggly
  elet(y, M[V\/x], cal(E)[punct("val") y])
  quad& #smallcaps("E-HdlShallow") \
  &(y "fresh and" sans("op") in.not cal(E)) \
  punct("inject") sans("op")(V) punct("into")
  cal(E)[punct("handle") (sans("op") x mapsto M)]
  &arrow.squiggly
  cal(E)[M[V\/x]]
  quad& #smallcaps("E-HdlShallow")^* \
  &(y "fresh and" sans("op") in.not cal(E)) \
$

Consider the following term:
$
  punct("inject") sans("op")(1) punct("into")
  punct("inject") sans("op")'(2) punct("into")
  punct("handle") (sans("op") x mapsto (
    punct("handle") (sans("op")' med z mapsto x + z)
  ))
$

Under the first rule, the term evaluates as follows:

$
  &punct("inject") sans("op")(1) punct("into")
  punct("inject") sans("op")'(2) punct("into")
  punct("handle") (sans("op") x mapsto (
    punct("handle") (sans("op")' med z mapsto x + z)
  )) \
  arrow.squiggly&
  elet(y, punct("handle") (sans("op")' med y mapsto 1 + y),
  punct("inject") sans("op")'(2) punct("into val") y)
$

This term is blocked until receiving another injection of $sans("op")'$. In contrast,
the same term evaluates as follows under the second rule:

$
  &punct("inject") sans("op")(1) punct("into")
  punct("inject") sans("op")'(2) punct("into")
  punct("handle") (sans("op") x mapsto (
    punct("handle") (sans("op")' med z mapsto x + z)
  )) \
  arrow.squiggly&
  punct("inject") sans("op")'(2) punct("into")
    punct("handle") (sans("op")' med y mapsto 1 + y) \
    arrow.squiggly&
    punct("val") 3 \
$

In the first example, the computation has received $sans("op")'$ _before_ $sans("op")$,
so the inner handler installed by the handler
for $sans("op")$ is not seen by the injection
of $sans("op")'$.
In contrast, the second example
does not care in what order injections are performed.

Ultimately, I regard the choice of rule style here as a design choice, although I lean strongly towards the "let-lifted" rules
(unstarred) over the "direct" rules (starred).

=== Conjectures

*Conjecture 1.* Asynchronous effects (as in @lambda-ae-simply) can _simulate_ the operational behavior
of these inbound effects (but not vice-versa) via a translation
with the following interesting rule:
$
  #trans($punct("handle") (sans("op") x mapsto M)$)
  eq.delta
  eprom("op", x, trans(M), p, punct("await") p)
$

Essentially, asynchronous effects _split_
the inbound $punct("handle")$ construct into
two parts: _promising to handle_ the operation
(via $punct("promise")$) and _receiving the result_ (via $punct("await")$).

*Conjecture 2.* Inbound and outbound effects
are _mutually expressible_ in terms of one another (for a particular flavor of outbound effects).

A suitable translation consists in swapping
handlers for operations, and thunking/dethunking
computations appropriately.
For instance, the inbound-to-outbound translation is roughly as follows:

$
  #trans($punct("handle") (sans("op") x mapsto M)$)
  &eq.delta
  punct("perform") sans("op")(lambda x.#trans($M$)) \
  #trans($punct("inject") sans("op")(V) punct("into") M$)
  &eq.delta
  punct("with") (sans("op") x mapsto x med V)
  punct("handle") #trans($M$) \
$

*Abstraction*. I conjecture that this translation preserves an
operational correspondence, but that it breaks full abstraction
_for effectful programs_, i.e. those with undelimited $punct("handle")$s
in the inbound language or those with unhandled $punct("perform")$s
in the outbound language.

For instance, consider
$#trans($punct("handle") (sans("op") x mapsto M)$)
  &eq.delta
  punct("perform") sans("op")(lambda x.#trans($M$))$.
We know that the $punct("handle")$ will always step to $elet(y, M[V\/x], ...)$
for some $V$ given by an injection.
However, we can easily put the $punct("perform")$ in a context where this is not the case:
$
  punct("with") (sans("op") x mapsto punct("val") W)
  punct("handle") punct("perform") sans("op")(lambda x.#trans($M$))
  ~> punct("val") W
$

We perform $sans("op")(lambda x.#trans($M$))$ with the expectation that
the $lambda$ will immediately be invoked with some value,
but this is not necessarily the case in the target language!
A "foreign" handler can ignore it (as above), invoke it multiple times,
recurse infinitely, etc...

In short, the difference between the two languages
is that, in an outbound-effect setting, the delimiter
"gains control" after a shift, while
in an inbound-effect setting, the _shift_ "gains control".
This difference matters when an abstraction boundary separates
a delimiter and a shift.


= Outbound Asynchronous Effects <async-outbound>

We further argue that _asynchrony_ is a distinct feature from
_inbound effect flow_
by providing a language of outbound effects
with asynchrony.

== Syntax

$
  "Values" V, W &::= x | () | lambda x.M | (V, W) | punct("now") V \
  "Computations" M, N &::= punct("val") V | elet(x, M, N)
  | V med W | punct("fst") V | punct("snd") V
  | punct("await") V \
& | punct("perform") p <- sans("op")(V) punct("in") M
  | punct("with") (sans("op") x mapsto M) punct("handle") N \
  grey("Performance Contexts " cal(P)) &::=
  [.] | punct("perform") p <- sans("op")(V) punct("in") cal(P) \
  grey("Evalutation Contexts " cal(E)) &::=
  [.] | elet(x, cal(E), N)
  | punct("perform") p <- sans("op")(V) punct("in") cal(E)\
  &| punct("with") (sans("op") x mapsto M) punct("handle") cal(E)\
  "Variables" x, y, p, q &in sans("Var") \
  "Operation names" sans("op") &in Sigma
$

Values are identical to those of inbound asynchronous effects,
as seen in @async-inbound.

Computations for lifting values via $punct("val")$,
sequencing via $punct("let")$,
application, and pair projection are all standard.
Awaiting via $punct("await") V$ also works identically to @async-inbound.

For operation calls, we introduce a new form,
$punct("perform") p <- sans("op")(V) punct("in") M$,
which asynchronously invokes operation $sans("op")$ with payload $V$.
The operation result is immediately bound to promise variable $p$
in continuation $M$, which can be explicitly $punct("await")$ed later.

Handlers, of form $punct("with") (sans("op") x mapsto M) punct("handle") N$,
reify operations $sans("op")$ which occur in continuation $N$
by binding the payload to $x$ and executing $M$.

*Contexts*. We retain an "asynchronous binding context" $cal(P)$,
which now represents a stack of performed operations. (In the inbound variant,
we called $cal(P)$ a promise context: we rename it here a performance context.)

Evaluation contexts $cal(E)$ encompass let-bindings as usual.
We can also evaluate underneath _both_ operations and handlers.

== Semantics

#align(center, rule-set(
  onerule(
    name: "E-Ctx",
    $M arrow.squiggly N$,
    $cal(E)[M] arrow.squiggly cal(E)[N]$
  )
))

$
  elet(x, cal(P)[punct("val") V], M)
  &arrow.squiggly
  cal(P)[M[V\/x]] & #smallcaps("E-Val")\
  (lambda x.M) med V &arrow.squiggly M[V\/x] & #smallcaps("E-App")\
  punct("fst") (V, W) &arrow.squiggly punct("val") V & #smallcaps("E-Fst")\
  punct("snd") (V, W) &arrow.squiggly punct("val") W & #smallcaps("E-Snd")\
  punct("await now") V &arrow.squiggly punct("val") V & #smallcaps("E-Await")\
  punct("with") (sans("op") x mapsto M)
    punct("handle") cal(P)[punct("val") V]
  &arrow.squiggly
  cal(P)[punct("val") V]
  & #smallcaps("E-Disc") \
  && ("where" sans("op") in.not cal(P))
  $$
  &punct("with") (sans("op") x mapsto M) punct("handle") cal(E)[
    punct("perform") p <- sans("op")(V) punct("in") N]
  & quad #smallcaps("E-Hdl") \
  &arrow.squiggly
  elet(p, M[V\/x], punct("with") (sans("op") x mapsto M) punct("handle") cal(E)[N])
  & quad ("where" sans("op") in.not cal(E)) \
$

Most rules (#smallcaps[E-Ctx, E-App, E-Fst, E-Snd, E-Await]) are
identical/analogous to @async-inbound.

#smallcaps[E-Val] also appears the same as in @async-inbound, but it is worth
re-emphasizing that contexts $cal(P)$ now range over operation calls
instead of promise handlers. Importantly, we "lift" $cal(P)$ out of the
bound computation and over the continuation for the same reason as before:
to ensure any promise variables $p$ which occur in the value $V$
do not escape the scope of their $punct("perform")$ clauses.

#smallcaps[E-Disc] discards a handler around an inert computation.
This computation may include operation calls, so long
as they are unrelated to the handler being discarded.

Finally, #smallcaps[E-Hdl] represents the handling of an operation.
A handler may react with an operation
underneath some evaluation context $cal(E)$,
and reduces to a let-binding for the reasons described in @sync-inbound-sem.
We bind the operation payload $V$ to $x$ in $M$, and then bind the result
of $M$ to $p$ in continuation $cal(E)[N]$.
We reinstall the handler around the continuation $cal(E)[N]$
(the handler is "deep").

As with inbound effects, our definition of evaluation contexts introduces
asynchrony. In the following computation, if continuation $N$ can reduce,
then either $N$ will reduce or the handler will "interrupt" $N$ by
handling the operation.
$
  punct("with") (sans("op") x mapsto M) punct("handle") cal(E)[
  punct("perform") p <- sans("op")(V) punct("in") N]
$


= Reintroducing Resumptions

== The Problem

Ordinary outbound synchronous effect handlers
have first-class access to a _delimited continuation_
in their handler bodies. For instance,
a single-operation handler (ignoring the return clause)
could be written as follows:
$
  punct("with") (sans("op") x med k mapsto M)
  punct("handle") N
$

Variable $x$ is bound
to the operation payload in $M$, while $k$
is the _continuation_ of the program, which
can be invoked once, multiple times, stored for later, etc.
Precisely, the relevant operational rule
can be given as follows:

$
  punct("with") (sans("op") x med k mapsto M)
  punct("handle") cal(E)[sans("op")(V)]
  &arrow.squiggly
  M[V\/x, (lambda y. punct("with") (sans("op") x med k mapsto M)
  punct("handle") cal(E)[punct("val") y])\/k] \
  &(y "fresh and" sans("op") in.not cal(E))
$

Above, the value $lambda y. punct("with") (sans("op") x med k mapsto M)
  punct("handle") cal(E)[punct("val") y]$
represents the program continuation.

In ordinary (synchronous and outbound) effect handler systems, continuations:
+ occur in the construct with a "handling computation" in its syntax
  (namely the handler),
+ occur in the construct which _algebraically behaves_
  like a handler (i.e. lives "above" the subcomputations
  it reacts with), and
+ immediately capture the current evaluation context— about which there can be no ambiguity, since operations are blocking.

In an _outbound_ setting, points 1 and 2 are (extensionally) identical, but in an _inbound_ setting, they are irreconcilable. We must choose one or the other.
(As a spoiler, point 1 is clearly more sensible.)

Furthermore, in an _asynchronous_ setting, point 3 introduces ambiguity: the continuation is _indeterminate_, since it can reduce without necessarily
resolving the handler first.

In this section, I formulate a sensible solution to both of these problems independently, before putting them together,
thus endowing Ahman and Pretnar's calculus with continuations.

== Synchronous Inbound Effects

We take the language of @sync-inbound and extend the
$punct("handle")$ construct to the following:
$
  punct("handle") (sans("op") x med k mapsto M)
$
where $k$ is a variable representing the _continuation_ of the program. (The rest of the syntax remains the same.)

We change the #smallcaps[E-Hdl] step rule to the following:
$
  punct("inject") sans("op")(V) punct("into")
  cal(E)[punct("handle") (sans("op") x med k mapsto M)]
  &arrow.squiggly
  M[V\/x, (lambda y.punct("inject") sans("op")(V) punct("into")
  cal(E)[punct("val") y])\/k] \
  &(y "fresh and" sans("op") in.not cal(E))
$
The continuation is now a first-class object in the scope
of the "handling computation" $M$.
We can trivially recover the behavior of before via a single tail-resumptive continuation call, but we can also
choose to invoke the continuation multiple times,
or not at all, or do some post-processing on the result of the continuation.

We no longer need to worry about the "let-lifting" problem
mentioned in @sync-inbound.
The re-injection is _underneath_ the continuation, so
any handlers installed by the handling computation $M$
will _never_ be handled by that re-injection.
(This fact lends credence to my choice to let-lift in the continuation-less language.)

Shallow operations are a straightforward adaptation:
we simply do not re-inject the operation in the continuation.
$
  punct("inject") sans("op")(V) punct("into")
  cal(E)[punct("handle") (sans("op") x med k mapsto M)]
  &arrow.squiggly
  M[V\/x, (lambda y.cal(E)[punct("val") y])\/k] \
  &(y "fresh and" sans("op") in.not cal(E))
$

*Takeaway*. Continuations ought to occur in the "handler",
i.e. the construct with the handling computation.
(The alternative— associating a continuation with the injection somehow— is, I hope, plainly nonsense.)

== Asynchronous Outbound Effects

We take the language of @async-outbound and extend the $punct("handle")$
construct to the following (as well as the corresponding evaluation context):

$
  punct("with") (sans("op") x med k mapsto M) punct("handle") N
$

We rephrase the #smallcaps[E-Hdl] rule as follows:

$
  &punct("with") (sans("op") x med k mapsto M) punct("handle") cal(E)[
    punct("perform") p <- sans("op")(V) punct("in") N]
  & quad #smallcaps("E-Hdl") \
  &arrow.squiggly
  M[V\/x, (lambda p.punct("with") (sans("op") x mapsto M) punct("handle") cal(E)[N])\/k]
  & quad ("where" sans("op") in.not cal(E)) \
$

Importantly, the lambda-term which reifies the continuation binds the variable $p$ found in the
original syntax of the $punct("perform")$ construct.

As in the previous subsection, the prior behavior is trivially recoverable, and a shallow version of the above rule is a simple adaptation.


This rule extends the nondeterminism of the original system in interesting ways. Consider the following term,
for which we display the first couple reduction steps:

$
  &punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle") \
  &quad punct("perform") p <- sans("get")() punct("in")
  punct("perform") q <- sans("get")() punct("in")\
  &quad punct("let") x <- punct("await") p punct("in")
  punct("let") y <- punct("await") q punct("in") x + y \
  arrow.squiggly&
  (lambda p. punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle") \
  &quad punct("perform") q <- sans("get")() punct("in")\
  &quad punct("let") x <- punct("await") p punct("in")
  punct("let") y <- punct("await") q punct("in") x + y \
  &) med (punct("now") 21) \
  arrow.squiggly&
   punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle") \
  &quad punct("perform") q <- sans("get")() punct("in")\
  &quad punct("let") x <- punct("await") (punct("now") 21) punct("in")
  punct("let") y <- punct("await") q punct("in") x + y \
$

So far, we have only ever had one choice of redex, so our execution has been deterministic.
Now, at any point, we may either _immediately handle_ the operation, or _reduce underneath_ the handler and operation.

Immediately handling leads to the following sequence:

$
  arrow.squiggly& (lambda q.
  punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle") \
  &quad punct("let") x <- punct("await") (punct("now") 21) punct("in")
  punct("let") y <- punct("await") q punct("in") x + y) med (punct("now") 21) \
  arrow.squiggly&
  punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle") \
  &quad punct("let") x <- punct("await") (punct("now") 21) punct("in")
  punct("let") y <- punct("await") (punct("now") 21) punct("in") x + y\
  arrow.squiggly^2&
  punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle")
  punct("let") y <- punct("await") (punct("now") 21) punct("in") 21 + y\
  arrow.squiggly^2&
  punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle")  21 + 21\
  arrow.squiggly^2&
  punct("val") 42\
$

Delaying handling as long as possible leads to the following sequence:

$
  arrow.squiggly&
   punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle") \
  &quad punct("perform") q <- sans("get")() punct("in")
  punct("let") x <- punct("val") 21 punct("in")
  punct("let") y <- punct("await") q punct("in") x + y \
  arrow.squiggly&
  punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle") \
  &quad punct("perform") q <- sans("get")() punct("in")
  punct("let") y <- punct("await") q punct("in") 21 + y \
  arrow.squiggly& (lambda q.
  punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle") punct("let") y <- punct("await") q punct("in") 21 + y) med (punct("now") 21)\
  arrow.squiggly&
  punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle") punct("let") y <- punct("await") (punct("now") 21) punct("in") 21 + y\
  arrow.squiggly^2&
  punct("with") (sans("get") \_ med k mapsto k med (punct("now") 21)) punct("handle") 21 + 21\
  arrow.squiggly^2&
  punct("val") 42\
$

In the second reduction, the continuation bound to $k$
is "more evaluated" than in the first reduction.
These reductions happen to be confluent, although this need not be the case as we have seen previously.

*Takeaway*. The captured continuation is _undetermined_ in an asynchronous setting, and that is okay!

== Asynchronous Inbound Effects

We utilize the two previous takeaways, restated here:
- the continuation occurs in the promise handler, and
- the continuation is nondeterministically "captured"
  whenever the handler chooses to react with the interrupt.

We take the language of @async-inbound and extend the $punct("promise")$
construct to the following (as well as the corresponding evaluation context):
$
  eprom("op", x med k, M, p, N)
$

We rephrase the #smallcaps[E-Prom] rule as follows:

$
  &einter("op", V, cal(E)[eprom("op", x med k, M, p, N)])
  & quad #smallcaps("E-Prom") \
  &arrow.squiggly
  M[V\/x, (lambda p. einter("op", V, cal(E)[N]))\/k]
  &("where" sans("op") in.not cal(E)) \
$

=== Examples

We reintroduce the ability for handlers to _reinstall_ themselves
(with state),
via the following rule (extending the one above):

$
  &einter("op", V, cal(E)[
    epromst("op", x med k med r med s, M, W, p, N)
  ]) \
  &arrow.squiggly
  M[...,
    W \/ s,
    (lambda y.epromst("op", x med k med r med s,
    M, y, q, sans("val") q))
    \/ r]
$

*Pre-Emptive Concurrency.*
Ahman and Pretnar give the example of "pre-emptive multithreading" for
continuation-less asynchronous effects.
We have two operations, $sans("stop"): 1$ and $sans("go"): 1$,
which pause and resume a computation.
This takes the form of the following
handler:
$
  &punct("let") "waitForStop" () = \
  &quad eprom("stop", \_ med r, \
  &quad quad eprom("go", \_, punct("val now") (), q, \
  &quad quad punct("await") q \; r () \
  &quad), p, punct("val") p)
$

To allow a computation $M$ to be pre-empted, we simply write
$"waitForStop"\; M$.

This example is limited in that, when we $sans("stop")$ the computation,
the thread cannot do any other work:
it remains paused until receiving $sans("go")$.
If each thread is running on its own machine, that machine's resources are
being wasted, which defeats (some of?) the point of concurrency.
If these are simply conceptual threads being run on the same machine,
then we are relying on an external scheduler to determine which thread
ought to gain control of the machine— and that scheduler is not expressible
in the language itself.

When I hear pre-emptive concurrency, I imagine
something like the following sequence:
- Computation $M$ is running on thread $T$.
- Thread $T$ receives a signal.
- In response, thread $T$ suspends $M$ and begins computation $N$.

In this sequence, $T$ splits its time/resources between $M$ and $N$.
This is (properly) concurrency.

Using continuations, we can express such behavior as follows.
We have one operation, $sans("swap"): 1$.

$
  &punct("let") "preempt" m med n = epromst("swap", \_ med k med r med s,
  r med k semi s med (), n, \_, m med ())
$

Our two arguments $m$ and $n$ are thunks ($lambda ().M$ and $lambda ().N$)
of type $1 -> A$.
We start off running $M$.
When we receive a $sans("swap")$ interrupt, we:
- store the continuation $k$ for later via a stateful reinstall, and
- invoke the currently stored continuation $s$.
Thus, after receiving our first interrupt, we store $M$ and begin running $N$.
We alternate between them whenever receiving a $sans("swap")$, as expected.

We can easily adapt/generalize this to:
- abort the current computation entirely (by discarding $k$),
- store a queue of thunks instead of a single one, letting us swap between
  any number of computations instead of only two,
- implementing any sort of logic in the handler body, e.g. prioritizing
  some computations over others,
- receiving a thunk _from the interrupt payload_ (unused above)
  and running it immediately, or queuing it, etc...

*Reduction Sequence*. Suppose we start with two computations
$M_0$ and $N_0$, and we have that $M_0 ~> M_1 ~> M_2 ~> ...$,
and likewise for $N$.

Throughout, we box the redex. We omit mention of $punct("now")$
for conciseness, since this has no expressive significance (its purpose
is to guarantee safety).

We initiate the pre-emptive behavior as follows.
$
  &"preempt" (lambda ().M_0) med (lambda ().N_0) \
  eq.delta&  epromst("swap", \_ med k med r med s,
  r med k semi s med (), (lambda ().N_0), \_,
    #rect($(lambda ().M_0) med ())$)) \
  ~>& epromst("swap", \_ med k med r med s,
  r med k semi s med (), (lambda ().N_0), \_,
    #rect($M_0$)) \
  ~>^m& epromst("swap", \_ med k med r med s,
  r med k semi s med (), (lambda ().N_0), \_,
    #rect($M_n$)) \
$

We start off by evaluating $M$ for some number $m$ of steps.
Let us now say that we receive an interrupt "from the outside world",
i.e. nondeterministically, which I denote via a $~>^!$ step:

$
  ~>^!& #rect($einter("swap", , epromst(
    "swap", \_ med k med r med s,
  r med k semi s med (), (lambda ().N_0), \_,
    #rect($M_m$)))$) \
$

At this point, we have _two_ possible redexes. We may continue
reducing $M$ as before, by evaluation context
$cal(E)=einter("swap", , epromst(
  "swap", \_ med k med r med s, ..., V, \_,
  [.]))$.
Alternatively, we may handle the interrupt (with $cal(E)=[.]$).
For the sake of example, we immediately choose the latter:

$
  &~> (r med k\; s med ()) cases(delim: "[",
    (lambda ().N_0) \/ s,
    (lambda ().einter("swap", , M_m)) \/ k,
    (lambda s'.epromst("swap", \_ med k med r med s,
      r med k\; s med (), s', p, sans("val") p)) \/ r
  ) \
  &= #rect($(lambda s'.epromst("swap", \_ med k med r med s,
      r med k\; s med (), s', p, sans("val") p))
      (lambda ().einter("swap", , M_m))$)med \;\
  &quad quad (lambda ().N_0) med () \
  &~> #rect($epromst("swap", \_ med k med r med s,
      r med k\; s med (), (lambda ().einter("swap", , M_m)),
       p, sans("val") p) \; (lambda ().N_0) med ()$) \
  &~> epromst("swap", \_ med k med r med s,
      r med k\; s med (), (lambda ().einter("swap", , M_m)),
       p, #rect($(lambda ().N_0) med ()$)) \
  &~> epromst("swap", \_ med k med r med s,
      r med k\; s med (), (lambda ().einter("swap", , M_m)),
       p, #rect($N_0$)) \
  &~>^n epromst("swap", \_ med k med r med s,
    r med k\; s med (), (lambda ().einter("swap", , M_m)),
      p, #rect($N_n$))
$

By the end of this sequence, we have begun to evaluate the stored computation
$N$.

Say after $n$ such steps, we receive another $sans("swap")$:

$
  ~>^!& #rect($einter("swap", , epromst(
    "swap", \_ med k med r med s,
  r med k semi s med (), (lambda ().einter("swap", , M_m)), \_,
    #rect($N_n$)))$) \
$
We again are free to either reduce $N$ further or handle the interrupt.
Again, for the sake of example, we immediately handle as follows:

$
  &~> (r med k\; s med ()) cases(delim: "[",
    (lambda ().einter("swap", , M_m)) \/ s,
    (lambda ().einter("swap", , N_m)) \/ k,
    (lambda s'.epromst("swap", \_ med k med r med s,
      r med k\; s med (), s', p, sans("val") p)) \/ r
  ) \
  &= #rect($(lambda s'.epromst("swap", \_ med k med r med s,
      r med k\; s med (), s', p, sans("val") p))
      (lambda ().einter("swap", , N_n))$)med \;\
  &quad quad (lambda ().einter("swap", , M_m)) med () \
  &~> #rect($epromst("swap", \_ med k med r med s,
      r med k\; s med (), (lambda ().einter("swap", , N_n)),
       p, sans("val") p) \; \
  (lambda ().einter("swap", , M_m)) med ()$) \
  &~> epromst("swap", \_ med k med r med s,
      r med k\; s med (), (lambda ().einter("swap", , N_n)),
       p, \
  &quad quad #rect($(lambda ().einter("swap", , M_m)) med ()$)) \
  &~> epromst("swap", \_ med k med r med s,
      r med k\; s med (), (lambda ().einter("swap", , N_n)),
       p, \
  &quad quad #rect($einter("swap", , M_m)$))
$

We are (essentially) back to where we started, with $M_m$ is in redex position.

*Shallow Interrupts*. We are not _exactly_ back to where we started:
instead of $M_m$, we have $einter("swap", , M_m)$.
This is due to the fact that our semantics implements _deep_ interrupts,
where upon handling, the interrupt is propagated inside the continuation $k$.

It may be preferable to implement this example with _shallow_
interrupts, wherein the continuation is exactly $lambda p.cal(E)[N]$,
with no interrupt. (In the first handling in the
above example, we would have $lambda ().M_m\/k$).
This would recover _exactly_ $M_m$ after two $sans("swaps")$,
instead of $einter("swap",, M_m)$.

Shallow handlers are not necessary for this example.
In particular, if $M$ and $N$ have no $sans("swap")$ handlers,
the propagated interrupt will be discarded, and the deep/shallow reductions
will coincide. The consequence of deep handlers is that _further_ swaps within
$M$ and $N$ themselves may occur: whether this behavior is desired or not
seems to be use-case dependent.

*Typing*. This is our complete typing rule for promises (assuming our semantics
wraps the continuation argument in $punct("now")$, instead of the
programmer doing it themselves):

#align(center, rule-set(
  onerule(
    name: "TC-Prom",
    $E[sans("op")] = (C, F)$,
    $Gamma, x: Sigma[sans("op")], k: C ->^F A, r: D ->^(op |-> F) angle(C),
      s: D tack M: A bang F$,
    $Gamma tack V: D$,
    $Gamma, p: angle(C) tack N: B bang E$,
    $Gamma tack epromst("op", x med k med r med s, M, V, p, N):
    B bang E$
  )
))

Define $epsilon = mu alpha. sans("swap") mapsto (A, alpha)$.
The term preempt then typechecks as follows,
assuming the answer type coincides with the function return type
(i.e. the interrupts and handler exist at the "top level"
of the computation).

#align(center, rule-set(
  prooftree(vertical-spacing: 5pt,
    rule(
      rule(
        $Gamma,
        k: 1 ->^epsilon A,
        r: (1 ->^epsilon A) ->^(sans("swap") |-> (A, epsilon)) angle(1),
        s: 1 ->^epsilon A tack r med k semi s med (): A bang epsilon$
      ),
      $Gamma tack n: 1 ->^epsilon A$,
      $Gamma tack m: 1 ->^epsilon A$,
      $Gamma tack epromst("swap", \_ med k med r med s,
    r med k semi s med (), n, \_, m med ()): A bang epsilon$
    )
  )
))

=== Danel's Problem

In discussions, Danel raised the following issue with
the above approach to continuations.
I will argue that it is not an issue.

In the original calculus (with continuations added), $punct("promise")$s bubble out
of $punct("let")$s as so:
$
  &elet(x, (eprom("op", y med k, M, p, N_1)), N_2) \
  arrow.squiggly
  &eprom("op", y med k, M, p, elet(x, N_1, N_2))
$

Before reduction, the continuation $k$ has the return type of $N_1$, but after reduction, the continuation
has the return type of $N_2$. The continuation is therefore untypeable (and really, this is a side effect of it not being clear what the continuation even _means_.)

*My response.* The continuation is not delimited by $punct("let")$s, but by $punct("interrupt")$s.
- This works like normal delimited continuations
  (e.g. shift/reset) in that shift "controls"
  the continuation, but is delimited by a different
  construct (reset).

The operational rule which implements continuations in the algebraic setting
is simply:

$
  &einter("op", V, eprom("op", x med k, M, p, N))
  & quad #smallcaps("E-Prom")^* \
  &arrow.squiggly
  M[V\/x, (lambda p. einter("op", V, N))\/k]
$

The $punct("promise")$ bubbles up (via the aforementioned rule, among others)
to the $punct("interrupt")$, which clearly acts as its delimiter.
The continuation is now just $N$: which will likely not be
the exact same $N$ written by the programmer, due to bubbling, but
its type ought to be statically determined regardless.

Typing the continuation is not straightforward, but _should be_ possible.
In $eprom("op", x med k, M, p, N)$, the continuation return type is
not given by the type of $N$.
We must adopt something like the _answer type system_
of Danvy and Filinski, but extended to a "multi-prompt" setting.

= Exploring Delimited Control

It is well-known that delimited control and (outbound) effect handlers are
closely related.
In this section, I investigate the relationship between delimited control
and _inbound_ effects and handlers.

I argue that inbound effects _are an extension_ of delimited control.
Starting with a fairly standard language of delimited control,
I incrementally generalize the language until arriving at _exactly_
inbound (synchronous) effects, as in @sync-inbound.

I have not yet considered formal translations, although this would be a natural
step in arguing for this correspondence.

This section also investigates typing. The incremental-extension approach
allows me to reuse type systems for delimited control
when designing one for inbound effects. (This was my original motivation
for exploring delimited control.)

== Basic Delimited Control <delim-basic>

We adopt the $s0$ (shift-0) and $reset0(med)$ (reset-0) operators
of Danvy and Filinski, and adapt the corresponding type system
of Cong and Asai (which does _not_ feature answer type modification).
We present this calculus in FGCBV style.

=== Syntax

$
  "Values" V, W &::= x | lambda x.M | () \
  "Computations" M, N &::= punct("val") V | elet(x, M, N)
    | V med W | s0 k.M | reset0(M) \
  "Evaluation contexts" cal(E) &::= [.] | elet(x, cal(E), N)
    | reset0(cal(E)) \
  "Types" A, B &::= 1 | A ->^E B \
  "Effect types" E &::= emptyset | E, A
$

Values are standard. We have variables, functions, and the unit value.
Standard computations include value injection, let-binding, and application.

Computation $s0 k.M$ (shift-0) binds to $k$ the _delimited continuation_
of the program and continues as $M$. The continuation is delimited by the
nearest enclosing $reset0(M)$ (reset-0) construct.
(In both cases, the subscript 0 is mere punctuation.)

Evaluation contexts include let-bindings as usual, but also include resets.

Types include the unit type and functions, where functions are annotated
with an "effect type" $E$. Effect types are (ordered) lists of ordinary types,
and they track the "answer types" of the surrounding $reset0(med)$ constructs.

=== Semantics

#align(center, rule-set(
  onerule(
    name: "E-Ctx",
    $M arrow.squiggly N$,
    $cal(E)[M] arrow.squiggly cal(E)[N]$
  )
))

$
  elet(x, punct("val") V, M) &arrow.squiggly M[V\/x]
  & #smallcaps[E-Val]\
  (lambda x.M) med V &arrow.squiggly M[V\/x]
  & #smallcaps[E-App]\
  reset0(punct("val") V) &arrow.squiggly punct("val") V
  & #smallcaps[E-Reset]\
  reset0(cal(E)[s0 k.M])
  &arrow.squiggly
  M[(lambda x.reset0(cal(E)[punct("val") x]))\/k]
  quad (reset0(med) in.not cal(E)) &quad #smallcaps[E-Shift]\
$

The first three rules #smallcaps[E-Ctx], #smallcaps[E-Val],
and #smallcaps[E-App] are standard.

In #smallcaps[E-Reset], if a computation reduces to a value
underneath a reset, we can discard the reset.

Rule #smallcaps[E-Shift] describes the heart of delimited control.
On the left, we have a shift inside a reset, separated by some
evaluation context $cal(E)$. Side condition $reset0(med) in.not cal(E)$
enforces that the reset in question is the _innermost_ reset.
(In this system, then, $cal(E)$ is a stack of $punct("let")$-bindings.)

On the right, we step to $M$, but with $k$ bound to the
function $lambda x.reset0(cal(E)[punct("val") x])$, representing
the delimited continuation. The continuation captures the previous
evaluation context $cal(E)$, such that invoking $k$ lets us "resume" the
previous context.

This rule involves two key design choices on the right-hand side:
- We _do not_ reinstall a delimiter around $M$, i.e.
  the right-hand side is not $reset0(M[...\/k])$.
  This would be the traditional `shift` of Danvy and Filinski.
- We _do_ reinstall a delimiter around the continuation body
  $cal(E)[punct("val")(x)]$. Not installing the delimiter,
  i.e. substituting $lambda x.cal(E)[punct("val") x]$ for $k$,
  would result in the `cupto` of Gunter et al.

I choose this particular flavor of delimited control precisely because
it is similar to how effect handlers work. It would be interesting to explore
variations of effect handlers which model the other variants
of delimited control (e.g. as summarized by Downen and Ariola).

=== Type System

We have two typing judgments: $Gamma tack V: A$ for values
and $Gamma tack M: A bang E$ for computations.

#align(center, rule-set(
  onerule(
    name: "TV-Var",
    $x: A in Gamma$,
    $Gamma tack x: A$
  ),
  onerule(
    name: "TV-Unit",
    $Gamma tack (): 1$
  ),
  onerule(
    name: "TV-Lam",
    $Gamma, x: A tack M: B bang E$,
    pad(top: 0.33em)[$Gamma tack lambda x.M: A ->^E B$]
  ),
  onerule(
    name: "TC-Val",
    $Gamma tack V: A$,
    $Gamma tack punct("val") V: A bang E$
  ),
  onerule(
    name: "TC-Let",
    $Gamma tack M: A bang E$,
    $Gamma, x: A tack N: B bang E$,
    $Gamma tack elet(x, M, N): B bang E$
  ),
  onerule(
    name: "TC-App",
    $Gamma tack V: A ->^E B$,
    $Gamma tack W: A$,
    $Gamma tack V med W: B bang E$
  ),
  onerule(
    name: "TC-Reset",
    $Gamma tack M: A bang E, A$,
    $Gamma tack angle(M)_0: A bang E$
  ),
  onerule(
    name: "TC-Shift",
    $Gamma, k: A ->^E B tack M: B bang E$,
    $Gamma tack s0 k.M: A bang E, B$
  ),
))

The first six rules (excluding #smallcaps[TC-Reset] and #smallcaps[TC-Shift])
are fairly standard for type-and-effect systems.
The effect annotation can be captured by #smallcaps[TC-Lam]
and reinvoked by #smallcaps[TC-App].
In #smallcaps[TC-Val], we allow values to have any effect type instead of
the most precise type $emptyset$, and in #smallcaps[TC-Let], we require both
computations to share an effect type.

Read bottom-up, rule #smallcaps[TC-Reset] extends the effect type,
while rule #smallcaps[TC-Shift] consumes it.
In #smallcaps[TC-Reset], we mark the _overall_ return type of the
delimited computation (the "answer type") by extending $E$ with $A$.

To type #smallcaps[TC-Shift], we must know the answer type of the
nearest delimiter, which is given by the most recently added (rightmost)
type in the effect list $B$.
The subcomputation $M$ should have this type $B$.
Continuation $k$ receives type $A ->^E B$, where $A$ is the type of
the _overall_ computation $s0 k.M$: intuitively, the shift is a "hole" in the
captured context, and we ought to "plug" that hole with something of the
same type.

=== Examples

We present examples in coarse-grain style.
We introduce strings and integers, along with two primitive functions:
- $sans("length"): sans("Str") -> sans("Int")$
  returns the length of the given string, and
- $sans("replicate"): sans("Str") -> sans("Int") -> sans("Str")$,
  where $sans("replicate") s med n$ concatenates $s$ repeatedly $n$ times.
(Assume these primitives are polymorphic in their effects. A full account of
polymorphism greatly exceeds our current scope.)

*Example 1*. Consider the following term, leaving $M$ abstract for the moment:
$
  reset0(sans("replicate") #raw("\"foo\"")
    reset0(sans("length") s0 k_1. s0 k_2. M))
$

Let $M = k_2 (k_1 med #raw("\"bar\""))$. This term executes safely:

$
  &reset0(sans("replicate") #raw("\"foo\"")
    reset0(sans("length") s0 k_1. s0 k_2. k_2 (k_1 med #raw("\"bar\"")))) \
  ~>
  &reset0(sans("replicate") #raw("\"foo\"")
    (s0 k_2. k_2 (k_1 med #raw("\"bar\"")))[
    (lambda y. reset0(sans("length") y))\/ k_1]) \
  ~>
  &(k_2 (k_1 med #raw("\"bar\"")))[
    lambda y. reset0(sans("length") y) \/ k_1,
    lambda z. reset0(sans("replicate") #raw("\"foo\"") z) \/ k_2
  ] \
  =
  & (lambda z. reset0(sans("replicate") #raw("\"foo\"") z))
    (lambda y. reset0(sans("length") y)) #raw("\"bar\"") \
  ~>
  & (lambda z. reset0(sans("replicate") #raw("\"foo\"") z))
    reset0(sans("length") #raw("\"bar\"")) \
  ~>^*
  & (lambda z. reset0(sans("replicate") #raw("\"foo\"") z)) med 3 \
  ~>
  &reset0(sans("replicate") #raw("\"foo\"") 3)
  ~>^* #raw("\"foofoofoo\"")
$

However, doing so _in general_ is unsafe: this is reflected in our type system
by the fact that $k_1$ is expected to be pure, but is not.
The following derivation fails:

#align(center, rule-set(
  prooftree(rule(
    rule(
      "...",
      rule(
        rule(
          rule(
            rule(
              "...",
              rule(
                $k_1: sans("Str") ->^sans("Str") sans("Int"),
                k_2: sans("Int") ->^emptyset sans("Str"),
                tack k_1: sans("Str") ->^emptyset sans("Int")$,
                "...",
                pad(top: 0.3em, $k_1: sans("Str") ->^sans("Str") sans("Int"),
                k_2: sans("Int") ->^emptyset sans("Str"),
                tack k_1 med #raw("\"bar\""):
                sans("Str") bang sans("Int")$)
              ),
              pad(top: 0.3em, $k_1: sans("Str") ->^sans("Str") sans("Int"),
              k_2: sans("Int") ->^emptyset sans("Str"),
              tack k_2 (k_1 med #raw("\"bar\"")):
              sans("Str") bang emptyset$)
            ),
            $emptyset tack s0 k_1. s0 k_2. k_2 (k_1 med #raw("\"bar\"")):
            sans("Str") bang sans("Str"), sans("Int")$
          ),
          $emptyset tack sans("length") s0 k_1. s0 k_2.
            k_2 (k_1 med #raw("\"bar\"")):
          sans("Int") bang sans("Str"), sans("Int")$
        ),
        $emptyset tack reset0(sans("length") s0 k_1. s0 k_2.
          k_2 (k_1 med #raw("\"bar\""))):
        sans("Int") bang sans("Str")$
      ),
      $emptyset tack sans("replicate") #raw("\"foo\"")
      reset0(sans("length") s0 k_1. s0 k_2. k_2 (k_1 med #raw("\"bar\""))):
      sans("Str") bang sans("Str")$
    ),
    $emptyset tack reset0(sans("replicate") #raw("\"foo\"")
    reset0(sans("length") s0 k_1. s0 k_2. k_2 (k_1 med #raw("\"bar\"")))):
    sans("Str") bang emptyset$
  ))
))

*Example 2.*
To see how this effect might arise, consider the alternative term
(where $s0().M$ is shorthand
for $s0 k.M$ with $k in.not f v(M)$)

$
  reset0(1 + reset0(
    elet(x, s0 k. s0 (). k med 2, s0 (). s0 (). 3)
  ))
$

This term gets stuck during reduction, as follows:

$
  &reset0(1 + reset0(
    elet(x, s0 k. s0(). k med 2, s0(). s0(). 3)
  ))\
  ~>
  &reset0(1 +s0(). k med 2)[
    (lambda y.reset0(elet(x, y, s0 (). s0 (). 3)))\/k
  ]\
  ~> &(lambda y.reset0(elet(x, y, s0 (). s0 (). 3))) med 2 \
  ~> &reset0(elet(x, 2, s0 (). s0 (). 3))\
  ~> &reset0(s0 (). s0 (). 3)\
  ~> &s0 (). 3 cancel(~>, angle: #45deg)
$

This term is ill-typed, as shown by the failing partial derivation below:

#align(center, rule-set(
  prooftree(
    rule(
      rule(
        rule(
          $k: sans("Int") ->^sans("Int") sans("Int") tack
          k: sans("Int") ->^emptyset sans("Int")$,
          $k: sans("Int") ->^sans("Int") sans("Int") tack 2: sans("Int")$,
          pad(top: 0.3em)[
            $k: sans("Int") ->^sans("Int") sans("Int")
            tack k med 2:
            sans("Int") bang emptyset$
          ]
        ),
        pad(top: 0.3em)[
          $k: sans("Int") ->^sans("Int") sans("Int")
          tack
          s0 (). k med 2:
          sans("Int") bang sans("Int")$
        ]
      ),
      $emptyset
      tack
      s0 k. s0 (). k med 2:
      sans("Int") bang sans("Int"), sans("Int")$
    )
  )
))

The effect type of $k$ says that, when run, $k$ may shift to some delimiter with
answer type $sans("Int")$.
We see this occur in the reduction: the function bound to $k$ performs two
shifts, only one of which is captured by the delimiter under the function.
Our type system is right to rule this out.

*Example 1, Revisited.*
To make this term typecheck, we need to add extra control constructs.
Choose $M = reset0(elet(x, k_1 #raw("\"bar\""), s0 ().k_2 med x))$,
and let $Gamma = k_1: sans("Str") ->^sans("Str") sans("Int"),
      k_2: sans("Int") ->^emptyset sans("Str")$ for readability:

#align(center, rule-set(
  prooftree(rule(
    rule(
      rule(
        rule(pad(top: 0.3em,
          $Gamma tack k_1: sans("Str") ->^sans("Str") sans("Int")$)
        ),
        $Gamma tack k_1 #raw("\"bar\""): sans("Int") bang sans("Str")$
      ),
      rule(
        rule(
          rule(pad(top: 0.3em,
            $Gamma, x: sans("Int") tack k_2:
              sans("Int") ->^emptyset sans("Str")$
          )),
          rule(
            $Gamma, x: sans("Int") tack x: sans("Int")$
          ),
          $Gamma, x: sans("Int") tack k_2 med x: sans("Str") bang emptyset$
        ),
        $Gamma, x: sans("Int") tack s0 ().k_2 med x):
        sans("Str") bang sans("Str")$
      ),
      $Gamma tack elet(x, k_1 #raw("\"bar\""), s0 ().k_2 med x):
      sans("Str") bang sans("Str")$
    ),
    $Gamma tack reset0(elet(x, k_1 #raw("\"bar\""), s0 ().k_2 med x)):
    sans("Str") bang emptyset$
  ))
))

The extra reset delimits any shifts done by $k_1$. To typecheck
$k_2$, we add a "dummy shift" that removes the extra reset. (In practice,
this would be better dealt with by subtyping: we know that,
since $k_2$ does not shift, it is safe to include in _any_ context.)

*Example 3*. Suppose we want to flip the order in which we compose the
continuations, as in the following reduction sequence:

$
  &reset0(sans("replicate") #raw("\"foo\"")
    reset0(sans("length") s0 k_1. s0 k_2. k_1 (k_2 med 2))) \
  ~>
  &reset0(sans("replicate") #raw("\"foo\"")
  s0 k_2. k_1 (k_2 med 2))[(lambda y. reset0(sans("length") y))\/ k_1]) \
  ~>
  &(k_1 (k_2 med 2))[
    lambda y. reset0(sans("length") y) \/ k_1,
    lambda z. reset0(sans("replicate") #raw("\"foo\"") z) \/ k_2
  ] \
  =
  &(lambda y. reset0(sans("length") y)) (
    lambda z. reset0(sans("replicate") #raw("\"foo\"") z)) med 2\
  ~>
  &(lambda y. reset0(sans("length") y))
    reset0(sans("replicate") #raw("\"foo\"") 2)\
  ~>^*
  &(lambda y. reset0(sans("length") y)) #raw("\"foofoo\"")
  ~>^* 6
$

Typing this term safely requires _answer type modification_.
Ordinarily, $sans("replicate")$ returns a string, but by hijacking the
continuations, we have modified the computation to integer type.
Tracking this behavior with types is difficult.

== Static Multi-Prompt Control <delim-multi>

We extend the system of @delim-basic with _labels_ for resets and shifts.

This differs from traditional "multi-prompt" systems
(e.g. Dybvig, Peyton Jones, and Sabry) in that we do not have _dynamic_
label creation, i.e. there is no `new-prompt` construct.
Instead, we draw labels from a fixed, statically known set
(which should remind one of operations.)

=== Syntax

$
  "Values" V, W &::= x | () | lambda x.M \
  "Computations" M, N &::= punct("val") V | elet(x, M, N)
    | V med W | reset0l(ell, M) | s0l(ell) k.M \
  "Evaluation contexts" cal(E) &::= [.] | elet(x, cal(E), N)
    | reset0l(ell, cal(E)) \
  "Types" A, B &::= 1 | A ->^E B \
  "Effect types" E, F &::= emptyset | E, ell: A
$

The extensions from @delim-basic consist in the addition of labels $ell$,
drawn from a predetermined set $cal(L)$.
The programmer labels resets and shifts with these $ell$.
We extend the reset evaluation context accordingly.

Effect types are likewise extended with labels:
we associate a label $ell$ with a type $A$.
Unlike row types, we do not permit exchange in these effect lists.

=== Semantics

#align(center, rule-set(
  onerule(
    name: "E-Ctx",
    $M arrow.squiggly N$,
    $cal(E)[M] arrow.squiggly cal(E)[N]$
  )
))

$
  elet(x, punct("val") V, M) &arrow.squiggly M[V\/x]
  & #smallcaps[E-Val]\
  (lambda x.M) med V &arrow.squiggly M[V\/x]
  & #smallcaps[E-App]\
  angle(punct("val") V)^ell_0 &arrow.squiggly punct("val") V
  & #smallcaps[E-Reset]\
  reset0l(ell, cal(E)[s0l(ell) k.M])
  &arrow.squiggly
  M[(lambda x.reset0l(ell, cal(E)[punct("val") x]))\/k]
  quad (ell in.not cal(E))
  & quad #smallcaps[E-Shift]\
$

The only rule which differs from @delim-basic is #smallcaps[E-Shift].
On the left-hand side, we require that the labels on the reset and shift
are matching. The context $cal(E)$ may now contain resets with _other_
labels: side condition $ell in.not cal(E)$ ensures that the reset in question
is the innermost such reset _for label_ $ell$.

=== Type System

#align(center, rule-set(
  onerule(
    name: "TV-Var",
    $x: A in Gamma$,
    $Gamma tack x: A$
  ),
  onerule(
    name: "TV-Unit",
    $Gamma tack (): 1$
  ),
  onerule(
    name: "TV-Lam",
    $Gamma, x: A tack M: B bang E$,
    pad(top: 0.33em)[$Gamma tack lambda x.M: A ->^E B$]
  ),
  onerule(
    name: "TC-Val",
    $Gamma tack V: A$,
    $Gamma tack punct("val") V: A bang E$
  ),
  onerule(
    name: "TC-Let",
    $Gamma tack M: A bang E$,
    $Gamma, x: A tack N: B bang E$,
    $Gamma tack elet(x, M, N): B bang E$
  ),
  onerule(
    name: "TC-App",
    $Gamma tack V: A ->^E B$,
    $Gamma tack W: A$,
    $Gamma tack V med W: B bang E$
  ),
  onerule(
    name: "TC-Reset",
    $Gamma tack M: A bang E, ell: A$,
    $Gamma tack reset0l(ell, M): A bang E$
  ),
  onerule(
    name: "TC-Shift",
    $Gamma, k: A ->^E B tack M: B bang E$,
    $ell in.not F$,
    $Gamma tack s0l(ell) k.M: A bang E, ell: B, F$
  ),
))

Most rules are the same as in @delim-basic. Rule #smallcaps[TC-Reset]
adds the label of the reset alongside the answer type to the effect list.
Rule #smallcaps[TC-Shift] may now "search" the effect list: we only require
that $ell: A$ is the most recent entry with label $ell$,
which is enforced by the condition that $ell in.not F$.
Any labels in $F$ will be _discarded_ in the continuation $k$
and the computation $M$: operationally, we shift outside of their scope.

=== Example

We present in coarse-grain style with integers, strings,
and two labels $a, b$.

Take the following term:
$
  reset0l(a, sans("intToStr")
    reset0l(b, 1 + s0l(a) k. (k med 2 plus.double k med 3)))
$

It is well-typed, as shown by the following derivation
(with some repetition omitted):

#align(center, rule-set(
  prooftree(
    rule(
      rule(
        rule(
          rule(
            rule(
              rule(
                rule(
                  rule(
                    pad(top:0.3em)[
                      $k: sans("Int") ->^emptyset sans("Str") tack
                      k: sans("Int") ->^emptyset sans("Str")$
                    ]
                  ),
                  $...$,
                  pad(top:0.3em)[
                    $k: sans("Int") ->^emptyset sans("Str") tack
                    k med 2:
                    sans("Str") bang emptyset$
                  ]
                ),
                $...$,
                pad(top:0.3em)[
                  $k: sans("Int") ->^emptyset sans("Str") tack
                  k med 2 plus.double k med 3:
                  sans("Str") bang emptyset$
                ]
              ),
              $emptyset tack
              s0l(a) k. (k med 2 plus.double k med 3):
              sans("Int") bang a: sans("Str"), b: sans("Int")$
            ),
            $...$,
            $emptyset tack
            1 + s0l(a) k. (k med 2 plus.double k med 3):
            sans("Int") bang a: sans("Str"), b: sans("Int")$
          ),
          $emptyset tack
          reset0l(b, 1 + s0l(a) k. (k med 2 plus.double k med 3)):
          sans("Int") bang a: sans("Str")$
        ),
        $emptyset tack sans("intToStr")
        reset0l(b, 1 + s0l(b) k. (k med 2 plus.double k med 3)):
        sans("Str") bang a: sans("Str")$
      ),
      $emptyset tack reset0l(a, sans("intToStr")
      reset0l(b, 1 + s0l(a) k. (k med 2 plus.double k med 3))):
      sans("Str") bang emptyset$
    )
  )
))

The term reduces as follows:

$
  &reset0l(a, sans("intToStr")
    reset0l(b, 1 + s0l(a) k. (k med 2 plus.double k med 3))) \
  ~>
  &(k med 2 plus.double k med 3)
  [lambda y.reset0l(a, sans("intToStr") reset0l(b, 1 + y)) \/ k] \
  ~>
  &reset0l(a, sans("intToStr") reset0l(b, 1 + 2)) plus.double
  (lambda y. reset0l(a, sans("intToStr") reset0l(b, 1 + y))) med 3 \
  ~>^*
  &\"3\" plus.double
  (lambda y. reset0l(a, sans("intToStr") reset0l(b, 1 + y))) med 3 \
  ~>
  &\"3\" plus.double reset0l(a, sans("intToStr") reset0l(b, 1 + 3)) \
  ~>^*
  &\"3\" plus.double \"4\" arrow.squiggly \"34\"
$


=== Relation to @delim-basic.

We recover the language of @delim-basic
by restricting ourselves to exactly one label.

We can also probably encode labels
into a label-less language with sums, by re-shifting if the labels
are not equal (similar in spirit to what Forster et al. do).

== Value Injection <delim-value>

We take the language of @delim-multi
and extend resets with the ability to pass values to shifts.

=== Syntax

$
  "Values" V, W &::= x | () | lambda x.M \
  "Computations" M, N &::= punct("val") V | elet(x, M, N)
    | V med W | reset0l(ell, V >> M)| s0l(ell) x med k.M \
  "Evaluation contexts" cal(E) &::= [.] | elet(x, cal(E), N)
    | angle(V >> cal(E))^ell_0 \
  "Types" A, B, C &::= 1 | A ->^E B \
  "Effect types" E, F &::= emptyset | E, ell: A arrow.b.twohead B
$

Values and basic computations remain the same as @delim-multi.
We extend resets $reset0l(ell, V >> M)$ to contain a value $V$.
We extend shifts $s0l(ell) x med k.M$ to bind an additional variable $x$
in $M$.

Effect types still take the form of an ordered list, but
we extend their entries to the form $ell: A arrow.b.twohead B$.
Here, $A$ is the type of the value provided by $ell$,
while $B$ is the answer type of the computation (as seen in prior sections).

=== Semantics

#align(center, rule-set(
  onerule(
    name: "E-Ctx",
    $M arrow.squiggly N$,
    $cal(E)[M] arrow.squiggly cal(E)[N]$
  )
))

$
  elet(x, punct("val") V, M) &arrow.squiggly M[V\/x]
  & #smallcaps[E-Val]\
  (lambda x.M) med V &arrow.squiggly M[V\/x]
  & #smallcaps[E-App]\
  reset0l(ell, V >>punct("val") W) &arrow.squiggly punct("val") W
  & #smallcaps[E-Reset]\
  reset0l(ell, V >> cal(E)[s0l(ell) x med k.M])
  &arrow.squiggly
  M[V\/x, (lambda y.reset0l(ell, V >> cal(E)[punct("val") y]))\/k]
  quad (ell in.not cal(E))
  & quad #smallcaps[E-Shift]\
$

The only rule which significantly changes from @delim-multi
is #smallcaps[E-Shift], where we substitute provided value $V$ for $x$ in
the shift-body $M$.
When reinstalling the reset in the continuation, we do so with the same value.
Discarding a reset (#smallcaps[E-Reset]) ignores the value.

=== Type System

#align(center, rule-set(
  onerule(
    name: "TV-Var",
    $x: A in Gamma$,
    $Gamma tack x: A$
  ),
  onerule(
    name: "TV-Unit",
    $Gamma tack (): 1$
  ),
  onerule(
    name: "TV-Lam",
    $Gamma, x: A tack M: B bang E$,
    pad(top: 0.33em)[$Gamma tack lambda x.M: A ->^E B$]
  ),
  onerule(
    name: "TC-Val",
    $Gamma tack V: A$,
    $Gamma tack punct("val") V: A bang E$
  ),
  onerule(
    name: "TC-Let",
    $Gamma tack M: A bang E$,
    $Gamma, x: A tack N: B bang E$,
    $Gamma tack elet(x, M, N): B bang E$
  ),
  onerule(
    name: "TC-App",
    $Gamma tack V: A ->^E B$,
    $Gamma tack W: A$,
    $Gamma tack V med W: B bang E$
  ),
  onerule(
    name: "TC-Reset",
    $Gamma tack V: A$,
    $Gamma tack M: B bang E, ell: A arrow.b.twohead B$,
    $Gamma tack reset0l(ell, V >> M): B bang E$
  ),
  onerule(
    name: "TC-Shift",
    $Gamma, x: A, k: C ->^E B tack M: B bang E$,
    $ell in.not F$,
    $Gamma tack s0l(ell) x med k.M: C bang E, ell: A arrow.b.twohead B, F$
  ),
))

Again, only rules #smallcaps[TC-Reset] and #smallcaps[TC-Shift] change from
@delim-multi.
In #smallcaps[TC-Reset], we extend (bottom-up) the effect type with
$A arrow.b.twohead B$, where $A$ is the type of the provided value $V$
and $B$ is the answer type (as before).
In #smallcaps[TC-Shift], when typing the body $M$, we extend the context
with the continuation $k$ as before, but also add $x: A$,
where $A$ is given by the left-hand side of the effect type.

=== Relation to Previous Sections

First and foremost: this is _exactly_ the inbound effects of @sync-inbound,
with a different coat of paint.

This system degenerates to that of @delim-multi if we only ever provide the
unit value via resets.

In principle, a label-less system (i.e. @delim-basic)
can similarly be extended with "value injection."
I do not consider this explicitly, since the usefulness of such an extension
is questionable (a single shift would only be able to receive values from
the nearest reset).
If we want to e.g. compose translations, this language might nevertheless
be worth writing out.

I also suspect that value injection is macro-expressible in a simpler system.
Broadly, we encode shift-bodies as abstractions over their non-continuation
variable, and resets immediately apply that function to their value.

== Aside: Local and Global Signatures

Most simply-typed effect systems involve a _global signature_
for operations, which ensures that an operation name _always_
has the same output and return types.
The reader may have noticed that, in the previous subsection,
we have no such signature: type information is, in a sense, _local_.

I argue here that sound typing is doable without a global signature.
I add a global signature to @delim-value as a _specialization_,
and I remove global signatures from ordinary outbound effect handlers
as a _generalization_.

The ramifications of local typing _beyond_ mere soundness
are likewise beyond me. I suspect there are other worthy reasons,
such as programmer convenience, links to the free-monad interpretation,
algorithmic typechecking, etc. to have a global signature.

=== Outbound Global Signatures

We briefly recap the role of a signature in a simply-typed (outbound)
effect handler calculus. We define our signature
$Sigma ::= emptyset | Sigma, sans("op"): A ->> B$ and
implicitly parameterize all typing judgments by a fixed $Sigma$.

The key rules (for performing and handling operations, respectively)
are as follows:

#align(center, rule-set(
  onerule(
    $sans("op"): A ->> B in Sigma$,
    $Gamma tack V: A$,
    $Gamma tack sans("op")(V): B bang E union {sans("op")}$
  ),
  onerule(
    $sans("op"): A ->> B in Sigma$,
    $F = E \\ {sans("op")}$,
    $Gamma, x: A, k: B ->^F C tack M: C bang F$,
    $Gamma tack N: C bang E$,
    $Gamma tack sans("with") (sans("op") x med k mapsto M) sans("handle") N:
      C bang F$
  ),
))

In both rules, we must access $Sigma$ to learn how to type the term.

=== Inbound Global Signatures

In the type system of @delim-value, we had no such global information.
Instead, we _locally accumulated_ a signature through the type derivation.
Recall the #smallcaps[TC-Reset] rule:

#align(center, rule-set(
  onerule(
    name: "TC-Reset",
    $Gamma tack V: A$,
    $Gamma tack M: B bang E, ell: A arrow.b.twohead B$,
    $Gamma tack reset0l(ell, V >> M): B bang E$
  ),
))

We first determine the type $A$ of the injected value $V$.
Then, when typechecking the body $M$, we associate label $ell$
with $A$ via the effect type. When typing a shift $s0l(ell) x med k.N$
inside of $M$, we then know that the free variable $x$ should have type $A$.

Alternatively, we could _globally fix_ such $A$. Define our signature
$Sigma ::= emptyset | Sigma, ell: A$, and implicitly parameterize all typing
judgments by a fixed $Sigma$.
We remove this information from local effect types $E ::= emptyset | E, ell: A$,
i.e. we revert to the local effect-typing system of @delim-multi.
The reset and shift rules become:

#align(center, rule-set(
  onerule(
    name: "TC-Reset*",
    $ell : A_ell in Sigma$,
    $Gamma tack V: A_ell$,
    $Gamma tack M: B bang E, ell: B$,
    $Gamma tack reset0l(ell, V >> M): B bang E$
  ),
  onerule(
    name: "TC-Shift*",
    $ell : A_ell in Sigma$,
    $Gamma, x: A_ell, k: C ->^E B tack M: B bang E$,
    $ell in.not F$,
    $Gamma tack s0l(ell) x med k.M: C bang E, ell: B, F$
  ),
))

As in @delim-multi, we still track answer types alongside labels. The
injected-value types, however, are now given by $Sigma$.

This system is _more conservative_ than the purely-local system.
For instance, the following term is well-typed via the purely-local
system, but there exists no well-formed $Sigma$ that admits it under
the global system:

$
  reset0l(ell, 1 >> reset0l(ell, #raw("\"hello\"") >> s0l(ell) x med k. x))
$

The issue under a global signature is that we associate the same label $ell$
with two different injection types ($sans("Int")$ and $sans("Str")$).
This poses no difficulty under a local system: when assigning a type
to $x$, we simply take the most recent entry in our local signature
($sans("Str")$).

*Fixing Answer Types*. If we like, we can similarly fix the answer types
of resets in a global signature. In other words, every reset with label $ell$
must have the same type $A$.

To do so, we again move information from our local effect type $E$ to our
signature $Sigma$. The signature now has form
$Sigma ::= emptyset | Sigma, ell: A arrow.b.twohead B$,
where $A$ is the injected value type and $B$ is the answer type.
Our effect types $E$ are now just lists of labels.
(Order still matters when we want to account for bypassed non-matching labels.)

#align(center, rule-set(
  onerule(
    name: "TC-Reset**",
    $ell : A arrow.b.twohead B in Sigma$,
    $Gamma tack V: A$,
    $Gamma tack M: B bang E, ell$,
    $Gamma tack reset0l(ell, V >> M): B bang E$
  ),
  onerule(
    name: "TC-Shift**",
    $ell : A arrow.b.twohead B in Sigma$,
    $Gamma, x: A, k: C ->^E B tack M: B bang E$,
    $ell in.not F$,
    $Gamma tack s0l(ell) x med k.M: C bang E, ell, F$
  ),
))

Such a system would rule out the following term,
since the two resets have irreconcilable answer types
($sans("Int")$ and $sans("Str")$):
$
  reset0l(ell, sans("intToStr") reset0l(ell, 1))
$

*Which Approach is Best?* Ahman and Pretnar fix injected types with a signature
but let answer types vary (i.e. they adopt #smallcaps[TC-Reset\*] and
#smallcaps[TC-Shift\*] above).

To me, fixing answer types seems much too restrictive.
I am undecided whether letting injected types vary is helpful enough to
outweigh any downsides (and I am unsure of any practical downsides).

=== Local-Signature Outbound Effects

The "local-signature" approach is readily adaptable to
an otherwise traditional outbound system. The syntax and type system
are as follows:

$
  "Values" V, W &::= x | () | lambda x.M \
  "Computations" M, N &::= punct("val") V | elet(x, M, N) | V med W  \
    &| sans("op")(V)
    | punct("with") (sans("op") x med k mapsto M) punct("handle") N \
  "Evaluation contexts" cal(E) &::= [.] | elet(x, cal(E), N)
    | punct("with") (sans("op") x med k mapsto M) punct("handle") cal(E)\
  "Types" A, B, C &::= 1 | A ->^E B \
  "Effect types" E, F &::= emptyset | E, ell: A ->> B
$

#align(center, rule-set(
  onerule(
    name: "TV-Var",
    $x: A in Gamma$,
    $Gamma tack x: A$
  ),
  onerule(
    name: "TV-Unit",
    $Gamma tack (): 1$
  ),
  onerule(
    name: "TV-Lam",
    $Gamma, x: A tack M: B bang E$,
    pad(top: 0.33em)[$Gamma tack lambda x.M: A ->^E B$]
  ),
  onerule(
    name: "TC-Val",
    $Gamma tack V: A$,
    $Gamma tack punct("val") V: A bang E$
  ),
  onerule(
    name: "TC-Let",
    $Gamma tack M: A bang E$,
    $Gamma, x: A tack N: B bang E$,
    $Gamma tack elet(x, M, N): B bang E$
  ),
  onerule(
    name: "TC-App",
    $Gamma tack V: A ->^E B$,
    $Gamma tack W: A$,
    $Gamma tack V med W: B bang E$
  ),
  onerule(
    name: "TC-Op",
    $Gamma tack V: A$,
    $ell in.not F$,
    $Gamma tack sans("op")(V): B bang E, sans("op"): A ->> B, F$
  ),
  onerule(
    name: "TC-Hdl",
    $Gamma, x: A, k: B ->^E C tack M: C bang E$,
    $Gamma tack N: C bang E, sans("op"): A ->> B$,
    $Gamma tack punct("with") (sans("op") x med k mapsto M) punct("handle") N:
    C bang E$
  ),
))

Rule #smallcaps[TC-Hdl] introduces entry $sans("op"): A ->> B$ to the effect
type in the handled computation $N$,
where $A$ is the parameter type of the operation and $B$ is the result type.
Rule #smallcaps[TC-Op] uses this (local!) information to ensure its argument
is well-typed and to determine the result type.

== Typing Async-Inbound Effects with Continuations

Adapting our approach to _asynchronous_ effects poses a particular challenge:
our strategy of ordering labels in a list no longer applies.
A computation may be prepared to receive more than one interrupt at a time,
and the act of receiving may introduce _new_ handlers for further interrupts.

Thankfully, the adaptation turns out fairly simple: effect types are now _trees_
instead of lists.

$
  "Effect types" E, F &::= emptyset | E, sans("op") mapsto (A, F)
$

If a computation has effect type $E$, it will handle all interrupts
in its domain $sans("dom")(E)$.

If $sans("op") mapsto (A, F) in E$ and a computation with effect type $E$
handles $sans("op")$, it will _then_ handle all interrupts in $F$
_and_ those in $E$ except for $sans("op")$. ($F$ types the handlers that are
installed by the $sans("op")$ handler.)

This local effect context also tracks the answer type $A$ of the
enclosing interrupt, which is needed to type the continuation.

We introduce a global signature
$Sigma ::= emptyset | Sigma, sans("op") mapsto A$ to type interrupt payloads.
As usual, all typing judgments are implicitly parameterized by a fixed $Sigma$.

#align(center, rule-set(
  onerule(
    name: "TV-Var",
    $x: A in Gamma$,
    $Gamma tack x: A$
  ),
  onerule(
    name: "TV-Unit",
    $Gamma tack (): 1$
  ),
  onerule(
    name: "TV-Lam",
    $Gamma, x: A tack M: B bang E$,
    pad(top: 0.33em)[$Gamma tack lambda x.M: A ->^E B$]
  ),
  onerule(
    name: "TV-Now",
    $Gamma tack V: A$,
    $Gamma tack punct("now") V: angle(A)$
  ),
  onerule(
    name: "TC-Val",
    $Gamma tack V: A$,
    $Gamma tack punct("val") V: A bang E$
  ),
  onerule(
    name: "TC-Let",
    $Gamma tack M: A bang E$,
    $Gamma, x: A tack N: B bang E$,
    $Gamma tack elet(x, M, N): B bang E$
  ),
  onerule(
    name: "TC-App",
    $Gamma tack V: A ->^E B$,
    $Gamma tack W: A$,
    $Gamma tack V med W: B bang E$
  ),
  onerule(
    name: "TC-Await",
    $Gamma tack V: angle(A)$,
    $Gamma tack punct("await") V: A bang E$
  ),
  onerule(
    name: "TC-Prom",
    $E[sans("op")] = (C, F)$,
    $Gamma, x: Sigma[sans("op")], k: angle(C) -->^(E, F) A tack M: A bang E,F$,
    $Gamma, p: angle(C) tack N: B bang E$,
    $Gamma tack eprom("op", x med k, M, p, N): B bang E$
  ),
  onerule(
    name: "TC-Inter",
    $Gamma tack V: Sigma[sans("op")]$,
    $Gamma tack M: A bang E, sans("op") mapsto (A, F)$,
    $Gamma tack einter("op", V, M): A bang E, F$
  ),
))

= Non-Deterministic Concurrency

Isolating the "asynchronous" part of asynchronous effects.

== First-Class Asynchrony

=== Syntax

The language is a $lambda$-calculus in a fine-grain call-by-value style.
It lacks a $punct("let")$ statement: instead,
we _decompose_ $punct("let")$s into two distinct constructs,
$punct("async")$ and $punct("await")$.
The $punct("async")$ construct introduces non-deterministic concurrency,
and its behavior is constrained (sequenced) by $punct("await")$.

Values $punct("now") V$ represent the result of a concurrent computation,
which have the "later type" $circle A$.
The $punct("await")$ construct eliminates $punct("now")$ and $circle$.

Evaluation contexts are notable for permitting reduction
under _both_ subcomputations of $punct("async")$.
This induces nondeterminism, in that whenever we have
an $punct("async")$ construct, we can choose which subcomputation
to reduce (unless one is blocked by an $punct("await")$).

$
  "Values" V, W &::= x | () | lambda x.M | punct("now") V \
  "Computations" M, N &::= punct("val") V | easync(x, M, N)
  | V med W | eawait(x, V, M) \
  "Evaluation Contexts" cal(E) &::=
  [.] | easync(x, cal(E), N) | easync(x, M, cal(E)) \
  "Types" A, B &::= 1 | A -> B | circle A
$

=== Typing Rules

We have judgments $Gamma tack_v V : A$ for values
and $Gamma tack_m M : A$ for computations.
Rules are as expected.

#align(center, rule-set(
  onerule(
    name: "TV-Var",
    $x: A in Gamma$,
    $Gamma tack_v x: A$
  ),
  onerule(
    name: "TV-Unit",
    $Gamma tack_v (): 1$
  ),
  onerule(
    name: "TV-Lam",
    $Gamma, x: A tack_m M: B$,
    $Gamma tack_v lambda x.M: A -> B$
  ),
  onerule(
    name: "TV-Now",
    $Gamma tack_v V: A$,
    $Gamma tack_v punct("now") V: circle A$
  ),
  onerule(
    name: "TC-Val",
    $Gamma tack_v V: A$,
    $Gamma tack_m punct("val") V: A$
  ),
  onerule(
    name: "TC-Async",
    $Gamma tack_m M: A$,
    $Gamma, x: circle A tack_m N: B$,
    $Gamma tack_m easync(x, M, N): B$
  ),
  onerule(
    name: "TC-App",
    $Gamma tack_v V: A -> B$,
    $Gamma tack_v W: A$,
    $Gamma tack_m V med W: B$
  ),
  onerule(
    name: "TC-Await",
    $Gamma tack_v V: circle A$,
    $Gamma, x: A tack_m M: B$,
    $Gamma tack_m eawait(x, V, M): B$
  ),
))

=== Operational Semantics

#align(center, rule-set(onerule(
  name: "EC-Ctx",
  $M ~> N$,
  $cal(E)[M] ~> cal(E)[N]$
)))

$
  easync(x, punct("val") V, M) &~> M[punct("now") V\/x] & #smallcaps[E-Val]\
  eawait(x, punct("now") V, M) &~> M[V\/x] & quad #smallcaps[E-Await]\
  (lambda x.M) med V &~> M[V\/x] & #smallcaps[E-App]\
$

=== Discussion

It is easy to see that this language is type-safe by progress and preservation.
I conjecture that the language is both confluent and terminating,
although this is slightly tricky to prove because of the nondeterminism.

*Relations to other calculi.*
The asynchronous calculus _generalizes_ the standard synchronous FGCBV calculus
as follows:
$
  trans(elet(x, M, N)) eq.delta easync(p, M, (eawait(x, p, N)))
$

We can translate the calculus into Fowler et al.'s $lambda_("ch")$ as follows:

$
  trans(easync(x, M, N)) &eq.delta
  elet(x, punct("newCh"),(
    punct("spawn") (elet(r, trans(M), punct("give") r med x)) \;
    trans(N))) \
  trans(eawait(x, V, M)) &eq.delta
  elet(x, punct("take") trans(V),
  (punct("give") x med trans(V); trans(M)))
$

*Relation to asynchronous effects.*
Ahman and Pretnar's asynchronous effects is _not_ given by the mere combination
of these $punct("async")$ constructs with generalized delimited control.
Intuitively, both of these features mess with evaluation contexts,
and getting their combination right is tricky and error-prone.

The obvious problem is scope-escape, as with $x$ in the following example:

$
  &reset0(easync(x, M, s0 k. eawait(y, x, punct("val") y)))
  ~> &eawait(y, x, punct("val") y)
$

In general, shifting past $punct("async")$ binders is clearly unsound.

Ahman and Pretnar's bubbling semantics addresses this issue by propagating
promises _outside_ of delimiters before any shifts can occur.
The promise-bound variables are therefore in scope of shifts.

With all that said, an adequately nuanced language should satisfy:
$
  trans(eprom("op", x med k, M, p, N))
  eq.delta
  easync(p, punct("handle") ("op" x med k mapsto M), N)
$

== An Adequate Semantics for AE

My earlier semantics for asynchronous effects suffers from this scope-escape
problem. I reformulate a fixed version here.

=== Syntax

$
  "Values" V, W &::= x | () | lambda x.M | (V, W) | punct("now") V \
  "Computations" M, N &::= punct("val") V | elet(x, M, N)
  | V med W | punct("fst") V | punct("snd") V \
& | eprom("op", x, M, p, N)
  | punct("await")(V) \
& | einter("op", V, M) \
  grey("Promise Contexts " cal(P)) &::=
  [.] | eprom("op", x, M, p, cal(P)) \
  grey("Pure Contexts " cal(F)) &::=
  [.] | elet(x, cal(F), M) \
  grey("Evalutation Contexts " cal(E)) &::=
  [.] | elet(x, cal(E), M) | eprom("op", x, M, p, cal(E)) \
  & | einter("op", V, cal(E))\
  "Variables" x, y, p, q &in sans("Var") \
  "Operation names" sans("op") &in Sigma
$

#align(center, rule-set(
  onerule(
    name: "E-Ctx",
    $M arrow.squiggly N$,
    $cal(E)[M] arrow.squiggly cal(E)[N]$
  )
))

$
  elet(x, cal(P)[punct("val") V], M)
  &arrow.squiggly
  cal(P)[M[V\/x]] & #smallcaps("E-Val")\
  (lambda x.M) med V &arrow.squiggly M[V\/x] & #smallcaps("E-App")\
  punct("fst") (V, W) &arrow.squiggly punct("val") V & #smallcaps("E-Fst")\
  punct("snd") (V, W) &arrow.squiggly punct("val") W & #smallcaps("E-Snd")\
  punct("await now") V &arrow.squiggly punct("val") V & #smallcaps("E-Await")\
  einter("op", W, punct("val") V)
  &arrow.squiggly
  punct("val") V
  & #smallcaps("E-Disc")
  $$
  &einter("op", V, cal(F)[eprom("op", x, M, p, N)])
  & quad #smallcaps("E-Prom") \
  &arrow.squiggly
  elet(p, M[V\/x], einter("op", V, cal(F)[N])) \
  &einter("op", V, cal(F)[eprom("op'", x, M, p, N)])
  & quad #smallcaps("E-Fwd") \
  &arrow.squiggly
  eprom("op'", x, M, p, einter("op", V, cal(F)[N]))
  &quad ("where" sans("op") eq.not sans("op'")) \
$

// Examples: pre-emptive concurrency, reactivity, classic actors

With respect to the original algebraic semantics,
it is easy to show a _simulation_ result.
Denote the algebraic semantics by $|->$:
we have that, if $M ~> N$, then $M |->^+ N$.

More difficult is showing _reflection_: the property that,
if $M |-> N$, then there is some $N'$ such that $M ~> N'$ and $N |->^* N'$.
The offending case is that of "let-algebraicity":
$
  elet(x, eprom("op", y, M, p, N_1), N_2)
  |->
  eprom("op", y, M, p, elet(x, N_1, N_2))
$
The context-based semantics is _unable_ to pull $punct("promise")$s out of
$punct("let")$s arbitrarily: in fact, this was a design _goal_.
However, this case is impossible to show unless we know $N_1$ terminates.
If we had this, we could let $N' = eprom("op", y, M, p, N_2[V\/x])$.
But this would require a typed setting (untyped is clearly non-terminating),
and even then, proving termination would be hard!

Thus, a route based on observational equivalence
might be the right choice here...

=== Progress

Our "result forms" are complicated due to
(a) the possibility of blocking awaits
and (b) the non-uniqueness of evaluation contexts.
Nevertheless, we can adapt the definitions of Ahman and Pretnar's
_original_ formulation. (The extended version introduces extra
"algebraic" step rules to simplify result forms.)

We write $p hourglass M$ to say that computation
$M$ is waiting on variable $p$,
which is defined as follows:

#align(center)[#rule-set(
  onerule($p hourglass punct("await") p$),
  onerule(
    $p hourglass M$,
    $p hourglass elet(x, M, N)$
  ),
  onerule(
    $p hourglass M$,
    $p hourglass einter("op", V, M)$
  )
)]

We can then define judgment "$Psi "blocks" M$"
as follows, where $Psi$ is a set of variables:

#align(center)[#rule-set(
  onerule(
    $p in Psi$,
    $p hourglass M$,
    $Psi "blocks" M$
  ),
  onerule(
    $Psi "blocks" M$,
    $Psi "blocks" elet(x, M, N)$
  ),
  onerule(
    $Psi, p "blocks" N$,
    $Psi "blocks" eprom("op", x med k, M, p, N)$
  )
)]

The changes from Ahman and Pretnar's original definition are that
we add $punct("let")$s to the "blocks" judgment (which they call
$sans("RunRes")$) and remove $punct("val")$s.

We have that if $Psi "blocks" M$, then there is no $N$
with $M ~> N$.

We distinguish blocked computations from _expectant_
computations, which merely have the form $cal(P)[punct("val") V]$.

Progress then characterizes computations into three kinds:
able-to-reduce, expectant, or blocked.

(Possible to-do: relate result forms to effect type?
I want to be able to say, e.g., if $M$ is expectant
and $E = emptyset$, then $M equiv punct("val") V$.)

== Integrating Basic DC: Semantics

I see two potential avenues for integrating delimited control into
our core calculus:
we can either restrict the _semantics_ or the _type system_
to prohibit the scope-escape problem mentioned above.

Given that Ahman and Pretnar's language ensures scope-safety
via semantics (for this problem),
we explore this avenue first.

$
  "Values" V, W &::= x | () | lambda x.M | punct("now") V \
  "Computations" M, N &::= punct("val") V | easync(x, M, N)
  | V med W | eawait(x, V, M)
  | reset0(M) | s0 k.M\
  "Pure Contexts" cal(F) &::= [.] | easync(x, cal(F), M) \
  "Evaluation Contexts" cal(E) &::= cal(F)[cal(E)]
    | easync(x, M, cal(E)) | reset0(cal(E))
$

#align(center, rule-set(onerule(
  name: "E-Ctx",
  $M ~> N$,
  $cal(E)[M] ~> cal(E)[N]$
)))

$
  easync(x, punct("val") V, M) &~> M[V\/x] & #smallcaps[E-Val]\
  (lambda x.M) med V &~> M[V\/x] & #smallcaps[E-App]\
  eawait(x, punct("now") V, M) &~> M[V\/x] & #smallcaps[E-Await]\
  reset0(cal(F)[s0 k.M]) &~> M[(lambda x.reset0(cal(F)[punct("val") x]))\/k]
  & #smallcaps("E-Shift")
$

By ensuring our shift-captured evaluation contexts are in
"head position",
we guarantee that $cal(F)$ does not bind any variables in $M$,
so evaluating $M$ _outside of_ $cal(F)$ is safe.

This approach has the (possibly unfortunate) side-effect of
making $s0$ a "semi-blocking" operation.
If we have $easync(x, M, N)$, we expect both of $M$ and $N$
to be able to reduce until $N$ hits an $punct("await")$.
However, if $N = s0 k.N'$, $N$ is now blocked until $M$ reduces fully.

== Integratic Basic DC: Types

Ahman and Pretnar introduce a _Fitch-style modal type system_
as an extension to address a similar scope-escape problem for
other effects (namely signaling and spawning).
We can adapt this approach for shifts.

=== Syntax

We add back basic effect-typing to our language,
and we also add _boxing/unboxing_.
Symbol $\#$ denotes our "lock" in the type context.

$
  "Values" V, W &::= x | () | lambda x.M | punct("now") V | punct("box") V \
  "Computations" M, N &::= punct("val") V | easync(x, M, N)
  | V med W | eawait(x, V, M) \
  &quad | reset0(M) | s0 k.M | punct("unbox") V\
  "Evaluation Contexts" cal(E) &::= [.] | easync(x, cal(E), M)
    | easync(x, M, cal(E)) | reset0(cal(E)) \
  "Types" A, B &::= 1 | A ->^E B | circle A | square A \
  "Effects" E, F &::= emptyset | E, A \
  "Type contexts" Gamma &::= emptyset | Gamma, x : A
    | Gamma, \#
$

=== Semantics

Same as before, except we allow shifting underneath an arbitrary
evaluation context,
and we add the obvious rule for unboxing.

#align(center, rule-set(onerule(
  name: "E-Ctx",
  $M ~> N$,
  $cal(E)[M] ~> cal(E)[N]$
)))

$
  easync(x, punct("val") V, M) &~> M[V\/x] & #smallcaps[E-Val]\
  (lambda x.M) med V &~> M[V\/x] & #smallcaps[E-App]\
  eawait(x, punct("now") V, M) &~> M[V\/x] & #smallcaps[E-Await]\
  reset0(cal(E)[s0 k.M]) &~> M[(lambda x.reset0(cal(E)[punct("val") x]))\/k]
  & quad #smallcaps("E-Shift") \
  punct("unbox box") V &~> punct("val") V & #smallcaps[E-Unbox]\
$

=== Type System

We first define _stable_ types (i.e. those that can be used
at any point) as follows:

#align(center, rule-set(
  onerule(
    name: "St-One",
    $1 "stable"$
  ),
  onerule(
    name: "St-Box",
    $square A "stable"$
  )
))

This notably excludes "later types" $circle A$,
and functions $A ->^E B$ (which may close over later-types).
If we had other ground types, e.g. products $A times B$,
we could judge them stable so long as $A$ and $B$ are stable.

We have judgments $Gamma tack V : A$ for values
and $Gamma tack M : A bang E$ for computations, as usual.
Auxiliary judgment $\# in.not Gamma$ is defined
as expected.

#align(center, rule-set(
  onerule(
    name: "TV-Var",
    $A "stable" or \# in.not Gamma'$,
    $Gamma, x: A, Gamma' tack x : A$
  ),
  onerule(
    name: "TV-Unit",
    $Gamma tack () : 1$
  ),
  onerule(
    name: "TV-Lam",
    $Gamma, x: A tack M : B bang E$,
    pad(top: 0.3em)[
      $Gamma tack lambda x.M : A ->^E B$
    ]
  ),
  onerule(
    name: "TV-Now",
    $Gamma tack V : A$,
    $Gamma tack punct("now") V: circle A$
  ),
  onerule(
    name: "TV-Box",
    $Gamma, \# tack V : A$,
    $Gamma tack punct("box") V: square A$
  ),
  onerule(
    name: "TC-Val",
    $Gamma tack V: A$,
    $Gamma tack punct("val") V: A bang E$,
  ),
  onerule(
    name: "TC-Async",
    $Gamma tack M: A bang E$,
    $Gamma, x : circle A tack N : B bang E$,
    $Gamma tack easync(x, M, N): B bang E$
  ),
  onerule(
    name: "TC-App",
    $Gamma tack V : A ->^E B$,
    $Gamma tack W : A$,
    $Gamma tack V med W : B bang E$
  ),
  onerule(
    name: "TC-Await",
    $Gamma tack V : circle A$,
    $Gamma, x : A tack M : B bang E$,
    $Gamma tack eawait(x, V, M): B bang E$
  ),
  onerule(
    name: "TC-Unbox",
    $Gamma tack V : square A$,
    $Gamma tack punct("unbox") V: A bang E$
  ),
  onerule(
    name: "TC-Reset",
    $Gamma tack M : A bang E , A$,
    $Gamma tack reset0(M) : A bang E$
  ),
  onerule(
    name: "TC-Shift",
    $Gamma, \#, k: A ->^E B tack M : B bang E$,
    $Gamma tack s0 k.M : A bang E, B$
  ),
))

The key is that rule #smallcaps[TC-Shift] introduces a lock,
and so its body may only use stable values (and $k$).

=== Discussion

*Overrestriction?*
The modal type system rules out some (possibly desired) behavior
from Ahman and Pretnar's calculus. Take the following term
(in the original calculus):

$
  &eprom("op", x, M, p,
    eprom("waitForOp", y, elet(z, punct("await") p, M'), q, N))
$

The purpose of $sans("waitForOp")$ is to block on the promise $p$,
and once fulfilled, do some postprocessing in $M'$.

The important bit here is that
we can receive $sans("op")$ and $sans("waitForOp")$ _in either order_.
Say we receive $sans("op")$ first (using shallow interrupts for brevity):

$
  &einter("op", V, eprom("op", x, M, p,
    \ &quad eprom("waitForOp", y,
    elet(z, punct("await") p, M'), q, N)))\
  ~>& elet(p, M[V\/x],
    eprom("waitForOp", y, elet(z, punct("await") p, M'), q, N))\
  ~>^*& elet(p, punct("val now") W,
    eprom("waitForOp", y, elet(z, punct("await") p, M'), q, N))\
  ~>& eprom("waitForOp", y, elet(z, punct("await now") W, M'), q, N)\
$

Whenever the above computation now receives $sans("waitForOp")$,
it can proceed immediately with $M'$.

Say instead that we receive $sans("waitForOp")$ first:

$
  &einter("waitForOp", V, eprom("op", x, M, p, \
    &quad eprom("waitForOp", y, elet(z, punct("await") p, M'), q, N)))\
  ~>&eprom("op", x, M, p, einter("waitForOp", V, \
    &quad eprom("waitForOp", y,
      elet(z, punct("await") p, M'), q, N)))\
  ~>&eprom("op", x, M, p,
    elet(q, (elet(z, punct("await") p, M')), N))\
$

The above computation is blocked until receiving $sans("op")$.

Returning to the modal system: I don't see a way of replicating this behavior.
The original term is clearly untypeable, since
the subcomputation for $sans("waitForOp")$ uses a promise variable $p$.
We can write a term that implements one order or another, but not both
simultaneously.

*Semantic Difference.*
Type systems aside, the two calculi have demonstrably different semantics.
Take the following term:
$
  &eprom("op", x, M, p, eprom("op'", y, M', q, N))
$

Say we receive $sans("op'")(V)$. In the original calculus,
we step to the following (again using shallow interrupts for brevity):

$
  &eprom("op", x, M, p, elet(q, M'[V\/y], N))
$

Notably, computation $M'[V\/y]$ can _still be interrupted_ by $sans("op")$:

$
  &einter("op", W, eprom("op", x, M, p, elet(q, M'[V\/y], N)))\
  ~>& elet(p, M[W\/x], elet(q, M'[V\/y], N))
$

However, in the new calculus, receiving $sans("op'")(V)$ gives us
(with the trivial continuation):
$
  elet(q, M'[V\/y], eprom("op", x, M, p, N))
$

Now, computation $M'[V\/y]$ is no longer interruptable by $sans("op")$:
a new interrupt must "wait" until $M'[V\/y]$ finishes until it can
interact with the promise handler beneath it.

Whether this difference is a _problem_, a _benefit_, or simply a _difference_
is unclear to me.