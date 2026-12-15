# Left translation at an involution

Let $Q$ be a finite simple noncommutative automorphic loop of even order.
Write $e$ for its identity, $H=\operatorname{Inn}(Q)$ for its inner mapping
group and $L_b$ for left translation by $b$. The conclusion of
[InnerSquare.lean](../Palomar/InnerSquare.lean) is

$$
c^{-1}=c \quad\Longrightarrow\quad L_c^2=1.
$$

The statement includes $c=e$. Right translations then have the same
property by [`Loop.involution_right_sq`](../Palomar/InnerShift.lean#L33).

## A finite group lemma

Suppose a finite group $H$ has no nontrivial abelian normal subgroup.
Let $Y=\langle S\rangle$ be normal in $H$. For $t\in H$, define

$$
I_t=\{u\in H : tut^{-1}=u^{-1},\ |u|\text{ odd}\},\qquad
D_t=I_t\cap C_H(I_t),\qquad B_t=\langle D_t\rangle.
$$

Use the convention $[g,t]=gtg^{-1}t^{-1}$. The lemma
[`InvolutionDisplacement.centralizes`](../Palomar/InnerSquare.lean#L119) states that

$$
\big(\forall g\in S,\ [g,t]\in D_t\big)
  \quad\Longrightarrow\quad Y\le C_H(t).
$$

First, $B_t$ is abelian because its generators commute pairwise. Every
element of $C_H(t)$ preserves $I_t$ and $D_t$ by conjugation, so it
normalizes $B_t$.

Fix $g\in S$ and put $v=[g,t]$. Since $v$ has odd order, it has a square
root $w$ in $\langle v\rangle$, for instance $w=v^{(|v|+1)/2}$. In
particular $w\in B_t$ and $twt^{-1}=w^{-1}$. The calculation

$$
[w^{-1}g,t]=w^{-1}[g,t]\,(twt^{-1})=w^{-1}w^2w^{-1}=1
$$

gives $g\in B_t C_H(t)$. Hence $Y$ normalizes $B_t$. The intersection
$A=Y\cap B_t$ is abelian and normal in $Y$. It contains every $[g,t]$
with $g\in S$, since normality of $Y$ in $H$ gives $[g,t]\in Y$.

To see that $A=1$, suppose otherwise and take a minimal nontrivial normal
subgroup $P$ of $Y$ inside $A$. Its conjugates under $H$ are also minimal
normal subgroups of $Y$ because $Y$ is normal in $H$. Two distinct such
subgroups have trivial intersection and commute, as their commutator is
contained in the intersection. Each conjugate is itself abelian. Therefore
the normal closure in $H$ of any nonidentity element of $P$ is nontrivial
and abelian, a contradiction. This is
[`InvolutionDisplacement.subnormal_abelian_eq_bot`](../Palomar/InnerSquare.lean#L32).

We have now shown $[g,t]=1$ for all $g\in S$, proving the lemma.

## Applying the lemma to the loop

For each $b=b^{-1}$ put $h_b=L_b^2$ and write $P_b$ for the inner step
[`Loop.innerStep`](../Palomar/InnerUnique.lean#L44), the product $d_b J=L_b J L_b^{-1}J$ of the label at $b$ with inversion $J$.
Both belong to $H$ and $P_b^2=1$. Put $S=\{h_b:b=b^{-1}\}$. Since every
$g\in H$ preserves the loop operation, $g h_b g^{-1}=h_{g(b)}$. Thus
$Y=\langle S\rangle$ is [normal in $H$](../Palomar/InnerSquare.lean#L157).

Fix $c=c^{-1}$ and set $t=P_c$. The results in
[the inner group argument](INNER_GROUP.md) give the hypotheses of the
finite group lemma.

* [`Loop.inn_normal_nonabelian`](../Palomar/InnerRadical.lean#L175) excludes nontrivial abelian normal subgroups
  of $H$.
* For $h_b\in S$, the commutator $v=[h_b,P_c]$ has odd order by
  [`Loop.square_step_odd`](../Palomar/InnerShiftOdd.lean#L19). Conjugation by $P_c$ inverts $v$ since $P_c^2=1$.
* [`Loop.square_step_exchange`](../Palomar/InnerShift.lean#L76) gives
  $v=[P_b,h_c]=[h_c,P_b]^{-1}$. By [`Loop.square_step_centralizes`](../Palomar/InnerShift.lean#L130),
  $[h_c,P_b]$ commutes with every member of $I_{P_c}$. Thus $v\in D_{P_c}$.

It follows that [$Y$ centralizes $P_c$](../Palomar/InnerSquare.lean#L172). The equivalence
[`Loop.commute_innerStep_iff`](../Palomar/InnerUnique.lean#L62) says that every member of $Y$ therefore fixes
$c$. By [`Loop.inn_normal_fixed'`](../Palomar/InnerUnique.lean#L97), a nontrivial normal subgroup of $H$ can
fix only $e$ in common. Hence either $Y=1$ or $c=e$, and in both cases
$L_c^2=1$. This is [`Palomar.Loop.left_square_of_involution`](../Palomar/InnerSquare.lean#L193).

The [coprime translation argument](COPRIME.md) uses this conclusion.
