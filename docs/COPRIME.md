# Odd displacements and coprime translations

The key conclusion is [existence of a nonidentity right translation centralizing all involution translations on the left](../Palomar/DiagonalCoprime.lean#L90). The first part of the argument uses only an odd-order inner mapping inverted by an involution step. The assumption $L_b^2=1$ for involutions $b$ enters at the end. This order of proof matters because the earlier displacement calculation also helps establish that assumption.

## Notation and inputs

Let $Q$ be a finite automorphic loop with identity $e$. Products of permutations act from right to left. Write $L_x(y)=xy$, $R_x(y)=yx$, $G=\operatorname{Mlt}(Q)$ and $H=G_e$. Every element of $H$ is a loop automorphism. In particular it commutes with inversion $J$ and conjugates translations by acting on their subscripts. Write $[a,b]=aba^{-1}b^{-1}$ for permutations.

The label and step at a point $x$ are

$$
d_x=L_x J L_x^{-1}=R_x J R_x^{-1},
\qquad P_x=d_x J=L_xR_{x^{-1}}^{-1}.
$$

We assume that the labels separate points. In a simple automorphic loop this follows from $J\ne1$, since equality of labels is a $G$-invariant equivalence relation, and a constant label would make $J$ commute with every translation and fix every point. See [label equivariance](../Palomar/Labels.lean#L45) and [step injectivity](../Palomar/InnerUnique.lean#L26).

The following identities will be used throughout.

$$
\begin{aligned}
d_{g(x)}&=g d_x g^{-1} &&(g\in G),\\
P_{h(x)}&=hP_xh^{-1} &&(h\in H),\\
JP_xJ&=P_x^{-1}=P_{x^{-1}},\\
P_{xy}&=L_xP_yL_x^{-1}P_x
       =R_yP_xR_y^{-1}P_y,\\
P_x(e)&=x^2,\qquad P_{x^n}=P_x^n &&(n\in\mathbb Z).
\end{aligned}
$$

The two expressions for $P_{xy}$ follow by transporting labels. To prove the power identity, translations at powers of one element commute with each other. In particular $L_x$ commutes with $P_x=L_xR_{x^{-1}}^{-1}$. The recurrence $P_{x^{n+1}}=L_xP_{x^n}L_x^{-1}P_x$ now gives the result in both directions from $n=0$. See [the translation calculus](PROOF.md#definitions-and-the-translation-calculus) for the elementary proof of power-associativity and the commutation used here. The corresponding assertion about powers of translations will be proved below for specific points.

Lean references include [commutation of translations at powers](../Palomar/Powers.lean#L101), [step formulas](../Palomar/InnerRotation.lean#L34), [the left formula](../Palomar/InnerUnique.lean#L30) and [powers of steps](../Palomar/DiagonalPower.lean#L19).

## An involution and its odd rotations

Fix $c$ with $c^{-1}=c$. Throughout, a loop involution means a point equal to its inverse, including the identity. Put

$$
t=P_c,\qquad \lambda=L_c,\qquad \beta=R_c,\qquad \tau_x=R_xL_x^{-1}.
$$

Both $t$ and $\tau_x$ belong to $H$. We have $t^2=1$, $\lambda^2\in H$, and $t=\lambda\beta^{-1}$ commutes with $\lambda,\beta$. Thus $\beta t=\lambda$ and $\beta=t\lambda$. By the antiautomorphic inverse property,

$$
t(x)=x^{-1}\quad\Longleftrightarrow\quad (cx)^{-1}=cx.
$$

Indeed $\beta t(x)=cx$ and $(cx)^{-1}=x^{-1}c$. When these conditions hold,

$$
\tau_x=P_{cx}t=\lambda P_x\lambda^{-1}. \tag{1}
$$

For the first equality, use the right formula for $P_{cx}$ and $t(x)=x^{-1}$ to obtain

$$
P_{cx}t=R_xR_{x^{-1}}^{-1}P_x^{-1}=R_xL_x^{-1}.
$$

The other equality follows from the left formula. See [step inversion and the twist](../Palomar/DiagonalQuotient.lean#L26) and [the right factor calculation](../Palomar/InnerRotation.lean#L100).

Take $u\in H$ of odd order with $tut^{-1}=u^{-1}$. Define

$$
X=\lambda u\lambda^{-1},\qquad
U=\lambda^2u\lambda^{-2},\qquad
s=uX.
$$

There is an involution $b$ with $u=P_b t$. To see this, choose $m$ with $2m\equiv1\pmod{|u|}$ and put $b=u^m(c)$. Then $P_b=u^mtu^{-m}=u^{2m}t$. The left formula gives $X=P_{cb}$. Moreover $u=d_bd_c$ fixes $cb$, since $d_c$ fixes $L_c(b)$ and $d_b$ fixes $R_b(c)$. Consequently $[u,X]=1$ and $JXJ=X^{-1}$.

One further observation about $U$ is useful. Put $q=\lambda^{-1}(b)$. Then $\tau_q=P_b t=u$ by (1), and $\lambda^2(q)=cb$. Equivariance of $\tau$ under $H$ gives $U=\tau_{cb}$. Every $h\in H$ commuting with $X=P_{cb}$ fixes $cb$ by injectivity of $P$, hence commutes with $U$. In particular $[u,U]=1$. Also $[X,U]=1$ by conjugating $[u,X]=1$ by $\lambda$.

These are the [odd inner pair](../Palomar/InnerRotation.lean#L141), [fixed product](../Palomar/InnerAction.lean#L171), [double conjugation](../Palomar/InnerRotation.lean#L123) and [centralizer implication](../Palomar/InnerRotation.lean#L181).

## Two differences of inner mappings

For every $j\ge0$ put $c_j=u^j(c)$. Since $J\lambda J=\beta$, conjugating $X=\lambda u\lambda^{-1}$ by $J$ gives $\beta u\beta^{-1}=X^{-1}$. Therefore

$$
R_{c_j}=u^j\beta u^{-j}=u^jX^j\beta=s^j\beta. \tag{2}
$$

Fix any test point $z$. The following product is in $H$.

$$
\Delta_j=L_{z^{-1}} R_{c_j}^{-1} L_z R_{c_j}^{-1}.
$$

Indeed it sends $e$ successively to $c_j$, $zc_j$, $z$ and $e$. Write $B=L_z\beta^{-1}$ and $A=L_{z^{-1}}\beta^{-1}$. By (2),

$$
\Delta_j=A s^{-j} B s^{-j},\qquad
D_j=\Delta_0^{-1}\Delta_j=B^{-1}s^{-j}B s^{-j}\in H.
$$

Set $D=D_1$. Direct cancellation gives $sDs^{-1}=D^{-1}D_2$. Both $D$ and $sDs^{-1}$ commute with $J$. Hence $D$ commutes with $s^{-1}JsJ=X^{-2}$, since $JsJ=uX^{-1}$. Thus $D$ commutes with $X$ by odd order. As $D\in H$, it also commutes with $U$ by the centralizer implication above.

For

$$
g=L_z^{-1}sL_z
$$

the definition of $D$ gives $\beta g\beta^{-1}=s^{-1}D^{-1}$. This commutes with $X$ and $U$. We already have $\beta u\beta^{-1}=X^{-1}$, and $\beta X\beta^{-1}=U^{-1}$ follows by conjugating $\lambda X\lambda^{-1}=U$ by $J$. We conclude that

$$
[g,u]=[g,X]=1. \tag{3}
$$

The Lean calculation is in [the right orbit formula](../Palomar/DiagonalDelta.lean#L84), [the two differences](../Palomar/DiagonalDelta.lean#L109) and [centralization by the shifted displacement](../Palomar/DiagonalDelta.lean#L146). Up to $[D,X^2]=1$ the difference argument works for any order if $[u,X]=1$ and $JXJ=X^{-1}$. In this generality it gives $[g,u^2]=1$. The [square version](../Palomar/InnerEven.lean#L58) is used in the argument about translation squares in [INNER_GROUP.md](INNER_GROUP.md).

## Transport at the test point

Define the inner mapping

$$
\alpha_z=L_z^{-1}L_{\beta^{-1}(z)}\lambda.
$$

It fixes $e$ by definition. Let $x=\lambda^{-1}(u(c))$ and $w=g(e)$. Applying (2) for $j=1$ at $z$ and at $\beta^{-1}(z)$ gives

$$
g(c)=u(c),\qquad w=\alpha_z(x). \tag{4}
$$

In particular the same $\alpha_z$ works for every choice of $u$.

By (3), $u$ fixes $w$. Thus $u^{-1}g$ fixes $c$ and sends $e$ to $w$. It commutes with $d_c$ by label equivariance. Since $d_c(e)=e$, also $d_c(w)=w$. Now $d_c=tJ$ and $t$ commutes with $J$, so $t(w)=w^{-1}$.

For the original quotient $x$, the point $cx=u(c)$ is an involution, and (1) gives

$$
\tau_x=P_{u(c)}t=utu^{-1}t=u^2,\qquad P_x=\lambda^{-1}u^2\lambda. \tag{5}
$$

Consequently $P_w=\alpha_z P_x\alpha_z^{-1}$ has odd order, and
$\tau_w=\alpha_z u^2\alpha_z^{-1}$. Because $t(w)=w^{-1}$ and $\tau_{w^{-1}}=\tau_w^{-1}$, conjugation by $t$ inverts this last permutation. In odd order an element is a power of its square, so $t$ also inverts $\alpha_z u\alpha_z^{-1}$. This is the transport property used in [the oddness test for shift differences](../Palomar/ShiftOdd.lean#L178).

See [the shift on two points](../Palomar/OddTransport.lean#L63), [inversion of the shifted point](../Palomar/OddTransport.lean#L115), [inversion of the shifted inner mapping](../Palomar/OddTransport.lean#L152) and [the quotient step](../Palomar/DiagonalQuotient.lean#L83).

## Recovering powers of translations

We first prove a product criterion. Suppose $P_a$ has odd order and $P_b$ commutes with both $P_a$ and $\tau_a$. Then

$$
[R_a,P_b]=[L_b,P_a]=1,\qquad P_{ba}=P_aP_b. \tag{6}
$$

Indeed $R_a R_{a^{-1}}^{-1}=\tau_a P_a$ commutes with $P_b$. The two right translations commute, so conjugating $P_b$ by either of them has the same result $Z$. Set $W=L_bP_aL_b^{-1}$. The two formulas for a step at a product, applied to $ba$ and $ba^{-1}$, give

$$
WP_b=ZP_a,\qquad W^{-1}P_b=ZP_a^{-1}.
$$

Eliminating $Z$ gives $W^2=P_bP_a^2P_b^{-1}=P_a^2$. As $W$ and $P_a$ have the same odd order, $W=P_a$. Substitution yields $Z=P_b$ and proves (6). See [the product criterion](../Palomar/InnerDirections.lean#L41).

Apply (6) with $a=w$ and $b$ replaced by $cb$, so that $P_{cb}=X$. The hypotheses follow from (3). In detail, $P_w=gJg^{-1}J$ commutes with $X$ since $g$ commutes with $X$ and $J$ inverts $X$. It commutes with $u$ since $u$ fixes $w$. Thus $\tau_w=\lambda P_w\lambda^{-1}$ commutes with $X=\lambda u\lambda^{-1}$. We obtain $[R_w,X]=1$, and $[R_w,u]=1$ follows again from $u(w)=w$. Hence

$$
[R_w,s]=1. \tag{7}
$$

For every $n\in\mathbb Z$, the quotient $\lambda^{-1}(u^n(c))$ is $x^n$. This follows by applying (5) to $u^n$ and using injectivity of $P$ and $P_{x^n}=P_x^n$. The displacement attached to $u^n$ is $s^n$, by $[u,X]=1$. Applying (4) to $u^n$ now gives

$$
g^n(e)=\alpha_z(x^n)=w^n.
$$

Since $s(z)=zw=R_w(z)$, equation (7) implies $s^n(z)=R_w^n(z)$ for every integer $n$. For example the commuting product $R_w^{-1}s$ fixes $z$, as does each of its integer powers. Combining the equations yields

$$
R_w^n(z)=s^n(z)=L_z(g^n(e))=zw^n. \tag{8}
$$

This is still a statement at one test point, and $w$ may depend on $z$.

To remove this dependence consider the finite set

$$
S_c=\{y\in Q\mid t(y)=y^{-1},\ \lvert P_y\rvert\ \text{is odd}\}.
$$

Every $y\in S_c$ occurs as a quotient $\lambda^{-1}(u(c))$. In fact $v=\tau_y=\lambda P_y\lambda^{-1}$ has odd order, and $t$ inverts it since $t$ commutes with $\lambda$ and sends $P_y$ to $P_y^{-1}$ by conjugation. Choose $u$ in the cyclic group generated by $v$ with $u^2=v$. Then $u$ is inverted by $t$ and

$$
P_{u(c)}t=u^2=\tau_y=P_{cy}t.
$$

Injectivity gives $u(c)=cy$. By (4) and (5), $\alpha_z$ takes $S_c$ into itself. Injectivity and finiteness imply that it permutes $S_c$. Given any $y\in S_c$ and any $z$, choose the preimage of $y$ under this permutation and use its quotient representation in (8). Now $w=y$, proving the first equality below. Conjugating by $J$ and using the exponent $-1$ gives the second.

$$
R_{y^n}=R_y^n,\qquad L_{y^n}=L_y^n \qquad (y\in S_c,\ n\in\mathbb Z). \tag{9}
$$

Lean references include [existence of the rotation](../Palomar/DiagonalQuotient.lean#L44), [powers of the quotient](../Palomar/DiagonalQuotient.lean#L102), [the displacement orbit](../Palomar/DiagonalTransport.lean#L39), [commutation with the right translation](../Palomar/DiagonalTransport.lean#L84), [the pointwise power identity](../Palomar/DiagonalTransport.lean#L125), and the [global right](../Palomar/DiagonalTransport.lean#L160) and [left identities](../Palomar/DiagonalTransport.lean#L178).

## Coprimality and associativity

Call $x$ a point with the inverse property when $R_{x^{-1}}=R_x^{-1}$ and $L_{x^{-1}}=L_x^{-1}$. Equation (9) supplies this for every $x\in S_c$. If $x,y$ both have the inverse property, the commutator

$$
k=[R_x,L_y]=R_xL_yR_x^{-1}L_y^{-1}
$$

fixes $e,x,y$. Its four factors act in the following order.

$$
\begin{array}{rcccl}
 e&\to y^{-1}&\to y^{-1}x^{-1}&\to x^{-1}&\to e,\\
 x&\to y^{-1}x&\to y^{-1}&\to e&\to x,\\
 y&\to e&\to x^{-1}&\to yx^{-1}&\to y.
\end{array}
$$

Thus $k\in H$, and since $H$ acts by automorphisms, $k$ commutes with both $R_x$ and $L_y$. It follows that $k^n=[R_x^n,L_y]=[R_x,L_y^n]$ for each natural number $n$. Its order divides both translation orders. In particular coprime orders force commutation. See [the fixed points of the mixed commutator](../Palomar/DiagonalPair.lean#L91) and [the coprime argument](../Palomar/DiagonalCoprime.lean#L26).

Now let $u$ be a **nonidentity** odd rotation as above. The point $x=\lambda^{-1}(u(c))$ has $P_x$ conjugate to $u^2$ by (5), so $x\ne e$ and $m=\lvert P_x\rvert$ is odd. Injectivity gives $x^m=e$ and (9) gives $R_x^m=1$. Assume additionally that $L_b^2=1$ whenever $b=b^{-1}$. Inversion gives $R_b^2=1$, so $b$ has the inverse property and the coprime argument gives

$$
[R_x,L_b]=1 \quad\text{for every } b=b^{-1}.
$$

This is [the odd inverse point](../Palomar/DiagonalCoprime.lean#L53) followed by [simultaneous commutation](../Palomar/DiagonalCoprime.lean#L90).

For the application to a finite simple automorphic loop of even order with $J\ne1$, there is a nonidentity involution $c$ since inversion pairs all its nonfixed points and fixes $e$. Commutativity would give $P_c=L_cR_c^{-1}=1=P_e$, contradicting injectivity. See [the involution test](../Palomar/Parity.lean#L82). The hypotheses of [the translation square theorem](INNER_SQUARE.md) now hold, so the additional square assumption is satisfied. We also have the required [odd rotation](../Palomar/OddRotation.lean#L83). The subgroup $N$ generated by all $L_b$ with $b=b^{-1}$ is normalized by $H$ and contains $L_c$, which moves $e$. Simplicity makes $H$ maximal in $G$, so $N$ is normal in $G$. Its full permutation centralizer contains $R_x\ne1$. Both $N$ and its centralizer are normalized by $G$, so both are transitive by primitivity. A permutation commuting with a transitive group and fixing a point fixes all points. Thus $N$ is regular, and the [regular normal subgroup theorem](../Palomar/Affine.lean#L190) yields associativity.

The case $J=1$ uses [the exponent-two theorem](../Palomar/ExponentTwo.lean#L31). The last step for $J\ne1$ is formalized in [the centralizer criterion](../Palomar/Socle.lean#L151), [normality of the involution subgroup](../Palomar/InvolutionClosure.lean#L60), [associativity from its centralizer](../Palomar/InvolutionClosure.lean#L81), and [the even-order reduction](../Palomar/EvenConclusion.lean#L27).
