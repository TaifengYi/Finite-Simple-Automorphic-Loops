# The inner mapping group and odd rotations

Let $Q$ be a finite simple automorphic loop of even order, with identity $e$.
Write $G=\operatorname{Mlt}(Q)$ for its multiplication group and
$H=\operatorname{Inn}(Q)=G_e$ for the stabilizer of the identity.
Suppose $Q$ is noncommutative. We prove three facts used in the exclusion of this case.

1. **The solvable radical of $H$ is trivial.** In fact $H$ has no nontrivial abelian normal subgroup.
2. **Each nonidentity loop involution gives an odd rotation.** Its step $t$ in $H$, defined below, inverts an element of odd prime order.
3. **The commutator $[L_c^2,P_b]$ has odd order** for any loop involutions $c,b$. It centralizes every odd-order element of $H$ inverted by $P_c$.

The corresponding Lean results are [`inn_normal_nonsolvable`](../Palomar/InnerRadical.lean#L196),
[`exists_odd_rotation`](../Palomar/OddRotation.lean#L83),
[`square_step_odd`](../Palomar/InnerShiftOdd.lean#L19) and
[`square_step_centralizes`](../Palomar/InnerShift.lean#L130).
The argument for the first assertion is elementary. The second uses the
[Baer–Suzuki theorem](../Palomar/Baer.lean). The third uses the second.
See [Inner translation squares](INNER_SQUARE.md) for the deduction that $L_c^2=1$,
and [Coprime commutation](COPRIME.md) for other consequences of the rotation calculations.

## Conventions and inversion

Permutations act on the left and products act from right to left. We write
${}^g x=gxg^{-1}$ and $[g,x]={}^g x\,x^{-1}$ in groups.
In the loop, $L_x(y)=xy$ and $R_x(y)=yx$. A loop involution in the formulas below
means any $c$ with $c^2=e$, allowing $c=e$ when no nonidentity condition is stated.

The [automorphic assumption](../Palomar/Basic.lean#L43) says that every element
of $H$ is a loop automorphism. In particular, if $p,q\in G$ send $e$ to the same
point, $q^{-1}p$ preserves multiplication and inverses. Thus $p(x)=q(x')$ and
$p(y)=q(y')$ imply $p(xy)=q(x'y')$ and $p(x^{-1})=q((x')^{-1})$.
Initially $x^{-1}$ denotes the solution of $x x^{-1}=e$.

The automorphism $L_x^{-1}R_x$ fixes $x$, so it commutes with $L_x$.
Hence $L_x$ and $R_x$ commute. Flexibility $(xy)x=x(yx)$ gives
$x(x^{-1}x)=(x x^{-1})x=x$, and cancellation gives $x^{-1}x=e$.
Inversion is therefore involutive. The maps $L_xL_y,L_{xy}$ agree at $e$ and at
$x$ by flexibility. They must agree at $x^{-1}$ as well, so
$x(yx^{-1})=(xy)x^{-1}$.

Set $a=xy$ and choose $b,d$ with $ab=x$ and $bd=a^{-1}$.
Put $p=L_aL_b$ and $q=L_x$. They agree at $e$. Since $p(b^{-1})=a=q(y)$,
we have $p(b)=q(y^{-1})$. Also $p(d)=e=q(x^{-1})$. Transporting the product $bd$
now gives

$$
x(y^{-1}x^{-1})=p(bd)=a(ba^{-1})=(ab)a^{-1}=x a^{-1}.
$$

Cancellation proves $(xy)^{-1}=y^{-1}x^{-1}$. Thus $J(x)=x^{-1}$ satisfies
$J^2=1$, ${}^J L_x=R_{x^{-1}}$ and ${}^J R_x=L_{x^{-1}}$. It centralizes $H$.
Noncommutativity implies $J\ne1$.
See [transport](../Palomar/Inversion.lean#L45),
[flexibility and inversion](../Palomar/Inversion.lean#L66) and
[conjugation by inversion](../Palomar/Inversion.lean#L130).

## Primitivity and common fixed points

[Simplicity](../Palomar/Basic.lean#L52) means that every $G$-invariant equivalence
relation on $Q$ is equality or the universal relation. If $H\le K\le G$, the
relation $x\sim y$ defined by $L_x^{-1}L_y\in K$ is such an equivalence.
Indeed $L_{gx}^{-1}gL_x\in H$ for every $g\in G$. The class of $e$ is $Ke$,
so equality gives $K=H$ and universality gives $K=G$. Consequently $H$ is maximal in $G$.

Suppose $1\ne N\trianglelefteq H$. Then $N_G(N)=H$. Otherwise maximality makes
$N$ normal in $G$, and a normal subgroup of $G$ fixing $e$ fixes every point
by transitivity. If $N$ fixes $x$, its automorphisms commute with $L_x$, so
$L_x\in C_G(N)\le H$. Therefore

$$
\operatorname{Fix}_Q(N)=\{e\}.
$$

A $2$-group acting on $Q$ has an even number of fixed points because every
nonsingleton orbit has even size. Thus $H$ has no nontrivial normal $2$-subgroup.
Applied to $\langle J\rangle$, the same count gives a point $c\ne e$ fixed by $J$,
hence a nonidentity loop involution.

Lean proves these steps in [`inn_maximal`](../Palomar/InnerAction.lean#L34),
[`inn_normalizer`](../Palomar/InnerAction.lean#L73),
[`inn_normal_fixed`](../Palomar/InnerAction.lean#L87),
[`inn_normal_twoGroup`](../Palomar/InnerAction.lean#L97) and
[`exists_fixed_inversion`](../Palomar/InnerAction.lean#L107).

## Labels and their steps

Define

$$
d_x=L_x J L_x^{-1},\qquad P_x=d_xJ=L_xR_{x^{-1}}^{-1},\qquad
\tau_x=R_xL_x^{-1}.
$$

Here $d_x$ is the inversion label, $P_x$ its step from the base label $J$,
and $\tau_x\in H$. Every transporter of $e$ to $x$ gives the same label, since
two such transporters differ on the right by an element of $H$. In particular
$d_x=R_xJR_x^{-1}$ and $d_{gx}={}^g d_x$ for all $g\in G$.
Equality of labels is a $G$-invariant equivalence. If all labels were equal,
$J$ would commute with the transitive group $G$ while fixing $e$, giving $J=1$.
Thus $x\mapsto d_x$ and $x\mapsto P_x$ are injective.

The identities below follow by conjugating labels and using $J^2=1$.

$$
\begin{aligned}
P_e&=1,& {}^J P_x&=P_{x^{-1}}=P_x^{-1},\\
P_{gx}&={}^g P_x\quad(g\in H),&
P_{xy}&={}^{L_x}P_y\,P_x={}^{R_y}P_x\,P_y.
\end{aligned}
$$

Conjugating $\tau_x$ by $J$ gives $\tau_{x^{-1}}^{-1}$. Since $\tau_x\in H$,
this proves $\tau_{x^{-1}}=\tau_x^{-1}$.
See [`label_equivariant`](../Palomar/Labels.lean#L45),
[`label_injective`](../Palomar/Labels.lean#L59),
[`coreStep`](../Palomar/InnerAction.lean#L127),
[`coreStep_left`](../Palomar/InnerUnique.lean#L30),
[`coreStep_right`](../Palomar/InnerRotation.lean#L45) and
[`twist_inv`](../Palomar/OddTransport.lean#L50).

Fix a loop involution $c$. Write $t=P_c$, $\lambda=L_c$, $\beta=R_c$ and
$h=\lambda^2$. Then $t=\lambda\beta^{-1}\in H$ and $t^2=1$.
Because $\lambda$ and $\beta$ commute, $t$ commutes with both,
$\beta=t\lambda$ and $\beta^2=h\in H$.
An element of $H$ centralizes $t$ exactly when it fixes $c$, by equivariance
and injectivity. Such an element commutes with $\lambda$ and $\beta$.

For any loop involution $b$, including $b=c$, put $u=P_b t$ and $X={}^{\lambda}u$.
The following identities hold with no restriction on the order of $u$.

$$
{}^t u=u^{-1},\qquad X=P_{cb},\qquad [u,X]=1,\qquad {}^J X=X^{-1}.
\tag{1}
$$

Indeed $u=d_b d_c$. The label $d_c=L_cJL_c^{-1}$ fixes $cb$, as does
$d_b=R_bJR_b^{-1}$. Thus $u$ fixes $cb$. The product formula for steps gives
$P_{cb}={}^{\lambda}(P_b t)$, and equivariance gives commutation.
In particular, when $n\in H$ and $b=n c$ we have $u=[n,t]$.
The key calculation is [`involution_step`](../Palomar/InnerAction.lean#L185).

## Triviality of the solvable radical

Assume $1\ne N\trianglelefteq H$ is abelian, and take $c\ne e$ as above.
The kernel of squaring on $N$ is a normal $2$-subgroup of $H$. Thus squaring
is injective and, by finiteness, surjective on $N$. Define two homomorphisms on $N$ by

$$
A(n)=[n,t],\qquad B(n)={}^{\lambda}A(n).
$$

The first lands in $N$ and is multiplicative because $N$ is abelian and
normalized by $t$. The second lands in $G$. Let $C=C_N(t)$ and $K=C_G(C)$.
Since $C$ fixes $c$, $\lambda\in K$, and since $N$ is abelian, $N\le K$.
Thus both homomorphisms take values in $K$. Also

$$
[n,t]\,({}^t n)n=n^2,\qquad ({}^t n)n\in C.
$$

Surjectivity of squaring gives $N=A(N)C$. It follows that if $g\in K$ centralizes
$A(N)$ and ${}^Jg=g^{-1}$, then $g^2=1$. Indeed $g$ centralizes all of $N$,
so $g\in N_G(N)=H$, where $J$ acts trivially.

Write $A_i=A(i)$ and $B_i=B(i)$. By (1) the elements $A_i,B_i$ commute
for each $i$, and $J$ fixes each $A_i$ and inverts each $B_i$.
For $i,j\in N$, write $Z(i,j)=[A_i,B_j]$. Expanding the commutation of
$A_{i^{-1}j}$ and $B_{i^{-1}j}$ gives

$$
A_i^{-1}A_j B_i^{-1}B_j=B_i^{-1}B_j A_i^{-1}A_j.
$$

Multiplying on the left by $B_i A_i$ and on the right by $A_j^{-1}B_j^{-1}$ gives

$$
Z(i,j)=[B_i,A_j].
\tag{2}
$$

In particular $B_j$ commutes with $Z(i,j)$, because it commutes with $B_i$
and $A_j$. Hence ${}^J Z(i,j)=[A_i,B_j^{-1}]=Z(i,j)^{-1}$.

For $w\in N$, expand (2) at $wi,j$ using
$[xy,z]={}^x[y,z]\,[x,z]$ and cancel the common factor $Z(w,j)$ on the right.
Putting $Z=Z(i,j)$ gives

$$
{}^{A_w}Z={}^{B_w}Z.
$$

Conjugating this equality by $J$ and taking inverses gives
${}^{A_w}Z={}^{B_w^{-1}}Z$. Since $A_w$ commutes with $B_w$, we get
${}^{A_w^2}Z={}^{B_w}({}^{A_w}Z)=Z$. Every element of $N$ is a square, so
$Z$ centralizes $A(N)$. The preceding centralizer argument gives $Z^2=1$.

Choose $r$ with $r^2=j$. Since $B_r$ centralizes $Z(i,r)$,

$$
Z(i,j)=[A_i,B_r^2]=Z(i,r)^2=1.
$$

Now each $B_j$ itself centralizes $A(N)$ and is inverted by $J$, so $B_j^2=1$.
Taking another square root in $N$ gives $B_j=1$ for every $j$. Therefore
$A(N)=1$, which says $N$ centralizes $t$ and hence fixes $c$. This contradicts
$\operatorname{Fix}_Q(N)=\{e\}$.

The last nontrivial term of the derived series of a nontrivial solvable normal
subgroup would be an abelian normal subgroup of $H$. This
[derived series argument](../Palomar/Radical.lean#L18) proves the first assertion.

Lean separates the group calculation in [`Paired.exchange`](../Palomar/InnerCommutator.lean#L26),
[`Paired.squares_commute`](../Palomar/InnerCommutator.lean#L71) and
[`Paired.trivial_of_centralizer`](../Palomar/InnerCommutator.lean#L94)
from [the squaring argument](../Palomar/InnerRadical.lean#L81) and
[its application to $H$](../Palomar/InnerRadical.lean#L110).
The final statements are [`inn_normal_nonabelian`](../Palomar/InnerRadical.lean#L175)
and [`inn_normal_nonsolvable`](../Palomar/InnerRadical.lean#L196).

## Odd rotations and the loop product

For $c\ne e$, injectivity of the steps gives $t\ne1$. Suppose that
$t\,{}^g t$ has $2$-power order for every $g\in H$. The two involutions
$t,{}^g t$ then generate a $2$-group, since the cyclic subgroup generated by
their product has index at most two. By Baer–Suzuki, $t$ belongs to a normal
$2$-subgroup of $H$, which we excluded above.

Thus some $v=t\,{}^g t$ has an odd prime divisor $p$ of its order. The power
$u=v^{|v|/p}$ has order $p$ and is inverted by $t$, as $t$ inverts $v$.
This proves the second assertion. Lean uses [`baer_two_power`](../Palomar/Baer.lean#L69),
[`odd_prime_inverted`](../Palomar/OddRotation.lean#L24) and
[`exists_odd_rotation`](../Palomar/OddRotation.lean#L83).

More generally, whenever $u\in H$ has odd order and $t$ inverts $u$, choose
$k$ with $2k\equiv1\pmod{|u|}$. Then $b=u^k(c)$ is a loop involution and

$$
P_b t=u^k t u^{-k}t=u^{2k}=u.
$$

This gives (1) for all such $u$. See [`odd_inner_pair`](../Palomar/InnerRotation.lean#L141).

We also need a way to recover an inner mapping from a single loop point.
For arbitrary involutions $b,c$ let $x=\lambda^{-1}(b)$ and $y=cb$.
Since $b=cx=(cx)^{-1}=x^{-1}c$, we have $t(x)=x^{-1}$. Thus

$$
\begin{aligned}
P_b t
 &=R_x t R_x^{-1}P_x t\\
 &=R_x R_{x^{-1}}^{-1}P_x^{-1}
 = R_x L_x^{-1}=\tau_x.
\end{aligned}
$$

In the second line we used that $t$ is an automorphism, so it takes
$R_x$ to $R_{x^{-1}}$ and $P_x$ to $P_x^{-1}$ by conjugation.
Since $h(x)=y$ and $h\in H$, this gives

$$
P_b t=\tau_{\lambda^{-1}(b)},\qquad {}^h(P_b t)=\tau_{cb}.
\tag{3}
$$

In particular if $g\in H$ centralizes $X=P_{cb}$, it fixes $cb$ and
therefore centralizes ${}^h(P_b t)$.
See [`twist_factor`](../Palomar/InnerRotation.lean#L100),
[`twist_conj`](../Palomar/InnerRotation.lean#L123) and
[`commute_double`](../Palomar/InnerRotation.lean#L181).

A further product identity used in [Coprime commutation](COPRIME.md) holds
for arbitrary $x,y$ with $P_x$ of odd order and $P_y$ commuting with both
$P_x$ and $\tau_x$. Write $X=P_x$, $Y=P_y$, and $W={}^{L_y}X$.
The two right translations $R_x,R_{x^{-1}}$ commute by
[commutation for powers](../Palomar/Powers.lean#L115).
Their ratio $R_xR_{x^{-1}}^{-1}=\tau_x X$ commutes with $Y$.
Computing $P_{yx}$ and $P_{yx^{-1}}$ in both ways gives

$$
WYX^{-1}={}^{R_x}Y={}^{R_{x^{-1}}}Y=W^{-1}YX.
$$

Thus $W^2=YX^2Y^{-1}=X^2$. The elements $W,X$ have the same odd order,
so raising both squares to the same power gives $W=X$. It follows that
$L_y$ centralizes $P_x$, $R_x$ centralizes $P_y$, and $P_{yx}=P_x P_y$.
This is [`coreStep_commuting_product`](../Palomar/InnerDirections.lean#L41).

## Shift differences centralize squares

We now work with arbitrary involutions $c,b$ and $u=P_b t$ as in (1).
For $z\in Q$ define

$$
\alpha_z=L_z^{-1} L_{R_c^{-1}(z)}\lambda\in H,\qquad
k_z=t\alpha_z^{-1}t\alpha_z.
$$

The inclusion $\alpha_z\in H$ follows by evaluating at $e$.
We claim that $k_z$ centralizes $u^2$ even when $u$ has even order.

Put $s=uX$ with $X={}^{\lambda}u$. Since $\beta=t\lambda$ and
$t$ inverts $X$, we have ${}^{\beta}u=X^{-1}$. Together with $[u,X]=1$
and $u\in H$ this gives

$$
R_{u^i(c)}=u^i\beta u^{-i}=s^i\beta.
$$

Define $A=L_{z^{-1}}\beta^{-1}$ and $B=L_z\beta^{-1}$.
For $i=0,1,2$ the product $\Delta_i=A s^{-i} B s^{-i}$ belongs to $H$.
Indeed, writing $q=u^i(c)$, we have $\beta^{-1}s^{-i}=R_q^{-1}$ and
$\Delta_i$ takes $e$ successively to $q,zq,z,e$.
Consequently $Z_i=\Delta_0^{-1}\Delta_i=B^{-1}s^{-i}B s^{-i}$ centralizes $J$.
Since $s Z_1 s^{-1}=Z_1^{-1}Z_2$, the element $Z_1$ also centralizes
$s^{-1}Js$. As $JsJ=sX^{-2}$, this implies $[Z_1,X^2]=1$.

For $\xi=L_z^{-1}sL_z$ the definition of $Z_1$ gives
$\beta\xi\beta^{-1}=s^{-1} Z_1^{-1}$. Both factors on the right centralize $X^2$,
so $\xi$ centralizes $u^2$. Moreover $s R_c=R_{u(c)}$ gives $\xi(c)=u(c)$.
By equivariance of labels,

$$
{}^\xi d_c={}^u d_c=u^2d_c,
$$

because $d_c=tJ$ inverts $u$. Since $d_c$ fixes $e$ and $u^2$ fixes
$\xi(e)$, it follows that $d_c$ fixes $w=\xi(e)$. Hence $t(w)=w^{-1}$.
From the formula for $s R_c$ we also have $w=\alpha_z(\lambda^{-1}(u(c)))$.
Applying (3) with $u(c)$ in place of $b$ yields

$$
\tau_w={}^{\alpha_z}(P_{u(c)}t)={}^{\alpha_z}(u^2).
$$

The identity $t(w)=w^{-1}$ makes $t$ invert $\tau_w$.
Therefore $\alpha_z^{-1}t\alpha_z$ and $t$ both invert $u^2$.
Their product in either order centralizes it. We have proved

$$
[k_z,(P_b t)^2]=1
\quad\text{for every loop involution }b.
\tag{4}
$$

For an odd-order $u\in H$ inverted by $t$, write $u=P_b t$ as above.
Since $u$ is a power of $u^2$, (4) gives $[k_z,u]=1$.

See [`shiftInner`](../Palomar/OddTransport.lean#L24),
[`right_orbit`](../Palomar/DiagonalDelta.lean#L84),
[`difference_sq`](../Palomar/InnerEven.lean#L27),
[`displacement_shift_sq`](../Palomar/InnerEven.lean#L58),
[`shift_square_inverted`](../Palomar/InnerEven.lean#L115) and
[`shift_difference_commutes`](../Palomar/InnerEven.lean#L194).

## Odd order of a shift difference

Fix $z$ and write $k=k_z$. Since $k$ is a product of $t$ and a conjugate of
$t$, we have $t k t=k^{-1}$. Also $tk^i$ is conjugate to $t$ in $H$ for
every nonnegative $i$. This holds at $i=0,1$, and conjugation by $k^{-1}$
takes $tk^i$ to $tk^{i+2}$.

Suppose $k$ has even order. Put $v=k^{|k|/2}$, a nonidentity involution
commuting with $t$. The conjugate $tv$ of $t$ is itself a step at a loop
involution, by equivariance. The product of two commuting involution steps
$t=P_c$ and $P_b$ is another such step. Indeed $t$ fixes $b$, whence
$cb=bc$ because $t=\beta^{-1}\lambda$. Also $t$ commutes with $L_b$.
Thus $P_{bc}=tP_b$ and $(bc)^{-1}=cb=bc$. Applying this to $t$ and $tv$
shows $v=P_a$ for some $a\ne e$ with $a^2=e$.

By the odd rotation result, $v$ inverts a nonidentity odd-order element
$w\in H$. Write $w=r v$ where $r$ is another involution step.
By (4), $v$ centralizes $(rt)^2$. Since it centralizes $t$ as well,
it centralizes $rtr$. Conjugating by $r$ shows $t$ centralizes $rvr$,
so $t$ centralizes $(rv)^2=w^2$, hence $w$.

But $tv$ then inverts $w$. Every odd-order element of $H$ inverted by $t$
is centralized by $k$ and therefore by $v$. Thus $tv$ inverts all these
elements too. The two sets of odd-order elements inverted by $t$ and by $tv$
have equal size by conjugacy. They coincide, so $t$ inverts $w$ as well.
This contradicts the nontrivial odd order of $w$. We have proved $k_z$ has
odd order.

The finite group test is [`odd_of_rotation_test`](../Palomar/ShiftOdd.lean#L93).
Its loop application is [`shift_difference_odd`](../Palomar/ShiftOdd.lean#L178).

## Commutators of translation squares and steps

Take a loop involution $b$, put $r=P_b$ and set $z=bc$.
The definition of $\alpha_z$ gives $\alpha_z=L_{bc}^{-1}L_b\lambda$.
Let $c'=\alpha_z^{-1}(c)$, another loop involution. Since $R_c^2=h$,

$$
cc'=L_b^{-1}((bc)c)=L_b^{-1}(h(b)).
$$

Apply the first identity in (3) to the involutions $b,h(b)$,
then the second to $c,c'$. This gives

$$
[h,r]=P_{h(b)}r
      =\tau_{cc'}
      ={}^h(P_{c'}t)
      ={}^h(k_z^{-1}).
\tag{5}
$$

Thus $[h,r]$ has odd order. Conjugation by $h\in H$ preserves $t$,
so it permutes the involution steps and the odd-order elements of $H$
inverted by $t$. By (4) and (5), $[h,r]$ centralizes all squares $(P_d t)^2$
with $d^2=e$ and every odd-order element of $H$ inverted by $t$.

Finally put $h_b=L_b^2$. Since $bc=(cb)^{-1}$, the two applications of (3)
with $b,c$ exchanged give

$$
{}^h(r t)=\tau_{cb}=\tau_{bc}^{-1}={}^{h_b}(r t).
$$

Here $h$ commutes with $t$ and $h_b$ with $r$. Multiplying by $r$ on the
left and $t$ on the right gives $[r,h]=[h_b,t]$. Taking inverses yields

$$
[L_c^2,P_b]=[P_c,L_b^2].
$$

These statements are [`square_step_commutator`](../Palomar/InnerShift.lean#L49),
[`square_step_exchange`](../Palomar/InnerShift.lean#L76),
[`square_step_commutes_sq`](../Palomar/InnerShift.lean#L107),
[`square_step_centralizes`](../Palomar/InnerShift.lean#L130) and
[`square_step_odd`](../Palomar/InnerShiftOdd.lean#L19).
They provide the input for [the proof that involution translations square to the identity](INNER_SQUARE.md).
