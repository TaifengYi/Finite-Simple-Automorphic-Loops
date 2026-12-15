# Simple automorphic loops of exponent two

**Theorem.** Let $Q$ be a finite simple automorphic loop with identity $0$.
Suppose $xx=0$ for every $x\in Q$. Then its multiplication is associative.
In particular, a nontrivial such loop is the group of order two.

Lean proves associativity in [`associative_of_exponent_two`](../Palomar/ExponentTwo.lean#L21) and
[`associative_of_inversion_eq_one`](../Palomar/ExponentTwo.lean#L31). The latter uses the equivalent
hypothesis that the inversion permutation $J$ (written $\iota_Q$ in the
manuscript) is the identity, by
[`inversion_eq_one_iff`](../Palomar/Inversion.lean#L193).

The manuscript invokes the solvability results of Grishkov, Kinyon and Nagy
[14] on pages 1 and 4. Here we prove the special case needed when $J=1$.
The proof uses elementary finite group theory and linear algebra over
$\mathbb F_2$. It requires neither a classification of simple groups nor a
solvability theorem for loops.

The main idea is to compare two operations on the same set. The auxiliary
addition of Jedlička, Kinyon and Vojtěchovský makes $Q$ a vector space.
If two points have translations of square one, their loop product is their
sum. A Sylow argument shows that the set of such points spans the space.
We express the obstruction to their closure under addition by a trilinear
operation. Its symmetrized operators have a common nonzero kernel, which
simplicity forces to be the whole space.

## 1. Conventions and elementary identities

Write $xy$ for the loop product, $L_x y=xy$, $R_x y=yx$ and
$x\backslash y=L_x^{-1}y$. Both translations are bijections by the loop
axioms. Permutations act on the left and compose from right to left. Put

$$
G=\langle L_x,R_x\mid x\in Q\rangle,\qquad H=G_0.
$$

Automorphicity means that every member of $H$ preserves multiplication.
Such maps also preserve division, and $h L_x h^{-1}=L_{h x}$ for $h\in H$.
A useful instance is $L_{g x}^{-1}gL_x\in H$ for any $g\in G$.

Simplicity means that the only $G$-invariant equivalence relations are
equality and the universal relation. To see why the usual normal-subloop
hypothesis suffices, let $\sim$ be such a relation. Its class at $0$ is
$H$-invariant. If $x,y\sim 0$, then $xy\sim x\sim 0$ and
$x\backslash y\sim x\backslash x=0$, and likewise for right division.
Thus the class is a normal subloop. All classes are translates of this one
because $G$ is transitive. The equivalence of definitions is proved in
[`simple_iff_normal`](../Palomar/Simplicity.lean#L120). See also [`Automorphic`](../Palomar/Basic.lean#L43) and
[`Simple`](../Palomar/Basic.lean#L52).

The one-point case is immediate. Assume $|Q|>1$ from now on.

**Commutativity.** The automorphism $L_x^{-1}R_x$ fixes $x$ and so commutes
with $L_x$. Hence $L_x$ commutes with $R_x$, giving flexibility
$x(yx)=(xy)x$. For $a=xy$, put $b=a\backslash x$, $c=b\backslash a$ and
$h=L_x^{-1}L_a L_b$. Since $ab=x$, we have $h\in H$. The square hypothesis
gives $h b=y$ and $h c=x$, hence $h a=h(bc)=yx$. On the other hand

$$
x(h a)=a(ba)=(ab)a=xa.
$$

Cancellation gives $yx=a=xy$. This is the exponent-two specialization of
the antiautomorphic inverse property in [`aaip`](../Palomar/Inversion.lean#L88). See
[`flexible`](../Palomar/Inversion.lean#L66) and [`commutative_of_exponent_two`](../Palomar/Diamond.lean#L75).

## 2. The auxiliary vector space

Define

$$
A(x,y)=L_{xy}^{-1} L_x L_y,\qquad
\theta_x=L_x^2=A(x,x),\qquad
x+y=x\backslash\bigl((xy)\backslash x\bigr).
$$

Both $A(x,y)$ and $\theta_x$ belong to $H$. Flexibility gives $A(x,y)x=x$.
Also $A(x,y)y=(xy)\backslash x$, so

$$
x+y=A(x,y)(x\backslash y). \tag{1}
$$

The law $+$ is the diamond operation of Jedlička, Kinyon and Vojtěchovský,
[*The structure of commutative automorphic loops*, §6](https://arxiv.org/abs/0810.1065).
It is an elementary abelian group law with identity $0$. For completeness,
[the appendix](#appendix-on-the-auxiliary-group-law) proves this directly.
Every loop automorphism preserves $+$ by its definition. We write
$V=(Q,+)$ as an $\mathbb F_2$-vector space. In particular $|Q|=2^n$ with
$n\ge 1$. Lean uses an additive commutative group with $x+x=0$.

**Irreducibility.** For $g\in G$ put $u=L_{g x}^{-1}gL_x\in H$.
Then $u(x\backslash y)=(g x)\backslash(g y)$, so by (1) the element

$$
A(g x,g y)\,u\,A(x,y)^{-1}\in H
$$

sends $x+y$ to $g x+g y$. If $W$ is an $H$-invariant subspace of $V$, the
equivalence relation $x+y\in W$ is therefore $G$-invariant. Its class at
$0$ is $W$, so $W=0$ or $W=V$.

**Recovering multiplication.** Since $\theta_x$ preserves division and
fixes $x$, we have $(x(xy))\backslash x=x(x(y\backslash x))$. Consequently

$$
x+(xy)=x(y\backslash x).
$$

Take $z=xy$. The same identity gives $z+(zx)=z(x\backslash z)=zy$.
Here $zx=\theta_x y$ and $zy=\theta_y x$. We have proved

$$
\boxed{xy=\theta_x y+\theta_y x.} \tag{2}
$$

In Lean see [`diamond_eq_inner`](../Palomar/Diamond.lean#L311), [`diamondGroup`](../Palomar/Diamond.lean#L290),
[`card_power_two_of_exponent_two`](../Palomar/Diamond.lean#L302), [`diamond_orbit`](../Palomar/Diamond.lean#L318),
[`diamond_irreducible`](../Palomar/Diamond.lean#L338) and [`mul_diamond_squares`](../Palomar/DiamondAction.lean#L33).

## 3. An inner mapping attached to a binary line

We use two subscripts for an edge or a line, omitting their comma for
single letters. Thus $S_{ab}$ depends on the pair $(a,b)$, whereas
$L_{ab}$ is the translation by their loop product. Define

$$
S_{ab}=L_a L_{a\backslash b}L_a^{-1},\qquad
p(a,b,c)=S_{ab}c=a\bigl((a\backslash b)(a\backslash c)\bigr).
$$

For $g\in G$, apply $L_{g a}^{-1}gL_a\in H$ to the product inside the
parentheses. This yields

$$
gS_{ab}g^{-1}=S_{g a,g b}.
$$

Commutativity makes $p$ symmetric in its last two variables. Also
$S_{0b}=S_{b0}=L_b$, since $b\backslash 0=b$. Moving $a$ to $0$ by a
member of $G$ now gives $S_{ab}=S_{ba}$. Thus $p$ is fully symmetric.
In particular $S_{ab}$ exchanges $a,b$ and sends $0$ to $ab$.

Use the group commutator $[s,t]=sts^{-1}t^{-1}$. For a triangle with
vertices $a,b,c$ let $u=S_{ab}$, $v=S_{ac}$ and $w=S_{bc}$. Conjugating
$v$ by either $u$ or $w$ gives $S_{b,p(a,b,c)}$. Hence $[u,v]=[w,v]$.
Permuting the vertices and taking inverses gives

$$
[u,v]=[w,v]=[w,u]=[v,u]=[v,w]=[u,w].
$$

These commutators equal their inverses. Taking one vertex to be $0$ gives
$[L_a,L_b]^2=1$ for all $a,b$.

For the line map we retain a comma in $P_{a,b}$ to distinguish the
pair $(a,b)$ from a step indexed by the loop product $ab$. Put

$$
P_{a,b}=A(a,b)A(b,a)^{-1}\in H,\qquad C=[L_a,L_b].
$$

Direct expansion gives $P_{a,b}=L_{ab}^{-1} C L_{ab}$, so $P_{a,b}^2=1$
and $P_{b,a}=P_{a,b}$. The triangle $0,a,b$ gives
$C=[L_a,S_{ab}]=L_{ab}S_{ab}^{-1}$, because conjugation by $L_a$
takes $S_{ab}$ to $S_{0,ab}$. Thus

$$
S_{ab}=C L_{ab}=L_{ab}P_{a,b}.
$$

By (1), $P_{a,b}(a+b)=A(a,b)(b\backslash a)=ab$. The last equality
follows from $a(b(b\backslash a))=0$. Conjugating the translation by the
automorphism $P_{a,b}$ gives the second expression below.

$$
S_{ab}=L_{ab}P_{a,b}=P_{a,b}L_{a+b},\qquad S_{ab}(a+b)=0. \tag{3}
$$

Let $c=a+b$. Then $S_{ac}$ takes $a$ to $c$ and $b$ to $0$ by symmetry
of $p$. The common commutator of the triangle $a,b,c$ is therefore

$$
[S_{ac},S_{ab}]=L_c S_{ab}^{-1}=P_{a,b}.
$$

Permuting the three vertices shows $P_{a,b}=P_{a,c}=P_{b,c}$. This works
also for repeated vertices. In particular the map attached to the line
sends any one of the three entries to the product of the other two. We
will use

$$
P_{a,b}a=b(a+b)=(ab)\backslash b,\qquad
P_{a,b}a=a\ \Longleftrightarrow\ \theta_a b=b. \tag{4}
$$

Here the division formula follows by using the definition of $b+a$.
All the formulas for $P$ are equivariant under $H$, since this holds for
$A$.

In Lean see [`edge_conj`](../Palomar/Minority.lean#L59), [`edge_rotate`](../Palomar/Minority.lean#L82),
[`edge_commutator_symm`](../Palomar/Minority.lean#L100), [`left_commutator_sq`](../Palomar/Minority.lean#L112),
[`line_sq`](../Palomar/Line.lean#L50), [`edge_eq_left_line`](../Palomar/Line.lean#L60), [`edge_eq_line_left`](../Palomar/Line.lean#L88),
[`line_eq_edge_commutator`](../Palomar/Line.lean#L93), [`line_move`](../Palomar/Line.lean#L100) and
[`line_fixed_left_iff`](../Palomar/LineAction.lean#L42).

## 4. Points with involutory translations span the space

Put $M=\{a\in V\mid \theta_a=I\}$. We include $0$ in $M$. Choose a Sylow
$2$-subgroup $R$ of $H$. Its action on $V\setminus\{0\}$ fixes some $a$,
because this set has odd size and each nontrivial orbit has even size.

Consider $f(v)=P_{a,v}a$ and $B=f(V)$. This set is $R$-invariant and
contains $a=f(0)$. Suppose $z=f(v)\ne a$ were also fixed by $R$.
The $H$-orbit of $(a,z)$ has odd size because its stabilizer contains $R$.
But $P_{a,v}$ interchanges $a,z$, so swapping the two coordinates preserves
this orbit and is a fixed-point-free involution there. This is impossible.
Thus $a$ is the only $R$-fixed point in $B$, and $|B|$ is odd.

All nonempty fibers of $f$ have the same size. Indeed, (4) gives

$$
f(v)=z\ \Longleftrightarrow\ (L_a L_z)(L_a v)=L_a v.
$$

So the fiber size is $|\operatorname{Fix}(L_a L_z)|$. Choose one $v$ in
the fiber and put $P=P_{a,v}$. Since $P a=z$ we have
$L_a L_z=(L_a P)^2$. To see that $L_a P$ is conjugate to $L_a$, observe
that it is conjugate by $P$ to

$$
P L_a=S_{v,a+v}=L_v L_{v\backslash(a+v)} L_v^{-1}
$$

by (3) and the line identity. By (1), $A(v,a+v)$ takes
$v\backslash(a+v)$ to $a$, proving the conjugacy. Hence

$$
|V|=|B|\cdot|\operatorname{Fix}(\theta_a)|.
$$

As $|V|$ is a power of two, $|B|=1$. By (4), $\theta_a=I$. Thus $M$
contains a nonzero vector. Its span is $H$-invariant since
$h\theta_a h^{-1}=\theta_{h a}$. Irreducibility gives
$\langle M\rangle_{\mathbb F_2}=V$.

In Lean see [`exists_sylow_fixed`](../Palomar/LineAction.lean#L71), [`no_swap_sylow_fixed`](../Palomar/TranslationSylow.lean#L24),
[`left_line_conjugate`](../Palomar/TranslationSylow.lean#L76), [`lineValue_card`](../Palomar/TranslationSylow.lean#L120),
[`left_sq_of_sylow`](../Palomar/TranslationSylow.lean#L128) and [`involutivePoints_span`](../Palomar/TernaryLoop.lean#L115).

## 5. Commutation with the image under a square

We prove that for $x\in M$ and any $y,z\in V$,

$$
[L_x,L_{\theta_y x}]=1,\qquad A(x,z)(\theta_y x)=\theta_y x. \tag{5}
$$

The first equality implies the second by evaluating the two commuting
translations at $z$ and using commutativity of the loop.

Put $u=L_x$, $t=L_y$, $r_i=t^iut^{-i}$ for $i\in\mathbb Z$, and $P=P_{x,y}$.
Each $r_i$ has square one. Since $[u,t]=r_0r_1$ has square one,
consecutive $r_i$ commute. By (4), $P$ fixes $x$, so $P$ commutes with $u$.
Conjugating $P_{x,x+y}=P$ by $P$ shows $P_{x,xy}=P$ because $P(x+y)=xy$.
Using $u^2=1$ we obtain

$$
u t u=S_{x,xy}=L_{x(xy)}P=tP,\qquad
r_{-1}=uP,\qquad r_0 r_{-1}=P.
$$

Linearity gives $P y=x+xy$ and $P^2=1$ gives $P(xy)=x+y$. By (2),
$\theta_y x=y+xy$, which is therefore fixed by $P$. Since
$r_2=L_{\theta_y x}$, this gives $[r_0 r_{-1},r_2]=1$. Conjugation by $t$
now gives $[r_1 r_0,r_3]=1$.

The map $B=A(y,x)$ fixes $y$ and also $x$, since $(yx)x=y$.
It therefore centralizes $t,u$ and all $r_i$. Conjugating $B$ by
$t^2=\theta_y$ shows $B=A(y,\theta_y x)$. Thus

$$
L_{yx}=tuB^{-1},\qquad L_{y(\theta_y x)}=t r_2 B^{-1}.
$$

Their commutator has square one by Section 3. The common factor $B^{-1}$
cancels in the commutator, and direct multiplication gives

$$
t^{-1}[tu,t r_2]t=r_0 r_3 r_1 r_2.
$$

The product $r_0 r_3 r_1$ is conjugate by $r_0$ to $r_3(r_1 r_0)$, a
product of two commuting permutations of square one. Hence $r_0 r_3 r_1$,
$r_2$ and their product all have square one. The two factors commute.
As $r_2$ already commutes with $r_3,r_1$, it commutes with $r_0$, proving
(5).

In Lean see [`line_of_left_sq'`](../Palomar/Sandwich.lean#L104), [`line_fixes_square_image`](../Palomar/Sandwich.lean#L112),
[`two_apart`](../Palomar/Sandwich.lean#L48), [`left_commute_square_image`](../Palomar/Sandwich.lean#L142) and
[`leftInner_fixes_square_image`](../Palomar/Sandwich.lean#L196).

## 6. From translations to a trilinear operation

For $a,b\in M$, (2) gives $ab=a+b$. The map $A(a,b)$ fixes both $a$ and
$b$ by the argument for $B$ above. It therefore fixes $a+b$ and commutes
with $L_{a+b}$. We obtain

$$
\begin{aligned}
A(a,b)^{-1}
   &=L_b L_a L_{a+b}=A(b,a)\theta_{a+b},\\
\theta_{a+b}&=A(a,b)^{-1} A(b,a)^{-1}.
\end{aligned} \tag{6}
$$

The second line follows by swapping $a,b$ in the first. For $x\in M$,
evaluate $A(b,a)L_{a+b}x=L_b L_a x$ using (2) and (6). The left side is
$A(a,b)^{-1}x+a+b$, and the right side is $a+x+\theta_{a+x}b$. Hence

$$
D(a,b)x:=A(a,b)^{-1}x+x=(\theta_{a+x}+I)b
\qquad(a,b,x\in M). \tag{7}
$$

These values extend uniquely to a trilinear operation on $V$. Indeed the
first expression respects all linear relations among the $x$ in $M$, and
the second respects all relations among the $b$. Symmetry in $a,x$ then
gives the same property for $a$. Choose a basis contained in $M$ and
extend from basis triples by trilinearity. Replacing each argument in turn
by its basis expansion recovers (7) on $M^3$. The first expression thus
holds for $a,b\in M$ and arbitrary $x$, the second for $a,x\in M$ and
arbitrary $b$. Uniqueness makes the extension $H$-equivariant.

We regard $D(a,b)$ as an endomorphism of $V$ and write

$$
d(a,b)=D(a,b)+D(b,a).
$$

For all $a,b,x$ we have $D(a,b)x=D(x,b)a$ and $D(a,b)a=0$.
The symmetry extends by trilinearity. The diagonal value is zero on
$M$ by $\theta_0=I$, and the cross terms in the diagonal of a sum
cancel by symmetry.

For $a\in M$, $D(a,a)=0$ by $A(a,a)=I$. Also for $a\in M$ and all $b,c$,

$$
D(a,b)D(c,a)=0. \tag{8}
$$

Indeed it suffices to take $b,c,x\in M$ and evaluate at $x$. By (7),
$D(c,a)x=\theta_{c+x}a+a$. Both summands are fixed by $A(a,b)$ by (5)
and flexibility. Thus $D(a,b)$ annihilates the sum.

For $a,b\in M$ the map $I+D(a,b)=A(a,b)^{-1}$ belongs to $H$, so it
preserves $M$ and the trilinear operation. Combining (6) and (8) gives

$$
\theta_{a+b}=(I+D(a,b))(I+D(b,a))=I+d(a,b). \tag{9}
$$

In particular $I+d(a,b)$ preserves $M$. By (7) with $x$ and $b$ exchanged,
(9) gives $d(a,b)x=D(a,x)b$ on $M^3$. This extends to all triples, so

$$
d(a,b)x=D(a,x)b\qquad(a,b,x\in V). \tag{10}
$$

We now seek a nonzero vector killed by every $d(a,b)$. The argument
for its existence uses the displayed identities, equivariance under
$I+D(a,b)$ for $a,b\in M$, and the fact that $M$ spans the finite
nonzero space $V$. We return to irreducibility at the end of Section 9.

In Lean see [`square_diamond_eq`](../Palomar/TernaryLoop.lean#L80),
[`inverse_leftInner_difference`](../Palomar/TernaryLoop.lean#L85), [`exists_trilinear`](../Palomar/TernaryExtension.lean#L47),
[`Laws`](../Palomar/Ternary.lean#L21) and [`exists_ternary_laws`](../Palomar/TernaryLoop.lean#L145).

## 7. Vanishing products and derivations

**A shared argument.** We first strengthen (8). If $a\in M$, then every
product of two $D$ operators having $a$ as an argument is zero, in either
order and in either position.

To start, take $a,b,c\in M$ and put $u=D(a,b)c$. All of $a+u,b+u,c+u$
belong to $M$. They are the images of $a,b,c$ under $I+D(c,b)$,
$I+d(a,c)$ and $I+D(a,b)$ respectively. By (8) and (10),

$$
d(b,u)t=D(b,t)D(a,b)c=0
$$

for every $t$. Expanding $D(b+u,b+u)=0$ gives $D(u,u)=0$, and expanding
$D(a+u,a+u)=0$ then gives $d(a,u)=0$. The latter identity is linear in
$b,c$ separately, so it holds for all $b,c$ when $a\in M$. Consequently

$$
D(a,t)D(a,b)c=d(a,D(a,b)c)t=0. \tag{11}
$$

For the other two placements let $F=D(a,b)$ with $a,b\in M$.
We use a consequence of equivariance. Suppose $F x=0$ and both products
of $F$ and $D(x,t)$ vanish for every $t$. Since $I+F\in H$ fixes $x$ and
commutes with $D(x,t)$,

$$
D(x,t+Ft)=(I+F)D(x,t)(I+F)^{-1}=D(x,t).
$$

Hence $D(x,Ft)=0$. By (10) this says $d(x,v)F=0$ for all $v$, since
$d(x,v)Ft=D(x,Ft)v$.

First use $x=a$. The hypotheses hold by (11) and $D(a,b)a=0$.
Subtracting $D(a,v)F=0$ from $d(a,v)F=0$ gives $D(v,a)F=0$.
This extends to arbitrary $b$ by linearity. Next use $x=b$. We have
$F b=D(b,b)a=0$, and both products with $D(b,t)$ vanish by (8) and
the placement just proved. Hence $D(v,b)F=0$, extending now to arbitrary
$a$. This proves the shared-argument claim.

**The derivation law.** For the remainder of the proof we use the
endomorphism bracket $[U,W]=UW+WU$ in characteristic two. We will show

$$
[D(a,b),D(x,y)]
  =D(D(a,b)x,y)+D(x,D(a,b)y). \tag{12}
$$

It suffices by multilinearity to take $a,b,x,y\in M$. Put $F=D(a,b)$
and $u=Fx$. The shared-argument claim gives $d(b,t)F=0$, hence
$D(b,u)t=d(b,t)u=0$. Also $d(b,u)=0$ as above, so $D(u,b)=0$.
It follows that $D(a+u,b)=F$. Apply the shared-argument claim first with
$a+u\in M$ and then with $a$. Subtracting the identities gives

$$
D(u,t)F=D(t,u)F=0.
$$

In particular $D(u,Fy)t=d(u,t)Fy=0$. The same argument applies with
$Fy$ in place of $u$. Expand the equivariance formula

$$
D(x+Fx,y+Fy)(I+F)=(I+F)D(x,y).
$$

The mixed term $D(Fx,Fy)$ vanishes, as do $D(Fx,y)F$ and $D(x,Fy)F$.
Cancel $D(x,y)$ to obtain (12).

In Lean see [`diag_image`](../Palomar/TernaryProducts.lean#L90), [`left_left`](../Palomar/TernaryProducts.lean#L118),
[`right_left`](../Palomar/TernaryProducts.lean#L145), [`right_right`](../Palomar/TernaryProducts.lean#L155),
[`image_zero`](../Palomar/TernaryProducts.lean#L186) and [`derivation`](../Palomar/TernaryProducts.lean#L224).

## 8. Centrality of the commutators

In this section and the next, $e$ is a free vector. The loop identity is $0$.
Put $E(a,b,c,e)=[d(a,b),d(c,e)]$. Adding instances of (12) gives

$$
E(a,b,c,e)=d(d(a,b)c,e)+d(d(a,b)e,c). \tag{13}
$$

We show that $E$ is symmetric in all four arguments. Introduce

$$
K(a,b,c,e)=D(d(a,b)c,e)+D(d(a,b)e,c).
$$

Compute $[D(a,c),D(b,e)]$ in both orders using (12) and (10). This gives

$$
\begin{aligned}
&D(d(a,b)c,e)+D(b,d(a,e)c)\\
&\hspace{2em}= D(d(a,b)e,c)+D(a,d(b,c)e),
\end{aligned}
$$

hence $K(a,b,c,e)=D(b,d(a,e)c)+D(a,d(b,c)e)$.
Apply this formula to $K(a,c,e,b)+K(a,e,c,b)$. The terms with first
argument $a$ cancel. Using symmetry in the last two arguments of $K$
yields

$$
K(a,c,b,e)+K(a,e,b,c)=D(c,d(a,b)e)+D(e,d(a,b)c).
$$

Together with (13) this says

$$
E(a,b,c,e)=K(a,b,c,e)+K(a,c,b,e)+K(a,e,b,c).
$$

The right side is symmetric in $b,c,e$. Since $E$ is already symmetric
in $a,b$, full symmetry follows.

Take six labeled positions with vector entries, allowing repeated values.
For distinct positions $i,j$ write $W_{ij}$ for the bracket of $E$ on
the other four entries with $d(i,j)$, using each label also for its value.
This is well-defined by the symmetry just proved. Fix $j$. For any three
of the other five positions $k,l,m$, let $a,b$ be the two remaining ones.
Then

$$
W_{mj}+W_{lj}+W_{kj}=0.
$$

Indeed expanding $E(a,b,k,l)$ via (13) gives

$$
W_{mj}=E(d(a,b)k,l,m,j)+E(d(a,b)l,k,m,j).
$$

Adding the two cyclic variants cancels each term in pairs by symmetry.
For any two positions other than $j$, compare the relations obtained by
adjoining each to the same pair of remaining positions. This makes all
five $W_{ij}$ equal, so the three-term relation forces them to vanish.
We have proved

$$
[E(a,b,c,e),d(f,g)]=0\qquad(a,b,c,e,f,g\in V). \tag{14}
$$

In Lean see [`four_expand`](../Palomar/TernaryLie.lean#L73), [`four_swap₂₃`](../Palomar/TernaryLie.lean#L105),
[`triple_relation`](../Palomar/TernaryLie.lean#L111) and [`four_central`](../Palomar/TernaryLie.lean#L129).

## 9. A common kernel and the conclusion

The shared-argument claim implies $d(a,b)^2=0$ whenever one argument lies
in $M$, by expanding the square into four products. If $c,e\in M$, both
summands of $E(a,b,c,e)$ in (13) therefore have square zero. They commute,
because their sum commutes with either of them by (14). Thus
$E(a,b,c,e)^2=0$. Also any two $E$ operators commute by (14) and the
definition of $E$.

A finite commuting family of square-zero endomorphisms on a nonzero space
has a nonzero common kernel. To see this, keep a nonzero vector killed by
the operators already considered. For the next operator $T$, keep the
vector if $T$ kills it and otherwise replace it by its image under $T$.
Commutation and $T^2=0$ give the induction step.

Apply this argument to all $E$ with entries in $M$. Their common kernel
is nonzero and is preserved by every $d(a,b)$ by (14). On this kernel
the $d(a,b)$ with $a,b\in M$ commute by the definition of $E$. Applying
the argument again gives a nonzero vector killed by all these $d(a,b)$.
As $M$ spans $V$, bilinearity gives

$$
U=\bigcap_{a,b\in V}\ker d(a,b)\ne 0.
$$

Equivariance of $D$ makes $U$ an $H$-invariant subspace. By Section 2,
$U=V$. Thus $d(a,b)=0$ for all $a,b$. Equation (9) now shows that $M$ is
closed under addition. It contains $0$ and spans $V$, so $M=V$.
Equation (2) reduces to $xy=x+y$ for all $x,y$. This proves associativity.
If $|Q|>2$, a one-dimensional subspace would be a proper nonzero normal
subgroup of this elementary abelian group, contradicting simplicity. This
proves the theorem.

In Lean see [`delta_square`](../Palomar/TernaryFixed.lean#L54), [`four_square`](../Palomar/TernaryFixed.lean#L58),
[`common_kernel`](../Palomar/TernaryFixed.lean#L22), [`exists_fixed`](../Palomar/TernaryFixed.lean#L86),
[`associative_of_ternary_common`](../Palomar/TernaryLoop.lean#L220) and [`isGroup_iff`](../Palomar/Simplicity.lean#L163).

## Appendix on the auxiliary group law

Here is a derivation of the fact about $+$ used in Section 2. It follows
§6 of Jedlička, Kinyon and Vojtěchovský, translated to left actions.
Only commutativity, automorphicity and the square hypothesis are used.
We do not assume associativity of either operation.

### A. Translation identities

Commutativity gives $(x\backslash y)\backslash y=x$. Recall that
$A(x,y)$ fixes $x$, sends $y$ to $(xy)\backslash x$ and sends
$y\backslash x$ to $xy$. Applying $A(x,y)$ to the factorization of $z$
as $(y\backslash x)((y\backslash x)\backslash z)$ and using its definition
on the second factor gives

$$
\begin{aligned}
A(x,y)z
 &=x\bigl(y((y\backslash x)\backslash z)\bigr)\\
 &=y\bigl((y\backslash x)\backslash(xz)\bigr).
\end{aligned} \tag{A1}
$$

The second equality follows by applying the first to $xz$ and cancelling
$x$. Conjugating $A(x,y)$ by itself and using equivariance gives
$A(x,y)=A(x,(xy)\backslash x)$. Replacing $y$ by $x\backslash y$ gives
$A(x,x\backslash y)=A(x,y\backslash x)$. Using the first formula of
(A1) in the self-conjugation identity and cancelling $x$ gives

$$
y((y\backslash x)\backslash z)
   =((xy)\backslash x)((xy)\backslash z). \tag{A2}
$$

By (1), applying $A(x,y)$ to $x\backslash y=y(y\backslash(x\backslash y))$
gives

$$
x+y=((xy)\backslash x)((xy)\backslash y).
$$

This proves symmetry of $+$. The defining formula and the division identity
at the start of the appendix give $x+0=x$ and $x+(x+y)=y$, hence $x+x=0$.
We also have $x+(xy)=x(y\backslash x)$ by the calculation in Section 2,
which only used the definition of $+$.

See [`inner_expand`](../Palomar/Diamond.lean#L91), [`inner_expand'`](../Palomar/Diamond.lean#L98),
[`inner_slide`](../Palomar/Diamond.lean#L114), [`quotient_slide`](../Palomar/Diamond.lean#L117), [`diamond_eq`](../Palomar/Diamond.lean#L125),
[`diamond_involutive`](../Palomar/Diamond.lean#L136) and [`diamond_mul`](../Palomar/Diamond.lean#L139).

### B. Sums involving an inner mapping

Let $c=ab$. The permutation $h=L_c L_a L_b$ fixes $0$, so it is an
automorphism. As $h b=ca$ and $h(b\backslash w)=c(aw)$ we have
$h w=(ca)(c(aw))$. Expanding the two inner mappings gives

$$
A(c,aw)A(a,w)b=(c(aw))\backslash (h w)=ca.
$$

Consequently

$$
c+A(a,w)b=((aw)\backslash c)((aw)\backslash b). \tag{A3}
$$

Indeed applying $A(c,aw)$ sends the left side to
$c+(ca)=c(a\backslash c)=cb$ and the right side to $cb$ by (A1).

Set $w=a\backslash(cd)$. By (A2) the right side of (A3) becomes
$d((d\backslash c)\backslash b)$. Also

$$
bw=A(c,b)d=A(c,c\backslash a)d
$$

by the second formula of (A1), $b\backslash c=a$ and the identity
$A(c,c\backslash a)=A(c,a\backslash c)$. Expanding the last map gives
$a(bw)=c((c\backslash a)d)$. Therefore

$$
\begin{aligned}
A(a,w)b &= A(c,d)(c\backslash a)=d((d\backslash c)\backslash a),\\
c+d((d\backslash c)\backslash a)&=d((d\backslash c)\backslash b).
\end{aligned} \tag{A4}
$$

For arbitrary $w$ choose $d=c\backslash(aw)$. Use the first line of (A4)
with $a,b$ interchanged to rewrite the right side of the second. This gives

$$
\begin{aligned}
c+A(a,w)b
 &= A(b,b\backslash(aw))a\\
 &= A(b,(aw)\backslash b)a\\
 &= b\bigl(((aw)\backslash b)((aw)\backslash a)\bigr)\\
 &= b\bigl(w((w\backslash a)\backslash b)\bigr)
  = b(a\backslash A(a,w)b).
\end{aligned} \tag{A5}
$$

The last two lines use (A1), (A2) and commutativity.

See [`inner_pair`](../Palomar/Diamond.lean#L148), [`diamond_inner_raw`](../Palomar/Diamond.lean#L168),
[`diamond_inner`](../Palomar/Diamond.lean#L176), [`inner_subst`](../Palomar/Diamond.lean#L182) and
[`diamond_inner_alt`](../Palomar/Diamond.lean#L207).

### C. The switch identity

Keep $c=ab$, and put $r=a\backslash d$ and
$u=r((r\backslash b)\backslash a)=A(b,r)(b\backslash a)$ by (A1).
Since $A(a,r)(r\backslash b)=d\backslash c$ and $A(a,r)$ fixes $a$,
applying it to $(r\backslash b)\backslash a$ gives
$d\backslash(au)=(d\backslash c)\backslash a$. Thus
$au=d((d\backslash c)\backslash a)$.

Also, $A(a,b)$ sends $b\backslash a$ to $c$, whence

$$
A(a,b)\bigl(r(b\backslash a)\bigr)=(A(a,b)r)c=a(br).
$$

By the definition of $A(b,r)$ this yields

$$
a((br)u)=a\bigl(b(r(b\backslash a))\bigr)=c(a(br)).
$$

Thus $A(a,br)u=c$. Combining (A4), symmetry of $+$ and (A5) yields the
switch identity

$$
\begin{aligned}
d((d\backslash c)\backslash b)
  &=c+(au)=(au)+A(a,br)u\\
  &=ub=A(b,r)a\\
  &=(b(a\backslash d))\backslash(db).
\end{aligned} \tag{A6}
$$

The penultimate equality is the first formula of (A1).

See [`inner_pair_cancel`](../Palomar/Diamond.lean#L196) and [`diamond_switch`](../Palomar/Diamond.lean#L223).

### D. Associativity

Put $w=xy$ and $s=y\backslash(x\backslash t)$. Since $A(x,y)$ preserves
$+$, evaluating $A(x,y)(y+s)$ and multiplying by $w$ gives

$$
x((x\backslash t)\backslash y)
   =w\bigl((w\backslash x)+(w\backslash t)\bigr). \tag{A7}
$$

Indeed $y(y+s)=(ys)\backslash y$, $ys=x\backslash t$ and
$A(x,y)s=w\backslash t$. In (A6) use $d=x$, $b=y$, $a=y\backslash t$
and $t=wz$. Then $c=t$. Applying (A7) first as written and then with
$x,y$ interchanged gives

$$
w\bigl((w\backslash x)+z\bigr)
   =\bigl[w\bigl((w\backslash y)+z\bigr)\bigr]\backslash w.
$$

Dividing by $w$ and using the definition of $+$ yields

$$
(w\backslash x)+z=w+\bigl((w\backslash y)+z\bigr).
$$

For arbitrary $u,v$ set $y=uv$, $x=y\backslash u$. Then $w=u$,
$w\backslash x=u+v$ and $w\backslash y=v$, proving
$(u+v)+z=u+(v+z)$. This completes the construction of the auxiliary
elementary abelian group.

See [`diamond_conj`](../Palomar/Diamond.lean#L246), [`diamond_composition`](../Palomar/Diamond.lean#L256),
[`diamond_assoc`](../Palomar/Diamond.lean#L270) and [`diamondAddGroup`](../Palomar/TernaryLoop.lean#L32).
