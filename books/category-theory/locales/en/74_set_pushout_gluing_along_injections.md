# Chapter 74 — Can Gluing along an Injection Recover the Fibre Data?

A disjoint union, as in the previous chapter, has no common part to identify. Now glue two sets along a common source, with an injection on one side and a map that may identify points on the other. We first locate the actual identifications, then check whether the fibres carried by both sides can be assembled. The calculation explains what can go wrong if neither attaching map is required to be injective. If two left-hand points are identified with the same right-hand point, should the original fibre tables become one table, or should they retain two readings? With the identifications specified, this can be worked out explicitly.

## 74.1 Separate the Points That the Left Side Actually Adds

Take set maps $i:A\hookrightarrow B$ and $f:A\to C$, with $i$ injective. With $i$ fixed, write $B_*=B\setminus i(A)$. Define
$$
D=B_*\sqcup C,\qquad k:B\to D,\qquad j:C\to D.
$$
The map $j$ is the right coproduct injection. On $b\in B_*$, $k$ gives the corresponding left point; on $b=i(a)$, it gives $j(f(a))$. Injectivity makes $a$ unique in the latter case, so there is no further choice of $a$.

**Proposition 74.1.** The square of $i,f,k,j$ is both a pushout and a pullback. The map $j$ is injective, but $k$ need not be.

**Proof.** First $ki=jf$. If $g:B\to E$ and $h:C\to E$ satisfy $gi=hf$, there is a unique map on $B_*\sqcup C$ whose restrictions are $g|_{B_*}$ and $h$. Its composite with $j$ is $h$. Its composite with $k$ is $g$ at new points and is $h(f(a))=g(i(a))$ at $i(a)$. This is the pushout property.

For the pullback, fix $(b,c)\in B\times_D C$. Since $k(b)=j(c)$, the point $b$ is not in the new left part, so $b=i(a)$ for a unique $a$. Now $j(c)=j(f(a))$, so $c=f(a)$ by injectivity of $j$. Therefore $a\mapsto(i(a),f(a))$ is a bijection $A\to B\times_D C$, making the original square a pullback. Identifications by $k$ on old points are exactly the identifications by $f$. $\square$

For example, if distinct points $a$ have the same $f(a)$, then $k$ identifies their distinct images in $B$. There is no step identifying two points already in $C$.

## 74.2 Changing the Base Still Gives the Same Kind of Pushout

For a map $q:E\to D$, pull the objects of the square back along it and write
$$
A_E=A\times_D E,\qquad B_E=B\times_D E,\qquad C_E=C\times_D E.
$$
The map from $A$ to $D$ is specified by $ki=jf$. The map $i_E:A_E\to B_E$ is injective, with complement $B_*\times_D E$. A fixed point $(b,e)\in B_E$ is in its image exactly when $b$ originally belongs to $i(A)$; there is no extra choice of $a$ during the pullback. By Proposition 74.1 the new pushout is $(B_*\times_D E)\sqcup C_E$. Since $D=B_*\sqcup C$, splitting $E$ according to where $q$ lands gives the canonical bijection
$$
(B_*\times_D E)\sqcup C_E\ \cong\ E.
$$
Thus pulling back along any $q$ gives another pushout square. This does not claim that pullback preserves arbitrary pushouts. It uses the complement representation made possible by the injection on the left.

## 74.3 Gluing Objects Carried by Points, Not Just the Points

Suppose $u:X\to B$ and $v:Y\to C$ are given. Being compatible over $A$ means specifying a slice isomorphism $\theta:i^*X\to f^*Y$, or, for each fixed $a\in A$, a bijection
$$
\theta_a:X_{i(a)}\xrightarrow{\ \cong\ }Y_{f(a)},\qquad
X_b=u^{-1}(\{b\}),\quad Y_c=v^{-1}(\{c\}).
$$
The same $c$ may occur for several values of $a$, but each $\theta_a$ has its own fixed $a$. Their domains need not be the same. A morphism between compatible data consists of maps over the respective bases $B,C$ and must commute with $\theta$.

**Theorem 74.2 (Gluing fibres along an injection).** Pullback from $\mathbf{Set}/D$ along $k,j$, using the common pullback over $A$ as the identification, is an equivalence to the category of compatible data above.

**Proof.** Given compatible data, let $X_*=u^{-1}(B_*)$ and put $Z=X_*\sqcup Y$. Its map to $D$ lands by $u$ in $B_*$ on the first side and by $v$ in $C$ on the second. Pullback along $j$ recovers $Y$. For pullback along $k$, the fibre at $b\in B_*$ is $X_b$; at $b=i(a)$ it is $Y_{f(a)}$, identified with $X_b$ by using $\theta_a$ in reverse. These identifications give the original $\theta$ over $A$.

For a compatible morphism $(r:X\to X',s:Y\to Y')$, restrict $r$ to $X_*$ on the first side and use $s$ on the second. This is the only possible glued map: the first part is determined by the fibres over $B_*$ and the second by those over $C$. Conversely, given $Z\to D$ to begin with, pulling back and gluing recovers the two tagged inverse images in $Z$, whose sum is canonically isomorphic to $Z$. These constructions are inverse up to natural isomorphism. $\square$

This is stronger than existence of the pushout of points: once the fibre identifications are specified, maps between the tables of data glue as well.

## 74.4 Without an Injection, the Identifications Can Conflict

Let $A=\{a_0,a_1\}$ and $B=C=\{*\}$, with both maps constant. Their pushout $D$ is a singleton. Let $X=Y=\{0,1\}$ over the respective singletons. Take $\theta_{a_0}=\mathrm{id}$ and let $\theta_{a_1}$ swap the two points. These are fibrewise bijections as required, but the datum cannot come from an object over $D$. Pulling back one table over a singleton uses the same fibre identification on the two sides at both values of $a$, namely $a_0$ and $a_1$. Relabelling $X,Y$ pre- and post-composes with the same permutations at each value, which cannot turn different identifications into equal ones. The obstruction is not a failure of the pushout to exist.

## 74.5 Exercises

<div data-mb-exercise="ct-74-1">

**74.1** Let $A=\{0,1\}$, $B=\{0,1,2\}$, with inclusion $i$, and let $C=\{c\}$ with $f$ constant. Compute $D$, $k$, and the pullback $B\times_D C$. Which arrow into the pushout is not injective?

</div>

<div data-mb-exercise="ct-74-2">

**74.2** Continue the previous exercise with $E=\{x,y,z\}$. Send $x,y$ to $j(c)$ and $z$ to $k(2)$ by $q$. Find the sizes of $A_E,B_E,C_E$, and find the complement $B_E\setminus i_E(A_E)$.

</div>

<div data-mb-exercise="ct-74-3">

**74.3** In the diagram of 74.1, take fibres of $X$ at $0,1,2$ of sizes $2,2,1$, and give $Y_c$ two points. With the two-point fibres labelled, use identity and swap as $\theta_0,\theta_1$. Find the two glued fibre sizes and explain how pulling back along $k$ identifies the original two-point fibres.

</div>

<div data-mb-exercise="ct-74-4">

**74.4** Prove that in the general construction of Section 74.1, $k$ is injective exactly when $f$ is injective. If both are injective, describe the intersection of $k(B)$ and $j(C)$ in $D$ and how it relates to $A$.

</div>

<div data-mb-exercise="ct-74-5">

**74.5** For the two constant maps in Section 74.4, now allow $X,Y$ to be arbitrary sets. Prove that compatible data comes by pullback from an object over $D$, up to isomorphism, exactly when $\theta_{a_0}=\theta_{a_1}$.

</div>
