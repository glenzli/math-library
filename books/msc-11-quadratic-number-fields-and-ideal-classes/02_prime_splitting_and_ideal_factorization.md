# 第二章　从素数的分裂读出理想的分解

在 $\mathbb Z[\sqrt{-5}]$ 中，模 $3$ 时 $\sqrt{-5}$ 可以分别映到 $1$ 或 $-1$，因为这两个数的平方都与 $-5$ 同余。两种取值给出两个不同的素理想。模 $2$ 时两种取值合在一起，同一个素理想会在分解中出现两次。本章先核对这两种分解，再证明每个非零理想都由这样的素理想唯一组成。

## 2.1 模素数后有哪些素理想

沿用[第一章](01_quadratic_integers_and_integral_bases.md)的 $K=\mathbb Q(\sqrt d)$、$O=\mathcal O_K=\mathbb Z[\omega]$ 与首一二次多项式 $f(X)=X^2-tX+u$。由于模首一多项式能取唯一的一次以下余式，代入 $\omega$ 给同构 $\mathbb Z[X]/(f)\simeq O$。对正素数 $p$ 再取模，得
$$
 O/pO\simeq\mathbb F_p[X]/(\bar f).
\tag{2.1}
$$
其中 $\bar f$ 指将系数模 $p$ 后的多项式。

若 $0\ne I\subset O$ 为理想，取 $0\ne\alpha\in I$，则 $N_{K/\mathbb Q}(\alpha)=\alpha\bar\alpha$ 是 $I$ 中的非零整数。故 $O/I$ 是某个有限群 $O/mO$ 的商，其中 $m$ 为该整数的绝对值。特别地，非零素理想 $\mathfrak p$ 的商是有限整环，任一非零元素的乘法都是有限集合上的单射，故也是满射，商因而为域。它有某个素数特征 $p$，所以 $\mathfrak p$ 包含 $pO$。这样，所有非零素理想都可由 (2.1) 找出。

## 2.2 同余里重复的根怎样变成平方

**定理 2.1（二次数域的素数分解）。** 在上述整数环中，正素数 $p$ 的理想 $pO$ 有三种分解。

1. 若 $\bar f$ 在 $\mathbb F_p[X]$ 不可约，则 $pO$ 自身为素理想，剩余域有 $p^2$ 个元素。称 $p$ 惰性。
2. 若 $\bar f$ 有两个不同根 $r,s$，则 $pO=\mathfrak p_r\mathfrak p_s$，其中 $\mathfrak p_r=(p,\omega-r)$、$\mathfrak p_s=(p,\omega-s)$，两个剩余域各有 $p$ 个元素。称 $p$ 分裂。
3. 若 $\bar f$ 有一个二重根 $r$，则 $pO=\mathfrak p_r^2$，且 $\mathfrak p_r$ 的剩余域有 $p$ 个元素。称 $p$ 分歧。

根写在理想生成式中时取任意整数代表。

**证明。** 第一种情形由 (2.1) 立即得到。第二种情形中，取根处的求值同构将商识别为 $\mathbb F_p\times\mathbb F_p$。两个坐标投影的核在 $O$ 中的原像分别为 $\mathfrak p_r,\mathfrak p_s$。它们互素，因为 $r-s$ 模 $p$ 非零，故 $pO=\mathfrak p_r\cap\mathfrak p_s=\mathfrak p_r\mathfrak p_s$。最后一个等号可直接由 $a+b=1$（$a\in\mathfrak p_r,b\in\mathfrak p_s$）验证。对交中的任一 $x$，$x=xb+xa$ 属于乘积。第一、第二种情形的素理想列表也由商得到。

第三种情形中，(2.1) 的商有唯一素理想，来自 $\omega-r$ 的像，故 $O$ 中包含 $pO$ 的素理想只有 $\mathfrak p_r$。由 $f(\omega)=0$ 有
$$
 (\omega-r)^2=(t-2r)(\omega-r)-f(r).
\tag{2.2}
$$
重根条件给 $p\mid(t-2r)$ 与 $p\mid f(r)$，因此 $p^2,p(\omega-r),(\omega-r)^2$ 都属于 $pO$，即 $\mathfrak p_r^2\subseteq pO$。

还需证 $p^2\nmid f(r)$。当 $p$ 为奇素数时，$4f(r)=(2r-t)^2-\Delta_K$。重根使 $p\mid\Delta_K$，而由 (1.3) 和 $d$ 平方自由，$p^2\nmid\Delta_K$。所以 $4f(r)$ 恰被 $p$ 整除一次。当 $p=2$ 且 $d\equiv1\pmod4$ 时，$t=1$，故 $\bar f$ 的导数恒为 $1$，没有重根。当 $d\equiv2\pmod4$ 时，可取 $r=0$、$f(r)=-d\equiv2\pmod4$。当 $d\equiv3\pmod4$ 时，可取 $r=1$、$f(r)=1-d\equiv2\pmod4$。把 $r$ 换成 $r+kp$ 不会改变 $f(r)$ 模 $p^2$ 的值，因为 $p\mid f'(r)$。这就对任一代表验证了所需条件。

式 (2.2) 也说明 $f(r)$ 属于 $\mathfrak p_r^2$，而 $p^2$ 已属于它。由于这两个整数的最大公因数为 $p$，其整数线性组合给出 $p\in\mathfrak p_r^2$，补足了反包含。$\square$

例如在 $\mathbb Q(\sqrt{-5})$ 中，$f(X)=X^2+5$，所以
$$
 (2)=(2,1+\sqrt{-5})^2,\qquad
 (3)=(3,\sqrt{-5}-1)(3,\sqrt{-5}+1).
$$
模 $11$ 的平方剩余中没有 $6=-5\bmod 11$，所以 $11$ 惰性。这些判别与一般二次域的分歧判据相容。[MIT 18.786《Topics in Algebraic Number Theory》，第 11 讲，Examples of ramification](https://ocw.mit.edu/courses/18-786-topics-in-algebraic-number-theory-spring-2010/620d0e82316d38d6bdaffdd4777f0449_MIT18_786S10_lec11.pdf#page=2)

## 2.3 从一条素理想开始逐次除去

称 $K$ 的非零 $O$ 子模 $J$ 为**分式理想**，若存在正整数 $m$ 使 $mJ\subseteq O$。其中包含于 $O$ 的称为整理想。两个分式理想的乘积由所有乘积的有限和组成，仍是分式理想。若 $JJ'=O$，称 $J$ 可逆，并以 $J^{-1}$ 表示其逆。逆若存在必唯一，由乘法结合律推出。

定理 2.1 使每个非零素理想都可逆。惰性时 $(p)^{-1}=p^{-1}O$。若分裂且 $\mathfrak p\mathfrak q=pO$，则 $\mathfrak p^{-1}=p^{-1}\mathfrak q$。分歧时 $\mathfrak p^{-1}=p^{-1}\mathfrak p$。这些逆都含 $O$。

**定理 2.2（非零理想的唯一分解）。** $O$ 的任一非零整理想是有限个非零素理想的乘积，因子在次序以外唯一。$O$ 对应空积。任一分式理想也可逆。

**证明。** 设 $I\ne O$ 为非零整理想。有限非零商 $O/I$ 有极大理想，拉回得极大理想 $\mathfrak p\supseteq I$。令 $J=\mathfrak p^{-1} I$，则
$$
 I\subseteq J\subseteq O,\qquad \mathfrak p J=I .
$$
第一项包含来自 $O\subseteq\mathfrak p^{-1}$，第二项来自 $I\subseteq\mathfrak p$。若 $I=J$，就有 $I=\mathfrak pI$。因为 $I$ 是 $\mathbb Z^2$ 的子群，它作为阿贝尔群有限生成，因此也作为 $O$ 模有限生成。设 $x_1,\ldots,x_s$ 是一组生成元。由 $I=\mathfrak pI$ 可写 $x_i=\sum_j c_{ij}x_j$，且 $c_{ij}\in\mathfrak p$。矩阵 $I_s-(c_{ij})$ 的行列式模 $\mathfrak p$ 等于 $1$，因此是非零元。然而该矩阵消去非零的生成元向量，在域 $K$ 上行列式必须为零，矛盾。

所以 $I\subsetneq J$，由 $[O:I]=[O:J][J:I]$ 得 $[O:J]<[O:I]$。对该正整数指数归纳，就得到分解。若一个理想有两套分解，第一套任一因子 $\mathfrak p$ 包含第二套的乘积。由素性，至少一个第二套的因子包含在 $\mathfrak p$ 中，否则每项都可选一个不在 $\mathfrak p$ 的元素，乘积会给出矛盾。非零素理想都是极大的，故找出的因子等于 $\mathfrak p$。乘以 $\mathfrak p^{-1}$ 消去这个因子，再重复。非空乘积仍包含于其中任一真因子，无法等于 $O$，所以两边同时终止。最后，将分式理想乘适当正整数化为整理想，后者是可逆因子的乘积，主分式理想也可逆，故原分式理想可逆。$\square$

每个非零素理想的剩余域大小已由定理 2.1 算出。下一章将证明这些大小在理想乘积中相乘，再用它们区分主理想和非主理想。

## 习题

[本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 在 $\mathbb Q(\sqrt{-5})$ 中分别对 $p=2,3,11$ 写出 $\bar f$ 的分解情况、相应的素理想和它们的剩余域大小。对惰性一项给出模素数平方剩余的具体检查。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 在 $\mathbb Q(\sqrt5)$ 的整数环中判定 $2,5,11$ 的分解类型。对重根情形给出满足 $p\mid f(r)$、$p^2\nmid f(r)$ 的代表 $r$。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 令 $A=\mathbb Z[\sqrt5]$、$\theta=\sqrt5$，取 $P=(2,\theta-1)$。证明 $P$ 是素理想且 $P^2=2P\ne2A$。用本题说明定理 2.1 的证明在哪一步需要用整数环的正确整基。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 在 $O=\mathbb Z[\sqrt{-5}]$ 中写出 $(6)$ 的素理想分解，求 $3$ 上方两个素理想的交，再求 $2$ 上方素理想的平方的指数。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 在高斯整数环 $\mathbb Z[i]$ 中把 $5$ 分解为两个素理想的乘积。写出其中一个素理想的逆分式理想，并指出逆中一个不属于 $\mathbb Z[i]$ 的元素。

</div>
