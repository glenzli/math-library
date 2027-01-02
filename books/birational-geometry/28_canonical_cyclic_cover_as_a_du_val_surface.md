# 第二十八章　典范循环覆盖与 Du Val 曲面

循环商曲面的典范除子具有有限 Cartier 指数。相应的指数一覆盖可由循环群的行列式字符直接构造：取该字符的核为子群并作平面商，所得覆盖具有可逆且平凡的典范层，覆盖次数即原曲面的典范指数。

## 28.1　二形式在哪个子群下不变

取 $r\ge2$、$1\le q<r$、$\gcd(r,q)=1$，记 $G=\mu_r$，取原始 $r$ 次单位根 $\zeta$ 为生成元。令它作用于 $\mathbb A^2$：
$$
          (x,y)\longmapsto(\zeta x,\zeta^q y).
$$
记 $R=\mathbb C[x,y]^G$、$X=\operatorname{Spec}R$，商点记为 $o$。由于两个坐标权都与 $r$ 互素，除原点外无非平凡稳定元；平面原点的补集到 $U=X\setminus\{o\}$ 是有限 étale 商。写 $\Omega=dx\wedge dy$，其拉回字符为 $\chi(\zeta)=\zeta^{1+q}$。令
$$
        g=\gcd(r,1+q),\qquad n=r/g,\qquad H=\ker\chi.
\tag{28.1}
$$
则 $H$ 的阶为 $g$，$\chi$ 的阶为 $n$。在 $H$ 上两个坐标权变成 $(1,-1)$，因为 $q\equiv-1\bmod g$。

令 $j:U\hookrightarrow X$。用 $\omega_X^{[m]}=j_*(\omega_U^{\otimes m})$ 表示典范层的自反幂，$m\ge0$。该自反幂由典范线丛的相应张量幂经正规延拓得到；本章的 $m=0$ 即 $\mathcal O_X$。截面拉回至平面原点的补集后表示为 $f\Omega^{\otimes m}$，其中 $f$ 正则且满足 $h^*f=\chi(h)^{-m}f$ 对所有 $h\in G$ 成立。这样的 $f$ 自动延拓成多项式：在 $x\ne0$ 与 $y\ne0$ 两图的函数环交集为 $\mathbb C[x,y]_x\cap\mathbb C[x,y]_y=\mathbb C[x,y]$。反之，这类多项式乘二形式张量幂后不变，在 $U$ 上下降。若记
$$
       A_\psi=\{f\in\mathbb C[x,y]:h^*f=\psi(h)f
                                      \text{ 对所有 }h\in G\},
$$
则截面模块恰为 $A_{\chi^{-m}}$，该识别由 $\Omega^{\otimes m}$ 给出，且保留截面模块结构。

当 $n\mid m$，$\Omega^{\otimes m}$ 可下降为对应自反幂的全局生成截面。当 $\omega_X^{[m]}$ 在 $o$ 邻域可逆时，取一个局部生成元，其平面拉回系数仍延拓跨过原点（由正规性给出局部延拓）。该系数在去原点的邻域处处非零。若该全纯系数在原点为零，非零主理想在正则二维局部环会有一条穿过原点的余维一零点，与去原点处无零点矛盾。因此可在原点取非零值；半不变字符条件于是推出 $\chi^m=1$。由此再次得到上一章所计算的典范指数 $n$。

## 28.2　典范覆盖的代数就是子群不变量

固定 $\omega_X^{[n]}$ 的平凡化，即由 $\Omega^{\otimes n}$ 下降的生成元。定义典范循环代数的截面为
$$
     \mathscr C=\bigoplus_{m=0}^{n-1}\Gamma(X,\omega_X^{[m]}).
$$
分量相乘后，若次数至少为 $n$，利用上述平凡化除以 $\omega_X^{[n]}$ 再按次数模该指数取对应分量。这里选正次幂；用负次幂构造的版本只反转循环分次。按上一节的识别，乘法就是普通多项式相乘，因为次数归约由 $\Omega^{\otimes n}$ 的平凡化实现。所有在 $H$ 上平凡的 $G$ 字符都是 $\chi$ 的幂；由有限循环群在多项式上的字符分解，故
$$
             \mathscr C\simeq
               \bigoplus_{m=0}^{n-1} A_{\chi^{-m}}=\mathbb C[x,y]^H .
\tag{28.2}
$$
覆盖 $Y=\operatorname{Spec}\mathscr C\to X$ 因而对应先取 $H$ 的不变量，再取商群 $G/H$ 的不变量。它是有限、连通的，度数 $n$，在 $U$ 上 étale；若 $n>1$，商点上方只有一个点，而去掉该点后剩余群作用自由。所谓准 étale，就是没有除子上的分歧，这不等于在商点处也 étale。

## 28.3　在覆盖上写出方程与剩余作用

因为 $H$ 的权为 $(1,-1)$，单项式 $x^a y^b$ 为不变量当且仅当 $a-b$ 是 $g$ 的倍数。若 $a\ge b$，先提出公共因子 $(xy)^b$，剩下 $x^{a-b}$ 是 $x^g$ 的幂；若 $a<b$ 则对称。令
$$
        u=x^g,\quad v=y^g,\quad w=xy,\qquad
        Y\simeq\operatorname{Spec}\mathbb C[u,v,w]/(uv-w^g).
\tag{28.3}
$$
该方程生成全部代数关系：用 $uv=w^g$ 约去同时含有 $u,v$ 的单项式，剩下 $w^d$、$u^cw^d$、$v^cw^d$（$c>0,\ d\ge0$）；代入后它们是互不相同的平面单项式。当 $g>1$，这正是第二十四章给出显式解消的 $A_{g-1}$；当 $g=1$，消去 $w$ 得到平面。覆盖的典范层已平凡，因为 $\Omega$ 在 $H$ 上不变且给去点部分的生成元，再经正规延拓至整个曲面。

设 $\epsilon=\zeta^g$，它是原始 $n$ 次单位根。$G/H$ 的生成元在 $(u,v,w)$ 上的权是
$$
            (u,v,w)\longmapsto
            (\epsilon u,\epsilon^q v,\epsilon^{(1+q)/g}w).
\tag{28.4}
$$
关系两侧均乘 $\epsilon^{1+q}$。例如 $r=8,q=3$ 时，$g=4,n=2$，覆盖是 $uv=w^4$，剩余对合将三个坐标同时乘以负一。这与 $r=8,q=7$ 的情况不同：后者 $n=1$，原曲面已是 A 型，指数一覆盖为恒等态射。这是二维循环商奇点的显式指数一覆盖构造，不涉及一般高维奇点分类；可与 [Reid 的曲面循环商讲义](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/reid.pdf) 对照。

## 习题

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 对 $\frac1{12}(1,5)$，算覆盖次数、覆盖方程和剩余生成元对 $u,v,w$ 的作用。检查作用确实保留方程。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 对 $\frac1{10}(1,3)$，在 $\mathscr C$ 的循环分次约定下算 $u,v,w$ 各属于哪个次数，验证 $uv=w^g$ 两边次数相同。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 何时本章的覆盖是平面？何时覆盖的次数为一？各给一个 $r=7$ 的例子，并判断例子中原曲面是否需要真正增加一层覆盖。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 在所有 $\mathbb A^2/H'\to X$ 的中间商中，其中 $H'\subset G$，说明要求原来的 $\Omega$ 在 $\mathbb A^2/H'$ 上下降时，为什么本文给出的覆盖度数最小。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 对 $\frac19(1,2)$，列出次数七的平面单项式中哪些给 $Y$ 上的函数，再判断哪些能下降为 $X$ 上的函数。

</div>

[本章习题解答](SOLUTIONS.md#第二十八章)
