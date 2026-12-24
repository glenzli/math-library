# 第三十一章　同一条 Kummer 方程，怎样挑出在无穷远衰减的那条解

在原点要求解析并且取值为一，会选出上一章的 Kummer 函数；但它沿正轴往往指数增长。若实际问题要求远处衰减，就要改用从无穷远来选解的条件。Tricomi 函数以一个正半轴上的积分直接满足这个条件。接下来要问的是：这个远端选出的解回到原点时，会保持有限、出现对数，还是发散成一个幂？答案也能从积分里读出，而且两端的比较可以固定整个解系的 Wronskian。

## 31.1 正半轴积分选出衰减支

给定实数 $a>0,b\in\mathbb R$，对 $x>0$ 定义
$$
               U(a,b,x)=\frac1{\Gamma(a)}\int_0^\infty
                      e^{-x t}t^{a-1}(1+t)^{b-a-1}\,dt.
 \tag{31.1}
$$
零点端靠 $a>0$ 可积，无穷端由指数压住增长。

**命题 31.1（方程与无穷远归一化）。** 函数 (31.1) 满足 Kummer 方程，且
$$
 U(a,b,x)=x^{-a}\left[1+\frac{a(b-a-1)}x+O(x^{-2})\right],\qquad
               U'(a,b,x)=-aU(a+1,b+1,x),
 \tag{31.2}
$$
其中撇号指自变量 $x$ 的导数。展开对固定 $a,b$ 成立，也可对允许参数的紧集统一。

**证明。** 对 $x$ 的紧正区间可在积分下微分。将方程左边写进积分，被积核附带的因子是 $xt(1+t)-bt-a$；它恰好给出
$e^{-xt}t^a(1+t)^{b-a}$ 对 $t$ 导数的负值。两个端点的边界项为零，所以满足方程。乘一个 $-t$ 并用 $\Gamma(a+1)=a\Gamma(a)$ 即得导数式。

为读出无穷远，令 $s=xt$，提出 $x^{-a}$。把 $(1+s/x)^{b-a-1}$ 展开到一阶：其余项可由 $C(s/x)^2(1+s)^N$ 控制，对紧参数集取同一个 $N$ 即可。乘 $s^{a-1}e^{-s}$ 后可积，故括号内的余项是 $O(x^{-2})$，一阶系数则由两次 Gamma 积分的比得到。$\square$

## 31.2 用两端归一化固定 Wronskian

**命题 31.2（增长支与衰减支的独立性）。** 若 $0<a<b$，令
$W(x)=M(a,b,x)U'(a,b,x)-M'(a,b,x)U(a,b,x)$。则
$$
                   W(x)=-\frac{\Gamma(b)}{\Gamma(a)}e^x x^{-b}.
 \tag{31.3}
$$
因此它们是正轴上的一组基解；在这个参数范围里，任何在 $x\to\infty$ 衰减的解都是 $U$ 的常数倍。

**证明。** 将方程除以 $x$，两解的 Wronskian 满足 $W'=(1-b/x)W$，所以 $W=C e^x x^{-b}$。由 [上一章](30_kummer_confluence_and_beta_integrals.md)，$M\sim \Gamma(b)e^x x^{a-b}/\Gamma(a)$；$M'=(a/b)M(a+1,b+1,x)$ 与 $M$ 具有相同首项。另一方面 $U\sim x^{-a}$ 且由导数式 $U'\sim-a x^{-a-1}$。于是在 $W$ 中，$-M'U$ 提供首项，而 $MU'$ 小一阶；比较得出 $C$。第二式非零保证线性独立，任一解是二者的线性组合。在 $M$ 有指数增长而 $U$ 衰减的情况下，衰减组合只能让 $M$ 的系数为零。$\square$

这里使用两个导数的独立积分或级数公式，而不是直接把带有 $O$ 余项的渐近式求导。这两种操作一般不等价。

## 31.3 回到零点：有限值、对数和幂

**定理 31.3（零点的三种情形）。** 对 $a>0$，当 $x\downarrow0$，
$$
 \begin{array}{ll}
 b<1:& \displaystyle U(a,b,x)\longrightarrow
                                \frac{\Gamma(1-b)}{\Gamma(1+a-b)},\\[4pt]
 b=1:& \displaystyle U(a,1,x)=\frac{\log(1/x)}{\Gamma(a)}+O(1),\\[4pt]
 b>1:& \displaystyle x^{b-1}U(a,b,x)
                              \longrightarrow\frac{\Gamma(b-1)}{\Gamma(a)}.
 \end{array}
 \tag{31.4}
$$

**证明。** 若 $b<1$，(31.1) 去掉指数后，在无穷远的幂次是 $b-2<-1$，从而可用支配收敛。极限积分用 $s=t/(1+t)$ 变为 Beta 积分，得到第一项。

若 $b=1$，在 $t\ge1$ 有
$t^{a-1}(1+t)^{-a}=t^{-1}+O(t^{-2})$；$[0,1]$ 和误差部分积分保持有界，主部成为
$\int_1^\infty e^{-xt}dt/t=\int_x^\infty e^{-s}ds/s=\log(1/x)+O(1)$。

若 $b>1$，令 $s=xt$，得到
$$
 x^{b-1}U(a,b,x)=\frac1{\Gamma(a)}
                     \int_0^\infty e^{-s}s^{a-1}(s+x)^{b-a-1}\,ds.
$$
极限被积函数是 $e^{-s}s^{b-2}$。若指数 $b-a-1$ 为负，则用 $s^{b-a-1}$ 上界最后因子；若该指数非负且 $x\le1$，用 $(s+1)^{b-a-1}$ 上界。两种都给可积支配，故得到最后一式。$\square$

**推论 31.4（$0<b<1$ 的两支连接）。** 若 $a>0$、$0<b<1$，则
$$
 U(a,b,x)=
 \frac{\Gamma(1-b)}{\Gamma(1+a-b)}M(a,b,x)+
 \frac{\Gamma(b-1)}{\Gamma(a)}
        x^{1-b}M(a-b+1,2-b,x).
 \tag{31.5}
$$

**证明。** 代入 $y=x^{1-b}v$，可得到 $v$ 满足参数 $(a-b+1,2-b)$ 的 Kummer 方程，因此右边使用的两支都是真解。它们在零点附近分别以一和 $x^{1-b}$ 开始，线性独立。第一系数由 (31.4) 的有限极限确定。第二支的导数首项为 $(1-b)x^{-b}$，第一支导数有界；另一方面 $U'=-aU(a+1,b+1,x)$，由 $b+1>1$ 的公式得
$x^bU'\to-\Gamma(b)/\Gamma(a)$。因此第二系数为
$-\Gamma(b)/[(1-b)\Gamma(a)]=\Gamma(b-1)/\Gamma(a)$，其中负区间的 Gamma 值按递推延拓。$\square$

$0<b<1$ 时，两个解都能在零点附近保持有界，却不都是解析的。只看有界性与只看原点解析性，是两个不同的选解条件。更广的参数和复方向公式可查 [NIST DLMF §13.2](https://dlmf.nist.gov/13.2) 与 [§13.7](https://dlmf.nist.gov/13.7)。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1** 令 $E_1(x)=\int_x^\infty e^{-s}\,ds/s$。用 (31.1) 证明 $U(1,1,x)=e^x E_1(x)$，核对它的近零对数首项。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2** 对 $a>0$ 直接求 $U(a,a+1,x)$。其结果怎样同时符合 (31.2) 和 (31.4)？

</div>

<div data-mb-exercise="ch31-ex03">

**31.3** 对 $0<a<b$，置 $p(x)=x^b e^{-x}$、$r(x)=x^{b-1}e^{-x}$，令
$\mathcal L y=-(p y')'+a r y$。构造在零点满足零加权通量、无穷远衰减的 Green 函数，并核对 $-\bigl[p(x)\partial_xG(x,s)\bigr]_{s-}^{s+}=1$。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4** 在 (31.5) 的参数范围内，求 $U(a,b,x)-U(a,b,0^+)$ 的首项并判断符号。它能否在零点有有限右导数？

</div>

<div data-mb-exercise="ch31-ex05">

**31.5** 对 $a>0,b\in\mathbb R,x>0$，证明 $(-1)^k\partial_x^kU(a,b,x)>0$ 对每个 $k\ge0$ 成立，写出其与参数平移后的 $U$ 的准确关系。

</div>

[本章习题解答](SOLUTIONS.md#第三十一章)
