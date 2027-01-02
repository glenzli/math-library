# 第六十八章　Banach 极限：滑动平均一致时，取极限的方式不再重要

Cesàro 平均仅涉及从第一项起算的有限和，而滑动平均同时考察所有起始位置。在有界序列空间上，Banach 极限是普通极限的正线性、移位不变延拓。本章利用滑动平均的上下界构造 Banach 极限，并刻画给定序列在全体 Banach 极限下的取值集合。

## 68.1 先从每个长度的最大块和开始

以下考虑实 Banach 空间 $X=\ell^\infty(\mathbb N;\mathbb R)$，序列的初始指标为 $1$。左移算子为 $(Sa)_k=a_{k+1}$，常数序列 $1$ 记为 $\mathbf1$。给定 $a\in X$，定义长度 $m$ 的滑动平均和最大块和为
$$
 P_m a=\frac1m\sum_{j=0}^{m-1}S^j a,\qquad
 U_m(a)=\sup_{k\ge1}\sum_{j=0}^{m-1}a_{k+j}.
$$
块和未必具有最大值，故采用上确界。将任一长度 $m+n$ 的连续块分成长度 $m$ 和 $n$ 的两段，可得 $U_{m+n}(a)\le U_m(a)+U_n(a)$。

**引理 68.1（长块上下界的存在）。** 对每个 $a\in X$，有
$$
 p(a)=\lim_{m\to\infty}\frac{U_m(a)}{m}
     =\inf_{m\ge1}\frac{U_m(a)}{m}.
$$
相应地，$q(a)=\lim_{m\to\infty}\inf_{k\ge1}(P_m a)_k=-p(-a)$。$p$ 是有限值的次线性泛函，并且 $q(a)\le p(a)$。

**证明。** 固定整数 $h\ge1$，对 $m=dh+r$、$0\le r<h$，令 $U_0=0$。由次可加性有 $U_m(a)\le dU_h(a)+U_r(a)$，且 $|U_r(a)|\le h\|a\|_\infty$。因 $d/m\to1/h$，取上极限得 $\limsup_m U_m(a)/m\le U_h(a)/h$。再对 $h$ 取下确界，结合逐项下界，得所述极限。注意 $\inf_k(P_ma)_k=-U_m(-a)/m$，故其极限为 $-p(-a)$。有限值性由 $|U_m(a)|\le m\|a\|_\infty$ 保证，次线性由 $U_m(ta)=tU_m(a)$（$t\ge0$）及 $U_m(a+b)\le U_m(a)+U_m(b)$ 取极限得到。每个 $m$ 的最小块平均不超过最大块平均，故 $q(a)\le p(a)$。

## 68.2 正性、平移不变和可取值的区间

**定义 68.2（Banach 极限）。** 实线性泛函 $B:X\to\mathbb R$ 若满足 $a_k\ge0$ 对所有 $k$ 成立时 $B(a)\ge0$，且 $B(\mathbf1)=1$、$B(Sa)=B(a)$，则称它为 Banach 极限。

由正性及归一化得到 $|B(a)|\le\|a\|_\infty$：对常数上下界 $-\|a\|_\infty\mathbf1\le a\le\|a\|_\infty\mathbf1$ 应用 $B$ 即得。因此任一 Banach 极限均为连续线性泛函，且范数为 $1$。Banach 极限与普通极限一致：若 $a_k\to L$，则对任何 $\eta>0$，除有限个初始坐标外，$|a_k-L|\le\eta$。因此任意长块中初始有限个坐标在块平均中的贡献的绝对值可由与起点无关的常数除以块长控制，故 $\|P_ma-L\mathbf1\|_\infty\to0$。由 $B(P_m a)=B(a)$ 及连续性得到 $B(a)=L$。

**定理 68.3（Banach 极限的全部可能取值）。** 对任意 $a\in X$，
$$
 \{B(a): B \text{ 是 Banach 极限}\}=[q(a),p(a)].
 \tag{68.1}
$$

**证明。** 先证明满足 $B\le p$ 的实线性泛函恰为 Banach 极限。若 $B$ 是 Banach 极限，则 $B(a)=B(P_ma)$。每个坐标的平均值不超过 $U_m(a)/m$，由正性知 $B(a)\le U_m(a)/m$。令 $m\to\infty$，得到 $B(a)\le p(a)$。

反之，若 $B\le p$，对 $a\ge0$ 有 $p(-a)\le0$，所以 $-B(a)\le p(-a)\le0$，即 $B$ 为正。由 $p(c\mathbf1)=c$ 对任意 $c\in\mathbb R$ 成立，分别对 $\pm\mathbf1$ 应用支配不等式得 $B(\mathbf1)=1$。又因为 $P_m(a-Sa)=(a-S^m a)/m$，其范数不超过 $2\|a\|_\infty/m$，故 $p(a-Sa)=p(Sa-a)=0$。对这两个向量应用 $B\le p$，得到 $B(a-Sa)=0$。

任一 Banach 极限由支配关系得 $B(a)\ge -p(-a)=q(a)$。为证明上端点可取，在子空间 $\operatorname{span}\{a\}$ 上定义 $B_0(ta)=t\,p(a)$；当 $a=0$ 时该子空间为零空间且 $p(0)=0$，故定义仍唯一。若 $t\ge0$，有 $B_0(ta)=p(ta)$；若 $t<0$，由 $p(a)+p(-a)\ge p(0)=0$ 得 $t p(a)\le(-t)p(-a)=p(ta)$。用 [实 Hahn–Banach 定理](04_hahn_banach_real_extension.md) 将 $B_0$ 延拓为满足 $B\le p$ 的全空间线性泛函。由前述刻画，该延拓为 Banach 极限，且 $B(a)=p(a)$。对 $-a$ 应用同一构造可得在 $a$ 上取 $q(a)$ 的 Banach 极限。两者的任一凸组合仍为 Banach 极限，因此闭区间内所有值均可取得。

## 68.3 几乎收敛不是从第一项开始求平均

**推论 68.4（滑动平均判据）。** 所有 Banach 极限在 $a$ 上取同一值 $L$，当且仅当
$$
 \|P_m a-L\mathbf1\|_\infty\longrightarrow0.
 \tag{68.2}
$$
这种 $a$ 称为**几乎收敛**于 $L$。

**证明。** 由式（68.1），取值唯一等价于 $q(a)=p(a)=L$。这等价于最大块平均与最小块平均都趋于 $L$，即等价于式（68.2）。注意这里的一致性针对同一序列的所有**起点**，并非关于单位球中所有不同序列的一致收敛。

**例 68.5（Cesàro 平均趋零而 Banach 极限可取 $1$）。** 令 $a_n=1$ 当且仅当 $n$ 位于某个块 $\{2^{j^2},\ldots,2^{j^2}+j-1\}$，其中 $j\ge1$，其他位置为 $0$。若 $2^{J^2}\le n<2^{(J+1)^2}$，其前 $n$ 项至多含 $J(J+1)/2$ 个 $1$，故 Cesàro 平均趋于零。另一方面，该数列有任意长的全 $1$ 块和全 $0$ 块；所以对每个 $m$ 最大和最小块平均分别等于 $1$ 和 $0$。式（68.1）给出 Banach 极限的取值区间 $[0,1]$。该例表明 Cesàro 收敛不足以保证滑动平均关于起始位置的一致收敛。

## 68.4 与差分值域的关系

**命题 68.6（几乎收敛到零的序列与差分值域闭包）。** 在实 $\ell^\infty$ 中有
$$
 \{a:\|P_m a\|_\infty\to0\}=\overline{\operatorname{ran}(I-S)}^{\,\|\cdot\|_\infty}.
 \tag{68.3}
$$

**证明。** 对 $a=(I-S)b$，由差分求和得 $\|P_m a\|_\infty\le2\|b\|_\infty/m$。又 $\|P_m\|\le1$。若 $a$ 属于差分值域的范数闭包，对任意 $\varepsilon>0$ 取 $b$ 使 $\|a-(I-S)b\|_\infty<\varepsilon$，则 $\|P_m a\|_\infty\le\varepsilon+2\|b\|_\infty/m$，故取上极限并令 $\varepsilon\downarrow0$ 即得左侧条件。反之，
$$
 a-P_m a=(I-S)\left(\frac1m\sum_{j=1}^{m-1}\sum_{i=0}^{j-1}S^i a\right);
$$
该恒等式由将 $a-S^j a$ 写为差分之和得到。若 $\|P_m a\|_\infty\to0$，左端各向量属于值域且按范数趋于 $a$，从而得反向包含。此处不能省略取闭包的运算：习题 68.4 给出一个普通收敛于零，却不是任何有界序列之差分的例子。

## 习题

<div data-mb-exercise="ch68-ex01">

**68.1** 设 $a$ 按 $2,-1,4$ 无限重复。求它的所有 Banach 极限取值，并给出依赖于块长 $m$ 的一致滑动平均误差上界。

</div>

<div data-mb-exercise="ch68-ex02">

**68.2** 求 $a_n=(-1)^n+1/(n+1)$ 的 Banach 极限取值。给出一个随 $m$ 趋于零的 $\|P_m a\|_\infty$ 上界。

</div>

<div data-mb-exercise="ch68-ex03">

**68.3** 令 $a_n$ 为完全平方数集合在指标 $n$ 处的指标函数值。证明长块平均一致趋于零，从而求出它的Banach 极限的全部取值。注意数列本身没有普通极限。

</div>

<div data-mb-exercise="ch68-ex04">

**68.4** 令 $a_n=1/n$。证明 $a$ 是 $(I-S)$ 值域中向量的范数极限，却不属于值域。利用差分求和证明后一结论。

</div>

<div data-mb-exercise="ch68-ex05">

**68.5** 令 $a_n=1$ 当 $4^j\le n<2\cdot4^j$（某整数 $j\ge0$），其余处为 $0$，并令 $b=\mathbf1-a$。求 $p(a),p(b),p(a+b)$。是否存在一个 Banach 极限同时在 $a,b$ 上达到各自可能范围的上端点？

</div>

[本章习题解答](SOLUTIONS.md#第六十八章)
