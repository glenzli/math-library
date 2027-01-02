# 第三十三章　Bloch 端点与 Abel 对偶配对

Bergman 投影对模恒为一的输入在每个内点均有定义，但不存在对所有此类输入和所有内点统一成立的输出上界。端点有界性的失效并不排除其他形式的有界估计：利用距边界的权因子控制导数，可以定义自然的全纯函数空间。该空间也提供 $A^1$ 上连续线性泛函的对偶表示，此时需采用适当的极限配对。

## 33.1 端点有界性失效

沿用[上一章](32_bergman_projection_weighted_schur_and_lp_duality.md)的归一化面积 $\mathrm dA$、核 $K(z,w)=(1-z\bar w)^{-2}$ 及其投影 $P$。对固定 $z$，取
$$
 f_z(w)=\frac{\overline{K(z,w)}}{|K(z,w)|}.
$$
它的模恒为一，故 (32.1) 给
$$
 (Pf_z)(z)=\int_{\mathbb D}|K(z,w)|\,\mathrm dA(w)
 =\frac{-\log(1-|z|^2)}{|z|^2},
 \tag{33.1}
$$
在 $z=0$ 处取其连续延拓值一（可由上一章习题 32.3 中的一维积分直接得到）。当 $|z|\to1$ 时，右端发散，故 $P$ 不具有从 $L^\infty$ 到 $L^\infty$ 的一致有界性。此处可对各个趋于边界的点分别选取相应的 $f_z$，已经足以否定一致的算子范数界。

$P$ 也不是 $L^1\to L^1$ 有界算子。若对 $f\in L^2\cap L^1$ 有 $\|Pf\|_1\le C\|f\|_1$，则对任意 $g\in L^\infty$，利用面积有限与 $L^2$ 自伴性，有
$$
 \left|\int f\,\overline{Pg}\,\mathrm dA\right|
 \le C\|f\|_1\|g\|_\infty .
$$
由 $L^1$ 的对偶表示定理，或者利用支撑在任意正测度集合上的有界相位函数进行检验，可推出 $\|Pg\|_\infty\le C\|g\|_\infty$，与上述反例矛盾。

## 33.2 Bloch 空间及 Bergman 投影的上端点

定义 Bloch 空间 $\mathcal B$ 为满足下式的全纯函数：
$$
 \|g\|_{\mathcal B}=|g(0)|+
 b(g),\qquad b(g)=\sup_{z\in\mathbb D}(1-|z|^2)|g'(z)|<\infty.
 \tag{33.2}
$$
沿径向积分得到 $|g(re^{i\theta})|\le |g(0)|+\tfrac{b(g)}2\log((1+r)/(1-r))$。因此 Bloch 函数未必有界，但其边界增长至多为对数量级，特别属于 $A^2$。

**定理 33.1（Bergman 投影的 Bloch 上端点）。** Bergman 投影从 $L^\infty$ 有界映到 $\mathcal B$，并且是满射。一个显式的有界原像是
$$
 \Psi_g(w)=(1-|w|^2)(2g(w)+wg'(w)),\qquad P\Psi_g=g .
 \tag{33.3}
$$

**证明。** 可在紧子圆盘内对 (32.1) 逐点微分，导数满足
$$
 |(Pf)'(z)|\le2\|f\|_\infty\int_{\mathbb D}|1-z\bar w|^{-3}\,\mathrm dA(w).
$$
作圆盘自同构换元 $w=(z-u)/(1-\bar z u)$。其面积雅可比为 $(1-|z|^2)^2/|1-\bar z u|^4$，且 $|1-z\bar w|=(1-|z|^2)/|1-\bar z u|$。于是
$$
 (1-|z|^2)\int_{\mathbb D}|1-z\bar w|^{-3}\,\mathrm dA(w)
   =\int_{\mathbb D}|1-\bar z u|^{-1}\,\mathrm dA(u).
$$
当 $|z|\le1/2$ 时，右端至多为二；否则将被积函数写为 $|z|^{-1}|u-1/\bar z|^{-1}$。点 $1/\bar z$ 到原点的距离小于二，所以单位圆盘包含于以该点为中心、半径为三的圆盘。对 $1/|u-1/\bar z|$ 在此较大圆盘上积分，得到一致上界。结合 $|(Pf)(0)|\le\|f\|_\infty$，即证有界性。

为证明满射性，由径向估计还有 $(1-r^2)|g(re^{i\theta})|\le |g(0)|+b(g)$，这可直接由 $\int_0^r(1-t^2)^{-1}\,\mathrm dt\le r/(1-r^2)$ 得出。因此 $\Psi_g$ 有界。若 $g(w)=\sum_{n\ge0}a_nw^n$，则 $2g+wg'$ 的第 $n$ 个系数为 $(n+2)a_n$。利用核的级数展开、角积分提取系数及面积积分，得到
$$
 P\bigl((1-|w|^2)w^n\bigr)(z)
 =(n+1)\left(\int_0^1 (1-t)t^n\,\mathrm dt\right)z^n
 =\frac{z^n}{n+2}.
$$
同一计算适用于 $\Psi_g$ 的第 $n$ 个系数：先在固定半径取角积分，再作径向积分，整体可积性由 $\Psi_g$ 有界保证。故投影的每个系数都是 $a_n$，证毕。$\square$

原像构造利用导数调整 Taylor 系数，再乘以边界权因子使所得输入有界。关于更一般的带权投影原像构造，可参阅 [Perälä 的分数导数与 Bergman 投影](https://arxiv.org/abs/1810.02070)。

## 33.3 下端点的全纯对偶与 Abel 配对

**定理 33.2（$A^1$ 的全纯对偶）。** 每个连续线性泛函 $\ell$ 在 $A^1$ 上有唯一的 Bloch 代表 $g$，通过
$$
 \ell_g(f)=\lim_{r\uparrow1}\int_{\mathbb D}
                      f(z)\overline{g(rz)}\,\mathrm dA(z)
 \tag{33.4}
$$
给出。并且 $\|\ell_g\|$ 与 $\|g\|_{\mathcal B}$ 互相控制到统一常数。

**证明。** 先给定 $g\in\mathcal B$，写 $g_r(z)=g(rz)$。因 $r(1-|z|^2)\le1-r^2|z|^2$，所有 $g_r$ 的 Bloch 范数至多 $\|g\|_{\mathcal B}$。所以 (33.3) 的 $\Psi_{g_r}$ 有一致的有界范数，且点态趋于 $\Psi_g$。由 $g_r=P\Psi_{g_r}$ 和 $L^2$ 自伴性，对 $f\in A^2$ 有 $\int f\bar g_r=\int f\overline{\Psi_{g_r}}$；对一般 $f\in A^1$，先以其径向压缩逼近。对固定 $r<1$，$g_r$ 和 $\Psi_{g_r}$ 都有界，故等式传到 $A^1$。最后对 $r\uparrow1$ 用支配收敛，(33.4) 等于 $\int f\overline{\Psi_g}\,\mathrm dA$，给出上界。

反之，将 $\ell$ 等范延拓至 $L^1$，取 $G\in L^\infty$ 作为表示函数，令 $g=PG$，由定理 33.1 得到相应的范数估计。对全纯多项式 $f$，由投影 $P$ 的自伴性及 $Pf=f$，得 $\ell(f)=\int f\bar g$。角积分只涉及有限个 Taylor 系数，故可在 (33.4) 中取极限，验证 $\ell=\ell_g$ 在所有多项式上一致。多项式在 $A^1$ 中稠密，因为可先用径向压缩逼近，再用 Taylor 部分和一致逼近压缩后的函数。由连续性知两个泛函在整个空间上一致。若两个代表之差与每个多项式的配对均为零，则利用各单项式可确定其所有 Taylor 系数均为零，故代表唯一。$\square$

一般不能将极限配对直接替换为积分：尽管 $A^1$ 函数可积且 Bloch 函数至多具有对数增长，二者的乘积仍未必可积。习题中的最后一题提供了反例。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　投影点值的最优上界。** 固定 $z\in\mathbb D$，证明在所有 $\|f\|_\infty\le1$ 的可测输入中，$|Pf(z)|$ 的最大值恰为 (33.1) 的右端。说明为何不必构造对全部 $z$ 同时取等的输入。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　对数函数的 Bloch 半范数。** 对 $g(z)=-\log(1-z)$（取从原点确定的解析支），求 $b(g)$，并写出由式 (33.3) 构造的一个 $L^\infty$ 原像。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　一般整数次边界权的投影。** 对非负整数 $n,k$，求 $P((1-|w|^2)^k w^n)(z)$ 的系数，写成阶乘表达式，并验证 $k=0,1$ 两种情形。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　Taylor 系数的 Abel 配对。** 对 $f(z)=\sum_{j\ge0}a_jz^j\in A^1$ 与 $g(z)=z^n$，直接计算 (33.4)。说明此计算为何也能用于检验 Bloch 代表的唯一性。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　未作 Abel 正则化的积分发散例。** 取解析支 $L(z)=\log(4/(1-z))$、$f(z)=(1-z)^{-2}L(z)^{-2}$。证明 $f\in A^1$、$L\in\mathcal B$，但 $f\overline L$ 不属于 $L^1$。可在 $1-z$ 的极坐标下利用径向积分进行比较。

</div>
