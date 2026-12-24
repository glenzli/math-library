# 第五十三章　Wiener 平移稠密性与 Tauber 型平均

如果知道一个卷积核怎样平均某个有界函数，能否由它推知其它核的平均？一个可行方向是尝试用原核的许多平移与线性组合来逼近目标核。Wiener 定理给出精确的判据：只要原核在任何实频率上都没有完全消失，它的平移在可积函数空间已经足够稠密。虽然这一点涉及无限多频率，证明却可归约到上一章的有限个局部逆。

## 53.1 平移的闭线性包也是卷积理想

给 $f\in L^1(\mathbb R)$，记 $I_f$ 为所有 $\tau_yf(x)=f(x-y)$ 的有限线性组合的 $L^1$ 闭包。它对平移稳定，因为平移是等距映射，并将生成元送到另一个生成元。

此外 $f*g\in I_f$ 对每个 $g\in L^1$ 成立。理由是把卷积看成 $\int g(y)\tau_y f\,dy$ 的积分。若先将 $g$ 截在有界区间内，按小区间分割并在每段选一个 $y_j$，可用

$$
\sum_j\left(\int_{I_j}g(y)\,dy\right)\tau_{y_j} f
$$

在 $L^1$ 中逼近截断卷积：误差至多 $\int |g(y)|\|\tau_y f-\tau_{y_j}f\|_1dy$，由平移连续性与网格变小控制。截断外的误差至多 $\|f\|_1$ 乘 $g$ 的尾部一范数。故卷积在闭线性包中。对 $F\in I_f$，先用有限平移组合逼近 $F$ 再利用 Young 界与平移稳定，得到 $F*g\in I_f$。这就是其作为闭卷积理想的性质。

## 53.2 无零点的判据

**Wiener 平移稠密定理。** $I_f=L^1(\mathbb R)$ 当且仅当 $\widehat f(\xi)\ne0$ 对每个实 $\xi$ 成立。

必要性很直接：若 $\widehat f(\xi_0)=0$，所有平移的该 Fourier 系数也为零。由于 $F\mapsto\widehat F(\xi_0)$ 是连续且非零的泛函，因此闭线性包包含在一个真闭核内，不可能是全空间。

证明充分性时，先取 $g$ 为 Schwartz 函数，且 $\widehat g$ 有紧支撑 $K$。在 $K$ 的每个点有 [上一章](52_wiener_local_inverse_by_slow_cutoffs.md) 的局部逆，于是取有限个开邻域 $U_j$ 覆盖 $K$，以及对应 $h_j\in L^1$ 满足 $\widehat h_j\widehat f=1$ 在 $U_j$。可取有限个光滑紧支函数 $\chi_j$，使 $\operatorname{supp}\chi_j\subset U_j$、$\sum_j\chi_j=1$ 在 $K$ 上：先取非负鼓包使总和在 $K$ 的邻域为正，再除以总和并乘一个支撑在该邻域、于 $K$ 等于一的截断函数。

令 $g_j$ 为 $\widehat g\chi_j$ 的逆 Fourier 变换。它仍是 Schwartz 函数，且 $\sum_j g_j=g$。由频率乘积，

$$
\widehat{f*h_j*g_j}=\widehat f\,\widehat h_j\,\widehat g_j=\widehat g_j.
$$

Fourier 唯一性给 $g_j=f*h_j*g_j$，因 $I_f$ 为闭卷积理想，所以 $g_j\in I_f$，进而 $g\in I_f$。

最后说明这类测试在 $L^1$ 中稠密。取 $\phi$ 如 52.2，但用通常的缩窄核 $\phi_R(x)=R\phi(Rx)$、$R\to\infty$。由 $\int\phi=1$ 与平移连续性，它是 $L^1$ 的近似恒等。对 $q\in C_c^\infty(\mathbb R)$，$q*\phi_R\to q$ 在 $L^1$ 中成立；其 Fourier 变换 $\widehat q\chi(\xi/R)$ 光滑紧支，故 $q*\phi_R$ 正是刚才处理的类型。由于 $C_c^\infty$ 稠密于 $L^1$（可先用第六章的连续紧支近似，再平滑），所以 $I_f=L^1$，定理得证。

## 53.3 从一个平均核推广到所有平均核

设 $f\in L^1$，$\int f=1$ 且 $\widehat f$ 处处非零，设 $b$ 是有界可测函数。如果

$$
(f*b)(x)\longrightarrow L\qquad(x\to+\infty),
$$

则每个 $g\in L^1$ 都满足

$$
(g*b)(x)\longrightarrow L\int_{\mathbb R}g(t)\,dt.
$$

证明：给 $\varepsilon>0$，用有限平移组合 $F=\sum_j c_j\tau_{y_j}f$ 在一范数下逼近 $g$，误差小于 $\varepsilon$。因为 $(\tau_{y_j}f*b)(x)=(f*b)(x-y_j)$，对固定的有限组平移都有 $(F*b)(x)\to L\sum_j c_j=L\int F$。而

$$
|(g*b)(x)-(F*b)(x)|\le\|b\|_\infty\|g-F\|_1,\qquad
|\textstyle\int g-\int F|\le\|g-F\|_1.
$$

故原目标差的上极限至多 $(\|b\|_\infty+|L|)\varepsilon$，任意缩小时得到结论。这个 Tauber 型结论只使用原始核的一个平均极限，便能推出所有其它可积核的对应平均极限。

## 53.4 平均极限不一定是原函数的逐点极限

若再假设 $b$ 全局一致连续，取非负、总质量一且支撑在很小零点邻域的核 $g$，则 $g*b$ 对 $b$ 的一致近似误差可以任意小。由上一节，$(g*b)(x)\to L$，故 $b(x)\to L$。

若缺少这种点态控制，就不能直接返回原函数。比如 $b(x)=e^{ix^2}$ 没有通常极限；但对任何 $g\in L^1$，

$$
(g*b)(x)=e^{ix^2}\int g(t)e^{it^2}e^{-2ixt}\,dt\longrightarrow0.
$$

积分是 $L^1$ 函数 $g(t)e^{it^2}$ 的 Fourier 变换在 $\xi=x/\pi$ 的值，由 Riemann–Lebesgue 性质趋零。它说明所有固定可积核的高频平均都可能趋零，却仍不能阻止原函数本身在更细尺度上不断振荡。

## 53.5 习题

<div data-mb-exercise="ch53-ex01">

给 $f,g\in L^1(\mathbb R)$，用有限区间近似详细证明 $f*g$ 落在 $f$ 的平移闭线性包中。写出截断误差和分段误差的分别控制。

</div>

<div data-mb-exercise="ch53-ex02">

取 $f=\frac12\mathbf1_{[-1,1]}$。计算一个实 Fourier 零点，并构造一个有界不恒零的函数 $b$，使 $(f*b)(x)\equiv0$。解释为何这时 53.3 的一般结论不能直接应用。

</div>

<div data-mb-exercise="ch53-ex03">

若 $f$ 满足 53.3 的假设、$(f*b)(x)\to L$，对任意固定实 $a$ 与 $h>0$ 说明 $h^{-1}\int_{x-a-h}^{x-a}b(t)\,dt$ 的极限。这对应了怎样的目标核？

</div>

<div data-mb-exercise="ch53-ex04">

给出在附加一致连续性假设下从所有核平均返回 $b(x)\to L$ 的 $\varepsilon$ 证明。说明小核的支撑长度为什么可以事先固定而不必随 $x$ 改变。

</div>

<div data-mb-exercise="ch53-ex05">

证明 $e^{ix^2}$ 在 $x\to+\infty$ 时没有极限，并用 Fourier 变换的衰减性质验证它关于任何 $L^1$ 核的卷积仍趋零。为什么不能只由一个平均核趋零推断原函数也趋零？

</div>

[本章习题解答](SOLUTIONS.md#第五十三章)
