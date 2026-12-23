# 第十五章　弱解真的多了一阶导：椭圆内点的二阶正则性

存在性定理给出的椭圆弱解通常只在 $H^1$ 中。要问它是否有平方可积的二阶导数，不能直接对可能不光滑的系数和弱解求导。本章只对方程做一次有限差分，再把得到的额外项逐一估计；特别是右端 $f$ 只有 $L^2$ 时，不会凭空要求它有导数。最后用一个间断系数的例子检查结论在哪个假设上会断掉。

## 15.1　让试验函数把差商反送到方程上

取同心球 $B_r\subset B_R\Subset\Omega$，$0<r<R$。设实矩阵 $A$ 在 $B_R$ 上一致椭圆、有界且 Lipschitz，即对所有有关的点 $x,y$、向量 $\xi$，
$$
\xi\cdot A(x)\xi\ge\lambda|\xi|^2,\qquad
\|A(x)\|_{\mathrm{op}}\le\Lambda,\qquad
\|A(x)-A(y)\|_{\mathrm{op}}\le K|x-y|.
$$
不要求 $A$ 对称。令 $u\in H^1(B_R)$ 弱解 $-\operatorname{div}(A\nabla u)=f$，其中 $f\in L^2(B_R)$。

**定理 15.1（内点二阶估计）。** $u$ 在 $B_r$ 上属于 $H^2$，且
$$
\|D^2u\|_{L^2(B_r)}
\le C\bigl(\|\nabla u\|_{L^2(B_R)}+\|f\|_{L^2(B_R)}\bigr),
\tag{15.1}
$$
其中 $C$ 只依赖维数、$\lambda,\Lambda,K$ 与 $R-r$。特别地，若这些条件在所有内球上局部成立，则 $u\in H^2_{\mathrm{loc}}(\Omega)$。这种差商路线可与 [Hunter 的偏微分方程讲义，内点正则性](https://math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=116) 对读；这里不讨论靠近边界时的估计。

**证明。** 取 $0\le\eta\le1$，在 $B_r$ 上恒为一、支撑在 $B_{(r+R)/2}$ 中，且 $\|\nabla\eta\|_\infty\le c/(R-r)$，其中 $c$ 可选为一个固定截止常数。固定一个坐标方向，省去差商记号的上标 $i$。只取足够小的 $|h|$，使所有支撑的平移仍在 $B_R$ 内。令 $v_h=\delta_h u$、$w=\eta^2v_h$。因固定 $h$ 的差商保持局部 $H^1$，$w$ 及 $\phi=-\delta_{-h}w$ 都是合法的紧支撑 $H^1$ 测试函数。[上一章](14_difference_quotients_and_local_energy_estimates.md)的差商分部积分给
$$
\int_{B_R} \delta_h(A\nabla u)\cdot\nabla w=-\int_{B_R}f\,\delta_{-h}w .
\tag{15.2}
$$
左边仅在 $\nabla w$ 的支撑计算差商。记 $A_h(x)=A(x+he_i)$；按乘积公式，
$$
\delta_h(A\nabla u)=A_h\nabla v_h+(\delta_h A)\nabla u.
$$
第一项仍一致椭圆，第二项的系数满足 $\|\delta_h A\|_{\mathrm{op}}\le K$。写
$$
X=\|\eta\nabla v_h\|_2,\quad Y=\|v_h\nabla\eta\|_2,\quad
U=\|\nabla u\|_{L^2(B_R)},\quad F=\|f\|_{L^2(B_R)}.
$$
展开 $\nabla w=\eta^2\nabla v_h+2\eta v_h\nabla\eta$。把 $w$ 延零到全空间，对它用差商范数估计，有
$$
\|\delta_{-h}w\|_2\le\|\partial_iw\|_2\le X+2Y.
$$
于是 (15.2) 右边可以直接由 $F(X+2Y)$ 控制，不必估计 $\delta_h f$。左侧展开，各项给
$$
\lambda X^2\le
2\Lambda XY+KU X+2KUY+F(X+2Y).
$$
再用上一章 (14.3) 得 $Y\le\|\nabla\eta\|_\infty U$。故右侧至多 $c_1(U+F)X+c_2(U+F)^2$，其中 $c_1,c_2$ 与 $h$ 无关。Young 不等式将前一项中含 $X$ 的部分吸收入 $\lambda X^2$，给出 $X\le C_0(U+F)$。

$\eta=1$ 于 $B_r$，且差商与弱导数交换，所以每个 $\delta_h\partial_j u$ 在 $B_r$ 上一致有界。把差商反向准则用于 $\partial_j u$，得到 $\partial_i\partial_j u\in L^2(B_r)$ 及其范数界。对所有坐标方向重复，合起来就是 (15.1)。

## 15.2　常系数 Poisson 方程可以继续提升

**推论 15.2。** 若 $-\Delta u=f$ 且 $u\in H^1_{\mathrm{loc}}(\Omega)$，对任意整数 $m\ge0$，$f\in H^m_{\mathrm{loc}}(\Omega)$ 蕴含 $u\in H^{m+2}_{\mathrm{loc}}(\Omega)$。若 $f$ 光滑，则 $u$ 有光滑代表。

**证明。** $m=0$ 是定理 15.1。若 $m\ge1$，由前一步先知 $u\in H^{m+1}_{\mathrm{loc}}$。对每个 $|\alpha|=m$ 的多重指标，$\partial^\alpha u\in H^1_{\mathrm{loc}}$，在分布意义下满足 $-\Delta(\partial^\alpha u)=\partial^\alpha f$，因为常系数 Laplace 算子与分布导数交换。右端是 $L^2_{\mathrm{loc}}$，再用定理即可得到该导数属于 $H^2_{\mathrm{loc}}$，从而 $u\in H^{m+2}_{\mathrm{loc}}$。

若 $f$ 光滑，则乘任一局部紧支撑截止后，$v=\chi u$ 延零属于全空间上任意整数阶 $H^j$。Plancherel 给 $(1+|\xi|^2)^{j/2}\widehat v\in L^2$。对固定阶数 $k$，取 $j>k+d/2$ 后用 Cauchy–Schwarz 得 $(1+|\xi|^k)\widehat v\in L^1$，因为 $(1+|\xi|^k)^2(1+|\xi|^2)^{-j}$ 可积。Fourier 反演因此给 $C^k$ 代表，并可在反演积分中求到 $k$ 阶导数。局部代表在重合处相等（连续且几乎处处相等），所以 $u$ 有光滑代表。

## 15.3　间断系数可以让一阶导数直接跳起来

在 $(-1,1)$ 上，令 $a(x)=1$ 于 $x<0$，$a(x)=2$ 于 $x>0$，并取 $u(x)=x$ 于 $x\le0$、$u(x)=x/2$ 于 $x\ge0$。函数连续、分段线性，因此 $u\in H^1$，而 $a(x)u'(x)=1$ 几乎处处。局部测试给 $\int a u'\phi'=\int\phi'=0$，故 $-(au')'=0$。但 $u'$ 在零点从 $1$ 降到 $1/2$，分布二阶导数是 $-\frac12\delta_0$，不能由 $L^2$ 函数表示（取在零为一而 $L^2$ 范数趋零的缩支撑测试）。这里椭圆性仍成立，坏的是跨界面的系数差商失去一致有界性。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 在 $(-1,1)$ 取 $f=\mathbf 1_{(0,1)}$，验证 $u=-x_+^2/2$ 弱解 $-u''=f$。它在零附近属于 $H^2$ 吗？属于 $H^3$ 吗？

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 在零点两侧让系数分别为正数 $a_-,a_+$。构造连续的分段线性 $u$ 使通量 $au'$ 恒等于给定常数 $b$，并精确判定它何时在零附近有 $L^2$ 二阶弱导数。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 若 $A$ 为常矩阵，指出 (15.2) 的能量不等式少了哪些项。仍然只有 $f\in L^2$ 时，证明控制右边不需要先假设 $\partial_i f$ 存在。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 若 $u$ 弱解 $-\Delta u=f$，且 $f\in H^1_{\mathrm{loc}}$，逐项解释怎样把定理 15.1 用在 $\partial_i u$ 上。为什么对变量系数不能直接把右端写成 $\partial_i f$？

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 在 $(-1,1)$ 上，证明 $f=-2\delta_0$ 是 $H^1_0(-1,1)$ 上的一个连续线性泛函，但存在该数据的一个 $H^1$ 弱解，在零附近不属于 $H^2$。这说明了定理 15.1 对数据的哪条要求？

</div>
