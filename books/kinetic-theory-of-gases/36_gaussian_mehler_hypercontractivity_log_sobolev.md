# 第三十六章　Gaussian 扩散不仅让范数变小，还能让函数具有更高阶的可积性

第三十四章通过 Gaussian 对数 Sobolev 不等式控制相对熵。它还暗示了另一种更精细的半群性质：即使一个初态只知道其 $p$ 次方可积，经过一定时间的速度 OU 半群后，它在更大的指数 $q$ 下的范数仍可受原 $p$ 范数控制。这称为超收缩性。本章在标准 Gaussian 概率空间中，从随时间变化的范数指数直接证明这一不等式，并用指数线性函数确定可达到的最优指数曲线。

## 36.1　概率测度上的熵型泛函和普通收缩

沿用第三十四章的标准 Gaussian 概率测度 $\gamma_d$ 及 OU 半群
$$
 P_t f(v)=\int f(e^{-t}v+\sqrt{1-e^{-2t}}z)\,d\gamma_d(z).
$$
对 $1\le p<\infty$，定义 $\|f\|_p=(\int|f|^p d\gamma_d)^{1/p}$。由转移概率 Jensen 不等式与 $\gamma_d$ 的不变性，
$$
 \|P_tf\|_p\le\|f\|_p,\qquad |P_tf|\le P_t|f|.
 \tag{36.1}
$$
一般 $L^p$ 函数可由转移公式定义几乎处处的像：积分后的 $p$ 次矩由上述 Jensen 界控制，所以对应绝对积分几乎处处有限。同一个概率测度上，若 $p\le q$，则 $\|f\|_p\le\|f\|_q$，方向正好与希望证明的半群超收缩估计不同；后者需要真的用到半群平滑作用。

对非负可积函数 $u$ 且 $0<\int u\,d\gamma_d<\infty$，在熵积分有限时定义
$$
 \operatorname{Ent}_\gamma(u)
 =\int u\log u\,d\gamma_d
       -\left(\int u\,d\gamma_d\right)\log\left(\int u\,d\gamma_d\right).
$$
这个写法允许 $u$ 未作概率归一化。由 (34.5) 对平方函数形式，可知正的光滑、有正上下界且导数有界的 $h$ 满足
$$
 \operatorname{Ent}_\gamma(h^2)
       \le2\int|\nabla h|^2d\gamma_d .
 \tag{36.2}
$$
下面恰用这一形式，不需为每一步把半群像重新归一化。

## 36.2　指数随时间改变时的范数导数

先令初态 $f$ 为光滑、有正上下界、一二阶导数有界的实函数。写 $u(t,v)=P_t f(v)>0$，它满足 $\partial_tu=Lu$，其中 $L=\Delta-v\cdot\nabla$。取光滑指数函数 $r(t)>1$，定义
$$
 A(t)=\int u(t,v)^{r(t)}d\gamma_d(v),\qquad
 N(t)=\log\|u(t,\cdot)\|_{r(t)}=\frac{\log A(t)}{r(t)}.
$$

**引理 36.1（变化指数的精确范数导数）。** 记 $r=r(t)$、$r'=dr/dt$，有
$$
 N'(t)=\frac{r'}{r^2 A}\operatorname{Ent}_\gamma(u^r)
       -\frac{r-1}{A}\int u^{r-2}|\nabla u|^2d\gamma_d .
 \tag{36.3}
$$

**证明。** 在任意紧时间区间，$u$ 保持初态的正上下界，导数有界，$Lu$ 至多线性增长，可用 Gaussian 的一阶矩控制对积分的微分。求导得
$$
 A'=r'\int u^r\log u\,d\gamma_d
       +r\int u^{r-1}Lu\,d\gamma_d
   =r'\int u^r\log u\,d\gamma_d
       -r(r-1)\int u^{r-2}|\nabla u|^2d\gamma_d ,
$$
第二式使用 Gaussian 分部积分 (34.2)。再由 $N'=A'/(rA)-r'\log A/r^2$，并用 $r\log u=\log u^r$ 合并含 $r'$ 的项，即得 (36.3)。证毕。

对 $h=u^{r/2}$ 使用 (36.2)，得到
$$
 \operatorname{Ent}_\gamma(u^r)
   \le\frac{r^2}{2}\int u^{r-2}|\nabla u|^2d\gamma_d.
 \tag{36.4}
$$
如果 $r'\ge0$，将这条不等式代入 (36.3)（乘子非负是这里所需的方向条件），便有
$$
 N'(t)\le
 \frac{r'/2-(r-1)}{A}\int u^{r-2}|\nabla u|^2d\gamma_d .
 \tag{36.5}
$$
由此指数的最大允许增长曲线自然来自 $r'=2(r-1)$，而非任意选择指数随时间变化的速度。

## 36.3　尖锐的 Mehler 超收缩定理

**定理 36.2（Gaussian 超收缩）。** 对 $1<p\le q<\infty$、$t\ge0$，若
$$
 q-1\le (p-1)e^{2t},
 \tag{36.6}
$$
则对所有 $f\in L^p(\gamma_d)$，
$$
 \|P_tf\|_q\le\|f\|_p.
 \tag{36.7}
$$
在所列指数范围内，算子范数恰为一。如果 (36.6) 不成立，则 $P_t$ 从 $L^p$ 到 $L^q$ 不存在任何有限的统一算子范数界。

**证明：充分性。** 先在引理 36.1 的正光滑函数类，取 $r(s)=1+(p-1)e^{2s}$，故 $r(0)=p$、$r'=2(r-1)>0$。由 (36.5)，$s\mapsto\log\|P_s f\|_{r(s)}$ 不增，积分即得 $\|P_tf\|_{r(t)}\le\|f\|_p$。当 $q\le r(t)$，概率测度的范数单调性给 (36.7)。

对任意非负 $f\in L^p$，先截断并加一个小正常数，例如 $f_n=(f\wedge n)+1/n$；则 $f_n\to f$ 于 $L^p$。对固定 $n$ 可用 $P_\delta f_n$ 平滑，$\delta>0$ 时 Gaussian 核微分给各阶导数有界，并保持正上下界。随 $\delta\downarrow0$ 它在 $L^p$ 中趋回 $f_n$：对有界连续函数由 Mehler 公式及支配收敛得到，再由此类函数在 $L^p(\gamma_d)$ 中稠密和 (36.1) 延拓。因此选择适当 $\delta_n>0$ 得所述光滑正函数 $g_n\to f$ 于 $L^p$。由 (36.1)，$P_tg_n\to P_tf$ 于 $L^p$，取几乎处处收敛子列并用 Fatou，即有
$\|P_tf\|_q^q\le\liminf_n\|P_tg_n\|_q^q\le\|f\|_p^q$。对实或复值一般 $f$，用 $|P_tf|\le P_t|f|$ 与非负函数的结论即得。常数函数保持不变，所以算子范数至少为一，故正好为一。

**证明：必要性与无界性。** 令 $a\in\mathbb R^d$，取 $f_a(v)=e^{a\cdot v}$，每个有限 $p$ 下均可积。记 $\rho=e^{-t}$。Gaussian 矩母函数给
$$
 P_t f_a(v)=\exp(\rho a\cdot v+(1-\rho^2)|a|^2/2),\qquad
 \|f_a\|_p=e^{p|a|^2/2}.
$$
进一步计算
$$
 \frac{\|P_t f_a\|_q}{\|f_a\|_p}
 =\exp\left\{\frac{|a|^2}{2}
       \big[(q-1)\rho^2-(p-1)\big]\right\}.
 \tag{36.8}
$$
若 (36.6) 违反，则方括号严格正，令 $|a|\to\infty$ 得比值无界。若达到临界等式，每个指数线性函数都恰好满足 (36.7) 等号；若严格不等且 $a\ne0$，其比值严格小于一，但常数函数仍给算子范数一。证毕。

例如从 $L^2$ 达到 $L^4$ 的最短时间为 $\tfrac12\log 3$。这不是逐点正则性的估计，而是 Gaussian 权重下统计量的高阶积分范数的精确门槛；即使更短时间的平滑像在点上非常光滑，也不能因此断言存在统一的 $L^2\to L^4$ 范数界。

## 36.4　从超收缩返回对数 Sobolev

数学上两个方向还有紧密关系。对具有正上下界的光滑有界 $f$（其导数也有界），若已知在 $p=2$ 下临界超收缩
$$
 \|P_sf\|_{1+e^{2s}}\le\|f\|_2,\qquad s\ge0 ,
$$
那么引理 36.1 可反向读出 (36.2)。因为 $N(s)\le N(0)$，零时刻右导数非正。代入 $r(0)=2,r'(0)=2,A(0)=\int f^2d\gamma_d$，得
$$
 \frac{\operatorname{Ent}_\gamma(f^2)}{2\int f^2d\gamma_d}
       -\frac{\int|\nabla f|^2d\gamma_d}{\int f^2d\gamma_d}\le0,
$$
整理即 $\operatorname{Ent}_\gamma(f^2)\le2\int|\nabla f|^2d\gamma_d$。这一计算只声称在上述函数类中两种推导可逆；完整空间的结论还需要各自的逼近论证。

若原速度 OU 方程含摩擦率 $\lambda>0$ 和平衡温度 $T>0$，则通过速度 $v/\sqrt T$、时间 $\lambda t$ 变换成标准 OU，故相对于 $N(0,TI_d)$ 的范数门槛为 $q-1\le(p-1)e^{2\lambda t}$。这与第三十四章熵收缩中的 $2\lambda$ 指数来自同一个对数 Sobolev 常数。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 在变化指数范数导数 (36.3) 中取常数 $r(t)\equiv p>1$，化简公式并验证 $L^p$ 范数不随时间增大；说明此时不需要使用对数 Sobolev 不等式。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 求从 $L^{3/2}$ 到 $L^5$ 所需的临界 OU 时间；若仅演化原临界时间的一半，证明不存在有界算子范数。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 对一维 $f(v)=e^{a v}$，$a\ne0$，取 $p=2,q=3$，显式计算 (36.8) 的范数比。给出在哪个 $t$ 等号成立，说明更短时间下如何利用同类函数证明无界性。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 在 $p=2$ 的临界超收缩轨迹上，重新从零时刻的范数右导数计算 (36.2)，指出常数 $2$ 来自哪一项。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 对有量纲速度 OU 方程，设 $\lambda=2$、$T>0$ 任意。求 $L^2(N(0,T I_d))$ 到 $L^{10}(N(0,T I_d))$ 的最短时间，说明为什么温度 $T$ 不改变该时间。

</div>
