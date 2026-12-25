# 第一百零七章 Airy 的混合 Strichartz、TT* 与迟后时间积分

上一章得到实线 Airy 传播的色散插值界。本章将第97章 Schrödinger 情形的 TT* 机制作用于新的色散幂，并证明一族 Airy 混合范数估计。除了有限空间指数，还讨论 $L^\infty_x$ 这一混合范数端点：这里时间卷积奇性依然可积，额外工作是正确实现空间一致范数的对偶测试，而不是假定 $L^\infty$ 的整个 Banach 对偶等同于 $L^1$。

## 107.1 容许指数与时间分数积分

固定 $2<r\le\infty$，记 $r'$ 为共轭指数（$r=\infty$ 时 $r'=1$）。上一章给出
$$
\|V(t-s)h\|_r\le C_A^{1-2/r}|t-s|^{-\gamma}\|h\|_{r'},
\qquad \gamma=\tfrac13(1-2/r).
$$
选择有限 $q$ 满足 $\gamma=2/q$，即
$$
\frac3q+\frac1r=\frac12.
$$
因此 $0<\gamma\le1/3$、$q\ge6$。沿用第10、97章的一维分数积分定理：若 $0<\alpha<1$、$1<a<1/\alpha$ 且 $1/b=1/a-\alpha$，则核 $|t|^{\alpha-1}$ 将 $L^a_t$ 有界映至 $L^b_t$。取 $\alpha=1-\gamma=1-2/q,a=q'$，因
$$
1/a-\alpha=(1-1/q)-(1-2/q)=1/q,
$$
知 $a>1,\alpha<1/a$，故
$$
\left\|\int |t-s|^{-\gamma}H(s)ds\right\|_q
\le C_{1-\gamma,q'}\|H\|_{q'}.
$$
记 $D_r=C_A^{1-2/r}C_{1-\gamma,q'}$。该常数在这里对给定指数是有限的；时间奇性从未到 $|t-s|^{-1}$，所以 $r=\infty,q=6$ 不会导致时间 HLS 的端点失败。相反 $r=2,q=\infty$ 时直接用酉性，无需本论证。

## 107.2 TT* 全时间组合

先取 $F$ 为时空紧支撑光滑测试，令
$$
T^*F=\int_\mathbb R V(-s)F(s)ds\in L_x^2.
$$
Bochner 积分由酉性及紧时间支撑存在；定义与 $Tf(t)=V(t)f$ 的配对吻合，因为 $V(-t)=V(t)^*$。群性质给
$$
TT^*F(t)=\int_\mathbb R V(t-s)F(s)ds.
$$
对每个 $t$，由色散和 Minkowski 得
$$
\|TT^*F(t)\|_r\le C_A^{1-2/r}
\int_\mathbb R |t-s|^{-\gamma}\|F(s)\|_{r'}ds .
$$
$r=\infty$ 时也成立：可直接在卷积核表达下逐 $x$ 取绝对值和积分，再取空间上确界，不需假设一般 $L^\infty$ 值的 Bochner 对象。对测试输入，这与群性质在 $L^2$ 意义下的组合通过配对一致。由前节时间分数积分界，
$$
\boxed{\|TT^*F\|_{L_t^qL_x^r}\le D_r\|F\|_{L_t^{q'}L_x^{r'}}.}
$$
因此
$$
\begin{aligned}
\|T^*F\|_2^2
&=\int_\mathbb R\langle V(t)T^*F,F(t)\rangle\,dt\\
&\le\|TT^*F\|_{L^qL^r}\|F\|_{L^{q'}L^{r'}}\\
&\le D_r\|F\|_{L^{q'}L^{r'}}^2 .
\end{aligned}
$$
第一式由酉伴随和紧时间支撑 Fubini 导出；第二式对 $r=\infty$ 仅用 $L^\infty$ 与 $L^1$ 配对，完全合法。

## 107.3 齐次估计与空间一致范数端点

由上式，任意 $f\in L^2$ 配对测试 $F$ 有
$$
\left|\int\langle V(t)f,F(t)\rangle\,dt\right|
\le\sqrt{D_r}\|f\|_2\|F\|_{L^{q'}L^{r'}}.
$$
当 $r<\infty$，普通混合 Lebesgue 对偶立即给
$$
\|V(t)f\|_{L_t^qL_x^r}\le\sqrt{D_r}\|f\|_2 .
$$
对于 $r=\infty,q=6$，不能引用 $L^\infty$ 的整个对偶等于 $L^1$。先取 Schwartz 初值，则 $u(t,x)=V(t)f(x)$ 联合连续且由 $\widehat f$ 的 $L^1$ 范数给全时空一致上界。于是 $M(t)=\sup_x|u(t,x)|=\sup_{x\in\mathbb Q}|u(t,x)|$ 可测。证明这个 $M$ 的 $L^6$ 范数确实由 $L_t^{6/5}L_x^1$ 测试所控制。

设 $a(t)\ge0$ 有界且紧时间支撑，$\varepsilon>0$。按固定的有理数枚举，对每个 $t$ 选择第一个 $x_j\in\mathbb Q$ 使 $|u(t,x_j)|>M(t)-\varepsilon$；其指标选择可测。若该点值非零，取单位相位 $\theta(t)=u(t,x_j)/|u(t,x_j)|$，否则取一。在 $x_j$ 周围从离散半径序列 $1,1/2,\ldots$ 中选第一个可使区间内 $|u(t,x)-u(t,x_j)|\le\varepsilon$ 的半径 $r(t)>0$；连续性确保存在，可测性来自在有理 $x$ 上检查相同闭区间内的上确界。定义
$$
F(t,x)=a(t)\theta(t)\mathbf1_{\{|x-x_j|\le r(t)\}}/(2r(t)).
$$
则 $\|F\|_{L_t^{6/5}L_x^1}=\|a\|_{6/5}$，且按复内积对第一变量线性的规范，
$$
\operatorname{Re}\int\langle u(t),F(t)\rangle dt
\ge\int a(t)(M(t)-2\varepsilon)dt.
$$
因 $u$ 全时空有界，可用光滑紧支撑函数逼近该测试于 $L^{6/5}_t L^1_x$，并将时间支撑限制在一个固定有界区间（先在空间和简单函数中逼近，再光滑化），其误差与 $u$ 配对通过该区间内的时间 Hölder 控制，故先前配对估计延拓至这个测试。令 $\varepsilon\downarrow0$，得到 $\int aM\le\sqrt{D_\infty}\|f\|_2\|a\|_{6/5}$。对所有此类 $a$，由普通标量对偶可知 $M\in L^6$ 且范数满足相应界。因此 $L_t^6L_x^\infty$ 齐次估计成立于 Schwartz 初值。由初值的 $L^2$ 稠密性及混合范数完备性，再延拓至任意 $L^2$；与酉群定义的轨道相容可用局部时空测试配对识别。

综上，对于 $2<r\le\infty$、$3/q+1/r=1/2$，
$$
\boxed{\|V(t)f\|_{L_t^qL_x^r}\le\sqrt{D_r}\|f\|_2.}
$$

## 107.4 迟后估计与能量界

对先前的测试 $F$ 定义 $\mathcal DF(t)=\int_{s<t}V(t-s)F(s)ds$。空间色散后直接取绝对时间卷积并延长为整条实线：
$$
\|\mathcal DF(t)\|_r\le C_A^{1-2/r}\int_{s<t}|t-s|^{-\gamma}\|F(s)\|_{r'}ds
\le C_A^{1-2/r}\int_\mathbb R|t-s|^{-\gamma}\|F(s)\|_{r'}ds.
$$
故得到同指数对迟后界
$$
\boxed{\|\mathcal DF\|_{L^q_tL_x^r}\le D_r\|F\|_{L^{q'}_t L_x^{r'}}.}
$$
另一条能量估计来自精确群性质：
$$
\mathcal DF(t)=V(t)T^*(\mathbf1_{\{s<t\}}F(s)).
$$
由 $T^*$ 有界延拓与酉性，得到
$$
\|\mathcal DF\|_{L^\infty_tL_x^2}\le\sqrt{D_r}\|F\|_{L^{q'}_tL_x^{r'}}.
$$
测试函数在输入范数中稠密（即使 $r'=1$ 仍然成立），故两估计给一般输入的连续延拓。若只考虑 $[0,T]$，可将输入零延拓，区间内即 $\int_0^t$，常数与区间长度无关；对不同容许指数对的迟后估计在本章没有推出。

## 107.5 尺度必要性

令 $f_\lambda(x)=\lambda^{1/2}f(\lambda x)$，则 $\|f_\lambda\|_2=\|f\|_2$，传播的相位换元给
$$
V(t)f_\lambda(x)=\lambda^{1/2}V(\lambda^3t)f(\lambda x).
$$
故其混合范数为 $\lambda^{1/2-1/r-3/q}\|V(t)f\|_{L_t^qL_x^r}$。若非零初值有有限非零的混合范数且估计在所有缩放下成立，指数必须为零，即 $3/q+1/r=1/2$；若指数非零，令 $\lambda$ 趋零或无穷即矛盾。这个关系与上面色散–HLS 证明完全一致，但仅尺度不保证具体混合估计成立，仍必须证明其有界性。

## 习题

<div data-mb-exercise="ch107-ex01">

由 Airy 色散幂推导容许指数关系，验证时间分数积分条件并核对 $r=4,6,\infty$ 的 $q$。

</div>
<div data-mb-exercise="ch107-ex02">

构造 $T^*$ 并证明 $TT^*$ 的全时间混合范数界，进而推导 $T^*$ 到 $L^2_x$ 的范数界。

</div>
<div data-mb-exercise="ch107-ex03">

说明有限 $r$ 时的对偶推出齐次界；在 $r=\infty$ 情形证明可测的局部化 $L^1_x$ 测试足以控制空间一致范数。

</div>
<div data-mb-exercise="ch107-ex04">

证明同指数对的迟后 Duhamel 混合范数界和 $L^\infty_tL^2_x$ 能量界，并说明时间区间零延拓。

</div>
<div data-mb-exercise="ch107-ex05">

验证 Airy 的 $L^2$ 保持缩放，并证明统一齐次混合范数估计的尺度必要条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百零七章)
