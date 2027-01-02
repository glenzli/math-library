# 第一百二十八章　无限 Bernoulli 乘积噪声半群的对数 Sobolev 不等式与非紧谱

第126章的高斯半群具有紧预解算子，但不具有从 $L^1$ 到 $L^\infty$ 的超有界性。本章研究可数个独立公平二点坐标的乘积概率空间。利用 Walsh 展开证明其噪声半群满足维数无关的对数 Sobolev 不等式和超 Poincaré 不等式，同时生成元的特征值一具有无限重数，故预解算子非紧，且热迹为无穷。

## 128.1 无限 Bernoulli 乘积与 Walsh 正交基

设 $X=\{-1,1\}^{\mathbb N}$，$\mu$ 为各坐标独立且取值正负一的概率均为二分之一的积测度。对有限集合 $S\subset\mathbb N$，定义 Walsh 函数

$$
w_S(x)=\prod_{i\in S}x_i,\qquad w_\varnothing=1.
$$

由独立性得 $\int w_Sw_Td\mu=0$ 除非 $S=T$，当指标集合相同时内积为一。对只依赖前 $n$ 个坐标的函数，所有 $S\subset\{1,\ldots,n\}$ 的 Walsh 函数构成 $2^n$ 个标准正交向量，因此构成该有限维空间的标准正交基。有限坐标函数在 $L^2(\mu)$ 中稠密（由柱集生成乘积 $\sigma$ 代数及简单函数逼近，或条件期望的 $L^2$ 收敛），故以全部有限子集为指标得到一组可数标准正交基。

对 $t\ge0$ 写 $\rho=e^{-t}$。对每个坐标独立地取噪声 $\varepsilon_i$，令其满足 $\mathbb P(\varepsilon_i=1)=(1+\rho)/2$、$\mathbb P(\varepsilon_i=-1)=(1-\rho)/2$。定义

$$
P_tf(x)=\mathbb E_\varepsilon f(x_1\varepsilon_1,x_2\varepsilon_2,\ldots).
$$

对柱函数直接计算 $P_t w_S=\rho^{|S|}w_S$。由乘子表示可知半群自伴，在 $L^2$ 中强连续且有半群性质；对噪声取期望保证算子保持非负性与常数，且保持测度 $\mu$（固定 $\varepsilon$ 时，各坐标符号翻转仍保持均匀分布）；由 Jensen 不等式及不变性得各 $L^p$ 收缩性。因此可延拓为对称 Markov 半群。其非负生成元及形式能量由谱展开给出

$$
Aw_S=|S|w_S,\qquad
\mathcal E(f)=\sum_{S\text{ 有限}}|S|\,|\widehat f(S)|^2.
$$

形式域由该级数有限的 $L^2$ 函数组成；算子域要求以 $|S|^2$ 加权之和有限。

## 128.2 离散平方差形式、截断及谱隙

记 $x^{(i)}$ 为第 $i$ 个坐标翻转后的点，并令 $D_if(x)=(f(x)-f(x^{(i)}))/2$。因坐标翻转保持积测度，$D_i$ 在 $L^2$ 上有界（范数不超过一）。在 Walsh 基上，$D_i w_S=w_S$ 若 $i\in S$，否则为零。因此

$$
\sum_{i\ge1}\|D_i f\|_2^2
=\sum_S|S||\widehat f(S)|^2=\mathcal E(f),
$$

其中允许无穷，交换非负级数由 Tonelli 定理保证。特别地，若 $f$ 属于形式域，则能量亦为 $\tfrac14\sum_i\int|f(x)-f(x^{(i)})|^2d\mu$。任意满足 $T(0)=0$ 的1-Lipschitz 实函数 $T$ 使 $T(f)\in L^2$，且逐对满足 $|T(f(x))-T(f(x^{(i)}))|\le|f(x)-f(x^{(i)})|$，故形式满足上一章要求。

由 Walsh 谱，

$$
\operatorname{Var}_\mu(f)=\sum_{S\ne\varnothing}|\widehat f(S)|^2
\le\mathcal E(f),
$$

并且单个坐标函数 $x_i$ 取得等号，所以谱隙恰为一。因此这里的谱隙不依赖坐标数目。

## 128.3 对数 Sobolev 不等式的张量化

对非负函数 $h$ 记 $\operatorname{Ent}_\mu(h)=\int h\log h\,d\mu-(\int h\,d\mu)\log\int h\,d\mu$，以 $0\log0=0$。在均匀二点概率测度上，若实值函数的两个值为 $u,v$，$m=(u^2+v^2)/2>0$，若 $u=v$ 则熵与能量均为零；否则由 $\log q\le q-1$（对零值乘以对应平方后按连续极限理解），

$$
\operatorname{Ent}(f^2)\le \frac{\operatorname{Var}(f^2)}m
=\frac{(u^2-v^2)^2}{2(u^2+v^2)}
\le(u-v)^2=4\mathcal E(f).
$$

最后一个不等式来自 $(u+v)^2\le2(u^2+v^2)$。零函数同样满足不等式。这里常数四为有效上界，未确定最优常数。

对两个有限乘积因子，令 $F(x,y)$ 是实函数，$h(y)=\sqrt{\int F(x,y)^2d\mu_1(x)}$。熵分解恒等式给

$$
\operatorname{Ent}_{\mu_1\otimes\mu_2}(F^2)
=\int \operatorname{Ent}_{\mu_1}(F(\cdot,y)^2)d\mu_2(y)
+\operatorname{Ent}_{\mu_2}(h^2).
$$

若第二因子的某个坐标翻转为 $y^{(i)}$，Hilbert 范数的反三角不等式得

$$
|h(y)-h(y^{(i)})|^2
\le\int |F(x,y)-F(x,y^{(i)})|^2d\mu_1(x).
$$

因此 $h$ 的每项平方差能量不超过 $F$ 的相应积分能量。以二点不等式的常数四为起点，再由熵分解和坐标能量控制归纳得到任意有限维均匀立方体上的相同常数：

$$
\operatorname{Ent}(F^2)\le4\sum_i\|D_i F\|_2^2.
$$

对无限乘积的实形式域函数 $f$，令 $f_n=\mathbb E(f\mid x_1,\ldots,x_n)$。Walsh 展开说明仅保留 $S\subset\{1,\ldots,n\}$ 的项，因此 $f_n\to f$ 在形式范数中成立，且 $\|f_n\|_2\to\|f\|_2$。选取几乎处处收敛的子列，因 $q\log q\ge-1/e$，由 Fatou 引理得 $\operatorname{Ent}(f^2)\le\liminf \operatorname{Ent}(f_n^2)$。于是

$$
\boxed{\operatorname{Ent}_\mu(f^2)\le4\mathcal E(f)}
$$

对无限乘积仍成立。此证明不需要把欧氏梯度公式用于离散二点空间。

## 128.4 指数型超 Poincaré 不等式与对数谱轮廓

由第124章熵下界的推导，令 $u=\|f\|_2^2/\|f\|_1^2\ge1$，则 $\operatorname{Ent}(f^2)\ge\|f\|_2^2\log u$。于是

$$
\beta_*(r)=\sup_{f\ne0}\frac{\|f\|_2^2-r\mathcal E(f)}{\|f\|_1^2}
\le\sup_{u\ge1}u(1-(r/4)\log u).
$$

对右侧求最大值可得 $\beta_*(r)\le(r/4)e^{4/r-1}$ 当 $0<r\le4$，而 $r\ge4$ 时上界为一。故每个正 $r$ 的常数均有限。

为证明下界，令 $B_n=\{x_1=\cdots=x_n=1\}$，$f_n=\mathbf1_{B_n}$。其 $L^2$ 范数平方及 $L^1$ 范数均为 $2^{-n}$。对于 $i\le n$，$f_n(x)-f_n(x^{(i)})$ 的模当且仅当其他前 $n$ 坐标都为正时为一，故 $\|D_i f_n\|_2^2=2^{-n-1}$；其余坐标为零。于是 $\mathcal E(f_n)=n2^{-n-1}$，并得

$$
\beta_*(r)\ge 2^n(1-rn/2).
$$

当 $0<r\le1$，取 $n=\lfloor1/r\rfloor$，右侧至少 $2^{n-1}$，因此 $\log\beta_*(r)$ 的增长阶为 $1/r$（此处不确定精确指数系数）。

若形式域中的非零 $f$ 有支撑测度至多 $s$，由 Cauchy–Schwarz 得 $u\ge1/s$，熵下界与 LSI 推出 $\mathcal E(f)/\|f\|_2^2\ge\frac14\log(1/s)$。另一方面取 $n=\lceil\log_2(1/s)\rceil$，则 $B_n$ 的测度至多 $s$，上面的指标 Rayleigh 商为 $n/2$。故对 $0<s<1$，

$$
\frac14\log(1/s)\le\Lambda(s)\le
\frac12\lceil\log_2(1/s)\rceil.
$$

于是谱轮廓为对数阶增长，并且上一章的积分判据在零点发散。

## 128.5 有限维超有界性与无限维非紧谱

在前 $n$ 坐标的均匀立方体上，转移密度相对于均匀概率测度为

$$
p_t(x,y)=\prod_{i=1}^n(1+\rho x_i y_i).
$$

单点从 $x_i$ 到 $y_i$ 概率 $(1+\rho x_i y_i)/2$，除以 $1/2$ 得对应密度；由独立性得转移密度的乘积。密度的最大值为 $(1+\rho)^n$，在 $y=x$ 处达到。取相应单点的示性函数并以该点测度归一化，则达到这个 $L^1\to L^\infty$ 范数，所以

$$
B_n(t)=(1+e^{-t})^n.
$$

在无限维，固定 $t>0$，取归一化柱集指标 $2^n\mathbf1_{B_n}$，其 $L^1$ 范数一，输出在整个 $B_n$ 上等于 $(1+\rho)^n$。由于该集合具有正测度，所以其本质上确界至少如此。令 $n\to\infty$，得 $\|P_t\|_{1\to\infty}=\infty$ 对任何有限正时间成立。

最后，对于无限多两两标准正交的坐标函数 $x_i$，有 $Ax_i=x_i$。故 $(I+A)^{-1}x_i=x_i/2$，像序列的任意两项间距离为 $\sqrt2/2$，不可能有收敛子列，预解不紧。热半群同样 $P_tx_i=e^{-t}x_i$，任意有限组的迹下界为 $ne^{-t}$，趋于无穷。这说明一般超 Poincaré（即使来自 LSI）不能推出紧预解、有限热迹或超有界性。与第126章的定理相容：后者需要更强的 $L^1\to L^\infty$ 界，而该条件在本模型中不成立。

## 128.6 习题

<div data-mb-exercise="ch128-ex01">

证明 Walsh 函数构成正交基、噪声乘子 $e^{-t|S|}$ 和能量平方差表示，求精确谱隙。

</div>

<div data-mb-exercise="ch128-ex02">

证明二点熵不等式 $\operatorname{Ent}(f^2)\le4\mathcal E(f)$，用熵分解及范数反三角不等式传递到无限乘积。

</div>

<div data-mb-exercise="ch128-ex03">

推导 $\beta_*(r)$ 的指数型上界及柱集指标的下界，证明 $\log\beta_*(r)$ 在 $r\downarrow0$ 时为 $1/r$ 阶。

</div>

<div data-mb-exercise="ch128-ex04">

由 LSI 和柱集 Rayleigh 商证明对数阶谱轮廓的双侧估计，并验证上一章的积分判据不成立。

</div>

<div data-mb-exercise="ch128-ex05">

求有限维的准确 $L^1\to L^\infty$ 范数；证明无限维没有任何有限正时间的该平滑界，并以坐标特征函数证明预解非紧、热迹无穷。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十八章)
