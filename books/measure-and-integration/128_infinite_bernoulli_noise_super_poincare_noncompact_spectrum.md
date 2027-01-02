# 第一百二十八章　无限 Bernoulli 乘积噪声半群的对数 Sobolev 不等式与非紧谱

第126章的 Gaussian 例子具有紧预解，却没有从 $L^1$ 到 $L^\infty$ 的超收缩。本章给出更明显的区别：在可数个独立二点坐标的乘积概率上，噪声半群满足维数无关的对数 Sobolev 和所有正参数的超 Poincaré，但其生成元的本征值一具有无限重数，因此预解不紧，热迹也无穷。所有关键量都可用有限坐标函数的 Walsh 展开直接核算。

## 128.1 有限坐标与无限乘积的噪声

设 $X=\{-1,1\}^{\mathbb N}$，$\mu$ 为每个坐标取正负一等概率且彼此独立的乘积概率。对有限集合 $S\subset\mathbb N$，定义 Walsh 函数

$$
w_S(x)=\prod_{i\in S}x_i,\qquad w_\varnothing=1.
$$

独立性给 $\int w_Sw_Td\mu=0$ 除非 $S=T$，等号时为一。对只依赖前 $n$ 个坐标的函数，所有 $S\subset\{1,\ldots,n\}$ 的 Walsh 函数正好给 $2^n$ 个标准正交向量，因此是一组基。有限坐标函数在 $L^2(\mu)$ 中稠密（由柱集生成乘积 $\sigma$ 代数及简单函数逼近，或条件期望的 $L^2$ 收敛），故全部有限集指标给一组可数标准正交基。

写 $\rho=e^{-t}$。对每个坐标独立地取噪声 $\varepsilon_i$，其满足 $\mathbb P(\varepsilon_i=1)=(1+\rho)/2$、$\mathbb P(\varepsilon_i=-1)=(1-\rho)/2$。定义

$$
P_tf(x)=\mathbb E_\varepsilon f(x_1\varepsilon_1,x_2\varepsilon_2,\ldots).
$$

先对柱函数计算 $P_t w_S=\rho^{|S|}w_S$。该乘子说明它自伴，在 $L^2$ 中强连续且有半群性质；概率平均则保证正性、保常数、保持 $\mu$（给定 $\varepsilon$ 每坐标翻转保持公平符号分布）及各 $L^p$ 压缩。因此可延拓为对称 Markov 半群。其非负生成元及形式能量由谱展开给

$$
Aw_S=|S|w_S,\qquad
\mathcal E(f)=\sum_{S\text{ 有限}}|S|\,|\widehat f(S)|^2.
$$

形式域是该和有限的 $L^2$ 函数；算子域则要求以 $|S|^2$ 加权之和有限。

## 128.2 离散平方差和截断

记 $x^{(i)}$ 为第 $i$ 个坐标翻转后的点，并令 $D_if(x)=(f(x)-f(x^{(i)}))/2$。在 Walsh 基上，$D_i w_S=w_S$ 若 $i\in S$，否则为零。因此

$$
\sum_{i\ge1}\|D_i f\|_2^2
=\sum_S|S||\widehat f(S)|^2=\mathcal E(f),
$$

其中允许无穷，交换非负级数由 Tonelli 合法。特别若 $f$ 属于形式域，则能量亦为 $\tfrac14\sum_i\int|f(x)-f(x^{(i)})|^2d\mu$。任意正规截断 $T$ 满足逐对 $|T(f(x))-T(f(x^{(i)}))|\le|f(x)-f(x^{(i)})|$，故形式满足上一章要求。

由 Walsh 谱，

$$
\operatorname{Var}_\mu(f)=\sum_{S\ne\varnothing}|\widehat f(S)|^2
\le\mathcal E(f),
$$

并且单个坐标函数 $x_i$ 取等，所以谱隙恰为一。这说明维数增加本身不必使谱隙变小。

## 128.3 从二点熵到维数无关对数 Sobolev

对非负函数 $h$ 记 $\operatorname{Ent}_\mu(h)=\int h\log h\,d\mu-(\int h\,d\mu)\log\int h\,d\mu$，以 $0\log0=0$。在公平二点概率上，若实函数值为 $u,v$，$m=(u^2+v^2)/2>0$，由 $\log q\le q-1$，

$$
\operatorname{Ent}(f^2)\le \frac{\operatorname{Var}(f^2)}m
=\frac{(u^2-v^2)^2}{2(u^2+v^2)}
\le(u-v)^2=4\mathcal E(f).
$$

最后一个不等式用 $(u+v)^2\le2(u^2+v^2)$。零函数直接满足。这里常数四仅是方便的有效界，不声称最佳。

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

因此 $h$ 的每项平方差能量不超过 $F$ 的相应积分能量。先在二点上用常数四，再由熵分解和坐标能量控制归纳得到任意有限维公平立方体上的同一常数：

$$
\operatorname{Ent}(F^2)\le4\sum_i\|D_i F\|_2^2.
$$

对无限乘积的实形式域函数 $f$，令 $f_n=\mathbb E(f\mid x_1,\ldots,x_n)$。Walsh 展开说明只保留 $S\subset\{1,\ldots,n\}$ 的项，因此 $f_n\to f$ 在形式范数中成立，且 $\|f_n\|_2\to\|f\|_2$。取几乎处处收敛子列，因 $q\log q\ge-1/e$，Fatou 给 $\operatorname{Ent}(f^2)\le\liminf \operatorname{Ent}(f_n^2)$。于是

$$
\boxed{\operatorname{Ent}_\mu(f^2)\le4\mathcal E(f)}
$$

对无限乘积仍成立。此证明不需要把欧氏梯度公式机械地用于不连续的二点空间。

## 128.4 超 Poincaré 增长与小集合谱轮廓

沿用第124章熵控制超 Poincaré 的一般推导，令 $u=\|f\|_2^2/\|f\|_1^2\ge1$，则 $\operatorname{Ent}(f^2)\ge\|f\|_2^2\log u$。于是

$$
\beta_*(r)=\sup_{f\ne0}\frac{\|f\|_2^2-r\mathcal E(f)}{\|f\|_1^2}
\le\sup_{u\ge1}u(1-(r/4)\log u).
$$

求极值可得 $\beta_*(r)\le(r/4)e^{4/r-1}$ 当 $0<r\le4$，而 $r\ge4$ 时上界为一。每个正 $r$ 的常数均有限。

为给出下界，令 $B_n=\{x_1=\cdots=x_n=1\}$，$f_n=\mathbf1_{B_n}$。其 $L^2$ 范数平方及 $L^1$ 范数均为 $2^{-n}$。对于 $i\le n$，$f_n(x)-f_n(x^{(i)})$ 的模在且仅在其他前 $n$ 坐标都为正时为一，故 $\|D_i f_n\|_2^2=2^{-n-1}$；其余坐标为零。于是 $\mathcal E(f_n)=n2^{-n-1}$，并得

$$
\beta_*(r)\ge 2^n(1-rn/2).
$$

当 $0<r\le1$，取 $n=\lfloor1/r\rfloor$，右侧至少 $2^{n-1}$，因此 $\log\beta_*(r)$ 的增长阶确为 $1/r$（上下常数可能不同）。

若形式域中的非零 $f$ 有支撑测度至多 $s$，由 Cauchy–Schwarz 得 $u\ge1/s$，熵下界与 LSI 推出 $\mathcal E(f)/\|f\|_2^2\ge\frac14\log(1/s)$。另一方面取 $n=\lceil\log_2(1/s)\rceil$，则 $B_n$ 的测度至多 $s$，上面的指标 Rayleigh 商为 $n/2$。故对 $0<s<1$，

$$
\frac14\log(1/s)\le\Lambda(s)\le
\frac12\lceil\log_2(1/s)\rceil.
$$

于是谱轮廓确为对数增长，并且上一章的积分判据在零点发散。

## 128.5 有限维平滑常数与无限维障碍

在前 $n$ 坐标的公平立方体上，转移密度相对于均匀概率为

$$
p_t(x,y)=\prod_{i=1}^n(1+\rho x_i y_i).
$$

证明很直接：单点从 $x_i$ 到 $y_i$ 概率 $(1+\rho x_i y_i)/2$，除以 $1/2$ 得对应密度；独立性使其相乘。最大密度为 $(1+\rho)^n$，在 $y=x$ 处达到。对非负输入取相应单点指标并除以该点测度，达到这个 $L^1\to L^\infty$ 范数，所以

$$
B_n(t)=(1+e^{-t})^n.
$$

在无限维，固定 $t>0$，仍可取归一化柱集指标 $2^n\mathbf1_{B_n}$，其 $L^1$ 范数一，输出在整个 $B_n$ 上等于 $(1+\rho)^n$。该集合虽小却有正测度，所以其本质上确界至少如此。让 $n\to\infty$，得 $\|P_t\|_{1\to\infty}=\infty$ 对任何有限正时间成立。

最后，对于无限多两两标准正交的坐标函数 $x_i$，有 $Ax_i=x_i$。故 $(I+A)^{-1}x_i=x_i/2$，像序列任意两项距离 $\sqrt2/2$，不可能有收敛子列，预解不紧。热半群同样 $P_tx_i=e^{-t}x_i$，任意有限组的迹下界为 $ne^{-t}$，趋于无穷。这说明一般超 Poincaré（即使来自 LSI）不能推出紧预解、有限热迹或超收缩。与第126章的定理相容：后者需要更强的 $L^1\to L^\infty$ 界，而这里恰不满足。

## 习题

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

求有限维的准确 $L^1\to L^\infty$ 范数；证明无限维没有任何有限正时间的该平滑界，并以坐标本征函数证明预解非紧、热迹无穷。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十八章)
