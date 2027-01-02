# 第一百二十六章　热半群的迹估计、谱计数与高斯 Hermite 谱

上一章给出了从超 Poincaré 不等式导出 $L^1\to L^\infty$ 半群范数上界的充分条件。在概率空间上，有限的该范数蕴含热半群的迹估计及生成元的紧预解性质。本章建立谱计数上界，并以标准高斯测度的 Hermite 谱说明离散谱及多项式热迹界不能反向蕴含超有界性。

## 126.1 超有界性蕴含 Hilbert–Schmidt 性质及热迹界

假设 $(X,\mu)$ 为概率空间、$L^2(\mu)$ 可分，非负自伴算子 $A$ 作用于 $L^2(\mu)$，$P_t=e^{-tA}$ 是保持常数的对称 Markov 半群。写 $B(t)=\|P_t\|_{1\to\infty}$，允许正无穷。若对某个 $t>0$，$B(t)<\infty$，则对 $f\in L^1\cap L^2$ 利用自伴与半群性质，

$$
\|P_{t/2}f\|_2^2=\langle f,P_t f\rangle\le B(t)\|f\|_1^2.
$$

稠密延拓得 $\|P_{t/2}\|_{1\to2}\le\sqrt{B(t)}$；由对偶性及对称性得 $\|P_{t/2}\|_{2\to\infty}\le\sqrt{B(t)}$。令 $(e_j)_{j\ge1}$ 为 $L^2$ 的一组标准正交基（有限维情形只取有限项）。选择 $P_{t/2}e_j$ 的可测代表。

对任何有限组有理系数 $c_j$（复空间用有理实部与有理虚部），由 $2\to\infty$ 界，

$$
\left|\sum_{j=1}^n c_j(P_{t/2}e_j)(x)\right|
\le \sqrt{B(t)}\left(\sum_{j=1}^n|c_j|^2\right)^{1/2}
$$

几乎处处成立。这里有可数个有限有理系数组合，故可以除去所有例外集的可数并使所有这些不等式同时成立。再由有理系数在有限维空间中的稠密性，任意实或复系数都有同样界。在该满测集上，对单位系数向量取上确界（复数情形按当前点处的各函数值取共轭系数），得到 $\sum_{j=1}^n |P_{t/2}e_j(x)|^2\le B(t)$，在无限维情形再令 $n\to\infty$，有限维情形直接取整个基。由单调收敛定理积分并利用概率测度的总质量为一，

$$
\sum_j\|P_{t/2}e_j\|_2^2\le B(t).
$$

因此 $P_{t/2}$ 是 Hilbert–Schmidt 算子，且由算子分解 $P_t=P_{t/2}^*P_{t/2}$ 属于迹类，热迹满足

$$
\boxed{\operatorname{Tr}(P_t)=\sum_j\langle e_j,P_te_j\rangle
=\sum_j\|P_{t/2}e_j\|_2^2\le B(t).}
$$

证明无须假定逐点连续的热核或定义核的对角线。可分性保证相应例外零测集可统一选取。

## 126.2 谱计数函数与紧预解算子

令 $\mathbf1_{[0,\lambda]}(A)$ 为谱投影，并定义

$$
N_A(\lambda)=\dim\operatorname{Ran}\mathbf1_{[0,\lambda]}(A),\qquad \lambda\ge0,
$$

维数允许无穷。若 $\xi_1,\ldots,\xi_m$ 是谱子空间的一组标准正交向量，则谱定理给每个 $\langle \xi_j,P_t\xi_j\rangle\ge e^{-t\lambda}$。正迹类算子的迹不小于任意有限标准正交组的相应对角项之和，所以

$$
m e^{-t\lambda}\le\operatorname{Tr}(P_t)\le B(t).
$$

若 $B(t)$ 有限，由此可知谱子空间有限维，而且

$$
\boxed{N_A(\lambda)\le e^{t\lambda}B(t).}
$$

于是 $A$ 的预解算子的紧性可直接证明：以 $E_\lambda=\mathbf1_{[0,\lambda]}(A)$，$(I+A)^{-1}E_\lambda$ 为有限秩算子，而

$$
\|(I+A)^{-1}-(I+A)^{-1}E_\lambda\|_{2\to2}
\le(1+\lambda)^{-1}\longrightarrow0.
$$

所以 $(I+A)^{-1}$ 紧。谱子空间维数有限且随 $\lambda\to\infty$ 谱投影强收敛至恒等算子，这些有限维谱投影约化 $A$ 且其值域包含本征向量基（有限谱区间上的限制为有界自伴）；其并的线性张成稠密，故 $A$ 在 $L^2$ 上具有离散谱（按重数计），无限维时按重数排序的特征值趋于正无穷。以上仅需要某一个有限正时间 $t$ 的 $B(t)$ 有限；若所有正时间都有界，则每个热迹都满足该上界。

## 126.3 短时间半群估计蕴含的谱计数上界

若前几章的多项式型准则给出 $B(t)\le C t^{-d/2}$ 对 $0<t\le1$ 成立（此处指数参数 $d>0$ 不一定对应实际几何维数），则对 $\lambda\ge1$ 选择 $t=\lambda^{-1}$，得到

$$
N_A(\lambda)\le e C\lambda^{d/2}.
$$

从计数函数还可推出特征值下界：若 $A$ 的特征值按重数递增排列 $\lambda_1\le\lambda_2\le\cdots$，在无限维情形，特征值趋于无穷，则对足够大的 $j$ 有 $j\le e C\lambda_j^{d/2}$，故 $\lambda_j\ge c j^{2/d}$。这是谱增长的单侧估计，不能直接推出精确 Weyl 渐近或相应反向界。

若有上一章次指数型半群范数估计形式

$$
B(t)\le C_0 e^{C_1 t^{-\delta}},\quad 0<t\le1,\quad C_0,C_1,\delta>0,
$$

则

$$
\log N_A(\lambda)\le\log C_0+t\lambda+C_1 t^{-\delta}
$$

（当 $N_A(\lambda)=0$ 时所求上界直接成立，无须取对数）。对充分大 $\lambda$ 选 $t=(\delta C_1/\lambda)^{1/(1+\delta)}\le1$；此时指数中的两个含时间参数的项之和等于 $[(\delta C_1)^{1/(1+\delta)}+C_1(\delta C_1)^{-\delta/(1+\delta)}]\lambda^{\delta/(1+\delta)}$。因此

$$
N_A(\lambda)\le C_0\exp(C_2\lambda^{\delta/(1+\delta)}).
$$

对于第125章的 $\delta=\alpha/(1-\alpha)$，这一指数恰为 $\alpha$。两种谱上界均只依赖短时间热平滑，并不提供谱计数的下界。

## 126.4 高斯 Hermite 正交基及紧预解算子

沿用第124章的标准高斯测度 $\gamma$ 及 Ornstein–Uhlenbeck 半群

$$
P_t f(x)=\int f(e^{-t}x+\sqrt{1-e^{-2t}}y)\,d\gamma(y).
$$

该半群对应非负生成元 $A$。Hermite 多项式 $H_n$（概率论规范）通过以下生成函数定义

$$
e^{z x-z^2/2}=\sum_{n=0}^\infty H_n(x)\frac{z^n}{n!}.
$$

比较系数可知 $H_n$ 为次数恰 $n$ 的首一多项式（最高项来自 $e^{zx}$ 的第 $n$ 项，其他项仅产生较低的 $x$ 次数）。由高斯矩母函数公式（实参数由配方得到，复参数由指数矩支配及整函数唯一性延拓），对任意实或复 $u,v$ 得，

$$
\int e^{u x-u^2/2}e^{v x-v^2/2}d\gamma(x)=e^{uv}.
$$

在有界复参数区域，任意有限阶参数导数都由某个多项式乘 $e^{C|x|}$ 控制，在高斯测度下可积。故可以在 $u=v=0$ 对两个参数分别求导，得到

$$
\int H_n(x)H_m(x)d\gamma(x)=n!\,\mathbf1_{\{m=n\}} .
$$

由此 $h_n=H_n/\sqrt{n!}$ 为标准正交族。

下面证明该正交族完备。若 $f\in L^2(\gamma)$ 与所有 $H_n$ 正交，则与所有多项式正交（因为 $H_n$ 首一且次数逐阶增长）。考虑

$$
F(z)=\int f(x)e^{zx}d\gamma(x).
$$

由 Cauchy–Schwarz 及高斯指数矩，对 $|z|\le R$ 的紧集，$|f(x)|\,|x|^k e^{R|x|}$ 在 $\gamma$ 下可积（由 Cauchy–Schwarz），支配 $F$ 的任意固定阶 $k$ 导数的被积函数，所以 $F$ 为整函数，导数 $F^{(n)}(0)=\int f(x)x^n d\gamma=0$。因此 $F$ 恒零。特别地，$F(i\xi)$ 是 $f(x)(2\pi)^{-1/2}e^{-x^2/2}$ 的 Fourier 变换（正号指数），该 Lebesgue 密度属于 $L^1(dx)$ 因为 $\gamma$ 是概率且 $f\in L^2(\gamma)$。由 Fourier 变换的唯一性定理得密度为零几乎处处，于是 $f=0$。因此正交族完备。

最后，由 Mehler 表示和矩母函数，

$$
P_t(e^{zx-z^2/2})(x)
=e^{e^{-t}zx-e^{-2t}z^2/2}.
$$

在 $z=0$ 逐项求导得到 $P_t H_n=e^{-nt}H_n$；可交换微分与高斯积分仍由有界参数区域上的指数矩控制。故对于标准正交基中的 $h_n$，$A h_n=n h_n$（因为 $t^{-1}(P_th_n-h_n)=t^{-1}(e^{-nt}-1)h_n$ 在 $L^2$ 中趋于 $-nh_n$）。于是

$$
\operatorname{Tr}(P_t)=\sum_{n=0}^\infty e^{-nt}=\frac1{1-e^{-t}},\quad t>0,
$$

且 $(I+A)^{-1}$ 的特征值为 $(1+n)^{-1}\to0$，有限秩截断的算子范数误差趋于零，故预解算子紧。热迹当 $t\downarrow0$ 与 $t^{-1}$ 同阶。

## 126.5 离散谱与热迹界不足以蕴含超有界性

然而第124章已经证明：对 $f_\lambda(x)=e^{\lambda x}$，

$$
\frac{\|P_t f_\lambda\|_2^2}{\|f_\lambda\|_1^2}
=e^{\lambda^2 e^{-2t}} .
$$

固定任意有限 $t>0$，令实参数 $\lambda\to\infty$ 比值趋于无穷。因此 OU 半群不存在有限 $L^1\to L^2$ 范数，因而也不存在有限 $L^1\to L^\infty$ 范数。这与 Hermite 谱给出的精确热迹及预解算子的紧性相容。

热迹仅由特征值的指数权重之和决定，而超有界性还涉及特征函数在空间中的取值。Hermite 多项式在尾部可能无界。由前述反例可知，即使对称 Markov 半群具有紧预解算子和多项式阶的热迹，也不一定具有超有界性。

## 126.6 习题

<div data-mb-exercise="ch126-ex01">

利用半群分解和可数稠密系数组合证明 $\operatorname{Tr}(P_t)\le\|P_t\|_{1\to\infty}$，说明概率归一化在哪一步使用。

</div>

<div data-mb-exercise="ch126-ex02">

在某个 $t>0$ 满足 $B(t)<\infty$ 的假设下，证明谱计数 $N_A(\lambda)\le e^{t\lambda}B(t)$，并由此构造紧预解算子的有限秩近似。

</div>

<div data-mb-exercise="ch126-ex03">

分别从多项式和次指数短时 $B(t)$ 上界推导对应的谱计数上界，优化次指数情形的时间参数。

</div>

<div data-mb-exercise="ch126-ex04">

从 Hermite 生成函数推导标准高斯测度下的正交关系与完备性，并用 Mehler 表示计算其特征值。

</div>

<div data-mb-exercise="ch126-ex05">

计算高斯 OU 半群的热迹与预解谱，结合指数测试证明它虽有多项式热迹和紧预解却不具有超有界性。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十六章)
