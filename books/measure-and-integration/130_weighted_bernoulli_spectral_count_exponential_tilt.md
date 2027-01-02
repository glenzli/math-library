# 第一百三十章　幂速率 Bernoulli 噪声半群的热迹与谱计数渐近

上一章建立加权 Bernoulli 噪声半群的热迹及超有界性范数的精确乘积公式。本章对坐标速率 $a_i=i^\gamma$，求热迹短时间对数渐近的主项，再通过能量的指数倾斜分布及集中估计，证明谱计数函数的精确对数渐近。

## 130.1 短时间热迹的 Riemann 和渐近

固定 $\gamma>0$、$\kappa=1/\gamma$。对有限子集 $S$，特征值为 $\lambda_S=\sum_{i\in S}i^\gamma$。由上一章得

$$
Z(t)=\prod_{i\ge1}(1+e^{-t i^\gamma}),\qquad
\log Z(t)=\sum_{i\ge1}\log(1+e^{-t i^\gamma}).
$$

令 $h=t^\kappa$，$F(x)=\log(1+e^{-x^\gamma})$。则 $t i^\gamma=(hi)^\gamma$，故

$$
h\log Z(t)=h\sum_{i\ge1}F(hi).
$$

$F$ 非负、单调非增、连续、可积（远端至多 $e^{-x^\gamma}$，原点处有限）。根据左右矩形积分夹逼，

$$
\int_h^\infty F(x)dx\le h\sum_{i\ge1}F(hi)\le\int_0^\infty F(x)dx.
$$

令 $t\downarrow0$ 即得

$$
\boxed{\log Z(t)\sim C_\gamma t^{-\kappa},\qquad
C_\gamma=\int_0^\infty \log(1+e^{-x^\gamma})dx>0.}
$$

符号 $\sim$ 表示两边比值趋于一；此处并非对 $Z$ 本身给相对误差渐近，而是确定其对数的主项。

令 $u=x^\gamma$，$dx=\kappa u^{\kappa-1}du$。对 $u>0$ 展开 $\log(1+e^{-u})=\sum_{k\ge1}(-1)^{k-1}e^{-ku}/k$。逐项积分绝对可求和，因为

$$
\sum_{k\ge1}\frac{\kappa}{k}
\int_0^\infty u^{\kappa-1}e^{-ku}du
=\Gamma(\kappa+1)\sum_{k\ge1}k^{-1-\kappa}<\infty .
$$

用 Dirichlet eta 函数 $\eta(s)=\sum_{k\ge1}(-1)^{k-1}k^{-s}$，得到

$$
C_\gamma=\Gamma(\kappa+1)\eta(\kappa+1)
=\Gamma(\kappa+1)(1-2^{-\kappa})\zeta(\kappa+1).
$$

这里 $\zeta$ 是收敛区域 $s>1$ 的绝对收敛的级数；后一等式由从全体项的和中减去偶数项之和的两倍直接得到。

## 130.2 谱计数函数的对数渐近上界

令

$$
N(E)=\#\{S\text{ 有限}:\lambda_S\le E\}.
$$

由于速率趋于无穷，计数有限，且按有限子集计入特征值重数（不同子集可能给相同特征值）。任意 $t>0$，每个计入的状态对热迹的贡献不小于 $e^{-tE}$，因此

$$
N(E)\le e^{tE}Z(t).
$$

对 $E>0$ 取 $t=t_E=(\kappa C_\gamma/E)^{1/(\kappa+1)}$，则 $t_E\to0$。代入第1节渐近，

$$
\limsup_{E\to\infty}
\frac{\log N(E)}{E^{\kappa/(\kappa+1)}}
\le (\kappa+1) C_\gamma^{1/(\kappa+1)}\kappa^{-\kappa/(\kappa+1)}.
$$

上述选择是最小化（严格凸的）近似上界 $tE+C_\gamma t^{-\kappa}$ 的正变量 $t$。为证明匹配的下界，需进一步控制倾斜分布中的能量集中性质。下节由指数倾斜计算均值和方差。

## 130.3 指数倾斜分布、能量均值与方差

固定 $t>0$，对所有有限子集定义概率

$$
\mathbb P_t(S)=\frac{e^{-t\lambda_S}}{Z(t)}.
$$

由热迹有限，该概率测度归一化良好。对前 $n$ 个索引的任一配置 $S_0\subset\{1,\ldots,n\}$，将后续坐标构成的有限子集求和后，分子分母的尾乘积相消；所以这些坐标的包含指示变量 $\xi_i=\mathbf1_{\{i\in S\}}$ 独立 Bernoulli，成功概率为

$$
q_i(t)=\frac{e^{-ti^\gamma}}{1+e^{-ti^\gamma}}=\frac1{1+e^{ti^\gamma}}.
$$

该概率是在有限子集空间上直接定义的，故每个样本只含有限多个成功项；独立性由任意有限前缀上的分解得到。定义能量随机变量 $X_t=\lambda_S=\sum_i i^\gamma\xi_i$。对任意固定 $t>0$，$\sum_i i^{2\gamma}e^{-t i^\gamma}<\infty$ 和 $\sum_i i^\gamma e^{-t i^\gamma}<\infty$，由积分比较成立。独立性给部分和均值和方差，非负求和及二阶可积尾控制（尾的平方范数为尾方差加尾均值平方，二者均趋零）给

$$
m(t)=\mathbb E_t X_t=\sum_i\frac{i^\gamma}{1+e^{ti^\gamma}},
\qquad
v(t)=\operatorname{Var}_t(X_t)
=\sum_i i^{2\gamma}\frac{e^{ti^\gamma}}{(1+e^{ti^\gamma})^2}.
$$

将 $h=t^\kappa$，有

$$
t^{\kappa+1}m(t)=h\sum_i \frac{(hi)^\gamma}{1+e^{(hi)^\gamma}},\qquad
t^{\kappa+2}v(t)=h\sum_i
\frac{(hi)^{2\gamma}e^{(hi)^\gamma}}{(1+e^{(hi)^\gamma})^2}.
$$

这两个函数非负连续可积，且尾部可由最终单调递减的可积函数 $x^\gamma e^{-x^\gamma}$、$x^{2\gamma}e^{-x^\gamma}$ 支配。故 Riemann 和收敛到各自积分：先在有限区间使用连续性，再用单调可积尾部包络一致控制大指标的求和。

第一个积分等于 $\kappa C_\gamma$，因为 $F'(x)=-\gamma x^{\gamma-1}/(1+e^{x^\gamma})$ 在 $x>0$，故

$$
\int_0^\infty\frac{x^\gamma}{1+e^{x^\gamma}}dx
=-\kappa\int_0^\infty xF'(x)dx
=\kappa\int_0^\infty F(x)dx=\kappa C_\gamma.
$$

分部积分的边界项 $xF(x)$ 在两端均为零。第二个积分亦有限正值（本章不需计算它的精确常数）。因而

$$
m(t)\sim\kappa C_\gamma t^{-\kappa-1},\qquad
v(t)=O(t^{-\kappa-2}).
$$

相对方差 $v(t)/m(t)^2=O(t^\kappa)\to0$。故倾斜能量相对于均值依概率集中，这将用于谱计数的下界。

## 130.4 由能量集中导出谱计数下界

记 $C=C_\gamma$、$\rho=\kappa/(\kappa+1)$。固定 $0<\delta<1/2$，对大 $E$ 令

$$
t=t_{E,\delta}=\left(\frac{\kappa C}{(1-\delta)E}\right)^{1/(\kappa+1)}.
$$

由第3节，$m(t)/E\to1-\delta$；且 $v(t)/E^2=O(E^{-\rho})\to0$。因此由 Chebyshev 不等式得

$$
\mathbb P_t((1-2\delta)E\le X_t\le E)\longrightarrow1 .
$$

具体地，充分大的能量参数下，均值离区间两端都至少 $\delta E/2$，故外部概率至多 $4v(t)/(\delta E)^2\to0$。

由概率定义，

$$
N(E)=Z(t)\mathbb E_t\big[e^{tX_t}\mathbf1_{\{X_t\le E\}}\big]
\ge Z(t)e^{t(1-2\delta)E}
\mathbb P_t((1-2\delta)E\le X_t\le E).
$$

取对数，由于概率项的对数趋于零，除以 $E^\rho$ 更趋零。因此

$$
\liminf_{E\to\infty}\frac{\log N(E)}{E^\rho}
\ge C^{1/(\kappa+1)}
\left(\left(\frac{1-\delta}{\kappa}\right)^{\rho}
+(1-2\delta)\left(\frac{\kappa}{1-\delta}\right)^{1/(\kappa+1)}\right).
$$

令 $\delta\downarrow0$，右侧变为

$$
(\kappa+1) C^{1/(\kappa+1)}\kappa^{-\kappa/(\kappa+1)},
$$

与第130.2节上界相同。由此得到对数渐近定理

$$
\boxed{
\log N(E)\sim (\kappa+1) C_\gamma^{1/(\kappa+1)}
\kappa^{-\kappa/(\kappa+1)}
 E^{\kappa/(\kappa+1)}.
}
$$

证明未使用一般 Tauber 型定理，而是利用模型中的独立坐标指数倾斜。结论给出 $\log N(E)$ 的主项，不能据此确定单个特征值重数的多项式因子或 $N(E)$ 的相对渐近式。

## 130.5 互异正整数分拆的累积计数渐近

当 $\gamma=1$，$\kappa=1$，特征值为不同正整数之和。此时特征值 $n$ 的重数等于把 $n$ 表示为互异正整数和的方式数（空集对应 $n=0$）。计数 $N(E)$ 为不超过 $E$ 的这些重数之和。

由上一节 $C_1=\Gamma(2)\eta(2)=\frac12\zeta(2)=\pi^2/12$，其中 $\zeta(2)=\pi^2/6$ 是已知 Basel 和式。于是

$$
\boxed{\log N(E)\sim\frac{\pi}{\sqrt3}\sqrt E.}
$$

同时上一章证明热迹与 $L^1\to L^\infty$ 范数精确相等，所以此例还有 $\log B(t)\sim\pi^2/(12t)$。一般 $\gamma>0$ 给 $E^{1/(1+\gamma)}$ 的对数谱计数增长和 $t^{-1/\gamma}$ 的对数短时平滑增长；这与普通有限维椭圆算子的幂次谱计数有不同的增长阶。

## 130.6 习题

<div data-mb-exercise="ch130-ex01">

证明短时热迹的 Riemann 和渐近，计算 $C_\gamma$ 的 Gamma–eta 表达并说明逐项积分合法。

</div>

<div data-mb-exercise="ch130-ex02">

由热迹推出谱计数的指数上界，并求最优平衡时间及对数渐近上系数。

</div>

<div data-mb-exercise="ch130-ex03">

证明指数倾斜下坐标指示变量独立，计算能量的均值与方差，证明相对方差趋零。

</div>

<div data-mb-exercise="ch130-ex04">

利用能量集中事件给谱计数下界，计算常数并与上界比较。

</div>

<div data-mb-exercise="ch130-ex05">

对 $\gamma=1$ 证明对数计数系数 $\pi/\sqrt3$，解释特征值重数的互异部件分拆意义，并说明本章没有证明哪类更精细计数结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十章)
