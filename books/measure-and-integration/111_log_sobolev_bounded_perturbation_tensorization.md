# 第一百一十一章 对数 Sobolev 不等式的有界扰动稳定性与乘积张量化

前两章在一维反射扩散的正曲率假设下得到对数 Sobolev 界及集中性质。如果势能有非凸部分，或者系统包含许多独立坐标，原来的曲率条件不一定是最方便使用的证书。本章证明两种稳定性质：有界密度比扰动只产生有限的常数损失，而独立坐标的乘积不随维数增加常数。二者结合还能处理一些有界相互作用。

## 111.1 熵的非负积分变分表示

对概率测度 $\mu$ 和非负有界函数 $g$，记 $M=\int g\,d\mu$，定义 $\operatorname{Ent}_\mu(g)=\int g\log g\,d\mu-M\log M$，以 $0\log0=0$ 延拓。对 $a>0$，定义
$$
D_a(t)=t\log(t/a)-t+a,\quad t\ge0.
$$
因为 $s\log s-s+1\ge0$（导数 $\log s$，最小点一，零端连续），$D_a(t)\ge0$。若 $M>0$，
$$
\int D_a(g)d\mu=\operatorname{Ent}_\mu(g)+D_a(M).
$$
右侧在 $a=M$ 取最小值，若 $M=0$ 则 $g=0$ 几乎处处、取 $a\downarrow0$ 给下确界零。因此
$$
\boxed{\operatorname{Ent}_\mu(g)=\inf_{a>0}\int D_a(g)d\mu.}
$$
与直接比较 $\int g\log g$ 不同，这里被积函数处处非负，允许比较不同概率测度的密度。以下全部用这种熵定义；不把一般 $g$ 当作质量一的概率密度。

## 111.2 Holley–Stroock 型有界扰动

在区间或欧氏紧立方体上，设概率 $\mu$ 已知满足
$$
\operatorname{Ent}_\mu(f^2)\le C\int|\nabla f|^2d\mu
$$
（本节先在 Lipschitz 测试类中使用）。另给概率 $\nu=w\mu$，假设有 $0<m\le w\le M_1<\infty$ 几乎处处。利用上一节非负积分变分，
$$
\operatorname{Ent}_\nu(f^2)
=\inf_{a>0}\int D_a(f^2)w\,d\mu
\le M_1\operatorname{Ent}_\mu(f^2).
$$
再利用梯度能量非负及 $w\ge m$，
$$
\boxed{\operatorname{Ent}_\nu(f^2)\le C(M_1/m)\int|\nabla f|^2d\nu.}
$$
若 $w=e^{-W}/\int e^{-W}d\mu$，且 $W$ 本质振荡 $\operatorname*{ess\,sup}W-\operatorname*{ess\,inf}W=\operatorname{osc}W<\infty$，则可取 $M_1/m=e^{\operatorname{osc}W}$。归一化分母在比值里抵消，所以加任何常数给 $W$ 不影响损失因子。该推导只需要可测有界振荡，不要求扰动力的导数存在。

作为一维应用，设光滑势能 $V$ 在 $[0,1]$ 上满足 $V''\ge-K$，$K\ge0$。给任意 $\kappa>0$，令
$$
\widetilde V(x)=V(x)+\tfrac12(K+\kappa)(x-1/2)^2 .
$$
则 $\widetilde V''\ge\kappa$，第109章保证 $\widetilde\mu\propto e^{-\widetilde V}dx$ 的对数 Sobolev 常数 $2/\kappa$。原概率 $\mu\propto e^{-V}dx$ 是将 $\widetilde\mu$ 以 $W=V-\widetilde V$ 扰动，且 $\operatorname{osc}W=(K+\kappa)/8$。因此
$$
\operatorname{Ent}_\mu(f^2)\le
\frac{2e^{(K+\kappa)/8}}{\kappa}\int|f'|^2d\mu.
$$
这个粗比较常数在 $\kappa=8$ 时达到本族中的最小值 $e^{1+K/8}/4$。即使 $V''$ 允许负值，也得到显式的有限常数；这不声称是该势的最佳对数 Sobolev 界。若权密度及其逆有界，通常 $H^1$ 的光滑稠密逼近和一致收敛可将一维结论延拓至全部 $H^1$。

## 111.3 两因子乘积上的熵分解

设 $\mu,\nu$ 为概率测度，$g\ge0$ 有界可测于乘积空间。记 $G(y)=\int g(x,y)d\mu(x)$。由 Fubini 和定义直接展开，
$$
\boxed{
\operatorname{Ent}_{\mu\otimes\nu}(g)
=\int\operatorname{Ent}_\mu(g(\cdot,y))d\nu(y)
+\operatorname{Ent}_\nu(G).
}
$$
其中 $\int G\log G\,d\nu$ 在两项之间相消；零质量纤维按零熵计算。

现在假设 $\mu,\nu$ 分别支持于欧氏立方体且对 Lipschitz 函数满足对数 Sobolev 界，常数分别为 $C_\mu,C_\nu$；为使用普通弱梯度，假设两概率均有相对于 Lebesgue 的有界密度。对积空间 Lipschitz $f(x,y)$，令 $g=f^2$，并定义
$$
u_\epsilon(y)=\sqrt{\int f(x,y)^2d\mu(x)+\epsilon^2},\quad\epsilon>0 .
$$
函数 $u_\epsilon$ Lipschitz：可以将它视为 Hilbert 空间 $L^2(\mu)\oplus\mathbb R$ 中 $(f(\cdot,y),\epsilon)$ 的范数，反三角不等式与 $f$ 的 Lipschitz 性给出。经 Fubini 和 a.e. 可微性，在几乎每个 $y$可在各坐标差商下由 Lipschitz 支配而交换微分与积分，
$$
\nabla_yu_\epsilon=\frac{\int f(x,y)\nabla_y f(x,y)d\mu(x)}
{\sqrt{\int f(x,y)^2d\mu(x)+\epsilon^2}} .
$$
向量 Cauchy–Schwarz（或者与任意单位方向配对后使用标量 Cauchy–Schwarz）给
$$
|\nabla_yu_\epsilon|^2\le \int|\nabla_y f(x,y)|^2d\mu(x).
$$
因为 $u_\epsilon^2=G+\epsilon^2$，取 $\nu$ 的对数 Sobolev 和 $\epsilon\to0$ 的熵连续性（有界函数的 $t\log t$ 在零端连续），得到
$$
\operatorname{Ent}_\nu(G)\le C_\nu\int|\nabla_y f|^2d(\mu\otimes\nu).
$$
对熵分解的第一项逐个 $y$ 应用 $\mu$ 不等式，再相加，
$$
\boxed{\operatorname{Ent}_{\mu\otimes\nu}(f^2)\le
C_\mu\int|\nabla_x f|^2d(\mu\otimes\nu)
+C_\nu\int|\nabla_y f|^2d(\mu\otimes\nu).}
$$
这就是能量区分坐标的张量化形式。证明没有把不同坐标的梯度交叉项重复计数。

## 111.4 多坐标、维数无关常数与集中

若在 $[0,1]^d$ 上有独立坐标概率 $\mu_1,\ldots,\mu_d$，各一维概率有对数 Sobolev 常数 $C_i$，均有有界密度，则反复应用上节得
$$
\operatorname{Ent}_{\otimes_i\mu_i}(f^2)
\le\sum_{i=1}^d C_i\int|\partial_i f|^2d(\otimes_i\mu_i)
\le \max_i C_i\int|\nabla f|^2d(\otimes_i\mu_i).
$$
特别若每个势能均满足 $V_i''\ge\kappa>0$，则 $C_i\le2/\kappa$，乘积概率有相同的对数 Sobolev 证书常数 $2/\kappa$，不随坐标数增大。对积空间中具有 Euclidean Lipschitz 常数 $K$ 的实观测 $F$，因 $|\nabla F|\le K$ 几乎处处，沿第110章的 Herbst 论证直接得到
$$
\mu(|F-\mu(F)|\ge b)\le2\exp(-b^2/(C_{\max}K^2)),\qquad C_{\max}=\max_i C_i .
$$
验证常数：对 $e^{s(F-\mu(F))/2}$，LSI 右端至多 $C_{\max}s^2K^2M(s)/4$，故 $\log M(s)\le C_{\max}K^2s^2/4$；指数 Markov 优化在 $s=2b/(C_{\max}K^2)$，得到所示双尾。关键是 Euclidean 总梯度通过一次积分控制，而非用每个坐标各自的最坏 Lipschitz 常数再直接相加。

若在乘积参考概率上加入一个有界振荡相互作用 $W(x_1,\dots,x_d)$，定义 $\pi\propto e^{-W}\otimes_i\mu_i$，虽不再独立，却由第111.2节仍有 LSI 常数 $e^{\operatorname{osc}W}C_{\max}$。只有振荡本身受到维数无关控制时，所得证书才是维数无关的。对振荡可能随维数线性增长的相互作用，这个比较界会有指数维数损失，不能声称它解决了任意强依赖系统的集中问题。

## 习题

<div data-mb-exercise="ch111-ex01">

证明非负积分熵变分式，并明确质量为零时的处理。

</div>
<div data-mb-exercise="ch111-ex02">

证明有界密度比扰动的对数 Sobolev 稳定性，推导势能有负曲率下界时的比较常数并优化参数。

</div>
<div data-mb-exercise="ch111-ex03">

证明乘积熵分解及 $\sqrt{\int f^2+\epsilon^2}$ 的梯度估计，推导两因子的张量化不等式。

</div>
<div data-mb-exercise="ch111-ex04">

推导多坐标乘积的维数无关 LSI 常数，并由 Herbst 方法给 Euclidean Lipschitz 观测的尾界。

</div>
<div data-mb-exercise="ch111-ex05">

对乘积概率加入有界振荡相互作用，证明扰动后的 LSI 及集中尾界，并说明常数如何依赖振荡。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十一章)
