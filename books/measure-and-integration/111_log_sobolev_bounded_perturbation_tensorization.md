# 第一百一十一章　对数 Sobolev 不等式的有界扰动与张量化

本章研究对数 Sobolev 不等式在测度有界扰动和独立乘积下的稳定性。利用熵的非负被积函数变分表示控制密度比扰动引起的常数变化；再由乘积熵分解和梯度估计建立张量化，并讨论有界振荡相互作用下的维数无关集中条件。

## 111.1 熵泛函的非负被积函数变分表示

对概率测度 $\mu$ 和非负有界函数 $g$，记 $M=\int g\,d\mu$，定义 $\operatorname{Ent}_\mu(g)=\int g\log g\,d\mu-M\log M$，以 $0\log0=0$ 延拓。对 $a>0$，定义
$$
D_a(t)=t\log(t/a)-t+a,\quad t\ge0.
$$
因为 $s\log s-s+1\ge0$（导数 $\log s$，其最小点为一，且在零处连续延拓），$D_a(t)\ge0$。若 $M>0$，
$$
\int D_a(g)d\mu=\operatorname{Ent}_\mu(g)+D_a(M).
$$
右侧在 $a=M$ 达到最小值，若 $M=0$ 则 $g=0$ 几乎处处、取 $a\downarrow0$ 可得下确界为零。因此
$$
\boxed{\operatorname{Ent}_\mu(g)=\inf_{a>0}\int D_a(g)d\mu.}
$$
与直接比较 $\int g\log g$ 不同，该变分表示使用非负被积函数，因此可通过密度比估计比较不同概率测度上的熵。以下采用此熵定义，允许一般 $g$ 不具有单位积分。

## 111.2 Holley–Stroock 型有界扰动

在区间或欧氏紧立方体上，设相对于 Lebesgue 测度绝对连续的概率测度 $\mu$ 满足如下对数 Sobolev 不等式
$$
\operatorname{Ent}_\mu(f^2)\le C\int|\nabla f|^2d\mu
$$
（本节先对 Lipschitz 测试函数论证；绝对连续性保证其通常梯度在该概率测度下几乎处处存在）。另取概率测度 $\nu=w\mu$，假设 $0<C<\infty$ 且 $0<m\le w\le M_1<\infty$ 几乎处处。利用上一节含非负被积函数的变分表示，
$$
\operatorname{Ent}_\nu(f^2)
=\inf_{a>0}\int D_a(f^2)w\,d\mu
\le M_1\operatorname{Ent}_\mu(f^2).
$$
再利用梯度能量非负及 $w\ge m$，
$$
\boxed{\operatorname{Ent}_\nu(f^2)\le C(M_1/m)\int|\nabla f|^2d\nu.}
$$
若 $W$ 为关于 $\mu$ 几乎处处有限的实值可测势，且 $w=e^{-W}/\int e^{-W}d\mu$，且其本质振荡 $\operatorname*{ess\,sup}W-\operatorname*{ess\,inf}W=\operatorname{osc}W<\infty$，则可取 $M_1/m=e^{\operatorname{osc}W}$。归一化常数在密度上、下界的比值中相消，所以对 $W$ 加任意常数不改变该因子。该推导只要求扰动势可测且具有有界振荡，不要求势函数可微。

考虑一维情形，设光滑势能 $V$ 在 $[0,1]$ 上满足 $V''\ge-K$，$K\ge0$。任取 $\kappa>0$，令
$$
\widetilde V(x)=V(x)+\tfrac12(K+\kappa)(x-1/2)^2 .
$$
则 $\widetilde V''\ge\kappa$，由第109章可知 $\widetilde\mu\propto e^{-\widetilde V}dx$ 具有对数 Sobolev 常数 $2/\kappa$。原概率 $\mu\propto e^{-V}dx$ 由 $\widetilde\mu$ 以 $W=V-\widetilde V$ 扰动得到，且 $\operatorname{osc}W=(K+\kappa)/8$。因此
$$
\operatorname{Ent}_\mu(f^2)\le
\frac{2e^{(K+\kappa)/8}}{\kappa}\int|f'|^2d\mu.
$$
对族中系数取对数，其关于 $\kappa>0$ 的导数为 $1/8-1/\kappa$，在参数 8 的左侧为负、右侧为正；故该比较常数在 $\kappa=8$ 时达到这一参数族中的最小值 $e^{1+K/8}/4$。即使 $V''$ 允许负值，也得到有限显式常数；该上界未必等于该势的最佳常数。若参考密度及其倒数有界，光滑函数在通常 $H^1$ 中的稠密性及相应的一致收敛可将一维结论延拓至全部 $H^1$。

## 111.3 两因子乘积上的熵分解

设 $\mu,\nu$ 为概率测度，$g\ge0$ 有界可测于乘积空间。记 $G(y)=\int g(x,y)d\mu(x)$。由 Fubini 和定义直接展开，
$$
\boxed{
\operatorname{Ent}_{\mu\otimes\nu}(g)
=\int\operatorname{Ent}_\mu(g(\cdot,y))d\nu(y)
+\operatorname{Ent}_\nu(G).
}
$$
其中 $\int G\log G\,d\nu$ 在两项之间相消；积分为零的截面函数的熵按零计算。

现在假设 $\mu,\nu$ 分别支撑于欧氏立方体且对 Lipschitz 函数满足对数 Sobolev 界，常数分别为 $C_\mu,C_\nu$；为使用通常的几乎处处梯度，假设两概率均有相对于 Lebesgue 的有界密度。对乘积空间上的 Lipschitz 函数 $f(x,y)$，令 $g=f^2$，并定义
$$
u_\epsilon(y)=\sqrt{\int f(x,y)^2d\mu(x)+\epsilon^2},\quad\epsilon>0 .
$$
函数 $u_\epsilon$ Lipschitz：它可表示为 Hilbert 空间 $L^2(\mu)\oplus\mathbb R$ 中 $(f(\cdot,y),\epsilon)$ 的范数，由反三角不等式及 $f$ 的 Lipschitz 性可得其 Lipschitz 界。由 Fubini 定理及几乎处处可微性，对 Lebesgue 几乎每个内点 $y$（因而也是 $\nu$ 几乎每个内点），相应的偏导在 $\mu$ 几乎处处的 $x$ 上存在，因此可在各坐标差商中利用 Lipschitz 界作支配估计，可以交换微分与积分，
$$
\nabla_yu_\epsilon=\frac{\int f(x,y)\nabla_y f(x,y)d\mu(x)}
{\sqrt{\int f(x,y)^2d\mu(x)+\epsilon^2}} .
$$
向量形式的 Cauchy–Schwarz 不等式（也可与任意单位方向配对后使用标量 Cauchy–Schwarz）给出
$$
|\nabla_yu_\epsilon|^2\le \int|\nabla_y f(x,y)|^2d\mu(x).
$$
因为 $u_\epsilon^2=G+\epsilon^2$，应用 $\nu$ 的对数 Sobolev 不等式，再利用 $\epsilon\to0$ 的熵连续性（有界函数的 $t\log t$ 在零处连续延拓），得到
$$
\operatorname{Ent}_\nu(G)\le C_\nu\int|\nabla_y f|^2d(\mu\otimes\nu).
$$
对熵分解第一项，对 $\nu$ 几乎每个 $y$，截面函数的 $x$ 梯度等于原函数的对应偏梯度 $\mu$ 几乎处处；应用 $\mu$ 的相应不等式，再将两项估计相加，
$$
\boxed{\operatorname{Ent}_{\mu\otimes\nu}(f^2)\le
C_\mu\int|\nabla_x f|^2d(\mu\otimes\nu)
+C_\nu\int|\nabla_y f|^2d(\mu\otimes\nu).}
$$
这就是分别估计各因子梯度能量的对数 Sobolev 张量化不等式。

## 111.4 有限乘积的张量化及维数无关集中

若在 $[0,1]^d$ 上有各独立坐标的概率测度 $\mu_1,\ldots,\mu_d$，各一维概率有对数 Sobolev 常数 $0<C_i<\infty$，均有有界密度，则反复应用上节结果可得
$$
\operatorname{Ent}_{\otimes_i\mu_i}(f^2)
\le\sum_{i=1}^d C_i\int|\partial_i f|^2d(\otimes_i\mu_i)
\le \max_i C_i\int|\nabla f|^2d(\otimes_i\mu_i).
$$
特别若每个势能均满足 $V_i''\ge\kappa>0$，则 $C_i\le2/\kappa$，乘积概率的对数 Sobolev 不等式常数可取 $2/\kappa$，不随坐标数增大。对于乘积空间中关于欧氏距离的 Lipschitz 常数为 $K$ 的实值函数 $F$，因 $|\nabla F|\le K$ 几乎处处，对 $K>0$、$b>0$，应用第110章 Herbst 方法得到
$$
\mu(|F-\mu(F)|\ge b)\le2\exp(-b^2/(C_{\max}K^2)),\qquad C_{\max}=\max_i C_i .
$$
若 $K=0$，$F$ 恒定，正阈值的尾概率为零。具体地，记 $M(s)=\int e^{s(F-\mu(F))}d\mu$，对 $e^{s(F-\mu(F))/2}$，LSI 右端至多 $C_{\max}s^2K^2M(s)/4$，故 $\log M(s)\le C_{\max}K^2s^2/4$；利用第110章的中心化 Herbst 积分论证对正负指数参数分别成立，再用指数 Markov 不等式，其上界在 $s=2b/(C_{\max}K^2)$ 处最小，进而得到上述双侧尾界。由于欧氏梯度范数由总 Lipschitz 常数控制，因此无需对各坐标的独立 Lipschitz 上界另外求和。

若在乘积参考概率上加入一个有界振荡相互作用 $W(x_1,\dots,x_d)$，定义 $\pi\propto e^{-W}\otimes_i\mu_i$，一般不再为独立乘积，但由第111.2节仍有 LSI 常数 $e^{\operatorname{osc}W}C_{\max}$。当原常数及扰动势振荡均具有维数无关上界时，所得不等式常数也具有维数无关上界。对振荡可能随维数线性增长的相互作用，该比较常数可随维数指数增长，因而不能直接用于证明任意依赖体系的维数无关集中。

## 111.5 习题

<div data-mb-exercise="ch111-ex01">

证明具有非负被积函数的熵变分表示，并明确质量为零时的处理。

</div>
<div data-mb-exercise="ch111-ex02">

证明有界密度比扰动下对数 Sobolev 不等式的稳定性，推导势能有负曲率下界时的比较上界并确定最优比较参数。

</div>
<div data-mb-exercise="ch111-ex03">

证明乘积熵分解及 $\sqrt{\int f^2+\epsilon^2}$ 的梯度估计，推导两因子的张量化不等式。

</div>
<div data-mb-exercise="ch111-ex04">

推导多坐标乘积的维数无关 LSI 常数，并使用 Herbst 方法推导欧氏 Lipschitz 函数的尾概率上界。

</div>
<div data-mb-exercise="ch111-ex05">

对乘积概率加入有界振荡相互作用，证明扰动后的 LSI 及集中尾界，并说明常数如何依赖振荡。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十一章)
