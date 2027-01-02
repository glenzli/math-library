# 第一百七十七章 Lattès 向量轨道大偏差的凸定义域、边界与退化空间

上一章确定了多观测压力 Hessian 的固定余边界核，并证明限制于正交补上的 Hessian 处处严格正定。本章据此建立向量大偏差原理，证明压力梯度像恰为速率函数有效定义域的内部，并给出有限速率边界点的凸逼近方法。最后将有效空间上的结论提升至原观测空间。

## 177.1 有效观测和良好凸速率函数

保持向量实 Lipschitz 观测 $f$、$\mu(f)=0$、轨道平均 $A_N=S_N f/N$。第176章定义了退化子空间 $\mathcal N$ 与有效空间 $\mathcal V=\mathcal N^\perp$，并已证明压力 $\Lambda(t)$ 只依赖 $t$ 的有效投影。先假定没有退化方向，即 $\mathcal V=\mathbb R^d$（$d\ge1$）；最后一节再处理一般情形。

令 $F=\sup_{x\in X}\|f(x)\|<\infty$，则 $A_N$ 的取值均属于紧闭球 $\mathcal B_F=\{a:\|a\|\le F\}$。定义 Legendre–Fenchel 变换

$$
I(x)=\sup_{t\in\mathbb R^d}[\langle t,x\rangle-\Lambda(t)].
$$

因为 $\Lambda(0)=0$，有 $I\ge0$；$\Lambda$ 为凸解析函数，$\nabla\Lambda(0)=\mu(f)=0$，故 $\Lambda(t)\ge0$，$I(0)=0$。作为连续仿射函数的上确界，$I$ 下半连续且凸。又 $\Lambda(t)\le F\|t\|$ 直接来自 $Z_N(t)$ 的有界指数矩估计，若 $\|x\|>F$，取 $t$ 沿 $x$ 方向趋于无穷即得 $I(x)=+\infty$。所以每个有限下水平集均闭且包含在 $\mathcal B_F$ 中，为紧集。$I$ 是良好速率函数。

记 $\mathcal D=\{x:I(x)<\infty\}$ 为速率函数的有效定义域。它为含0的凸集，但不必预先假定其闭合。下文将确定其内部及有限速率边界点的性质。

## 177.2 压力梯度像恰等于速率的定义域内部

第176章给 $\nabla^2\Lambda(t)\succ0$ 对所有实 $t$。固定任意 $t_0$，令 $x_0=\nabla\Lambda(t_0)$。由凸性切线不等式

$$
\Lambda(t)\ge\Lambda(t_0)+\langle x_0,t-t_0\rangle,
$$

故 $I(x_0)=\langle t_0,x_0\rangle-\Lambda(t_0)<\infty$。又由通常的有限维逆函数定理，$\nabla\Lambda$ 在 $t_0$ 附近具有开放的局部像，所以 $x_0\in\operatorname{int}\mathcal D$。特别取 $t_0=0$ 可知内部非空。

反过来，取任意 $x\in\operatorname{int}\mathcal D$。选 $\delta>0$ 足够小，使 $x\pm\delta e_j\in\mathcal D$ 对 $j=1,\ldots,d$ 均成立（$e_j$ 为标准基）。令

$$
M=\max_{j,\pm} I(x\pm\delta e_j)<\infty .
$$

由 Legendre 变换的定义，$\Lambda(t)\ge\langle t,v\rangle-I(v)$ 对任意 $v\in\mathcal D$。特别选择 $t$ 中绝对值最大坐标的符号和基方向，即

$$
\Lambda(t)-\langle t,x\rangle
\ge\delta\max_j |t_j|-M\ge(\delta/\sqrt d)\|t\|-M .
$$

因此连续函数 $\Lambda(t)-\langle t,x\rangle$ 具有强制性（参数模长趋于无穷时函数趋于正无穷），故在有限维实空间上达到最小值。由于 Hessian 严格正定，极小点唯一；一阶最优性条件为 $\nabla\Lambda(t)=x$。所以

$$
\boxed{\nabla\Lambda(\mathbb R^d)=\operatorname{int}\mathcal D,}
$$

因此每个内部斜率唯一对应一个参数 $t=t(x)$，且 $I(x)=\langle t(x),x\rangle-\Lambda(t(x))$。也可沿任意两参数之间的线段积分 Hessian 的严格正性，证明梯度的全局单射性。由局部逆函数定理，$t(x)$ 在内部光滑，微分关系给出 $\nabla I(x)=t(x)$、$\nabla^2I(x)=H_{t(x)}^{-1}\succ0$。这些 Hessian 公式仅在内部成立；边界上的有限速率点不必对应有限参数 $t(x)$。

更精确地，若内部点列 $x_j\in\operatorname{int}\mathcal D$ 趋向边界点 $x$，则对应的有限参数必满足 $\|t(x_j)\|\to\infty$。否则存在参数有界子列，可取收敛子列 $t(x_{j_k})\to t_*$；由梯度连续性得 $x=\nabla\Lambda(t_*)\in\operatorname{int}\mathcal D$，与边界假设矛盾。这个结论不依赖该边界点的速率是否有限。

## 177.3 全闭集的大偏差上界

任取闭集 $H\subset\mathbb R^d$。因原轨道平均在 $\mathcal B_F$ 内，只需考虑紧集 $H_0=H\cap\mathcal B_F$。若 $H_0$ 为空，则相应概率为0；若非空，取任意有限 $M_0<\inf_{x\in H_0}I(x)$，即使下确界是无穷也可以任取有限 $M_0$。

对每个 $x\in H_0$，由定义选择有限 $t_x$ 使 $\langle t_x,x\rangle-\Lambda(t_x)>M_0$。取足够小的 $\epsilon_x>0$ 令 $\langle t_x,x\rangle-\|t_x\|\epsilon_x-\Lambda(t_x)>M_0$。对于 $\|A_N-x\|<\epsilon_x$，有 $\langle t_x,A_N\rangle\ge\langle t_x,x\rangle-\|t_x\|\epsilon_x$。Markov 估计给

$$
\mathbb P(\|A_N-x\|<\epsilon_x)
\le Z_N(t_x)\exp[-N(\langle t_x,x\rangle-\|t_x\|\epsilon_x)].
$$

由压力极限，归一化对数上界严格小于 $-M_0$。取有限个这些开球覆盖 $H_0$，使用并集界及有限项数的对数除以 $N$ 趋零，可得 $\limsup N^{-1}\log\mathbb P(A_N\in H)\le-M_0$。令 $M_0$ 趋于下确界（如果为无穷则趋无穷），并注意 $I$ 在 $\mathcal B_F$ 外为无穷，得到

$$
\boxed{\limsup_{N\to\infty}N^{-1}\log\mathbb P(A_N\in H)
\le-\inf_{x\in H}I(x).}
$$

上述闭集上界只依赖压力极限与轨道平均的有界性，而不需要 Hessian 非退化。有限覆盖允许在各局部邻域中选取不同的倾斜参数。

## 177.4 内部下界及一般边界点

任取内部斜率 $x\in\operatorname{int}\mathcal D$，由第2节选择 $t$ 使 $\nabla\Lambda(t)=x$。第176章的有限倾斜均值及协方差渐近给 $\mathbb E_{N,t}A_N=x+O(N^{-1})$、$\operatorname{Cov}_{N,t}(A_N)=H_t/N+O(N^{-2})$，所以 $A_N$ 在 $\mu_{N,t}$ 下均方趋 $x$。对任意 $\epsilon>0$，原概率的反倾斜恒等式和 Cauchy–Schwarz 给

$$
\begin{aligned}
\mathbb P(\|A_N-x\|<\epsilon)
&=Z_N(t)\mathbb E_{N,t}[e^{-N\langle t,A_N\rangle}
1_{\{\|A_N-x\|<\epsilon\}}]\\
&\ge Z_N(t)e^{-N(\langle t,x\rangle+\|t\|\epsilon)}
\mu_{N,t}(\|A_N-x\|<\epsilon).
\end{aligned}
$$

最后的概率因子趋于一。取归一化对数下界并令 $\epsilon\downarrow0$，即得任一包含内部点 $x$ 的开集的下界 $-I(x)$。

现在取任意 $\mathcal D$ 中的边界点 $x$（因此 $I(x)<\infty$），以及固定内部点 $x_0\in\operatorname{int}\mathcal D$。对 $0<\delta<1$，$x_\delta=(1-\delta)x+\delta x_0$ 是内部点：因为 $x_0$ 的一个小球 $B(x_0,r)$ 包含于凸集 $\mathcal D$，其凸组合 $(1-\delta)x+\delta B(x_0,r)=B(x_\delta,\delta r)$ 也在 $\mathcal D$ 内。又凸性给

$$
I(x_\delta)\le(1-\delta)I(x)+\delta I(x_0),
$$

下半连续性给 $\liminf_{\delta\downarrow0}I(x_\delta)\ge I(x)$，故 $I(x_\delta)\to I(x)$。所以对任意含边界点 $x$ 的开集，充分小的 $\delta$ 保证内部点 $x_\delta$ 仍在其中，应用内部下界并取极限便给 $-I(x)$。若边界点速率无穷，它不需要单独提供非平凡下界。

对任意开集 $G$，若其速率下确界有限，可选有限速率点使 $I$ 任意接近下确界，然后用对应内部或边界证明；若下确界为无穷，下界自动成立。因此

$$
\boxed{\liminf_{N\to\infty}N^{-1}\log\mathbb P(A_N\in G)
\ge-\inf_{x\in G}I(x).}
$$

结合第3节的闭集上界，得到速度为 $N$ 的向量大偏差原理。梯度像为有效定义域的内部，而有限速率边界点则由凸性与下半连续性逼近。

内部倾斜的均方收敛使用有限维恒等式 $\mathbb E\|A_N-x\|^2=\operatorname{tr}\operatorname{Cov}(A_N)+\|\mathbb EA_N-x\|^2$。迹为有限个方差之和，故由矩阵估计趋于零，偏差平方也趋于零。于是相应开球的倾斜概率由 Markov 不等式趋于一。

## 177.5 固有退化的提升与维数零情形

恢复一般退化子空间 $\mathcal N$ 及其正交补 $\mathcal V=\mathcal N^\perp$。若 $\dim\mathcal V>0$，将观测正交投影至 $\mathcal V$，并用正交基将其识别为 $\mathbb R^{\dim\mathcal V}$。第176章保证限制压力的 Hessian 处处严格正定，故前四节适用，投影平均 $B_N=\operatorname{proj}_{\mathcal V} A_N$ 在 $\mathcal V$ 上具有良好速率函数 $I_{\mathcal V}$。定义全空间速率

$$
I_{\rm full}(x)=
\begin{cases}I_{\mathcal V}(x),&x\in\mathcal V,\\+\infty,&x\notin\mathcal V.\end{cases}
$$

这恰等于原压力的全空间 Legendre 变换：若 $x$ 有非零 $\mathcal N$ 分量，沿该方向参数无界而压力不变，仿射项任意大；若 $x\in\mathcal V$，全空间上确界等于有效参数上确界。且第176章对有限退化基的有界轨道和给确定性界 $\|A_N-B_N\|\le C/N$，对所有原初点成立。

具体提升上界：若 $H$ 闭，则对足够大的 $N$，$\{A_N\in H\}\subset\{\operatorname{dist}(B_N,H)\le\epsilon\}$，对于任意固定 $\epsilon>0$。交上 $\mathcal B_F$ 与 $\mathcal V$ 是紧集，用投影的闭集上界得 $-\inf_{x\in\mathcal V\cap\mathcal B_F,\operatorname{dist}(x,H)\le\epsilon} I_{\mathcal V}(x)$。让 $\epsilon\downarrow0$，由这些紧集递减及速率下半连续性，连续缩窗的速率下确界趋于交集的下确界：若有限则取近似极小子列在紧集抽聚点，若交集速率为无穷，则任何有界速率子列均会矛盾。这给原闭集上界。

对于开集 $G$，任取 $x\in G\cap\mathcal V$ 且速率有限，选球 $B(x,\epsilon)\subset G$。充分大的 $N$ 时，$B_N\in B(x,\epsilon/2)$ 保证 $A_N\in G$，投影开集下界至少为 $-I_{\mathcal V}(x)$；取 $x$ 逼近下确界即可。若 $\dim\mathcal V=0$，全部观测均为余边界，$A_N=O(1/N)$ 一致趋零，此时速率在0为0、在别处为无穷，开闭集不等式由这项确定性界直接验证。故任意退化情形也得到原空间完整良好大偏差原理。

全空间速率的良好性也可直接核验：对每个有限 $M$，其下水平集等于 $\{x\in\mathcal V:I_{\mathcal V}(x)\le M\}$。后者在闭子空间 $\mathcal V$ 中紧，作为原空间的子集仍紧，且域外速率为无穷。因此提升后仍为良好速率函数。

## 习题

<div data-mb-exercise="ch177-ex01">

证明向量速率非负、凸下半连续且具有紧下水平集，解释为何定义域不必先假设闭性。

</div>

<div data-mb-exercise="ch177-ex02">

证明非退化压力的梯度像恰是 Legendre 定义域内部，说明强制目标的构造及内部速率 Hessian 的表达。

</div>

<div data-mb-exercise="ch177-ex03">

用紧闭集的局部倾斜覆盖推导完整多维大偏差上界，包括下确界无穷的情形。

</div>

<div data-mb-exercise="ch177-ex04">

证明内部斜率的反倾斜下界及任意有限速率边界点的凸内部逼近，推导全开集下界。

</div>

<div data-mb-exercise="ch177-ex05">

对固有退化子空间证明原全空间速率表达，并利用确定性投影误差将有效空间大偏差原理提升到原空间。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十七章)
