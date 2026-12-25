# 第三十四章　角谱的大角阶尾部，怎样决定天空随机场在小角度上的起伏

第三十二章先限制了球谐展开的最大角阶，讨论单次天空实现的功率涨落。现在放开这个截断：当角阶越来越大时，各向同性高斯场何时有有限方差？两个靠近的方向上的场值究竟有多相似？关键是角谱的高阶衰减和 Legendre 多项式近端点的变化。我们在数学理想模型中建立一个从无限角谱到增量方差的精确尺度关系，不将有限仪器分辨率混入随机场的本征正则性。

## 34.1 无限球谐级数如何定义随机场

设 $Y_{\ell m}$ 是第三十二章的实正交归一球谐基，角阶 $\ell\ge0$、$-\ell\le m\le\ell$。球面面积测度总质量 $4\pi$，角阶 $\ell$ 的 Laplace–Beltrami 本征值为 $\ell(\ell+1)$（采用负 Laplace 算子）。球谐加法公式为
$$
 \sum_{m=-\ell}^{\ell}Y_{\ell m}(\boldsymbol n)Y_{\ell m}(\boldsymbol n')
 =\frac{2\ell+1}{4\pi}P_\ell(\boldsymbol n\cdot\boldsymbol n'),
 \tag{34.1}
$$
其中 $P_\ell$ 是满足 $P_\ell(1)=1$ 的 Legendre 多项式。这个公式可从球谐本征空间在旋转下不变、其投影核只依赖两个方向的内积推出：固定 $\boldsymbol n'$ 时核为轴对称的 $\ell$ 阶球谐，故为 $P_\ell(\boldsymbol n\cdot\boldsymbol n')$ 的倍数；对角线常数由积分等于该空间维数 $2\ell+1$ 确定。

设 $C_\ell\ge0$ 且
$$
 M=\sum_{\ell=0}^\infty(2\ell+1)C_\ell<\infty .
 \tag{34.2}
$$
取独立标准正态变量 $Z_{\ell m}$，定义部分和
$X_L(\boldsymbol n)=\sum_{\ell=0}^L\sum_m\sqrt{C_\ell}Z_{\ell m}Y_{\ell m}(\boldsymbol n)$。

**命题 34.1（有限方差场与协方差）。** 在概率空间和球面面积测度的乘积 $L^2$ 空间中，部分和收敛；对每个固定方向也在概率意义的 $L^2$ 中收敛，并以这些点值定义零均值高斯场。其协方差只依赖于球面距离 $\theta=\arccos(\boldsymbol n\cdot\boldsymbol n')$：
$$
 K(\theta)=\mathbb E[X(\boldsymbol n)X(\boldsymbol n')]
 =\frac1{4\pi}\sum_{\ell\ge0}(2\ell+1)C_\ell P_\ell(\cos\theta).
 \tag{34.3}
$$

**证明。** 部分和尾的平方期望在乘积空间积分后恰为 $\sum_{\ell>L}(2\ell+1)C_\ell$（截断到更高阶时只取相应有限尾）。对固定方向，由 (34.1) 的对角线公式，该尾的点值方差为上述尾量除以 $4\pi$，均趋零且不依赖方向。故所述两种 $L^2$ 极限存在。任意有限个方向的所成向量是高斯向量在 $L^2$ 中的极限，仍为高斯（任意实线性组合的特征函数由相应收敛的方差确定）。独立系数与 (34.1) 给出协方差式；由加法公式和 Cauchy 不等式，$|P_\ell(\cos\theta)|\le1$，结合 (34.2) 保证级数绝对一致收敛，$K$ 连续。该点值场的所有有限维高斯分布因此在旋转下不变。证毕。

若 (34.2) 发散，则这种未缩放部分和在每个固定方向的方差都发散，不能以点值均方收敛方式构造同一场。其他广义随机场解释另需说明，不能直接将发散式当成有限方差协方差。

## 34.2 Legendre 核怎样在近端点变化

定义增量方差（有的文献将其一半称为半变差）
$$
 D(\theta)=\mathbb E[(X(\boldsymbol n)-X(\boldsymbol n'))^2]
 =\frac1{2\pi}\sum_{\ell\ge1}(2\ell+1)C_\ell
                   [1-P_\ell(\cos\theta)].
 \tag{34.4}
$$
零阶模式在差中完全抵消。所有括号非负，便于估计而不必担心不同角阶的抵消。

**引理 34.2（端点界）。** 对整数 $\ell\ge1$、$0\le\theta\le1$，有
$$
 0\le1-P_\ell(\cos\theta)\le\min(2,\ell^2\theta^2/2).
 \tag{34.5}
$$
若再有 $\ell\theta\le1/2$，则 $1-P_\ell(\cos\theta)\ge c\ell^2\theta^2$，其中 $c>0$ 可取绝对常数。

**证明。** 已由 (34.1) 得 $|P_\ell(t)|\le1$ 对 $t\in[-1,1]$。用区间 $[-1,1]$ 上多项式的经典 Markov 不等式（次数 $n$ 给 $\|p'\|_\infty\le n^2\|p\|_\infty$），得 $\|P_\ell'\|_\infty\le\ell^2$，再次应用得 $\|P_\ell''\|_\infty\le\ell^4$（一次多项式的二阶导数为零亦满足）。对 $P_\ell$ 的微分方程
$(1-t^2)P_\ell''-2tP_\ell'+\ell(\ell+1)P_\ell=0$ 在 $t=1$ 取值，得 $P_\ell'(1)=\ell(\ell+1)/2$。故由 Taylor 公式，令 $u=1-\cos\theta$，
$$
 1-P_\ell(1-u)\ge\ell(\ell+1)u/2-\ell^4u^2/2 .
$$
若 $\ell\theta\le1/2$，则 $\ell^2 u\le\ell^2\theta^2/2\le1/8$，所以右边至少为 $(7/16)\ell^2 u$。而 $u\ge 2\theta^2/\pi^2$（用 $\sin(\theta/2)$ 的弦下界），得所需下界。上界由一阶导数界与 $u\le\theta^2/2$、以及 $|P_\ell|\le1$ 得。证毕。

## 34.3 高角阶尾部的幂律、临界对数与平方律

写 $f(\theta)\asymp g(\theta)$ 当 $\theta\downarrow0$ 表示存在正的常数 $a,b$，使足够小的 $\theta$ 上有 $ag(\theta)\le f(\theta)\le bg(\theta)$。

**定理 34.3（增量方差临界指数）。** 假设存在 $\beta>2$ 和常数 $a,b>0$ 使充分大的 $\ell$ 满足 $a\ell^{-\beta}\le C_\ell\le b\ell^{-\beta}$，则
$$
 D(\theta)\asymp
 \begin{cases}
 \theta^{\beta-2}, & 2<\beta<4,\\
 \theta^2\log(1/\theta), & \beta=4,\\
 \theta^2, & \beta>4.
 \end{cases}
 \tag{34.6}
$$

**证明。** 首先条件保证 (34.2)。一般有限个低阶的贡献为 $O(\theta^2)$。把高阶和式在 $L=\lfloor1/\theta\rfloor$ 处分开，由 (34.5) 得上界至多常数乘以
$$
 \theta^2\sum_{\ell\le L}\ell^{3-\beta}
                  +\sum_{\ell>L}\ell^{1-\beta}.
 \tag{34.7}
$$
后一个和式为 $O(L^{2-\beta})$（用积分比较），第一个和式的求和部分在 $\beta<4$ 时是 $O(L^{4-\beta})$，在 $\beta=4$ 时是 $O(\log L)$，在 $\beta>4$ 时有界。因此三种上界如 (34.6)。为得下界，只保留充分大的固定角阶起、终点为 $\lfloor 1/(2\theta)\rfloor$ 的那段非负项。引理 34.2 给下界为正比于 $\theta^2$ 的 $\sum \ell^{3-\beta}$。这在 $2<\beta<4$ 和 $\beta=4$ 时分别与相应的幂及对数同阶；在 $\beta>4$ 时至少可保留一项固定正贡献。结合上界，得结论。证毕。

**命题 34.4（较光滑情形的精确系数）。** 若 $\sum_{\ell\ge1}(2\ell+1)C_\ell\ell(\ell+1)<\infty$，则
$$
 \lim_{\theta\downarrow0}\frac{D(\theta)}{\theta^2}
 =\frac1{8\pi}\sum_{\ell\ge1}(2\ell+1)C_\ell\ell(\ell+1).
 \tag{34.8}
$$

**证明。** 固定 $\ell$ 时，$1-P_\ell(\cos\theta)\sim\ell(\ell+1)\theta^2/4$，由引理 34.2 中计算的端点导数得到。上界 (34.5) 除以 $\theta^2$ 后提供可和支配，故由支配收敛在 (34.4) 中逐项取极限，得到 (34.8)。证毕。

这意味着即使总方差已有限，角谱尾部仍可能主导两点增量；只有当高角阶平方加权的和式也有限时，小角度增量才满足简单的平方律。下一章将进一步区分均方导数、样本路径 Hölder 正则性与 Sobolev 正则性。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 设 $C_0=0,C_\ell=\ell^{-3}$（$\ell\ge1$）。证明方差有限并求小角度的增量方差阶数。若在此基础上加入任意有限的 $C_0$，这两个结论分别有何变化？

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 设只有 $\ell=1$ 阶的功率 $C_1=A>0$（其他为零）。用 $P_1(t)=t$ 求 $K(\theta),D(\theta)$，再核对 (34.8) 的系数。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 若角谱满足 $C_\ell\asymp \ell^{-4}$（大角阶），使用 (34.6) 证明 $D(\theta)/\theta^2\to\infty$，但 $D(\theta)\to0$。说明这与有限方差连续协方差不矛盾。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 设 $C_\ell=0$ 对所有奇数阶 $\ell$ 成立。证明在对跖点 $\boldsymbol n,-\boldsymbol n$ 的增量方差为零。若 $C_\ell$ 只支持奇数阶且方差有限，两点的协方差是多少？

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 对 $C_\ell\asymp\ell^{-\beta}$，$\beta>2$，用 (34.1) 求截断到 $L$ 后固定方向的均方误差阶数，并指出它与方向无关的原因。

</div>
