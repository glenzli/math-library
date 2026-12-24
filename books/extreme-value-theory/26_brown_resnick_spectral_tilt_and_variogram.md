# 第二十六章　用高斯差分刻画空间极端，为什么极大值还能平移

设想一场很强的降雨，在一个地点的峰值由一次天气过程占据，邻近地点的峰值却可能取自另一次天气过程。想描写它们联合达到的高处，只给每对地点一个相关数还不够，还要保证任意多个地点的分布能放在同一张图上。本章用带高斯形状的 Poisson 权重生成每一次候选过程。形状从一个坐标原点出发，但对整片空间只取其极大值后，分布不再偏爱那个原点。

## 26.1 对每次可能的强事件，给它一个正形状

令 $W(t)$（$t\in\mathbb R^k$）为中心高斯场，$W(0)=0$，有平稳增量。用 $\gamma(t-s)=\operatorname{Var}(W(t)-W(s))$ 记增量方差（本章不除以二），并设
$$
Y(t)=\exp[W(t)-\tfrac12\operatorname{Var}(W(t))].
$$
于是每个位置 $Y(t)>0$ 且 $\mathbb EY(t)=1$。取 $(U_i)$ 为 $(0,\infty)$ 上强度 $u^{-2}du$ 的 Poisson 点，独立给每一点配一份 $Y$ 的副本 $Y_i$。定义 $Z(t)=\sup_i U_iY_i(t)$。以下讨论所有有限个地点的联合分布，不要求路径连续。

**命题 26.1（极大值的 Poisson 空集公式）。** 对有限地点 $t_1,\ldots,t_d$ 及正阈值 $x_j$，
$$
\Pr(Z(t_j)\le x_j,\ 1\le j\le d)=e^{-V(x)},\qquad
V(x)=\mathbb E\max_j\frac{Y(t_j)}{x_j}.
$$
特别地，每点为单位 Fréchet 律 $\Pr(Z(t)\le x)=e^{-1/x}$，且 $V$ 具有负一次齐次性。

**证明。** 任何一个标记的形状 $Y$ 会违背阈值，当且仅当其权 $u>1/\max_j[Y(t_j)/x_j]$。对强度 $u^{-2}du$ 积这一区间，得 $\max_j[Y(t_j)/x_j]$。再对标记求平均，得到违例点数的平均。它有限，因为最大值不超过各项之和，而各谱均值为一。Poisson 空集的概率于是给公式；单点和齐次性直接可见。 $\square$

齐次性说明若取 $n$ 个独立的同类极大过程再逐点取最大、最后除以 $n$，联合律仍不变。这是空间模型的极大稳定性，不是说同一过程的各个地点独立。

## 26.2 借一个新地点的谱值加权，原点就可以换掉

**定理 26.2（高斯重标的平稳性）。** 上述 $Z$ 的有限维分布平移不变，只通过增量方差 $\gamma(t_i-t_j)$ 依赖各地点。任取锚点 $s$，以 $Y(s)$ 为密度改用概率 $\mathsf Q_s$。在 $\mathsf Q_s$ 下，
$$
\log\!\frac{Y(t_j)}{Y(s)}
$$
构成高斯向量，均值为 $-\gamma(t_j-s)/2$，协方差的 $i,j$ 元为
$$
\frac{\gamma(t_i-s)+\gamma(t_j-s)-\gamma(t_i-t_j)}2.
$$

**证明。** $\mathbb E Y(s)=1$ 保证这是真正的概率。按高斯指数矩，乘以 $e^{W(s)-\operatorname{Var}(W(s))/2}$，会让任意高斯向量的均值增加其与 $W(s)$ 的协方差，协方差不变；这一点可把指数和联合矩母函数的线性项核对。对差值 $W(t)-W(s)$，再扣去 $\tfrac12[\operatorname{Var}(W(t))-\operatorname{Var}(W(s))]$，新的均值恰为 $-\tfrac12\operatorname{Var}(W(t)-W(s))$。协方差由两差值的平方差恒等式给出。最后将指数函数写为
$$
V(x)=\mathbb E_{\mathsf Q_s}\max_j\frac{Y(t_j)/Y(s)}{x_j}.
$$
若把锚点和全部地点同时平移，上一组高斯均值与协方差保持不变，于是指数函数保持不变。 $\square$

若从增量方差开始建模，可以先检查候选对称函数 $\gamma$ 是否条件负定：$\gamma(0)=0$，且对任意有限个 $t_i$ 和 $\sum_i c_i=0$，有 $\sum_{i,j}c_ic_j\gamma(t_i-t_j)\le0$。这是可行性限制，不是只要每个距离非负就行。必要性来自该和恰等于 $-2\operatorname{Var}(\sum_i c_i W(t_i))$。反之，把锚点零加到表里，并给它配系数 $-\sum_i c_i$，上述不等式说明以零为锚点的协方差矩阵正半定。这样可为每个有限地点集定义相容的中心高斯律，再由这些有限律构成高斯场。更一般的模型性质见 [Kabluchko、Schlather 与 de Haan 的原论文](https://doi.org/10.1214/09-AOP455)。

## 26.3 两个地点时，极值联系退化为一个参数

令 $g=\gamma(t-s)>0$。对 $\max(Y(s)/x,Y(t)/y)$ 分析哪一项较大，对第一项用 $\mathsf Q_s$、第二项用 $\mathsf Q_t$，分别得到
$$
V(x,y)=\frac1x\Phi\!\left(\frac{\sqrt g}{2}+
                             \frac{\log(y/x)}{\sqrt g}\right)
       +\frac1y\Phi\!\left(\frac{\sqrt g}{2}+
                             \frac{\log(x/y)}{\sqrt g}\right).
$$
例如第一项的条件是 $\log(Y(t)/Y(s))\le\log(y/x)$，而倾斜后它的均值为 $-g/2$、方差为 $g$。令 $x=e^u,y=e^v$，就得到[第十七章](17_husler_reiss_near_unit_correlations.md)的 Hüsler–Reiss 参数 $\lambda=\sqrt g/2$。如果 $g=0$，谱比恒为一，两个地点同步；若考察 $g\to\infty$，固定阈值下两项分别趋 $1/x,1/y$，联合极限独立。等阈值的极端系数为 $\theta(g)=2\Phi(\sqrt g/2)$，由联合分布在阈值 $x\to\infty$ 处的一阶展开，尾依赖系数为 $2-\theta(g)$。所以位置越远并不自动意味着极端越独立，真正起作用的是其增量方差有无长到足够大。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 从命题 26.1 证明极大稳定性，并求单个地点的中位数。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 取两侧布朗运动乘 $\sigma>0$ 为高斯场。写出距离 $h$ 的两个地点的 $\gamma$、极端系数和尾依赖系数，并求 $h\downarrow0$ 时极端系数超过一的首项。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 取 $W(t)=t^\top G$，其中 $G$ 是 $d$ 维标准高斯。核对其增量方差并证明由它构造的模型中，两点距离趋向无穷时二元律趋于独立，尽管原 $W$ 只用有限个高斯坐标。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 某三点拟合分别得到增量方差 $\gamma_{12}=1,\ \gamma_{13}=1,\ \gamma_{23}=9$。证明不存在一个高斯向量能够同时具有这三个差值方差。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 两个地点的增量方差趋零，固定正阈值 $x\ne y$。直接用两个正态分布函数的极限核对二元指数函数，不可只代入等阈值公式。

</div>
