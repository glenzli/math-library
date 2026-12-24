# 第二十九章　共同随机趋势怎样在协整差中消失

让两支传感器同时测量一个缓慢漂移的环境。看每支传感器自己的读数，上一周偏高并不保证下一周能回到原来的零点；可如果二者跟着同一个环境变化，只要按正确比例相减，差值仍然可以围绕固定水平波动。这和相关系数高不是一回事：要相消的是每次新冲击留下的长期分量，而不只是样本中某些已发生的涨跌。本章先从增长率分辨哪些方向在漂，再把「读数偏离后往回调」写成一个完整的向量系统。

## 29.1　长期增长只占据一部分方向

设 $X_t\in\mathbb R^p$，且在整数 $t\ge0$ 有
$$
X_t=C S_t+V_t,\qquad
S_t=\sum_{j=1}^t\varepsilon_j .
\tag{29.1}
$$
这里 $C$ 为满列秩的 $p\times r$ 实矩阵，$0<r<p$；$\varepsilon_j\in\mathbb R^r$ 独立同分布、均值零、协方差 $\Omega$ 正定；$V_t$ 是具有有限二阶矩的弱平稳向量序列。这里只要求 $V_t$ 本身弱平稳，不要求它与创新独立。称使 $\beta^{\mathsf T}X_t$ 弱平稳的实列向量 $\beta$ 为协整方向，讨论其线性空间时也包括零向量。常见的 $I(1)$ 系统还要求各非平稳坐标的一阶差分平稳；若要从 (29.1) 得到差分联合弱平稳，可另要求 $(\varepsilon_t,V_t)$ 联合弱平稳。以下增长判据不需这个附加条件。

**定理 29.1（共同趋势的秩与协整空间）。** 对模型 (29.1)，有矩阵极限
$$
\frac1t\operatorname{Cov}(X_t)\longrightarrow C\Omega C^{\mathsf T}.
\tag{29.2}
$$
该极限的秩为 $r$，协整空间恰为 $\ker C^{\mathsf T}$，维数为 $p-r$。对固定起点 $t$，$\operatorname{Cov}(X_{t+h}-X_t)/h$ 有相同极限；只要 $V_t$ 的二阶矩有统一上界，后一个极限的误差界可取为对 $t$ 一致。

**证明。** $\operatorname{Cov}(CS_t)=tC\Omega C^{\mathsf T}$。$V_t$ 的方差矩阵各项有界；任一单位向量对中的混合协方差由 Cauchy–Schwarz 控制为 $O(\sqrt t)$。因此除以 $t$ 后只剩首项。若 $C^{\mathsf T}\beta=0$，$\beta^{\mathsf T}X_t$ 就等于固定的平稳组合 $\beta^{\mathsf T}V_t$。反过来，若 $C^{\mathsf T}\beta\ne0$，(29.2) 给 $\operatorname{Var}(\beta^{\mathsf T}X_t)/t\to \beta^{\mathsf T}C\Omega C^{\mathsf T}\beta>0$，排除弱平稳。因为 $\Omega$ 正定，矩阵核恰为 $\ker C^{\mathsf T}$；由 $C$ 满列秩得秩与维数。对长差分用同一估计：$C(S_{t+h}-S_t)$ 的方差为 $h C\Omega C^{\mathsf T}$，而 $V_{t+h}-V_t$ 的方差一致有界，从而混合项为 $O(\sqrt h)$，不依赖于 $t$。

即便两组读数的日变化协方差满秩，长时段差分的每单位时间协方差也可以降秩：第一种量包括当日与昨日的测量噪声，第二种量把中途的噪声差望远镜般消掉了。反之，某个有限样本的水平相关系数很高，并不能替代 (29.2) 中的秩结构。

## 29.2　误差修正沿着特定方向回去

设 $\alpha,\beta$ 为实 $p\times k$ 矩阵，$0<k<p$，给定动态模型
$$
\Delta X_t=\alpha\beta^{\mathsf T}X_{t-1}+\eta_t,\qquad
M=I_k+\beta^{\mathsf T}\alpha .
\tag{29.3}
$$
$\eta_t$ 为定义在整数时刻上的独立同分布创新，均值零、协方差 $\Sigma$ 正定。设 $\rho(M)<1$。矩阵 $\beta$ 的各列描述哪些组合应回到平稳水平；$\alpha$ 的各列描述水平偏离后各坐标怎么调整，并不要求向着正交方向回去。

**定理 29.2（永久投影与平稳误差）。** 令 $K=\beta^{\mathsf T}\alpha$，
$$
D=\alpha K^{-1},\qquad P=I_p-D\beta^{\mathsf T}.
\tag{29.4}
$$
取 $Z_0=\sum_{j\ge0}M^j\beta^{\mathsf T}\eta_{-j}$，初值为 $X_0=DZ_0$。则
$$
\begin{split}
Z_t&=\beta^{\mathsf T}X_t=M Z_{t-1}+\beta^{\mathsf T}\eta_t,\\
X_t&=P\sum_{j=1}^t\eta_j+DZ_t .
\end{split}
\tag{29.5}
$$
$Z_t$ 平稳，$P$ 是到 $\ker\beta^{\mathsf T}$ 上的斜投影，其核为 $\operatorname{im}\alpha$。协整空间恰为 $\operatorname{im}\beta$，永久冲击协方差为 $P\Sigma P^{\mathsf T}$，秩为 $p-k$。

**证明。** 因 $\rho(M)<1$，$1$ 不是 $M$ 的本征值，故 $K=M-I_k$ 可逆，$\alpha,\beta$ 各自满列秩。$\beta^{\mathsf T}D=I_k$ 直接给 $P^2=P$、$\beta^{\mathsf T}P=0$、$P\alpha=0$，且 $P$ 对 $\ker\beta^{\mathsf T}$ 的向量作用为恒等。$Px=0$ 等价于 $x=D\beta^{\mathsf T}x$，它的解空间正是 $\operatorname{im}D=\operatorname{im}\alpha$。从 (29.3) 左乘 $\beta^{\mathsf T}$ 得 $Z$ 的递推；左乘 $P$ 得 $PX_t-PX_{t-1}=P\eta_t$。把 $X_t=PX_t+D Z_t$ 拼回去，且 $PX_0=0$，便得分解。

$\rho(M)<1$ 使 $\|M^j\|$ 以某个几何界趋零，因此两边无穷创新上的级数 $Z_t=\sum_{j\ge0}M^j\beta^{\mathsf T}\eta_{t-j}$ 在 $L^2$ 收敛。独立创新在时移后仍同联合律，故该级数的有限维分布时移不变。对任意列向量 $\gamma$，其永久冲击方差是 $\gamma^{\mathsf T}P\Sigma P^{\mathsf T}\gamma$，仅当 $P^{\mathsf T}\gamma=0$ 才为零。由 $\ker P^{\mathsf T}=(\operatorname{im}P)^\perp=\operatorname{im}\beta$，加上定理 29.1 证明中的增长估计（无需独立性），得到协整空间与秩。

这里初始的平稳误差只为简化陈述。若 $Z_0$ 换成其他有限二阶矩初值、后续用同一批创新，则两幅误差路径的差在第 $t$ 时刻正好是 $M^t$ 乘初始误差之差，而不是一个新的随机游走分量。另一个可见区别是水平转移矩阵 $I_p+\alpha\beta^{\mathsf T}$ 在 $\ker\beta^{\mathsf T}$ 上为恒等，而在 $\operatorname{im}\alpha$ 上满足 $(I_p+\alpha\beta^{\mathsf T})\alpha=\alpha M$，所以单位根方向和稳定方向的数目都由分解解释。

## 29.3　两个传感器各退一步

例如取
$$
\beta=\begin{pmatrix}1\\-1\end{pmatrix},\quad
\alpha=\begin{pmatrix}-1/4\\1/2\end{pmatrix},\quad
\Sigma=I_2 .
$$
误差 $Z_t=X_{t,1}-X_{t,2}$ 的自回归系数为 $1-1/4-1/2=1/4$。当传感器一读得过高，下一时刻它往下调，传感器二同时往上调；并不是两支都退同样多。投影为
$$
P=\begin{pmatrix}2/3&1/3\\2/3&1/3\end{pmatrix}.
$$
两个读数最终共同继承的每步随机趋势冲击是 $(2\eta_{t,1}+\eta_{t,2})/3$，方差 $5/9$；它们的差则由稳定的误差方程吸收。真正待估的往往是差的系数，而仪器本身不停漂：[下一章](30_cointegrating_regression_and_endogeneity.md)从可完全算清的模型开始，说明这个回归为何比较快、又为什么「估得快」不等于「检验没问题」。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 令 $S_t$ 为一维单位方差创新的随机游走，$X_t=(S_t+u_t,\,2S_t+v_t,\,-S_t+w_t)^{\mathsf T}$，其中三个噪声都是方差一且相互独立的白噪声，与 $S$ 也独立。求两个线性独立的协整方向，并计算 $X_{t,2}-X_{t,1}$ 的方差。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 在正文的两传感器误差修正例里，求平稳差值的方差与一阶自协方差；再求长差的协方差矩阵除以时间后的极限。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 用任意可逆的 $k\times k$ 矩阵 $L$ 作 $\tilde\beta=\beta L,\ \tilde\alpha=\alpha L^{-\mathsf T}$。证明水平递推、协整空间与永久投影都不变，并给出新旧误差矩阵 $M$ 的关系。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 取 $\beta=(1,-1)^{\mathsf T}$、$\alpha=(1,-1)^{\mathsf T}/4$，创新协方差为 $I_2$。从 $X_0=0$ 出发求误差轴的一步系数及第 $t$ 步的方差。$\alpha\beta^{\mathsf T}$ 的秩与正文相同，为什么不能由此判定协整？

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 令 $X_t=(S_t+U_t,S_t+V_t)^{\mathsf T}$，三个序列的创新或白噪声相互独立、方差皆为一，$S_t$ 为累加后的随机游走。比较 $\operatorname{Cov}(\Delta X_t)$ 与 $\lim_{h\to\infty}h^{-1}\operatorname{Cov}(X_{t+h}-X_t)$ 并求秩。哪个能识别共同趋势的数目？

</div>

## 继续阅读

Robert F. Engle 与 Clive W. J. Granger，[Co-integration and Error Correction: Representation, Estimation, and Testing](https://doi.org/10.2307/1913236)，1987。本文研究协整与误差修正的一般表述；本章用单阶向量模型把永久与暂时两部分显式分开。
