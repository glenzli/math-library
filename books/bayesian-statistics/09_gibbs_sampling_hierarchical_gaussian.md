# 第九章　层级正态模型的 Gibbs 抽样与相关性

在层级正态模型中，组间差异与各组均值的收缩程度都依赖未知的组间方差。若该方差只取有限个值，可以逐项计算后验；赋予连续先验时，则可利用共同中心和各组均值的条件正态分布实施 Gibbs 抽样。本章检验其后验不变性，并在二元正态例子中计算抽样自相关。

## 9.1 层级模型的连续方差先验

沿用[第六章](06_unknown_between_group_variance.md)的层级模型。各组读数均值记为 $z_j$，已知其观测方差 $v_j>0$，潜在真值为 $\theta_j$。令 $M\sim N(m_0,V_0)$，$T$ 独立于 $M$，取逆 Gamma 先验 $T\sim\mathrm{IG}(a,b)$，$a,b>0$；本书用密度
$$
g(t)=\frac{b^a}{\Gamma(a)}\,t^{-a-1} e^{-b/t},\qquad t>0.
$$
这个记号明确 $b$ 出现在 $b/t$；实际抽样可先取形状 $a$、率 $b$ 的 Gamma 变量，然后取倒数。给定 $M=m,T=t$，各 $\Theta_j$ 独立为 $N(m,t)$；给定 $\Theta$，读数独立为 $N(\Theta_j,v_j)$。后验是正规的，因为先验正规，且边际似然 $L(t;z)$ 正且统一有界（命题 6.2）。

**命题 9.1（完整条件分布）。** 在这个模型里，
$$
\begin{aligned}
\Theta_j\mid m,t,z &\sim N\!\left(r_j(z_j/v_j+m/t),r_j\right),
& r_j&=(v_j^{-1}+t^{-1})^{-1},\\
M\mid \theta,t,z &\sim N\!\left(s(m_0/V_0+\textstyle\sum_j\theta_j/t),s\right),
& s&=(V_0^{-1}+J/t)^{-1},\\
T\mid\theta,m,z &\sim\mathrm{IG}\!\left(a+\tfrac J2,\ b+\tfrac12\sum_j(\theta_j-m)^2\right).
\end{aligned}
$$
第一行的各分量在条件下独立。

**证明。** 第一行只保留后验密度里含 $\theta_j$ 的两个正态因子，指数关于 $\theta_j$ 配方后得到精度 $1/v_j+1/t$，线性项 $z_j/v_j+m/t$。不同 $j$ 的因子相乘而不混合。第二行只保留 $M$ 的先验和所有 $\Theta_j\mid M,T$ 因子，精度为 $1/V_0+J/t$，线性项为 $m_0/V_0+\sum_j\theta_j/t$。第三行保留逆 Gamma 先验和 $J$ 个方差为 $t$ 的正态因子；它们共同贡献 $t^{-J/2}\exp[-\sum_j(\theta_j-m)^2/(2t)]$，与先验相乘即得所得形状和率参数（这里的率指倒数的 Gamma）。 $\square$

## 9.2 Gibbs 更新的后验不变性

给定初始 $(\theta,m,t)$、$t>0$，取一种固定顺序，例如先抽 $\Theta$，再用新的 $\Theta$ 抽 $M$，最后用新的 $\Theta,M$ 抽 $T$。每一步只重抽一个块，称为 Gibbs 更新；这里的“一轮”指三个块各更新一次。后续块使用本轮刚得到的值，不是三块同时用上一轮的值重新抽取。

**命题 9.2（逐块更新保持联合分布）。** 若完整后验为 $\pi(du,dv)=\pi_V(dv)\pi(du\mid v)$，保留 $v$ 并从 $\pi(du'\mid v)$ 重抽 $u$ 的转移保持 $\pi$ 不变。每个块都这样更新的固定次序的复合转移也保持 $\pi$。

**证明。** 若旧状态已按 $\pi$ 分布，$v$ 的边缘为 $\pi_V$，而新抽的 $u'$ 给定 $v$ 恰有正确的条件分布，故新状态的联合分布仍是 $\pi_V(dv)\pi(du'\mid v)$。对每一块重复这个论证便得到整轮的不变性。 $\square$

不变性只回答“若已经在后验上，下一步还在不在”，没有同时证明从某个坏起点出发会多快接近后验，也不把输出变成独立样本。Gibbs 用于边缘后验的经典讨论见 [Gelfand 与 Smith](https://www.tandfonline.com/doi/abs/10.1080/01621459.1990.10476213)。

## 9.3 二元高斯 Gibbs 链的自相关

取联合目标 $(X,Y)$ 的两个边缘均为 $N(0,1)$，相关系数 $\rho\in(-1,1)$。一轮先用 $X_k$ 抽 $Y_{k+1}$，再用 $Y_{k+1}$ 抽 $X_{k+1}$，可写为
$$
Y_{k+1}=\rho X_k+\sqrt{1-\rho^2}\,\varepsilon_{k+1},\qquad
X_{k+1}=\rho Y_{k+1}+\sqrt{1-\rho^2}\,\eta_{k+1},
$$
其中新引入的标准正态噪声彼此和过去都独立。

**命题 9.3（二元 Gibbs 的边缘记忆）。** $X$ 的递推为 $X_{k+1}=\rho^2 X_k+\sqrt{1-\rho^4}\,\zeta_{k+1}$，其中 $\zeta_{k+1}$ 是独立标准正态创新。若从平稳分布开始，则 $\operatorname{Corr}(X_k,X_{k+j})=\rho^{2j}$。若 $X_0=x$ 固定，则 $X_k\sim N(\rho^{2k}x,1-\rho^{4k})$（$k=0$ 为退化情形）。

**证明。** 代入第一步，合并的创新为 $\sqrt{1-\rho^2}(\rho\varepsilon_{k+1}+\eta_{k+1})$，其方差是 $(1-\rho^2)(1+\rho^2)=1-\rho^4$。将递推展开，给定初值的均值、方差分别来自初值传播和新噪声的几何级数。平稳时往后 $j$ 步，新的创新与 $X_k$ 独立，所以积协方差剩下 $\rho^{2j}\operatorname{Var}(X_k)$；平稳方差为 $1$。 $\square$

当 $|\rho|$ 接近 $1$ 时，两步都使用了正确条件，样本却要很久才摆脱上一轮的影响。这个例子提示：能把强相关参数合并抽，或者把易积分的参数先消去时，应当考虑这样做；不能仅凭迭代次数来衡量获得了多少独立信息。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 取 $J=2,v_j=1,z=(1,-1),m_0=0,V_0=1,a=2,b=1$。分别求：（一）给定 $m=0,t=2$ 的 $\Theta$ 条件分布；（二）给定 $\theta=(1,-2),t=2$ 的 $M$ 条件分布；（三）给定 $\theta=(1,-2),m=0$ 的 $T$ 条件分布。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 对命题 9.3 的平稳链取 $\rho=3/5$，求 $X$ 的相邻相关系数和 $N\operatorname{Var}(N^{-1}\sum_{k=1}^N X_k)$ 的极限。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 在二元高斯例中取 $\rho=1/2,X_0=2$。求 $X_k$ 的分布，给出 $k=2$ 时的数值参数，说明混合并不是“一轮完成”。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 如果 $T=t$ 已知，根据第五章写一个不需要 Gibbs 轮换、每次直接给出独立 $(M,\Theta)$ 后验样本的两阶段办法，并解释为何不能将未知的 $T$ 随便代成一个固定值。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 对二元高斯的固定顺序 Gibbs 链，从平稳开始且 $0<|\rho|<1$。比较 $\operatorname{Cov}(X_k,Y_{k+1})$ 和 $\operatorname{Cov}(Y_k,X_{k+1})$。说明联合链即使不变，也不一定可逆。

</div>
