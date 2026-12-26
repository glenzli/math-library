# 第七十六章　矩阵阶数固定、乘积越来越长：特征值的对数增长率

上一章固定因子个数而增加矩阵阶数，得到一个幂律圆盘。反过来固定矩阵阶数、不断加入独立因子时，最适合观测的是模的对数除以乘积长度。独立 Gamma 半径表征把这些对数化成独立随机和，从而可求每个按模排列的特征值的指数增长率、相邻指数差、以及联合高斯波动。特别是从每一长度的分布等式出发，仍能得到原始矩阵序列上的几乎必然结论，但需要额外的可求和概率界。

## 76.1　Gamma 对数的均值和方差

定义 Gamma 函数及其对数导数
$$
\Gamma(x)=\int_0^\infty u^{x-1}e^{-u}du,\qquad
\psi(x)=(\log\Gamma)'(x),\qquad \psi_1(x)=\psi'(x),\quad x>0.
$$

**引理 76.1（对数 Gamma 的矩与递推）。** 若 $G\sim\operatorname{Gamma}(k,1)$，其中 $k>0$，则
$$
\mathbb E\log G=\psi(k),\quad \operatorname{Var}(\log G)=\psi_1(k)>0,\quad
\mathbb E e^{t\log G}=\frac{\Gamma(k+t)}{\Gamma(k)}\quad(t>-k).
\tag{76.1}
$$
并且 $\psi(k+1)-\psi(k)=1/k$，$\psi_1(k+1)-\psi_1(k)=-1/k^2$。

**证明。** 直接积分 $G^t$ 得矩生成函数，且 $t>-k$ 为零附近可积的精确条件。对 $t$ 在零附近求导时，乘上任意固定阶对数幂仍可由在零端指数稍减的幂及无穷端指数衰减控制，故可在积分号内求导。令 $K(t)=\log\Gamma(k+t)-\log\Gamma(k)$，则 $K'(0)$、$K''(0)$ 分别为对数变量均值和方差；该变量非退化，故方差严格正。对 Gamma 递推 $\Gamma(x+1)=x\Gamma(x)$ 取对数并求一、二次导，得所述递推。证毕。

## 76.2　有限阶排序与长期增长率

固定 $n\ge1$，在同一概率空间上取独立的无穷序列标准复 Ginibre 矩阵 $A_1,A_2,\ldots$，令 $P_d=A_d\cdots A_1$。其特征值均非零几乎必然（所有因子可逆是可数个概率一事件的交集）。将模按非减顺序排列，记 $\mathcal R_{1,d}\le\cdots\le\mathcal R_{n,d}$。每个 $d$，定理 75.1 表明
$$
\left\{\frac{\log|z_j(P_d)|}{d}:1\le j\le n\right\}
\stackrel d=
\{X_{1,d},\ldots,X_{n,d}\},
\qquad
X_{k,d}=\frac1{2d}\sum_{a=1}^d\log G_{a,k},
\tag{76.2}
$$
其中各 $a,k$ 的 Gamma 变量相互独立，形状为 $k$、率为一。这里的等式只直接比较每个固定长度 $d$ 的分布，而没有断言随长度变化的矩阵特征值路径就是 Gamma 和路径。

**定理 76.2（固定阶数的特征值模指数）。** 对 $k=1,\ldots,n$，在原始矩阵乘积序列上同时有
$$
\frac{\log\mathcal R_{k,d}}{d}\longrightarrow\frac12\psi(k)
\quad\text{几乎必然}.
\tag{76.3}
$$

**证明。** 先对单个形状 $k$ 的 Gamma 对数建立指数尾界。令 $\mu_k=\psi(k)$，由 (76.1) 知中心化变量的对数矩生成函数 $J_k(t)=\log\Gamma(k+t)-\log\Gamma(k)-t\mu_k$ 在零两侧可微且 $J_k(0)=J_k'(0)=0$。对任意 $\varepsilon>0$，选择充分小的正 $t$，使 $J_k(t)<\varepsilon t$、$J_k(-t)<\varepsilon t$ 且 $t<k$。指数 Markov 界由此给
$$
\Pr\left(|X_{k,d}-\mu_k/2|>\varepsilon\right)
\le e^{d(J_k(t)-2\varepsilon t)}+e^{d(J_k(-t)-2\varepsilon t)}
\le2e^{-d\varepsilon t}.
$$
若 $n>1$，设 $g=\min_{k<n}(\psi(k+1)-\psi(k))/2>0$；$n=1$ 时可取任意 $g>0$。对于给定误差 $\eta>0$，选 $\varepsilon<\min(\eta,g/2)$。在所有 $X_{k,d}$ 均距其中心不超过 $\varepsilon$ 的事件上，独立表示里的变量按 $k$ 已严格递增（$n=1$ 无排序问题），且已排列的变量与其对应中心误差不超过 $\eta$。依 (76.2)，实际已排序的特征值对数偏离相应中心的概率至多 $\sum_k 2e^{-d\varepsilon t_k}$，对 $d$ 可求和。第一 Borel–Cantelli 引理直接在矩阵序列上应用，不需要不同长度事件独立。取可数误差 $\eta\downarrow0$，得到同时的几乎必然收敛。证毕。

由递推，两个相邻指数之差为 $1/(2k)$。即使开始时谱模不一定分离，长期乘积的相邻排序之比具有严格正的指数增长率。

## 76.3　排序后的联合高斯波动

**定理 76.3（特征值对数指数的联合中心极限）。** 在固定 $n$ 下，
$$
\left(\frac{\log\mathcal R_{k,d}-d\psi(k)/2}{\sqrt d}\right)_{k=1}^n
\Rightarrow (Z_k)_{k=1}^n,
\tag{76.4}
$$
其中 $Z_k$ 为独立中心正态变量，方差 $\psi_1(k)/4$。

**证明。** 在 (76.2) 的独立表示中，对每个 $k$，$\log G_{a,k}$ 关于 $a$ 独立同分布，由引理 76.1 有有限均值和方差，故普通中心极限给 $\sqrt d(X_{k,d}-\psi(k)/2)\Rightarrow N(0,\psi_1(k)/4)$。对不同 $k$ 这些统计量独立，联合特征函数为各因子乘积，因此得到联合独立正态极限。定理 76.2 证明中排序错误的事件概率趋零（取小于相邻间距一半的固定误差）。在其余事件，排序不改变任何统计量，所以排序向量与未排序向量的分布对任意有界连续测试函数的期望之差至多 $2\|f\|_\infty$ 乘错误概率，趋于零。最后依据 (76.2) 的固定长度分布等式，得实际排序特征值的 (76.4)。证毕。

若每张因子先除以 $\sqrt n$，则整体乘积额外乘 $n^{-d/2}$，每个增长指数减去 $\frac12\log n$，而按相应新中心化后的高斯方差不变。这里始终固定 $n$；当 $n$ 随长度同时增长时，相邻指数的最小间距也会变化，不能直接照搬排序错误估计。

## 习题

[查看本章题解](SOLUTIONS.md#第七十六章)

<div data-mb-exercise="ch76-ex01">

**习题 76.1。** 仅从 Gamma 递推，用 $\psi(1)$ 和 $\psi_1(1)$ 写出 $k=2,3$ 的增长指数与中心极限方差，不要求计算这两个常数的特殊值。

</div>

<div data-mb-exercise="ch76-ex02">

**习题 76.2。** 对三阶乘积，用定理 76.2 求 $\lim d^{-1}\log(\mathcal R_{3,d}/\mathcal R_{1,d})$，并证明该比值以严格正的指数率增长。

</div>

<div data-mb-exercise="ch76-ex03">

**习题 76.3。** 对任意固定 $n$ 的乘积，使用 (76.4) 求 $\log|\det P_d|$ 经过合适的中心化和除以 $\sqrt d$ 后的极限方差，写出其中心。要求说明为什么排序不影响行列式模。

</div>

<div data-mb-exercise="ch76-ex04">

**习题 76.4。** 对 $n=2$、各因子除以 $\sqrt2$ 的乘积，写出两个按非减排列的指数及其高斯波动方差；比较归一化前后的相邻指数差。

</div>

<div data-mb-exercise="ch76-ex05">

**习题 76.5。** 给定 $\delta>0$，只用引理 76.1 的方差和 Chebyshev 不等式，推导独立表示 (76.2) 中任一 $X_{k,d}$ 偏离中心超过 $\delta$ 的概率上界，并解释这一上界单独为何不足以应用第一 Borel–Cantelli 引理。

</div>
