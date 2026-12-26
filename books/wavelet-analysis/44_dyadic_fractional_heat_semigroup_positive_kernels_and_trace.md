# 第四十四章　二分谱的指数演化为何保持非负：热半群的层均值表示与热迹增长

上一章将二分超度量分数能量精确地对角化到 Haar 基，得到常数特征值为零、各层特征值 $\lambda_j$ 按几何级数增长的非负自伴算子 $L_s$。本章从这些特征值直接构造 $e^{-\tau L_s}$。虽然 Haar 函数自身有正负符号，指数乘子展开也包含许多符号变化的基函数，我们将证明整个演化可改写成不同层条件均值的正权混合，因此保持非负及常数。随后从二分核和特征值重数计算谱隙与小时间热迹的幂律尺度。

## 44.1　由 Haar 指数乘子定义半群

沿用 $s>0$、$\beta=2^{2s}>1$、$\lambda_j$ 为式 (43.5) 的特征值。记 $E_j$ 为到第 $j$ 层二分分片常值空间的条件均值投影：

$$
 (E_j f)(x)=2^j\int_{I_j(x)}f(y)\,dy ,
$$

其中 $I_j(x)$ 是包含 $x$ 的唯一第 $j$ 层区间。于是 $E_0 f=\bar f$，$D_j=E_{j+1}-E_j$ 为第 $j$ 层 Haar 细节投影。对任意 $f\in L^2$，有正交展开 $f=E_0f+\sum_{j\ge0}D_jf$。

对 $\tau\ge0$，定义

$$
 T_\tau f=E_0 f+\sum_{j=0}^\infty
                  e^{-\tau\lambda_j}D_j f .
 \tag{44.1}
$$

级数在 $L^2$ 收敛，因为各系数绝对值至多一、各层正交。直接有 $T_0=I$、$T_{\tau+\rho}=T_\tau T_\rho$，且自伴、$L^2$ 收缩。对每个固定 $f$，由平方可和系数及 $e^{-\tau\lambda_j}\to1$，支配收敛给 $\|T_\tau f-f\|_2\to0$ 当 $\tau\downarrow0$；故它是强连续半群。对 $f\in\operatorname{dom}L_s$，利用 $|(e^{-\tau\lambda}-1)/\tau|\le\lambda$ 可再逐项取极限，得

$$
 \lim_{\tau\downarrow0}
       \frac{T_\tau f-f}{\tau}=-L_s f\quad\text{在 }L^2\text{ 中}.
$$

所以 (44.1) 是上一章算子的热半群。对均值零的 $f$，$\lambda_j\ge1$ 给谱隙估计

$$
 \|T_\tau f\|_2\le e^{-\tau}\|f\|_2,
 \tag{44.2}
$$

且根 Haar 函数取等。

## 44.2　正权层均值表示

令 $a_j=e^{-\tau\lambda_j}$，并固定 $\tau>0$。由 $\lambda_j$ 严格增加且趋于无穷，$1>a_0>a_1>\cdots\to0$。定义

$$
 b_0=1-a_0,\qquad b_j=a_{j-1}-a_j\quad(j\ge1).
$$

所有 $b_j$ 严格正，且 $\sum_{j=0}^\infty b_j=1$，由伸缩求和直接得到。

**定理 44.1（正层均值混合）。** 对所有 $\tau>0$，在 $L^2$ 中成立

$$
 T_\tau=\sum_{j=0}^\infty b_jE_j .
 \tag{44.3}
$$

**证明。** 截断 (44.1) 的细节和至第 $N$ 层，代入 $D_j=E_{j+1}-E_j$ 并整理得

$$
 E_0+\sum_{j=0}^{N}a_jD_j
   =(1-a_0)E_0+\sum_{j=1}^{N}(a_{j-1}-a_j)E_j
                                      +a_NE_{N+1}.
$$

最后一项的算子范数至多 $a_N\to0$。正权级数绝对收敛于算子范数，因为 $\|E_j\|_{2\to2}=1$ 且 $\sum b_j=1$。令 $N\to\infty$ 得 (44.3)。证毕。

每个 $E_j$ 都保持非负、保持常数及积分，并且由 Jensen 不等式对 $L^p$ 范数收缩（$1\le p<\infty$，$p=\infty$ 时直接由均值界）。由 (44.3)，$T_\tau$ 具有同样性质：例如 $f\ge0$ 的有限正线性组合非负，$L^2$ 非负锥闭，故极限非负。对任意 $L^p$ 空间，右侧级数因 $\sum b_j=1$ 给收敛的收缩算子，并与 $L^2$ 上的定义在交集中一致。

特别当 $f\in L^2\cap L^\infty$，有 $\operatorname*{ess\,inf} f\le T_\tau f\le\operatorname*{ess\,sup} f$（实值函数），因为算子保序且保持常数。尽管原始 Haar 指数展开不是逐点非负的级数，这个重写严格证明了整个演化的正性，即它是一种 Markov 演化。

## 44.3　热核及共同祖先的层级形式

条件均值的积分核为

$$
 E_j(x,y)=2^j\mathbf1_{\{I_j(x)=I_j(y)\}} .
$$

由定理44.1 定义

$$
 k_\tau(x,y)=\sum_{j=0}^\infty
      b_j 2^j\mathbf1_{\{I_j(x)=I_j(y)\}} .
 \tag{44.4}
$$

这是逐项非负的核；其每行积分为 $\sum_j b_j=1$（Tonelli 定理）且关于 $x,y$ 对称。在 $\tau>0$ 时，$\lambda_{j-1}\ge\beta^{j-1}$，故 $b_j\le a_{j-1}\le e^{-\tau\beta^{j-1}}$ 对 $j\ge1$。这给可求和上界 $\sum_{j\ge1}2^j e^{-\tau\beta^{j-1}}<\infty$，因为指数中 $\beta^{j-1}$ 的增长压过线性 $j$。所以核处处有限、有界，级数一致收敛。

对 $f\in L^2$，由于区间测度为一，$f\in L^1$，且核级数可由与 $x,y$ 无关的有限常数支配。因而可以逐项积分，得到

$$
 T_\tau f(x)=\int_0^1 k_\tau(x,y)f(y)\,dy
 \quad\text{几乎处处}.
 \tag{44.5}
$$

若 $x\ne y$，最小共同二分区间在第 $m$ 层，即 $\delta_d(x,y)=2^{-m}$。则 $I_j(x)=I_j(y)$ 当且仅当 $j\le m$，所以核有精确有限值形式

$$
 k_\tau(x,y)=\sum_{j=0}^{m}2^j b_j .
 \tag{44.6}
$$

它只取决于共同祖先层，而不依赖欧氏坐标间隔。在对角线上，全体指示均为一，有

$$
 k_\tau(x,x)=\sum_{j=0}^\infty 2^j b_j
             =1+\sum_{j=0}^\infty 2^j a_j .
 \tag{44.7}
$$

最后一个等式由 $b_j$ 代入伸缩：或直接对 $E_0+\sum_j a_jD_j$ 的对角值计算，每层 $D_j$ 核在对角上为 $2^{j+1}-2^j=2^j$，两种级数都绝对收敛。此核的对角值与位置无关。对 $x,y$ 不同且分属于根的两个子格，则热核只有常数项 $b_0=1-e^{-\tau}$，随着 $\tau\to\infty$ 其值趋一，与均匀平稳分布相符。

## 44.4　热迹与细尺度特征值的数目

因为第 $j$ 层的 Haar 函数数量恰为 $2^j$，由 (44.1)，对 $\tau>0$ 的热迹为

$$
 \Theta_s(\tau)=\operatorname{tr}T_\tau
                  =1+\sum_{j=0}^\infty 2^j e^{-\tau\lambda_j}.
 \tag{44.8}
$$

该迹有限，由上节的指数衰减可知 $T_\tau$ 是非负迹类算子。由 (44.7) 它也等于 $\int_0^1 k_\tau(x,x)\,dx$。

**定理 44.2（热迹的小时间双侧幂律）。** 对每个固定 $s>0$，存在仅依赖 $s$ 的正数 $c_s,C_s$，使对 $0<\tau\le1$，

$$
 c_s\tau^{-1/(2s)}\le\Theta_s(\tau)
                    \le C_s\tau^{-1/(2s)}.
 \tag{44.9}
$$

**证明。** 由 (43.5)，记 $M_s=1+[2(\beta-1)]^{-1}$，则 $\beta^j\le\lambda_j\le M_s\beta^j$。选整数 $J=\lfloor\log_\beta(1/\tau)\rfloor\ge0$，则

$$
 \beta^J\le\tau^{-1}<\beta^{J+1},
 \qquad \frac12\tau^{-1/(2s)}<2^J\le\tau^{-1/(2s)}.
$$

特别对 $j\le J$，有 $\tau\lambda_j\le M_s\tau\beta^J\le M_s$，故

$$
 \Theta_s(\tau)\ge\sum_{j=0}^J 2^j e^{-M_s}
                    \ge e^{-M_s}2^J
                    >\tfrac12 e^{-M_s}\tau^{-1/(2s)}.
$$

反之，低层和不超过 $\sum_{j=0}^J2^j<2^{J+1}$。高层写 $j=J+k$，$k\ge1$，由 $\tau\beta^J>1/\beta$ 得

$$
 \sum_{j>J}2^je^{-\tau\lambda_j}
       \le2^J\sum_{k=1}^\infty 2^k e^{-\beta^{k-1}}.
$$

后面的级数与 $\tau$ 无关且有限。再将常数特征值贡献一也并入 $2^J$ 的常数倍，利用 $2^J\le\tau^{-1/(2s)}$ 得上界。证毕。

这个结论是双侧尺度界，不意味着 $\tau^{1/(2s)}\Theta_s(\tau)$ 必有一个普通极限；指数级分层可能留下依赖于尺度位置的波动，而上述证明只使用整数截断层给出统一常数。因此不应把幂律阶估计自动读成带精确首系数的渐近等价。

## 44.5　能量随时间衰减

对 $f\in L^2$，沿 $u(\tau)=T_\tau f$，由 (43.6) 有

$$
 \mathcal E_s(u(\tau))=\sum_{j\ge0}\lambda_j
                           e^{-2\tau\lambda_j}\|D_jf\|_2^2.
 \tag{44.10}
$$

对任意 $\tau>0$，乘子 $\lambda e^{-2\tau\lambda}$ 在 $\lambda\ge0$ 的最大值为 $1/(2e\tau)$，故

$$
 \mathcal E_s(T_\tau f)\le\frac1{2e\tau}\|f-E_0f\|_2^2.
 \tag{44.11}
$$

初值即使没有有限能量，任意正时间后也获得有限能量。同样 $\lambda^2e^{-2\tau\lambda}$ 有界，所以 $T_\tau f\in\operatorname{dom}L_s$。对 $\tau$ 位于任意紧正区间，可以逐项微分 $L^2$ 模平方，得到

$$
 \frac{d}{d\tau}\|T_\tau f-E_0f\|_2^2
                 =-2\mathcal E_s(T_\tau f).
 \tag{44.12}
$$

逐项微分由 $\sum\|D_jf\|_2^2<\infty$ 和正时间上的统一乘子界保证。这个恒等式明确连接了热半群与原始差分能量：均值保持，而其余层的平方质量按由超度量核定义的能量耗散。这里只涉及二分几何下的演化，不等同于实线上通常的分数 Laplace 热方程。

**小结。** Haar 对角化给热演化的强连续性、谱隙和能量耗散。层乘子的单调性又将它精确改写成正权条件均值，产生非负、有界且只依赖共同祖先的热核。最后通过特征值重数和几何分层，得到显式小时间热迹双侧幂律。

## 习题

<div data-mb-exercise="ch44-ex01">

取根 Haar 函数 $h_{[0,1)}$，求 $T_\tau h_{[0,1)}$、其平方 $L^2$ 范数与能量，并核查 (44.12)。

</div>

<div data-mb-exercise="ch44-ex02">

设 $s=1/2$、$\tau=\log2$。计算 $a_0,a_1,a_2$ 以及 $b_0,b_1,b_2$，核查这三个 $b_j$ 的部分和为何小于一。

</div>

<div data-mb-exercise="ch44-ex03">

分别计算 $x,y$ 最小共同区间在第零层和第一层时的热核值，以 $a_0,a_1$ 表示，比较二者大小。

</div>

<div data-mb-exercise="ch44-ex04">

设 $s=1/4$。由定理44.2 写出 $\Theta_s(\tau)$ 的小时间双侧幂律，并计算 $\tau=2^{-k}$ 时证明中的截断层 $J$（$k$ 为非负整数）。

</div>

<div data-mb-exercise="ch44-ex05">

对 $f=\mathbf1_{[0,1/2)}$，求 $T_\tau f$ 在两个根子格上的值。验证保持非负、保持平均值，并计算 $\tau\to\infty$ 的共同极限。

</div>
