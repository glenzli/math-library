# 第一百五十章　Laguerre 硬边缘与 Wishart 最小特征值：同一个 Bessel 核

前两章证明 Jacobi 系综的硬边缘由 Bessel 核描述。复 Wishart 系综的原始特征值具有 Laguerre 权，而不是有界区间的 Jacobi 权。在固定行列数差时，其谱最小值也位于硬边缘。本章证明 Laguerre 对应的局部核极限不仅有相同短距幂阶，而且和 Jacobi 极限是同一个 Bessel 核；唯一不同之处是必须选对有限维归一化后的横坐标尺度。

## 150.1　Laguerre 正交多项式及其范数

取固定实数 $\alpha>-1$，在 $(0,\infty)$ 上以 $w_\alpha(t)=t^\alpha e^{-t}$ 为权，定义 $n$ 点 Laguerre 系综的联合密度与 $\prod_i w_\alpha(t_i)\prod_{i<j}(t_j-t_i)^2$ 成正比。第 25 章在复 Wishart 整数参数中已出现该密度；这里允许任意实 $\alpha>-1$，仍可定义有限正的配分积分，因为 Vandermonde 平方为多项式，指数衰减控制无穷远，端权在零点可积。

取标准 Laguerre 多项式
$$
L_j^\alpha(t)=\frac{t^{-\alpha}e^t}{j!}\frac{d^j}{dt^j}\big(t^{j+\alpha}e^{-t}\big),\quad j\ge0.
$$
通过 Leibniz 展开它具有有限级数
$$
L_j^\alpha(t)=\frac{\Gamma(j+\alpha+1)}{\Gamma(\alpha+1)\Gamma(j+1)}
\sum_{k=0}^j\frac{(-j)_k}{(\alpha+1)_k k!}t^k,
\tag{150.1}
$$
升积记号同前。这里最高次项为 $(-1)^j t^j/j!$。证明正交性时，对次数小于 $j$ 的多项式作 $j$ 次分部积分，使其 $j$ 阶导数消失。端点零处，$t^{j+\alpha}e^{-t}$ 的每个低于 $j$ 阶导数最坏阶为 $t^{j+\alpha-k}$，指数至少 $1+\alpha>0$，而无穷远由指数衰减控制。故端点项消失且各积分合法。

把测试多项式取为 $L_j^\alpha$ 自身，$j$ 阶导数为 $(-1)^j$，同样分部积分可得平方范数
$$
H_j^\alpha=\int_0^\infty (L_j^\alpha(t))^2 t^\alpha e^{-t}dt
=\frac{\Gamma(j+\alpha+1)}{j!}.
\tag{150.2}
$$
正交性和首一化（乘 $(-1)^j j!$）使第 132 章的 Vandermonde 论证适用，给出 Lebesgue 参考测度下的投影核
$$
K_{n,\alpha}(t,u)=\sqrt{w_\alpha(t)w_\alpha(u)}\sum_{j=0}^{n-1}\frac{L_j^\alpha(t)L_j^\alpha(u)}{H_j^\alpha}.
\tag{150.3}
$$
这里的 $n$ 是粒子数，而 $e^{-t}$ 权中没有额外的 $n$。若改成样本协方差的常见 $e^{-nt}$ 权，须同时缩放原始特征值，不能保留这一核的横坐标不动。

## 150.2　端点多项式的统一极限

仍记 $G_\alpha(x)=\sum_{k\ge0}(-x/4)^k/[k!\Gamma(k+\alpha+1)]$，与上一章定义完全相同。

**定理 150.1（Laguerre 端点 Mehler–Heine 极限）。** 对固定 $\alpha>-1$，在任意复数 $x$ 的紧集上一致有
$$
j^{-\alpha}L_j^\alpha(x/(4j))\to G_\alpha(x).
\tag{150.4}
$$
且对任意固定 $L>0$ 存在 $C_L$ 使 $0\le j\le n$、$|x|\le L$ 时
$$
|L_j^\alpha(x/(4n))|\le C_L(j+1)^\alpha.
\tag{150.5}
$$

**证明。** 由 Gamma 比的 Stirling 渐近，$j^{-\alpha}\Gamma(j+\alpha+1)/\Gamma(j+1)\to1$。对每个固定 $k$，$(-j)_k/j^k\to(-1)^k$，故 (150.1) 在 $t=x/(4j)$ 代入后逐项趋于 $G_\alpha$ 对应项。对 $k\le j\le n$，$|(-j)_k|\le j^k\le n^k$，于是当 $t=x/(4n)$ 时级数的每项绝对值由 $(L/4)^k/[(\alpha+1)_k k!]$ 支配，这是可求和数列。前面的 Gamma 比除以 $(j+1)^\alpha$ 统一有界（利用渐近和有限个初值）。因此得到 (150.5)；取 $j=n$ 并交换有限级数极限（把超出次数的项补零）、使用共同尾界，得到 (150.4)。估计只用 $|x|$，故复紧集上一致。证毕。

和 Jacobi 的差异在于这里是 $x/(4j)$ 而不是 $x/(4j^2)$；另外一个超几何升积也不再出现。这正反映原始 Laguerre 特征值的天然尺度与支撑在单位区间的 Jacobi 根不同。

## 150.3　Laguerre 的硬边缘投影核极限

取展开坐标 $x=4nt$，令
$$
\mathscr K_n(x,y)=\frac1{4n}K_{n,\alpha}(x/(4n),y/(4n)),\qquad
\overline{\mathscr K}_n(x,y)=(xy)^{-\alpha/2}\mathscr K_n(x,y).
$$
后一个加权核可连续延拓至 $x,y=0$。对 $\alpha<0$，实际核在端点可能发散；加权表示同第 148 章一样保留这项可积奇性。

**定理 150.2（Laguerre 与 Jacobi 共享 Bessel 核）。** 对任意 $L>0$，$\overline{\mathscr K}_n$ 在 $[0,L]^2$ 上一致收敛至
$$
\frac1{4^{\alpha+1}}\int_0^1 v^\alpha G_\alpha(vx)G_\alpha(vy)dv=\overline{\mathcal B}_\alpha(x,y),
\tag{150.6}
$$
其中 $\overline{\mathcal B}_\alpha$ 是第 148 章的加权 Bessel 核。因此对正坐标，实际核收敛至 $(xy)^{\alpha/2}\overline{\mathcal B}_\alpha(x,y)=\mathcal B_\alpha(x,y)$；且在 $0<x\le L$ 有统一对角界 $\mathscr K_n(x,x)\le C_L x^\alpha$。

**证明。** 代入 (150.3)，得到
$$
\overline{\mathscr K}_n(x,y)=(4n)^{-\alpha-1}e^{-(x+y)/(8n)}\sum_{j=0}^{n-1}\frac{L_j^\alpha(x/(4n))L_j^\alpha(y/(4n))}{H_j^\alpha}.
$$
由 (150.2)，$H_j^\alpha\sim j^\alpha$，且对所有 $j\ge0$ 有 $c(j+1)^\alpha\le H_j^\alpha\le C(j+1)^\alpha$。固定 $0<\delta<1$，对 $\delta n\le j<n$，令 $v=j/n$，以 (150.4) 在 $vx,vy$ 上取一致极限，得到每个项的分子除以 $j^{2\alpha}$ 后趋于 $G_\alpha(vx)G_\alpha(vy)$，而范数除以 $j^\alpha$ 后趋于一，所有误差对此段 $j$ 一致。因此在提出 $(4n)^{-\alpha-1}$ 后，此段变成
$$
4^{-\alpha-1}\cdot\frac1n\sum_{\delta n\le j<n} (j/n)^\alpha G_\alpha((j/n)x)G_\alpha((j/n)y)+o(1).
$$
在 $x,y$ 有界且 $v\in[\delta,1]$ 时被积函数连续，Riemann 和一致趋于该区间上的积分。

对 $j<\delta n$ 的低次部分，由 (150.5) 与范数界，其总贡献至多
$$
C_L n^{-\alpha-1}\sum_{j<\delta n}(j+1)^\alpha\le C_L(\delta+1/n)^{\alpha+1}.
$$
因为 $\alpha>-1$，这趋于零当先取 $n\to\infty$ 再令 $\delta\downarrow0$。极限积分从 $0$ 到 $\delta$ 的部分同样趋零。于是得到 (150.6)，且从同一估计控制全部和式给出加权核的一致有界性，原核对角界随即成立。将 (148.6) 的积分变量 $v$ 换成其平方，正好给 (150.6) 的积分系数及指数，所以两个加权核相同。证毕。

## 150.4　最小 Wishart 根在硬边缘的正确尺度

**推论 150.3（Laguerre 根的 Bessel 极限与 Wishart 归一化）。** 记 $T_{\min}$ 为使用权 $t^\alpha e^{-t}$ 的最小 Laguerre 根，则对每个 $s\ge0$，
$$
\Pr(4nT_{\min}>s)\to E_\alpha(s),
\tag{150.7}
$$
其中 $E_\alpha$ 是 (149.1) 中相同 Bessel 核的空区间尾函数；固定窗口的完整计数也趋于第 149 章的相同计数分布。若 $X$ 是 $n\times(n+q)$ 个独立标准复高斯元素组成的矩阵，$q\ge0$ 为固定整数，$W=XX^*$、$S=W/n$，则
$$
\Pr(4n^2\lambda_{\min}(S)>s)=\Pr(4n\lambda_{\min}(W)>s)\to E_q(s).
\tag{150.8}
$$

**证明。** 有限 Laguerre 系综为投影行列式过程，故对窗口计数的生成函数使用同样的相关函数展开。定理 150.2 给加权一致极限及可积对角上界 $C_sx^\alpha$，由第 149.1 节证明中的共同级数尾界可逐项积分取极限，于是得到相同的整生成函数 $G_{\alpha,s}$。其零点概率尾函数为同一个 $E_\alpha$，且前一章已证明它连续且趋零，故确实给最小根的概率分布极限。对标准复高斯 Wishart，第 25 章给未归一化根的 Laguerre 权参数为 $q$、恰使用 $e^{-t}$。而 $\lambda_{\min}(S)=\lambda_{\min}(W)/n$，换元即得 (150.8)。证毕。

若改用协方差归一 $W/(n+q)$，最小根乘 $4n(n+q)$ 与上式右侧恰一致；也可以乘 $4n^2$ 得同一固定 $q$ 极限，因为比例趋一。另一方面，当长宽比固定远离一时，最小特征值的软边缘不在同一尺度，本章没有证明那种情形的极限。

一个特例是 $q=0$ 的方形复高斯矩阵：未归一化 Laguerre 密度在把每个根平移 $s/(4n)$ 后，只改变指数权的共同因子，所以有限维已有 $\Pr(4nT_{\min}>s)=e^{-s/4}$。这与第 149 章的 $E_0(s)$ 相符。下一章还将说明 $q$ 为其他固定整数时，空区间 Bessel 行列式可化为有限的修正 Bessel 函数行列式。

## 习题

[查看本章题解](SOLUTIONS.md#第一百五十章)

<div data-mb-exercise="ch150-ex01">

**习题 150.1。** 从 (150.1) 求 $L_1^\alpha(t)$ 与 $L_2^\alpha(t)$，核对首项和 (150.2) 对应的两个范数。

</div>

<div data-mb-exercise="ch150-ex02">

**习题 150.2。** 当 $\alpha=0$，精确计算展开核 $\mathscr K_n(0,0)$，核对 (150.6) 在零点的值。再比较第 148.2 题的 Jacobi 零点值。

</div>

<div data-mb-exercise="ch150-ex03">

**习题 150.3。** 当 $\alpha=-3/4$，低次项 $j<\delta n$ 的加权核贡献上界对 $\delta$ 的指数是什么？与 Jacobi 同参数情况比较，并解释为什么两者仍有相同极限核。

</div>

<div data-mb-exercise="ch150-ex04">

**习题 150.4。** 对 $n\times(n+2)$ 标准复高斯矩阵 $X$，分别给出 $XX^*$、$XX^*/n$ 和 $XX^*/(n+2)$ 的最小特征值乘以何种尺度才对应 $E_2(s)$ 极限。

</div>

<div data-mb-exercise="ch150-ex05">

**习题 150.5。** 利用 (149.2) 及 (150.7)，写出固定 $\alpha>-1$ 时硬边缘极限最小根分布在零点附近的首项。说明当 $\alpha$ 从零变为一时，概率阶如何变化。

</div>
