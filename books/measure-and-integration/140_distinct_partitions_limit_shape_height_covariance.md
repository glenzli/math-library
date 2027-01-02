# 第一百四十章　互异正整数分拆的极限形状与高度波动协方差核

本章应用条件线性统计中心极限定理，研究固定能量及部件数的互异正整数分拆。首先证明缩放经验测度与高度函数的依概率收敛，再计算有限位置高度波动的条件协方差核，验证起始高度及面积所对应的两个约束。

## 140.1 缩放经验测度的弱收敛

沿用第135–139章的 Bernoulli Gibbs 表示，记 $L(b)=\log(1+e^b)$、$C(b)=\int_0^\infty x p_b(x)dx$、$A(b)=p_b(0)$。对整数 $k,n$（其中 $n\to\infty$），假设 $k/\sqrt n$ 落在第136章的内部紧区间，选取该章证明存在且唯一的参数 $b$ 及温度

$$
\frac{L(b)}{\sqrt{C(b)}}=\frac{k}{\sqrt n},\qquad
t=\sqrt{\frac{C(b)}n}.
$$

于是 $b$ 位于固定紧区间内，$t\downarrow0$；并且 $\sqrt t(k-\mathbb EK)=O(\sqrt t)$、$t^{3/2}(n-\mathbb EX)=O(t^{3/2})$。在 $E=\{K=k,X=n\}$ 下，所有能量为 $n$、含 $k$ 个互异正整数部件的分拆具有相同条件概率，因为原 Gibbs 权重只依赖于 $(K,X)$。定义有限正测度

$$
\nu_t=t\sum_{j\ge1}\xi_j\delta_{tj}.
$$

由整数约束得 $\nu_t([0,\infty))=tk=L(b)$ 及 $\int x d\nu_t=t^2n=C(b)$。首先设参数沿序列收敛 $b\to b_0$。对任意固定有界局部 Riemann 可积函数 $\psi$，第139章条件中心极限蕴含统计 $\sqrt t\sum_j\psi(tj)(\xi_j-p_b(tj))$ 在条件分布下紧。于是

$$
\int \psi d\nu_t-t\sum_j\psi(tj)p_b(tj)\ \xrightarrow{\ \mathbb P\ }0.
$$

由参数紧集上的 Riemann 和一致收敛及指数尾估计，确定性求和与随参数变化的 $\int_0^\infty\psi(x)p_b(x)dx$ 的差趋零。若 $b\to b_0$，再由支配收敛得到

$$
\int \psi d\nu_t\xrightarrow{\ \mathbb P\ }\int_0^\infty\psi(x)p_{b_0}(x)dx .
$$

这是经验测度的极限结论；测度中的每个原子质量为 $t$，所得结论并非逐个格点占据变量的收敛。

用有界 Lipschitz 距离将有限测试函数的收敛推广为弱收敛。对 $|\psi|\le1$、Lipschitz 常数至多1的函数，在 $[0,R]$ 用定义在长度至多 $\delta$ 的有限个互不相交、并覆盖 $[0,R]$ 的子区间（采用半开区间并适当包含端点）上的阶梯函数作近似，误差至多 $\delta$。阶梯函数与原函数的积分之差由 $\delta$ 乘测度总质量控制；阶梯函数积分差的绝对值不超过所有有限区间质量差之和，每个质量差由上面的指标测试趋零。尾部由一阶矩界

$$
\nu_t((R,\infty))\le\frac{C(b)}R,\qquad
\int_R^\infty p_b(x)dx\le\frac{C(b)}R
$$

统一控制。先取充分大的 $R$、再取充分小的 $\delta$、最后令 $t\to0$，得到有界 Lipschitz 距离依概率趋零；该距离可测，因为有界 Lipschitz 测试类可在各紧区间上取可数稠密近似族，并对有限测度用尾部截断。即使 $b$ 本身不收敛，仍有 $\nu_t$ 与指定的 $p_b(x)dx$ 之间的距离依概率趋零：若失败，从反例序列在紧参数区间抽出 $b\to b_0$，上述论证及 $p_b\to p_{b_0}$ 的 $L^1$ 收敛将导致矛盾。

## 140.2 高度函数的一致极限

定义累计高度函数

$$
H_t(x)=\nu_t((x,\infty))=t\sum_{tj>x}\xi_j,\qquad x\ge0.
$$

其确定性形状为

$$
H_b(x)=\int_x^\infty p_b(y)dy=\log(1+e^{b-x}).
$$

对于每个固定 $x$，第1节的阈值测试给出 $H_t(x)-H_b(x)\to0$（依概率）。离散 Gibbs 均值与连续中心之差可一致估计：因为 $p_b$ 单调下降、$0<p_b<1$，设 $m=\lfloor x/t\rfloor$，比较相邻网格点的左右积分可知

$$
\left|t\sum_{j>m}p_b(tj)-H_b(x)\right|\le2t .
$$

这里的期望是条件化前的 Gibbs 中心，只用于第139章的中心极限定理，并未假定条件期望恰好相等。

$H_t$ 非增，$H_b$ 亦非增且 Lipschitz 常数至多1。对有限网格 $0=x_0<\cdots<x_m=R$，网格间距至多 $\delta$，若任一相邻节点之间 $x_i\le x\le x_{i+1}$，则 $H_t(x_{i+1})\le H_t(x)\le H_t(x_i)$，故

$$
\sup_{0\le x\le R}|H_t(x)-H_b(x)|
\le\max_i|H_t(x_i)-H_b(x_i)|+\delta .
$$

尾部对两个高度在 $x\ge R>0$ 时均可用 $C(b)/R$ 控制。于是

$$
\boxed{\sup_{x\ge0}|H_t(x)-H_b(x)|
\xrightarrow{\ \mathbb P\ }0.}
$$

部件数约束给出 $H_t(0)=tk=L(b)=H_b(0)$，能量约束给出面积恒等式：

$$
\int_0^\infty H_t(x)dx=t^2X=C(b)=\int_0^\infty H_b(x)dx.
$$

上述两个恒等式在每个条件分拆上精确成立，其中面积式由 Tonelli 定理交换非负积分与求和得到。

## 140.3 高度波动的有限维中心极限定理

现在假设 $b\to b_0$，对有限个固定的 $x_1,\ldots,x_\ell\ge0$，考察

$$
Z_t(x_i)=\frac{H_t(x_i)-H_b(x_i)}{\sqrt t}.
$$

以 $\psi_i(y)=1_{\{y>x_i\}}$ 应用第139章，离散中心的误差在当前缩放下为 $O(\sqrt t)$。鞍点参数选择使约束的归一化偏差趋零，故条件极限为中心高斯向量。其协方差有显式表达。记 $\Sigma_b$ 为第139章的约束协方差矩阵，并定义

$$
v_b(x)=
\begin{pmatrix}p_b(x)\\x p_b(x)+H_b(x)\end{pmatrix}.
$$

由于 $p_b'=-q_b$，有

$$
\int_x^\infty q_b(y)dy=p_b(x),\qquad
\int_x^\infty y q_b(y)dy=x p_b(x)+H_b(x).
$$

后一式由分部积分得到，指数尾保证边界项消失。两个高度指标函数的无条件协方差矩积分为 $\int_{\max(x,y)}^\infty q_b=p_b(\max(x,y))$。因此第139章 Schur 补给出核

$$
\boxed{\mathcal K_b(x,y)=p_b(\max(x,y))-v_b(x)^T\Sigma_b^{-1}v_b(y).}
$$

具体地，$Z_t$ 在任意有限个固定位置的联合分布趋于协方差矩阵为 $(\mathcal K_{b_0}(x_i,x_j))_{ij}$ 的中心高斯。该核为半正定核，因为它是各高度指标函数在 $L^2(q_bdx)$ 中除去在 $\operatorname{span}\{1,x\}$ 上的投影后所得残差的 Gram 核。对 $x>0$，单个高度方差严格正：阈值函数在两个具有正测度的区间上分别取0、1，不可能几乎处处为单一仿射函数。

在 $x=0$，$v_b(0)=(A(b),L(b))^T$ 正是 $\Sigma_b$ 的第一列，因此 $\mathcal K_b(0,y)=0$，与精确固定部件数一致。对固定 $y\ge0$，计算

$$
\begin{aligned}
\int_0^\infty p_b(\max(x,y))dx&=yp_b(y)+H_b(y),\\
\int_0^\infty v_b(x)dx&=(L(b),2C(b))^T.
\end{aligned}
$$

第二项是 $\Sigma_b$ 的第二列，故 $\int_0^\infty\mathcal K_b(x,y)dx=0$，对应固定能量。所有积分都绝对收敛。上述等式为协方差核的性质，不能仅凭有限维收敛断言连续路径高斯过程收敛；后者还需要进一步证明路径律的紧性。

## 140.4 单能量约束的极限形状及协方差核

若取消部件数约束，令 $b=0,t=\sqrt{C(0)/n}$，只条件化于 $X=n$。第139章的一维版本仍给每个允许测试函数的依概率收敛（由 $m_{t,0}=n+O(1)$ 知归一化条件偏差趋零）。总质量不再是确定值，但测试 $\psi=1$ 得 $\nu_t([0,\infty))\to L(0)$（依概率），因而第1节的有限网格近似误差仍可由依概率有界的总质量乘 $\delta$ 控制；一阶矩仍精确固定。第2节的单调网格论证及尾部一阶矩界不依赖固定部件数，故一致高度极限仍成立（形状取 $b=0$）。

有限维高斯波动仅除去函数 $x$ 所张成子空间上的分量：

$$
\mathcal K^{X}_0(x,y)
=p_0(\max(x,y))-
\frac{(xp_0(x)+H_0(x))(yp_0(y)+H_0(y))}{2C(0)}.
$$

此时 $\int_0^\infty\mathcal K^{X}_0(x,y)dx=0$，但

$$
\mathcal K^{X}_0(0,0)=A(0)-\frac{L(0)^2}{2C(0)}>0.
$$

严格正性来自 $1$ 与 $x$ 在 $L^2(q_0dx)$ 中线性无关。与第3节相比，$x=0$ 处的高度方差可以区分这两种约束。

## 140.5 Young 图的单位面积缩放

亦可用 $\sqrt n$ 同时归一化横、纵坐标。令

$$
h_n(s)=n^{-1/2}\sum_{j>s\sqrt n}\xi_j
=\frac{H_t(\sqrt{C(b)}s)}{\sqrt{C(b)}}.
$$

$C(b)$ 在紧参数范围内有正下界，因此第2节给

$$
\sup_{s\ge0}\left|h_n(s)-\frac{\log(1+e^{b-\sqrt{C(b)}s})}{\sqrt{C(b)}}\right|
\xrightarrow{\ \mathbb P\ }0.
$$

这条确定性曲线的起始高度为 $L(b)/\sqrt{C(b)}=k/\sqrt n$，面积为1，故适用于面积归一化的 Young 图。若 $b\to b_0$，由参数连续性亦得向 $b_0$ 对应极限形状的收敛：对有限 $s$ 区间连续性一致，尾部由面积和单调性或统一指数估计控制。固定温度坐标的高度波动在当前非退化位置具有 $t^{1/2}\asymp n^{-1/4}$ 尺度（即极限分布的归一化尺度）；本章证明的是固定温度坐标处的有限维波动，而不把它表述成整个路径的弱收敛。

![三个部件数参数的单位面积极限形状](assets/figures/ch140-unit-area-limit-shapes.svg)

图140.1　取 b=−1,0,1，由正文公式计算三个面积归一化的高度剖面。各曲线起始高度等于相应部件数比例 κ，整个半轴的面积均为1；可见部分并非另行归一。

## 140.6 习题

<div data-mb-exercise="ch140-ex01">

从条件线性统计中心极限定理证明经验测度的有界 Lipschitz 距离依概率收敛，并说明为何紧参数不必自身收敛。

</div>

<div data-mb-exercise="ch140-ex02">

证明高度函数的单调网格估计、一致离散中心误差及半轴上一致极限，并验证两个精确约束恒等式。

</div>

<div data-mb-exercise="ch140-ex03">

计算高度协方差核，证明其半正定性、$x>0$ 的正方差以及质量和面积对应的两个零方向。

</div>

<div data-mb-exercise="ch140-ex04">

取消部件数约束，证明单能量高度协方差核仍有面积零方向，但起始高度有严格正方差；说明弱形状极限的总质量界如何处理。

</div>

<div data-mb-exercise="ch140-ex05">

换到面积归一的 $\sqrt n$ 缩放；验证极限形状的面积、起始高度，并计算波动尺度在两种坐标约定之间的转换（以同一温度缩放位置比较）。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十章)
