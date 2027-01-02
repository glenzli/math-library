# 第一百四十章　互异正整数分拆的极限形状与高度波动协方差核

条件线性统计的中心极限定理可以把局部的占用随机变量组织为宏观形状。对于从相同大小及部件数的不同部件分拆中均匀抽取的 Young 图，本章证明缩放高度的一致收敛，并计算有限个位置高度波动的条件协方差。精确固定部件数和能量在核中留下两个可验证的零方向。

## 140.1 缩放经验测度

仍用第135--139章的 Bernoulli Gibbs 表示，记 $L(b)=\log(1+e^b)$、$C(b)=\int_0^\infty x p_b(x)dx$、$A(b)=p_b(0)$。对整数 $k,n$，假设 $k/\sqrt n$ 落在第136章的内点紧区间，选择该章给出的唯一参数 $b$ 及温度

$$
\frac{L(b)}{\sqrt{C(b)}}=\frac{k}{\sqrt n},\qquad
t=\sqrt{\frac{C(b)}n}.
$$

于是 $b$ 留在紧区间，$t\downarrow0$；并且 $\sqrt t(k-\mathbb EK)=O(\sqrt t)$、$t^{3/2}(n-\mathbb EX)=O(\sqrt t)$。在 $E=\{K=k,X=n\}$ 下，各对应大小为 $n$、含 $k$ 个不同正部件的分拆等概率，因为原 Gibbs 权重只依赖于 $(K,X)$。定义有限正测度

$$
\nu_t=t\sum_{j\ge1}\xi_j\delta_{tj}.
$$

精确约束立即给出 $\nu_t([0,\infty))=tk=L(b)$ 及 $\int x d\nu_t=t^2n=C(b)$。假设先沿一条参数收敛序列 $b\to b_0$。对任意固定有界局部 Riemann 可积函数 $\psi$，第139章条件中心极限蕴含统计 $\sqrt t\sum_j\psi(tj)(\xi_j-p_b(tj))$ 在条件分布下紧。于是

$$
\int \psi d\nu_t-t\sum_j\psi(tj)p_b(tj)\ \xrightarrow{\ \mathbb P\ }0.
$$

确定性和一致趋向 $\int_0^\infty\psi(x)p_b(x)dx$，由 Riemann 和及指数尾控制。因此有

$$
\int \psi d\nu_t\xrightarrow{\ \mathbb P\ }\int_0^\infty\psi(x)p_{b_0}(x)dx .
$$

这并不是逐个格点的占用判断；测度中的每个原子质量为 $t$，统计的是宏观平均。

用有界 Lipschitz 距离把有限测试推广到弱收敛。对 $|\psi|\le1$、Lipschitz 常数至多1的函数，在 $[0,R]$ 以长度至多 $\delta$ 的有限区间阶梯函数近似，误差至多 $\delta$。阶梯函数与原函数的积分之差由 $\delta$ 乘测度总质量控制；阶梯函数积分差又不超过所有有限区间质量差之和，每个质量差由上面的指标测试趋零。尾部由一阶矩界

$$
\nu_t((R,\infty))\le\frac{C(b)}R,\qquad
\int_R^\infty p_b(x)dx\le\frac{C(b)}R
$$

统一控制。先选大 $R$、再选小 $\delta$、最后令 $t\to0$，得到有界 Lipschitz 距离趋零（依概率）。不要求 $b$ 自身收敛时，仍有 $\nu_t$ 与指定的 $p_b(x)dx$ 之间的距离依概率趋零：若失败，从反例序列在紧参数区间抽出 $b\to b_0$，上述论证及 $p_b\to p_{b_0}$ 的 $L^1$ 收敛立即产生矛盾。

## 140.2 高度函数的一致极限

定义垂直累计高度函数

$$
H_t(x)=\nu_t((x,\infty))=t\sum_{tj>x}\xi_j,\qquad x\ge0.
$$

其确定性形状为

$$
H_b(x)=\int_x^\infty p_b(y)dy=\log(1+e^{b-x}).
$$

对于每个固定 $x$，第1节的阈值测试给出 $H_t(x)-H_b(x)\to0$（依概率）。高度期望的离散中心与连续中心的差也容易统一控制：因为 $p_b$ 单调下降、$0<p_b<1$，设 $m=\lfloor x/t\rfloor$，比较相邻网格点的左右积分可知

$$
\left|t\sum_{j>m}p_b(tj)-H_b(x)\right|\le2t .
$$

这里的期望是条件化前的 Gibbs 中心，只用于第139章的中心极限定理，并未假定条件期望恰好相等。

$H_t$ 非增，$H_b$ 亦非增且 Lipschitz 常数至多1。对有限网格 $0=x_0<\cdots<x_m=R$，网格间距至多 $\delta$，若任一相邻节点之间 $x_i\le x\le x_{i+1}$，则 $H_t(x_{i+1})\le H_t(x)\le H_t(x_i)$，故

$$
\sup_{0\le x\le R}|H_t(x)-H_b(x)|
\le\max_i|H_t(x_i)-H_b(x_i)|+\delta .
$$

尾部对两个高度均可用 $C(b)/R$ 控制。于是

$$
\boxed{\sup_{x\ge0}|H_t(x)-H_b(x)|
\xrightarrow{\ \mathbb P\ }0.}
$$

尤为重要的是固定部件数保证 $H_t(0)=tk=L(b)=H_b(0)$，能量约束保证面积相等：

$$
\int_0^\infty H_t(x)dx=t^2X=C(b)=\int_0^\infty H_b(x)dx.
$$

这两个恒等式由非负积分交换直接得到，并不是仅靠极限形状推断的近似等式。

## 140.3 有限位置的高度波动

现在假设 $b\to b_0$，对有限个固定的 $x_1,\ldots,x_\ell\ge0$，考察

$$
Z_t(x_i)=\frac{H_t(x_i)-H_b(x_i)}{\sqrt t}.
$$

以 $\psi_i(y)=1_{\{y>x_i\}}$ 应用第139章，离散中心的误差在当前缩放下为 $O(\sqrt t)$。由选择参数造成的约束偏移趋零，故条件极限为中心 Gaussian 向量。其协方差有显式表达。记 $\Sigma_b$ 为第139章的约束协方差矩阵，并定义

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

具体地，$Z_t$ 在任意有限个固定位置的联合分布趋于协方差矩阵为 $(\mathcal K_{b_0}(x_i,x_j))_{ij}$ 的中心 Gaussian。核是半正定的，因为它是把各高度指标函数在 $L^2(q_bdx)$ 中投影掉 $\operatorname{span}\{1,x\}$ 后的 Gram 核。对 $x>0$，单个高度方差严格正：阈值函数在两个具有正测度的区间上分别取0、1，不可能几乎处处为单一仿射函数。

在 $x=0$，$v_b(0)=(A(b),L(b))^T$ 正是 $\Sigma_b$ 的第一列，因此 $\mathcal K_b(0,y)=0$，与精确固定部件数一致。对固定 $y\ge0$，计算

$$
\begin{aligned}
\int_0^\infty p_b(\max(x,y))dx&=yp_b(y)+H_b(y),\\
\int_0^\infty v_b(x)dx&=(L(b),2C(b))^T.
\end{aligned}
$$

第二项是 $\Sigma_b$ 的第二列，故 $\int_0^\infty\mathcal K_b(x,y)dx=0$，对应固定能量。所有积分都绝对收敛。这是协方差核的代数性质，不能仅凭有限维收敛断言连续路径 Gaussian 过程收敛；后者还需要另外控制随机函数的紧性。

## 140.4 只固定能量时的变化

如果取消部件数约束，令 $b=0,t=\sqrt{C(0)/n}$，只条件化于 $X=n$。第139章的一维版本仍给每个有界测试的收敛及大数律。总质量不再是确定值，但测试 $\psi=1$ 得 $\nu_t([0,\infty))\to L(0)$（依概率），因而第1节的有限网误差仍可由依概率有界的总质量乘 $\delta$ 控制；一阶矩仍精确固定。第2节的一致高度极限也不变（形状取 $b=0$）。

有限位置 Gaussian 波动则只投影掉函数 $x$：

$$
\mathcal K^{X}_0(x,y)
=p_0(\max(x,y))-
\frac{(xp_0(x)+H_0(x))(yp_0(y)+H_0(y))}{2C(0)}.
$$

此时 $\int_0^\infty\mathcal K^{X}_0(x,y)dx=0$，但

$$
\mathcal K^{X}_0(0,0)=A(0)-\frac{L(0)^2}{2C(0)}>0.
$$

严格正性来自 $1$ 与 $x$ 在 $L^2(q_0dx)$ 中线性无关。与第3节相比，$x=0$ 是区别这两个约束体系的最直接观测。

## 140.5 换回面积为1的 Young 图缩放

实践中也常用 $\sqrt n$ 同时缩放两个坐标。令

$$
h_n(s)=n^{-1/2}\sum_{j>s\sqrt n}\xi_j
=\frac{H_t(\sqrt{C(b)}s)}{\sqrt{C(b)}}.
$$

$C(b)$ 在紧参数范围内有正下界，因此第2节给

$$
\sup_{s\ge0}\left|h_n(s)-\frac{\log(1+e^{b-\sqrt{C(b)}s})}{\sqrt{C(b)}}\right|
\xrightarrow{\ \mathbb P\ }0.
$$

这条确定性曲线的起始高度为 $L(b)/\sqrt{C(b)}=k/\sqrt n$，面积为1，从而直接可与面积归一化的分拆图比较。若 $b\to b_0$，参数连续性也给收敛到 $b_0$ 的剖面：对有限 $s$ 区间连续性一致，尾部由面积和单调性或统一指数估计控制。有限维波动本身的尺度自然为 $t^{1/2}\asymp n^{-1/4}$；本章在固定温度缩放位置证明该波动结论，而不把它表述成整个路径的弱收敛。

## 习题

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
