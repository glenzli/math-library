# 第一百二十三章　Hermitian 矩阵的幂迭代与移位逆迭代

数值特征值问题常只要求部分特征对。在严格模谱隙及适当初始向量的条件下，反复作用矩阵可以使迭代方向逼近主特征直线。若目标为最接近给定实移位的特征值，则可对移位矩阵的逆实施幂迭代。本章以实对称或复 Hermitian 矩阵为对象，利用正交谱展开证明这两种基本迭代的收敛条件和误差估计，并明确收敛的适用条件与失效情形。

## 123.1 幂迭代的特征直线收敛

设 $A=A^*\in\mathbb C^{n\times n}$，其中 $n\ge2$。取一组正交归一特征基 $u_1,\ldots,u_n$，对应实特征值 $\lambda_1,\ldots,\lambda_n$，按模非增排列，并假设
$$
|\lambda_1|>|\lambda_2|\ge\cdots\ge|\lambda_n|.
\tag{123.1}
$$
特别地 $\lambda_1\ne0$。取任意非零初始向量 $x_0=\sum_i c_i u_i$，且假设 $c_1\ne0$。定义归一化幂迭代
$$
x_{k+1}=\frac{Ax_k}{\|Ax_k\|},\qquad k\ge0.
$$
因初始第一特征分量非零，每次乘以 $A$ 后该分量仍非零，所以迭代在各步均有定义。写
$$
\rho=\frac{|\lambda_2|}{|\lambda_1|}\in[0,1).
$$
向量与目标特征直线的夹角 $\theta_k\in[0,\pi/2)$ 定义为
$$
\cos\theta_k=\frac{|u_1^*x_k|}{\|x_k\|},\qquad
\tan\theta_k=\frac{\|x_k-u_1u_1^*x_k\|}{|u_1^*x_k|}.
$$

**定理 123.1（幂迭代的夹角收敛界）。** 在 (123.1) 和 $c_1\ne0$ 下，对每个 $k\ge1$，
$$
\tan\theta_k\le\rho^k\tan\theta_0.
\tag{123.2}
$$

**证明。** 归一化不改变张成的直线，由归纳法知 $x_k$ 与 $A^kx_0$ 共线。谱展开给出
$$
A^kx_0=c_1\lambda_1^ku_1+\sum_{i=2}^n c_i\lambda_i^ku_i.
$$
由特征基的正交归一性，
$$
\tan^2\theta_k
=\frac{\sum_{i=2}^n |c_i|^2|\lambda_i|^{2k}}{|c_1|^2|\lambda_1|^{2k}}
\le\rho^{2k}\frac{\sum_{i=2}^n|c_i|^2}{|c_1|^2}
=\rho^{2k}\tan^2\theta_0.
$$
取平方根即得 (123.2)。$\square$

由此 $\theta_k\to0$，因而迭代向量张成的直线收敛于目标特征直线。但迭代向量本身不一定收敛于 $u_1$：如果 $\lambda_1<0$，归一化后的主特征分量交替变号；复初值还可能具有非平凡的相位因子。更精确地，对 $k\ge1$ 有 $x_k=A^kx_0/\|A^kx_0\|$。将该式分子、分母同除 $|\lambda_1|^k$，由严格模谱隙可知 $\|x_k-\frac{c_1}{|c_1|}(\frac{\lambda_1}{|\lambda_1|})^ku_1\|\to0$。当 $\lambda_1>0$ 时，向量收敛于 $\frac{c_1}{|c_1|}u_1$；当 $\lambda_1<0$ 时，偶数与奇数子列分别趋于该向量及其相反向量。直线夹角不依赖代表向量的符号与相位，因此适合度量上述收敛。

若 $c_1=0$，初始向量属于其他特征方向张成的空间，该子空间是 $A$ 的不变子空间，迭代的主特征分量始终为零。若存在两个模相等且达到全谱最大模、但符号不同的特征值，则不能由严格模谱隙的结论确定唯一目标直线，且可能出现周期振荡。例如 $A=\operatorname{diag}(1,-1)$，$x_0=(1,1)^{\mathsf T}$，迭代向量的方向在 $(1,1)$ 与 $(1,-1)$ 之间交替。

## 123.2 Rayleigh 商的二阶夹角误差界

定义非零向量 $x$ 的 Rayleigh 商
$$
r(x)=\frac{x^*Ax}{x^*x}.
$$
设 $u_1$ 与 $\lambda_1$ 仍为上述目标特征对。令 $M=\max_{2\le i\le n}|\lambda_i-\lambda_1|$，则有下述由夹角控制的特征值误差估计。

**命题 123.2（Rayleigh 商误差界）。** 对上述幂迭代的每个 $k\ge1$，
$$
|r(x_k)-\lambda_1|\le M\sin^2\theta_k
\le M\rho^{2k}\tan^2\theta_0.
\tag{123.3}
$$

**证明。** 对任意非零向量 $x=\sum_i a_i u_i$，
$$
r(x)-\lambda_1
=\frac{\sum_{i=2}^n|a_i|^2(\lambda_i-\lambda_1)}{\|x\|^2}.
$$
取绝对值可得上界 $M\sum_{i=2}^n|a_i|^2/\|x\|^2=M\sin^2\theta$。对迭代向量应用 $\sin^2\theta_k\le\tan^2\theta_k$ 和定理 123.1，即得 (123.3)。$\square$

该界给出二阶夹角误差估计：角度受 $\rho^k$ 控制，而 Rayleigh 商误差受 $\rho^{2k}$ 控制。这是由于 Hermitian 矩阵的 Rayleigh 商在特征方向为驻值，其误差仅由正交补中各特征分量的模平方贡献。

例如 $A=\operatorname{diag}(4,2)$、$x_0=(1,1)^{\mathsf T}$。第 $k$ 步迭代向量与 $(4^k,2^k)^{\mathsf T}$ 共线，故 $\tan\theta_k=2^{-k}$。其 Rayleigh 商是
$$
r(x_k)=\frac{4+2\cdot4^{-k}}{1+4^{-k}},
$$
因此与目标特征值 $4$ 的距离恰为 $2\cdot4^{-k}/(1+4^{-k})$，满足二阶夹角误差估计。

## 123.3 移位逆迭代

设目标为最接近给定实数 $\mu$ 的特征值，并假定 $\mu\notin\operatorname{spec}(A)$，令
$$
B_\mu=(A-\mu I)^{-1}.
$$
它仍为 Hermitian 矩阵，具有同一特征基，特征值是 $(\lambda_i-\mu)^{-1}$。因此与 $\mu$ 距离最近的特征值对应于逆矩阵的最大模特征值。

**定理 123.3（移位逆迭代的夹角收敛界）。** 若唯一指标 $j$ 达到严格最小距离
$$
0<|\lambda_j-\mu|<\min_{i\ne j}|\lambda_i-\mu|,
$$
且 $u_j^*x_0\ne0$，则对迭代
$$
(A-\mu I)y_k=x_k,\qquad
x_{k+1}=y_k/\|y_k\|
$$
有目标特征直线的角度估计
$$
\tan\theta_k\le
\left(\frac{|\lambda_j-\mu|}{\min_{i\ne j}|\lambda_i-\mu|}\right)^k
\tan\theta_0
\qquad(k\ge1).
\tag{123.4}
$$
这里 $\theta_k$ 是 $x_k$ 与目标直线 $\mathbb C u_j$ 的角度。

**证明。** 逆矩阵 $B_\mu$ 的特征值的最大模为 $|\lambda_j-\mu|^{-1}$，次大模为 $(\min_{i\ne j}|\lambda_i-\mu|)^{-1}$。由严格距离差知前者大于后者，所以定理 123.1 应用于 $B_\mu$ 即得 (123.4)。求解移位线性方程得到 $y_k=B_\mu x_k$，故上述迭代即为对逆矩阵的归一化幂迭代。$\square$

若 $\mu$ 等于某个特征值，$A-\mu I$ 不可逆，上述逆迭代无定义。若存在两个特征值与 $\mu$ 的距离同为最小值，则不存在严格模谱隙，也不能保证收敛到其中某个单一特征方向。

## 123.4 残差估计及谱分离条件

在任何迭代步骤中，对于单位向量 $x$ 和近似特征值 $\nu$，定义并计算残差 $e=Ax-\nu x$。谱展开得
$$
\|e\|^2=\sum_{i=1}^n|\lambda_i-\nu|^2|u_i^*x|^2
\ge \left(\min_i|\lambda_i-\nu|\right)^2.
$$
故至少存在一个特征值与 $\nu$ 的距离不超过 $\|e\|$。若额外知道指定目标以外的所有特征值都与 $\nu$ 相距至少 $\gamma>0$，则同一等式还给出
$$
\sin\angle(x,\mathbb C u_j)\le\|e\|/\gamma.
$$
这里假定目标特征方向由单个 $u_j$ 张成。仅由小残差不能确定所逼近的是指定目标特征值：任一精确特征对的残差均为零。因此须结合目标选择条件或谱分离条件，才能确定目标特征对的方向误差和特征值误差。

## 习题

<div data-mb-exercise="ch123-ex01">

**123.1** 取 $A=\operatorname{diag}(4,2)$ 与 $x_0=(1,2)^{\mathsf T}$，计算第 $k$ 步目标直线的角度正切和对应 Rayleigh 商，验证定理 123.1 的角度界达到等号。

</div>

<div data-mb-exercise="ch123-ex02">

**123.2** 对 $A=\operatorname{diag}(-3,1)$，从 $x_0=(1,1)^{\mathsf T}$ 开始幂迭代，写出单位归一化向量并区分向量收敛与直线收敛，求 Rayleigh 商的极限。

</div>

<div data-mb-exercise="ch123-ex03">

**123.3** 取 $A=\operatorname{diag}(1,3,6)$、$\mu=5/2$ 和 $x_0=(1,1,1)^{\mathsf T}$，确定移位逆迭代的目标特征值、理论角度收敛比，并写出第 $k$ 步方向的精确表达。

</div>

<div data-mb-exercise="ch123-ex04">

**123.4** 对 $A=\operatorname{diag}(1,-1)$ 和 $x_0=(1,1)^{\mathsf T}$，计算前若干步归一化后的方向及 Rayleigh 商，解释为什么定理 123.1 在此不适用。

</div>

<div data-mb-exercise="ch123-ex05">

**123.5** 取 $A=\operatorname{diag}(2,5)$、单位向量 $x=(3/5,4/5)^{\mathsf T}$ 及 $\nu=4$。求残差范数，确定最近的真实特征值，并用残差证书估计与目标方向 $e_2$ 的角度正弦。

</div>
