# 第一百二十三章　幂迭代与移位逆迭代

求矩阵全部特征值并不总是必要的。如果只关心模最大的特征值及其方向，可以从任意具有适当分量的初始向量出发，反复乘矩阵来逐渐抑制其他特征方向。若希望找到接近某个指定实数的特征值，则先对矩阵进行移位，再用逆作用放大距离该数最近的谱方向。本章以实对称或复 Hermitian 矩阵为对象，从正交谱展开直接证明这两种基本迭代的收敛条件和误差估计，并明确它们何时不能找到目标。

## 123.1 幂迭代的角度收敛率

设 $A=A^*\in\mathbb C^{n\times n}$，其中 $n\ge2$。取一组正交归一特征基 $u_1,\ldots,u_n$，对应实特征值 $\lambda_1,\ldots,\lambda_n$，按模排列且假定
$$
|\lambda_1|>|\lambda_2|\ge\cdots\ge|\lambda_n|.
\tag{123.1}
$$
特别地 $\lambda_1\ne0$。取任意非零初始向量 $x_0=\sum_i c_i u_i$，条件是 $c_1\ne0$。定义归一化幂迭代
$$
x_{k+1}=\frac{Ax_k}{\|Ax_k\|},\qquad k\ge0.
$$
因初始第一特征分量非零，乘 $A$ 后这一分量始终非零，所以每一步都可进行。写
$$
\rho=\frac{|\lambda_2|}{|\lambda_1|}\in[0,1).
$$
向量与目标特征直线的角度 $\theta_k\in[0,\pi/2)$ 定义为
$$
\cos\theta_k=\frac{|u_1^*x_k|}{\|x_k\|},\qquad
\tan\theta_k=\frac{\|x_k-u_1u_1^*x_k\|}{|u_1^*x_k|}.
$$

**定理 123.1。** 在 (123.1) 和 $c_1\ne0$ 下，对每个 $k\ge1$，
$$
\tan\theta_k\le\rho^k\tan\theta_0.
\tag{123.2}
$$

**证明。** 归一化不改变向量所在直线，通过归纳知 $x_k$ 与 $A^kx_0$ 共线。谱展开给出
$$
A^kx_0=c_1\lambda_1^ku_1+\sum_{i=2}^n c_i\lambda_i^ku_i.
$$
因特征基正交归一，
$$
\tan^2\theta_k
=\frac{\sum_{i=2}^n |c_i|^2|\lambda_i|^{2k}}{|c_1|^2|\lambda_1|^{2k}}
\le\rho^{2k}\frac{\sum_{i=2}^n|c_i|^2}{|c_1|^2}
=\rho^{2k}\tan^2\theta_0.
$$
取平方根即得 (123.2)。$\square$

由此 $\theta_k\to0$，所以迭代向量所在的直线趋近目标特征直线。不能不加条件地声称向量本身一定收敛于 $u_1$：如果 $\lambda_1<0$，归一化后的主分量会在正负方向之间交替；复数初值还带有固定相位。角度定义忽略这些符号和相位，准确表达了所需的收敛。

若 $c_1=0$，初始向量完全位于其他特征方向张成的空间，此空间对 $A$ 不变，迭代不可能产生主分量。若两个最大模特征值相等而且符号不同，也可能发生目标直线不唯一或周期振荡。例如 $A=\operatorname{diag}(1,-1)$，$x_0=(1,1)^{\mathsf T}$，归一化后方向在 $(1,1)$ 与 $(1,-1)$ 之间交替。

## 123.2 Rayleigh 商的二阶角度误差

定义非零向量 $x$ 的 Rayleigh 商
$$
r(x)=\frac{x^*Ax}{x^*x}.
$$
设 $u_1$ 与 $\lambda_1$ 仍为上述目标特征对。令 $M=\max_{2\le i\le n}|\lambda_i-\lambda_1|$，则可由方向误差得到特征值近似误差。

**命题 123.2。** 对上述幂迭代的每个 $k\ge1$，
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
取绝对值，上界为 $M\sum_{i=2}^n|a_i|^2/\|x\|^2=M\sin^2\theta$。对迭代向量再使用 $\sin^2\theta_k\le\tan^2\theta_k$ 和定理 123.1，即得 (123.3)。$\square$

这一估计通常比角度收敛率快一倍指数：角度受 $\rho^k$ 控制，而 Rayleigh 商误差受 $\rho^{2k}$ 控制。原因是 Hermitian 矩阵的 Rayleigh 商在特征方向上的一阶方向变化消失，只留下其他特征分量的模平方。

例如 $A=\operatorname{diag}(4,2)$、$x_0=(1,1)^{\mathsf T}$。第 $k$ 步方向与 $(4^k,2^k)^{\mathsf T}$ 相同，故 $\tan\theta_k=2^{-k}$。其 Rayleigh 商是
$$
r(x_k)=\frac{4+2\cdot4^{-k}}{1+4^{-k}},
$$
因此与目标特征值 $4$ 的距离恰为 $2\cdot4^{-k}/(1+4^{-k})$，体现了二阶角度误差。

## 123.3 移位逆迭代

若目标是靠近给定实数 $\mu$ 的特征值，而不是模最大的特征值，假设 $\mu\notin\operatorname{spec}(A)$，令
$$
B_\mu=(A-\mu I)^{-1}.
$$
它仍为 Hermitian 矩阵，具有同一特征基，特征值是 $(\lambda_i-\mu)^{-1}$。因此距离 $\mu$ 最近的特征值，将成为逆矩阵的模最大特征值。

**定理 123.3。** 若唯一指标 $j$ 达到严格最小距离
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

**证明。** 逆矩阵 $B_\mu$ 的模最大特征值为 $|\lambda_j-\mu|^{-1}$，次大模为 $(\min_{i\ne j}|\lambda_i-\mu|)^{-1}$。前者严格较大，所以定理 123.1 应用于 $B_\mu$ 即得 (123.4)。求解线性方程所得 $y_k=B_\mu x_k$，与归一化的逆矩阵幂迭代完全一致。$\square$

若 $\mu$ 恰好是特征值，$A-\mu I$ 不可逆，上述实现不适用。若距离最近的两个特征值到 $\mu$ 的距离相等，则不具备严格谱比，也不能保证收敛到其中某个单一特征方向。

## 123.4 残差证书与目标识别

在任何迭代步骤中，对于单位向量 $x$ 和近似特征值 $\nu$，可直接计算残差 $e=Ax-\nu x$。谱展开得
$$
\|e\|^2=\sum_{i=1}^n|\lambda_i-\nu|^2|u_i^*x|^2
\ge \left(\min_i|\lambda_i-\nu|\right)^2.
$$
所以至少有一个真实特征值与 $\nu$ 的距离不超过 $\|e\|$。若额外知道指定目标以外的所有特征值都与 $\nu$ 相距至少 $\gamma>0$，则同一等式还给出
$$
\sin\angle(x,\mathbb C u_j)\le\|e\|/\gamma.
$$
这里假定目标特征方向由单个 $u_j$ 张成。残差小本身并不能保证找到了自己希望的特征值：不同的真实特征方向都可产生零残差。结合迭代的目标条件或明确的谱分离条件，才能同时控制方向与特征值定位。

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
