# 第一百三十九章 不同部件分拆的条件线性统计中心极限：投影掉能量与部件数方向

前几章研究了部件数、能量及极端尾部。在典型主体区域内，一个自然的问题是：当能量和部件数被精确固定后，某些线性统计量的波动怎样改变？本章通过带测试函数的二维整数 Fourier 反演，证明有限组线性统计在精确整数约束下仍具有条件 Gaussian 极限。它的协方差恰是原协方差去掉约束方向后的 Schur 补，这比单纯的联合中心极限定理更强。

## 139.1 测试函数和协方差积分

沿用第135章 Gibbs 变量，$t\downarrow0$、$b$ 在固定紧区间 $I$ 中；令

$$
p_b(x)=\frac1{1+e^{x-b}},\quad q_b(x)=p_b(x)(1-p_b(x)),\quad
K=\sum_{j\ge1}\xi_j,\quad X=\sum_{j\ge1}j\xi_j,
$$

其中独立 $\xi_j$ 的成功率为 $p_b(tj)$。设 $k_{t,b}=\mathbb EK$、$m_{t,b}=\mathbb EX$。取固定 $\ell\ge1$ 及实函数向量 $\psi=(\psi_1,\ldots,\psi_\ell)^T$，各 $\psi_i$ 在 $[0,\infty)$ 上有界、在任一有限区间 Riemann 可积。例如有界连续函数或有限阈值的指标函数都允许。定义

$$
Y_{t,b}=\begin{pmatrix}\sqrt t(K-k_{t,b})\\t^{3/2}(X-m_{t,b})\end{pmatrix},\qquad
W_{t,b}=\sqrt t\sum_{j\ge1}\psi(tj)(\xi_j-p_b(tj)).
$$

成功集合几乎必然有限，且确定性中心化和因 $p_b(tj)$ 可和而绝对收敛，所以这些和定义明确。记 $e(x)=(1,x)^T$，定义相应积分矩阵

$$
\Sigma_b=\int_0^\infty e(x)e(x)^T q_b(x)dx,\quad
B_b=\int_0^\infty e(x)\psi(x)^Tq_b(x)dx,\quad
C_b^\psi=\int_0^\infty\psi(x)\psi(x)^Tq_b(x)dx .
$$

这里 $C_b^\psi$ 是 $\ell\times\ell$ 矩阵，不同于第135章的标量 $C(b)$。已知

$$
\Sigma_b=
\begin{pmatrix}A(b)&L(b)\\L(b)&2C(b)\end{pmatrix}\succ0,
$$

且在紧 $I$ 上有统一正常数的最小特征值下界。其余两个矩阵也有限且依赖于 $b$ 连续，因为各函数有界，而 $q_b(x)$ 在紧参数范围一致受 $Ce^{-x}$ 支配。

对缩放向量 $(Y_{t,b},W_{t,b})$，协方差是以 $t\sum_j$ 近似的上述块矩阵

$$
\Gamma_b=\begin{pmatrix}\Sigma_b&B_b\\B_b^T&C_b^\psi\end{pmatrix}.
$$

Riemann 和在 $b\in I$ 上一致趋积分：先在固定有限区间对各有界 Riemann 可积函数及连续权取 Riemann 和，再用统一指数尾包络控制截断外部分。关于参数的一致性可用 $\partial_b q_b$ 同样受指数包络支配所给的统一 Lipschitz 界，在紧参数上选有限网逼近。$\Gamma_b$ 总半正定，但不一定正定，因为某个线性统计可能是固定约束的线性组合。我们不需要排除这种退化。

## 139.2 联合中心展开本身还不够

对固定频率 $v\in\mathbb R^2,u\in\mathbb R^\ell$，联合特征函数的单项中心化变量为

$$
Z_j=\sqrt t\,[v^Te(tj)+u^T\psi(tj)](\xi_j-p_b(tj)).
$$

由 $|\psi|$ 有界、$b$ 范围紧及指数尾支配，

$$
\sum_j\mathbb E|Z_j|^3
\le t^{3/2}\sum_j|v^Te(tj)+u^T\psi(tj)|^3q_b(tj)
=O_{v,u,I}(t^{1/2}).
$$

单项方差的上界为 $O(t)$，总方差由第1节矩积分一致趋向 $(v,u)^T\Gamma_b(v,u)$，这里将 $(v,u)$ 视为列拼接。用第135章同一 Taylor 和对数展开（$\mathbb E Z_j=0$，三阶余项可和并趋零，单项差平方和趋零）可得

$$
\sup_{b\in I}\left|
\mathbb E e^{iv^TY_{t,b}+iu^TW_{t,b}}-
\exp[-\tfrac12 (v,u)^T\Gamma_b(v,u)]\right|\to0 .
$$

若只需无条件弱收敛，此式就足够。不过事件 $(K,X)=(k,n)$ 的概率是 $O(t^2)$，随 $t$ 趋零。一般联合中心极限定理不能直接除以这样的概率来推出条件中心极限：它仅控制固定大小的连续窗口概率。本章接着估计带线性统计测试的整数局部 Fourier 积分。

## 139.3 带测试的全基本域控制

在整数原频率 $(\theta,\varphi)\in[-\pi,\pi]^2$ 中，联合加权特征函数（忽略不影响模长的中心化相位）的因子为

$$
1-p_b(tj)+p_b(tj)e^{i(\theta+j\varphi+\sqrt t\,u^T\psi(tj))}.
$$

由 Bernoulli 单因子模的平方估计，乘积的模长至多

$$
\exp\left[-2\sum_{j\ge1} q_b(tj)
\sin^2\left((\theta+j\varphi+\sqrt t\,u^T\psi(tj))/2\right)\right].
$$

对实数 $a,d$，因 $|\sin(a+d)-\sin a|\le|d|$，且实数 $x,y$ 满足 $(x+y)^2\ge x^2/2-y^2$（完成平方），有

$$
\sin^2(a+d)\ge\tfrac12\sin^2 a-d^2.
$$

因此上述加权乘积的模长至多

$$
\exp\left[\tfrac t2\sum_j q_b(tj)|u^T\psi(tj)|^2\right]
\exp\left[-\sum_j q_b(tj)\sin^2((\theta+j\varphi)/2)\right].
$$

第1个因子对固定 $u$ 一致有界，因为 $t\sum_j q_b(tj)=O(1)$；第2个因子正是第135章原特征函数指数控制的减半版，仍有同样形状的低频 Gaussian 与高频指数界。记 $L_t=\lfloor1/t\rfloor$，得到

$$
|\Phi_{t,b,u}(\theta,\varphi)|\le C_u
\begin{cases}
e^{-c_I(L_t\theta^2+L_t^3\varphi^2)},&|\varphi|\le1/L_t,\\
e^{-c_I L_t},&1/L_t<|\varphi|\le\pi.
\end{cases}
$$

常数对 $b$ 在紧集内一致，$C_u$ 可依赖该固定测试频率。这一步非常重要：即使 $\psi$ 有跳点，也只用其有界性，不会因加入统计量而失去完整基本域控制。

## 139.4 条件特征函数与 Schur 补极限

取整数目标 $k,n$ 与 $t,b$ 同时变化，假设 $b\to b_0\in I$ 且

$$
c_t=\begin{pmatrix}\sqrt t(k-k_{t,b})\\ t^{3/2}(n-m_{t,b})\end{pmatrix}
\longrightarrow c\in\mathbb R^2.
$$

事件 $E_t=\{K=k,X=n\}$ 的概率由第135章局部极限给

$$
t^{-2}\mathbb P(E_t)\to
g_{b_0}(c)>0,\qquad
g_b(c)=\frac{\exp(-c^T\Sigma_b^{-1}c/2)}{2\pi\sqrt{\det\Sigma_b}}.
$$

对分子，整数 Fourier 反演给

$$
t^{-2}\mathbb E[e^{iu^T W_{t,b}}1_{E_t}]
=\frac1{(2\pi)^2}\int_{\mathcal R_t} e^{-iv^Tc_t}
\mathbb E[e^{iv^TY_{t,b}+iu^TW_{t,b}}]dv,
$$

其中 $\mathcal R_t=[-\pi/\sqrt t,\pi/\sqrt t]\times[-\pi/t^{3/2},\pi/t^{3/2}]$。这来自整数频率变元 $\theta=\sqrt t\,v_1,\varphi=t^{3/2}v_2$，Jacobian 正是 $t^2$。第3节保证低频缩放积分由统一 $C_u e^{-c|v|^2}$ 支配，而高频区积分绝对值不超过 $4\pi^2 t^{-2}C_u e^{-c_I L_t}\to0$。低频区域最终覆盖每个固定 $v$，第2节点态联合高斯极限结合 $c_t\to c$，由支配收敛得到分子的极限为

$$
\frac1{(2\pi)^2}\int_{\mathbb R^2}
e^{-iv^Tc}\exp[-\tfrac12(v^T\Sigma v+2v^TB u+u^TC^\psi u)]dv
$$

其中 $\Sigma,B,C^\psi$ 为 $b_0$ 处的矩阵。计算这个积分：将 $v$ 用实平移 $w=v+\Sigma^{-1}B u$，所以平方部分变成 $w^T\Sigma w$ 与 $u^T(C^\psi-B^T\Sigma^{-1}B)u$，振荡相位给额外 $e^{iu^TB^T\Sigma^{-1}c}$。剩余 Gaussian Fourier 反演就是 $g_{b_0}(c)$。除以分母后得到

$$
\boxed{
\mathcal L(W_{t,b}\mid E_t)
\ \xrightarrow{\ d\ }\
\mathcal N_\ell\big(B^T\Sigma^{-1}c,\
C^\psi-B^T\Sigma^{-1}B\big).}
$$

最后使用 Lévy 特征函数连续性定理。这个高斯分布允许退化：其协方差为半正定 Schur 补，不需假设严格正定。证明首先精确控制趋零概率的整数分母，才进行比值和弱极限。

## 139.5 作为加权 $L^2$ 正交投影的条件协方差

在实 Hilbert 空间 $L^2([0,\infty),q_{b_0}(x)dx)$ 中，约束函数是 $1,x$，它们的 Gram 矩阵为 $\Sigma$，严格正定。对任意 $u\in\mathbb R^\ell$，令 $\varphi(x)=u^T\psi(x)$。它在 $\operatorname{span}\{1,x\}$ 上的正交投影系数为 $\Sigma^{-1}Bu$，因为正规方程 $\int e(\varphi-\alpha^T e)q=\!Bu-\Sigma\alpha=0$。因此

$$
u^T(C^\psi-B^T\Sigma^{-1}B)u
=\int_0^\infty[\varphi(x)-(\Sigma^{-1}Bu)^Te(x)]^2 q_{b_0}(x)dx .
$$

所以 Schur 补半正定，而且该方向恰在 $\varphi$ 属于约束跨度（加权几乎处处意义）时退化。这说明条件化精确消去了约束方向的 Gaussian 波动，并不意味着所有观测之间都变成不相关。

特别当只固定 $X=n$、取 $b=0$ 时，同样证明可以把二维约束缩为一维：在第3节取 $\theta=0$，其低频只需 $e^{-c v^2}$、高频积分至多 $C t^{-3/2}e^{-cL_t}$，Jacobian 为 $t^{3/2}$。第132章一维局部极限提供正分母。若 $t^{3/2}(n-m_{t,0})\to c_x$，则条件 Gaussian 均值和协方差分别为

$$
\frac{\left(\int_0^\infty x\psi(x)q_0(x)dx\right)c_x}{2C(0)},\qquad
C_0^\psi-\frac{gg^T}{2C(0)},\quad g=\int_0^\infty x\psi(x)q_0(x)dx .
$$

这里只投影掉能量函数 $x$，而不投影掉部件数函数 $1$。下一章将把以上条件中心极限用于累计高度函数，精确得到宏观形状及高度协方差核。

## 习题

<div data-mb-exercise="ch139-ex01">

计算联合缩放统计的块协方差并验证 Riemann 和对紧参数的一致性、联合中心特征函数展开。

</div>

<div data-mb-exercise="ch139-ex02">

证明正弦平方的扰动下界，并利用原整数基本域估计导出带有界测试统计的全频控制。

</div>

<div data-mb-exercise="ch139-ex03">

完成二维整数反演及 Gaussian 积分，从分子和分母的相同局部尺度推出条件中心极限定理。

</div>

<div data-mb-exercise="ch139-ex04">

验证 Schur 补的正交投影解释和退化条件，说明精确固定两个整数约束为何削减两个方向的极限方差。

</div>

<div data-mb-exercise="ch139-ex05">

推导仅固定能量的一维条件中心极限及其单约束协方差；用 $\psi=1$ 连接第134章条件部件数方差。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十九章)
