# 第一百三十九章　互异正整数分拆的条件线性统计中心极限定理与 Schur 补

本章研究精确固定能量和部件数条件下的有限组有界线性统计量。利用带测试函数的二维整数 Fourier 反演，证明条件中心极限定理并给出其协方差的 Schur 补表达。证明涉及消失概率条件事件的精确局部估计，不能仅由联合中心极限定理推出。

## 139.1 测试函数与联合协方差积分

沿用第135章 Gibbs 变量，$t\downarrow0$、$b$ 在固定紧区间 $I$ 中；令

$$
p_b(x)=\frac1{1+e^{x-b}},\quad q_b(x)=p_b(x)(1-p_b(x)),\quad
K=\sum_{j\ge1}\xi_j,\quad X=\sum_{j\ge1}j\xi_j,
$$

其中独立 $\xi_j$ 的成功率为 $p_b(tj)$。设 $k_{t,b}=\mathbb EK$、$m_{t,b}=\mathbb EX$。取固定正整数 $\ell\ge1$ 及实函数向量 $\psi=(\psi_1,\ldots,\psi_\ell)^T$，各 $\psi_i$ 在 $[0,\infty)$ 上有界、在任一有限区间 Riemann 可积。例如有界连续函数或有限阈值的指标函数都允许。定义

$$
Y_{t,b}=\begin{pmatrix}\sqrt t(K-k_{t,b})\\t^{3/2}(X-m_{t,b})\end{pmatrix},\qquad
W_{t,b}=\sqrt t\sum_{j\ge1}\psi(tj)(\xi_j-p_b(tj)).
$$

成功集合几乎必然有限，且中心化所包含的确定性级数因 $p_b(tj)$ 可和而绝对收敛，故上述随机级数具有明确定义；中心化坐标的方差尾和趋于零，故部分和还在 $L^2$ 中收敛，协方差可逐项求和。记 $e(x)=(1,x)^T$，定义相应积分矩阵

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

且在紧区间 $I$ 上，最小特征值有统一的正常数下界。其余两个矩阵均为有限矩阵，且关于 $b$ 连续，因为各测试函数有界，约束向量的坐标增长至多线性，而 $q_b(x)$ 在参数紧集上一致受 $C_Ie^{-x}$ 支配，因此相关矩阵被积函数受 $C(1+x^2)e^{-x}$ 型可积包络支配。

对缩放向量 $(Y_{t,b},W_{t,b})$，协方差矩阵由 $t\sum_j$ 形式的 Riemann 和给出，相应的极限块矩阵为

$$
\Gamma_b=\begin{pmatrix}\Sigma_b&B_b\\B_b^T&C_b^\psi\end{pmatrix}.
$$

Riemann 和在 $b\in I$ 上一致趋于相应积分：先在固定有界区间对各有界 Riemann 可积函数乘连续权函数取 Riemann 和，再用统一指数尾包络控制区间外尾部。关于参数的一致性可用 $\partial_b q_b$ 同样受指数包络支配所给的统一 Lipschitz 界，在紧参数上取有限参数网格作近似；这里级数与导数的公共包络在紧区间外具有一致的求和尾界。$\Gamma_b$ 总是半正定，但不一定正定，因为某个线性统计可能是固定约束的线性组合。以下允许协方差矩阵退化。

## 139.2 联合中心特征函数的展开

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

单项方差的上界为 $O(t)$，总方差由第1节矩积分一致趋向 $(v,u)^T\Gamma_b(v,u)$，这里将 $(v,u)$ 视为拼接的列向量。采用第135章的 Taylor 展开与复对数展开（$\mathbb E Z_j=0$，三阶余项可和并趋零，单项差平方和趋零）可得

$$
\sup_{b\in I}\left|
\mathbb E e^{iv^TY_{t,b}+iu^TW_{t,b}}-
\exp[-\tfrac12 (v,u)^T\Gamma_b(v,u)]\right|\to0 .
$$

当参数收敛到固定值时，该式给出联合无条件弱极限所需的特征函数估计；参数只在紧区间移动时，式中目标高斯协方差矩阵也随之变化。不过事件 $(K,X)=(k,n)$ 的概率由第135章一致局部极限定理知为 $O(t^2)$，随 $t$ 趋零。一般联合中心极限定理不能直接用于上述消失概率条件事件：它不提供所需的格点概率尺度的误差界。以下估计带线性统计测试的整数局部 Fourier 积分。

## 139.3 带测试函数的全频域特征函数估计

在整数频率 $(\theta,\varphi)\in[-\pi,\pi]^2$ 中，联合加权特征函数（除去不影响模长的中心化相位）的因子为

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

第一个因子对固定 $u$ 一致有界，因为 $t\sum_j q_b(tj)=O(1)$；第二个因子为第135章原特征函数模长上界中指数系数减半后的表达式，仍给出低频高斯包络和高频指数衰减。记 $L_t=\lfloor1/t\rfloor$，得到

$$
|\Phi_{t,b,u}(\theta,\varphi)|\le C_u
\begin{cases}
e^{-c_I(L_t\theta^2+L_t^3\varphi^2)},&|\varphi|\le1/L_t,\\
e^{-c_I L_t},&1/L_t<|\varphi|\le\pi.
\end{cases}
$$

常数对 $b$ 在紧集内一致，$C_u$ 可依赖该固定测试频率。即使 $\psi$ 有跳点，上述证明仅需其有界性，仍可获得整个基本频域的估计。

## 139.4 条件特征函数与 Schur 补

设整数目标 $k,n$ 与 $t,b$ 同时变化，假设 $b\to b_0\in I$ 且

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

其中 $\mathcal R_t=[-\pi/\sqrt t,\pi/\sqrt t]\times[-\pi/t^{3/2},\pi/t^{3/2}]$。这来自整数频率变元 $\theta=\sqrt t\,v_1,\varphi=t^{3/2}v_2$，Jacobi 行列式为 $t^2$。第3节保证低频缩放积分由统一 $C_u e^{-c|v|^2}$ 支配，而高频区积分绝对值不超过 $4\pi^2 t^{-2}C_u e^{-c_I L_t}\to0$。低频区域最终覆盖每个固定 $v$，第139.2节联合特征函数的点态极限结合 $c_t\to c$，由支配收敛得相应归一化分子的极限

$$
\frac1{(2\pi)^2}\int_{\mathbb R^2}
e^{-iv^Tc}\exp[-\tfrac12(v^T\Sigma v+2v^TB u+u^TC^\psi u)]dv
$$

其中 $\Sigma,B,C^\psi$ 为 $b_0$ 处的矩阵。为计算该积分，作 $v$ 的实平移 $w=v+\Sigma^{-1}B u$，二次型分解为 $w^T\Sigma w$ 与 $u^T(C^\psi-B^T\Sigma^{-1}B)u$，相位因子另外产生 $e^{iu^TB^T\Sigma^{-1}c}$。余项的高斯 Fourier 反演等于 $g_{b_0}(c)$。除以分母后得到

$$
\boxed{
\mathcal L(W_{t,b}\mid E_t)
\ \xrightarrow{\ d\ }\
\mathcal N_\ell\big(B^T\Sigma^{-1}c,\
C^\psi-B^T\Sigma^{-1}B\big).}
$$

最后使用 Lévy 特征函数连续性定理。这个高斯分布允许退化：其协方差为半正定 Schur 补，不需假设严格正定。上述条件极限依赖分子、分母在相同尺度上的局部渐近。

## 139.5 加权 $L^2$ 正交投影与条件协方差

在实 Hilbert 空间 $L^2([0,\infty),q_{b_0}(x)dx)$ 中，约束函数是 $1,x$，它们的 Gram 矩阵为 $\Sigma$，严格正定。对任意 $u\in\mathbb R^\ell$，令 $\varphi(x)=u^T\psi(x)$。它在 $\operatorname{span}\{1,x\}$ 上的正交投影系数为 $\Sigma^{-1}Bu$，因为正交投影的正规方程 $\int e(\varphi-\alpha^T e)q=\!Bu-\Sigma\alpha=0$。因此

$$
u^T(C^\psi-B^T\Sigma^{-1}B)u
=\int_0^\infty[\varphi(x)-(\Sigma^{-1}Bu)^Te(x)]^2 q_{b_0}(x)dx .
$$

所以 Schur 补半正定，且当且仅当 $\varphi$ 属于约束函数的线性张成空间（加权几乎处处意义）时，该方向的方差为零。这说明条件化对应去除高斯极限中的约束分量，并不意味着所有观测之间都变成不相关。

特别地，只固定 $X=n$、取 $b=0$ 时，可将上述证明改为一维整数反演：在第3节取 $\theta=0$，低频由 $C_u e^{-c v^2}$ 支配、高频积分至多 $C_u t^{-3/2}e^{-cL_t}$，Jacobi 行列式为 $t^{3/2}$。若 $n$ 为随 $t$ 变化的非负整数且 $t^{3/2}(n-m_{t,0})\to c_x$，第132章一维局部极限给分母除以 $t^{3/2}$ 后趋于方差 $2C(0)$ 的中心高斯密度在 $c_x$ 处的正值。因此条件高斯均值和协方差分别为

$$
\frac{\left(\int_0^\infty x\psi(x)q_0(x)dx\right)c_x}{2C(0)},\qquad
C_0^\psi-\frac{gg^T}{2C(0)},\quad g=\int_0^\infty x\psi(x)q_0(x)dx .
$$

这里仅去除能量函数 $x$ 所张成子空间上的分量，而不去除部件数函数 $1$。下一章将把以上条件中心极限用于累计高度函数，推导极限形状与高度协方差核。

## 139.6 习题

<div data-mb-exercise="ch139-ex01">

计算联合缩放统计的块协方差并验证 Riemann 和对紧参数的一致性、联合中心特征函数展开。

</div>

<div data-mb-exercise="ch139-ex02">

证明正弦平方的扰动下界，并利用原整数基本域估计导出带有界测试统计的全频域估计。

</div>

<div data-mb-exercise="ch139-ex03">

完成二维整数反演及高斯积分，从分子和分母的相同局部尺度推出条件中心极限定理。

</div>

<div data-mb-exercise="ch139-ex04">

验证 Schur 补的正交投影解释和退化条件，说明精确固定两个整数约束如何去除约束子空间对应的极限波动。

</div>

<div data-mb-exercise="ch139-ex05">

推导仅固定能量的一维条件中心极限及其单约束协方差；用 $\psi=1$ 连接第134章条件部件数方差。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十九章)
