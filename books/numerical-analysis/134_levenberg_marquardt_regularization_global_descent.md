# 第一百三十四章 Levenberg–Marquardt：秩亏时仍可解的阻尼与下降证书

Gauss–Newton 可能因 Jacobian 列秩不足而没有唯一模型解，也可能因残差曲率很大而使一个完整步发散。本章给线性最小二乘模型增加各向同性二次阻尼，以实际目标下降检验步长；再证明只要目标值有下界、相关导数在搜索区域内有统一控制，就有一阶驻点的复杂度保证。最后说明为什么在零残差附近可以把阻尼逐步退去，而不损失上章的二阶收敛。

## 134.1 阻尼模型、预测下降和奇异值滤波

沿用第133章的 $f=\|r\|^2/2$、$g=J^Tr$、$G=J^TJ$。给定 $\lambda>0$，Levenberg–Marquardt（LM）步是下列严格凸二次问题的唯一解：

$$
\min_s\left\{\tfrac12\|r+Js\|^2+\tfrac\lambda2\|s\|^2\right\},\qquad
(G+\lambda I)s_\lambda=-g .
$$

这里 $\lambda>0$ 已保证可逆，不要求 Jacobian 列满秩。若 $J$ 采用紧奇异值分解 $J=U\Sigma V^T$，正奇异值为 $\sigma_i$，则

$$
s_\lambda=-\sum_{\sigma_i>0}
\frac{\sigma_i}{\sigma_i^2+\lambda}(u_i^Tr)v_i .
$$

模型忽略 $\ker J$ 中无法改变线性残差的方向，阻尼又把解中这些方向唯一确定为零。由 $(\sigma-\sqrt\lambda)^2\ge0$ 可知 $\sigma/(\sigma^2+\lambda)\le1/(2\sqrt\lambda)$，所以 $\|s_\lambda\|\le\|r\|/(2\sqrt\lambda)$。另一方面正定逆范数给出 $\|s_\lambda\|\le\|g\|/\lambda$，后者在大阻尼分析中更方便。

当 $\lambda\downarrow0$ 时，每个正奇异值系数趋于 $1/\sigma_i$，故固定 $J,r$ 的步趋于最小范数线性最小二乘解 $-J^\dagger r$。这一定点极限不意味着在随迭代改变并趋于秩亏的 Jacobian 上也可无条件交换极限。

真实目标值不含阻尼。故定义相对于未加阻尼残差模型的预测下降

$$
P=q_x(0)-q_x(s_\lambda)
=-g^Ts_\lambda-\tfrac12s_\lambda^TGs_\lambda
=\tfrac12s_\lambda^TGs_\lambda+\lambda\|s_\lambda\|^2.
$$

它还有另一个精确表示

$$
P=\tfrac12g^T(G+\lambda I)^{-1}g+\tfrac\lambda2\|s_\lambda\|^2 .
$$

若 $g\ne0$，则 $P>0$。实际下降 $A=f(x)-f(x+s_\lambda)$ 与预测下降的比值 $\rho=A/P$ 反映残差线性化是否可信。阻尼虽然参与步的计算，却不应被误当成真实目标的一部分。

## 134.2 明确的全局验收算法

设 $f$ 在 $\mathbb R^n$ 上连续可微，$r$ 连续可微，初始子水平集 $K=\{x:f(x)\le f(x_0)\}$。假设存在 $R>0$、$L\ge0$，使 $\nabla f$ 在每条从 $x\in K$ 出发、长度至多 $R$ 的线段上满足 Lipschitz 常数 $L$；同时 $\|g(x)\|\le B$、$\|J(x)\|\le M$ 对所有 $x\in K$ 成立。若 $K$ 紧而 $r$ 二次连续可微，这些条件可由其闭 $R$ 邻域上的连续导数界得到。也允许在非紧集合上直接验证这些界。目标 $f\ge0$，天然有下界。

选择固定参数 $0<\eta<1$、$\lambda_{\min}>0$、增长因子 $\tau>1$。每个外层点先检测 $g=0$（此时已驻点）。否则从 $\lambda=\lambda_{\min}$ 开始，求解 LM 步，计算 $\rho$；若 $\rho\ge\eta$，接受试点 $x+s_\lambda$；否则令 $\lambda\gets\tau\lambda$ 重试。

证明内层搜索有限终止。定义

$$
\Lambda=\max\left\{\lambda_{\min},B/R,\frac{L}{2(1-\eta)}\right\}.
$$

若 $\lambda\ge\Lambda$，则 $\|s_\lambda\|\le B/\lambda\le R$。从梯度沿线段积分可得

$$
f(x+s_\lambda)\le f(x)+g^Ts_\lambda+\tfrac L2\|s_\lambda\|^2.
$$

因此 $A\ge P-L\|s_\lambda\|^2/2$，且 $P\ge\lambda\|s_\lambda\|^2$，所以

$$
\rho\ge1-\frac{L}{2\lambda}\ge\eta.
$$

于是每个外层点最多

$$
N_{\rm try}=1+\left\lceil
\frac{\log(\Lambda/\lambda_{\min})}{\log\tau}
\right\rceil
$$

次模型解与试点目标评价，即一定接受。被接受阻尼满足 $\lambda\le\overline\lambda=\tau\Lambda$；目标下降 $\eta P>0$ 保证新点仍在 $K$，所以每个外层都能重复使用相同的常数。算法不要求提前知道 $B,M,L,R$，但复杂度证明需要它们存在。

## 134.3 一阶复杂度与整序列驻点残差

由 $G+\lambda I\preceq(M^2+\overline\lambda)I$，逆矩阵的谱下界与预测下降的第二种表达式给出

$$
P\ge\frac{\|g(x)\|^2}{2(M^2+\overline\lambda)},\qquad
f(x)-f(x_+)\ge
\frac{\eta\|g(x)\|^2}{2(M^2+\overline\lambda)}.
$$

若未有限停机，求和并令 $f_{\inf}=\inf_{x\in K} f(x)\ge0$，有

$$
\sum_{k=0}^{\infty}\|g(x_k)\|^2
\le \frac{2(M^2+\overline\lambda)(f(x_0)-f_{\inf})}{\eta}
=:C.
$$

故全序列梯度范数趋于零，任意收敛子列的极限都是驻点。此外在前 $N\ge1$ 个外层点中，

$$
\min_{0\le k<N}\|g(x_k)\|\le\sqrt{C/N}.
$$

若给定 $\varepsilon>0$，检查前 $\max\{1,\lceil C/\varepsilon^2\rceil\}$ 个点足以找到梯度范数不超过 $\varepsilon$ 的点。总试点评价数不超过这一外层数量乘 $N_{\rm try}$（并另计各外层构造模型的残差和 Jacobian）。这是一阶非凸保证；本章没有从仅有驻点残差推出全局极小性，也没有在一般情况下保证整序列位置收敛。事实上若 Jacobian 在不同点有秩亏，驻点甚至可能使所有残差都不为零。

## 134.4 何时可以减少阻尼而保留二阶速度

回到第133章的零残差根 $x_*$，设 $J_*$ 列满秩，$J$ 局部 Lipschitz，记 $\sigma_*=\sigma_{\min}(J_*)>0$。充分小邻域有 $\|(G+\lambda I)^{-1}\|\le4/\sigma_*^2$ 对 $\lambda\ge0$ 成立。沿误差 $e=x-x_*$，LM 误差恒等式为

$$
e_+=(G+\lambda I)^{-1}\{ \lambda e-J^T[r(x)-J(x)e]\}.
$$

在这个邻域内 $\|J\|\le M_*$，上一章的积分余项界给出

$$
\|e_+\|\le\frac4{\sigma_*^2}
\left(\lambda\|e\|+\frac{M_* L_r}{2}\|e\|^2\right),
$$

其中 $L_r$ 是局部 Jacobian 的 Lipschitz 常数。选择 $\lambda_{\rm loc}=c\|g(x)\|$，$c>0$，因为 $g(x)=O(\|e\|)$，所以 $\lambda_{\rm loc}=O(\|e\|)$，步的误差满足二阶上界。还必须验证这一步真的能通过验收。

令 $s=s_{\lambda_{\rm loc}}$，并假设整个试点线段留在局部球内（$\|s\|=O(\|e\|)$，缩小初始球可确保）。残差的 Taylor 余项 $d=r(x+s)-r(x)-Js$ 满足 $\|d\|\le L_r\|s\|^2/2$，从平方展开精确得到

$$
|A-P|\le\|r(x)+Js\|\tfrac{L_r}{2}\|s\|^2
+\tfrac{L_r^2}{8}\|s\|^4 .
$$

因 $r=O(\|e\|)$、$s=O(\|e\|)$ 且 $G\succeq(\sigma_*^2/4)I$，

$$
P\ge \tfrac{\sigma_*^2}{8}\|s\|^2,\quad
|\rho-1|\le C_1\|e\|+C_2\|s\|^2\longrightarrow0
$$

（$g\ne0$ 时 $s\ne0$）。因此任意固定 $\eta<1$ 下，足够靠近根的这种试步都会被接受。这里局部没有非零驻点聚集到根：$g(x)=G_*e+o(\|e\|)$，故充分小穿孔邻域内 $g\ne0$。

可以把它与第2节算法合并：每个外层先试 $\lambda=c\|g\|$，若 $\rho\ge\eta$ 就接受，否则执行原来固定正下界的阻尼搜索。全局仍满足第3节同类下降界，只需把阻尼上界换成 $\max(\overline\lambda,cB)$，每个外层最多增加一次试点；局部正规地进入小球后，首个试步总被接受，缩小该球可使二阶误差递推把后续点保持在球内。因此全局安全层并不要求牺牲局部收敛速度。

## 134.5 非零残差时正阻尼可以稳定严格极小点

设一般驻点 $g(x_*)=0$，$G_*$ 正定，且真实 Hessian $H_*=G_*+S_*$ 正定。固定 $\lambda>0$ 的 LM 映射 $T_\lambda=x-(G+\lambda I)^{-1}g$ 在该点的导数为

$$
DT_\lambda(x_*)=I-(G_*+\lambda I)^{-1}H_*.
$$

令 $W=G_*+\lambda I$。在 $W$ 内积中这一导数自伴；其诱导范数小于一当且仅当

$$
0\prec W^{-1/2}H_*W^{-1/2}\prec2I.
$$

左侧由真实 Hessian 正定保证；右侧等价于 $H_*\prec2W$，当 $\lambda>\|H_*\|/2$ 时充分成立。故足够大的固定阻尼能把整步变为局部收缩（使用映射导数连续性和线段积分，与第133章相同）。这一结论针对固定阻尼映射，不等价于任何自适应控制器都能实现最快收敛。

对上章的残差 $r=(x,c+ax^2/2)^T$，在根 $0$ 有 $G_*=1$、$S_*=ac$，导数等于

$$
T_\lambda'(0)=\frac{\lambda-ac}{1+\lambda}.
$$

若 $ac>1$，无阻尼整步排斥；而 $\lambda>(ac-1)/2$ 时导数绝对值小于一，局部收缩。取 $\lambda=ac$，该特例的导数为零，实际上

$$
T_{ac}(x)=\frac{a^2x^3/2}{1+ac+a^2x^2},
$$

是三阶局部误差递推。这不说明未知问题可以直接选出最优阻尼，因为 $ac$ 正是这个特例的被忽略曲率。

## 习题

<div data-mb-exercise="ch134-ex01">

用奇异值分解求 LM 步，给出两种范数界和固定矩阵下的最小范数极限。推导两种预测下降公式。

</div>

<div data-mb-exercise="ch134-ex02">

在第2节假设下，证明阻尼搜索的有限试点次数及被接受阻尼的统一上界。说明为什么至少一个安全候选一定存在。

</div>

<div data-mb-exercise="ch134-ex03">

导出单步梯度平方下降界、全序列梯度趋零与一阶复杂度。给出秩亏且驻点残差非零的简单例子。

</div>

<div data-mb-exercise="ch134-ex04">

证明零残差满列秩下 $\lambda=c\|g\|$ 的二阶误差界及 $\rho\to1$，再证明与全局后备搜索结合仍保留一阶复杂度。

</div>

<div data-mb-exercise="ch134-ex05">

推导固定阻尼在一般严格极小点的加权收缩判据。对正文二分量残差求使导数绝对值严格小于一的所有正阻尼值，并计算 $\lambda=ac$ 时的准确收敛阶。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十四章)
