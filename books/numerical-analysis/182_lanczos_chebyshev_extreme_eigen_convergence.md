# 第一百八十二章 Chebyshev 多项式为何加速 Lanczos 极值收敛

第181章已说明 Lanczos 的每个 Ritz 向量都属于低次矩阵多项式作用在起始向量构成的空间。寻找最小特征值可视为在这个空间内寻找一个尽可能把目标谱分量放大、把其它分量压小的向量。Chebyshev 多项式恰能在整个非目标谱区间保持有界，同时在区间外迅速增长，由此可导出依赖谱隙和起始方向的指数型收敛界。

## 182.1 把 Rayleigh 商误差化成多项式过滤误差

设 $A$ 实对称、$n\ge2$，$\lambda_1<\lambda_2\le\cdots\le\lambda_n$。取单位初始向量 $q_1=\sum_i c_iv_i$（$v_i$ 是标准正交特征向量），并假定 $c_1\ne0$。对任意次数至多 $m-1$ 的实多项式 $p$，若 $p(\lambda_1)=1$，则

$$
z=p(A)q_1=c_1v_1+\sum_{i=2}^n c_ip(\lambda_i)v_i\ne0
$$

属于第181章的 $\mathcal K_m$，其 Rayleigh 商满足

$$
\frac{z^TAz}{z^Tz}-\lambda_1
=\frac{\sum_{i=2}^n(\lambda_i-\lambda_1)c_i^2p(\lambda_i)^2}
{c_1^2+\sum_{i=2}^n c_i^2p(\lambda_i)^2}.
$$

记 $\tan^2\varphi=(1-c_1^2)/c_1^2$（初始向量与第一特征直线夹角的正切平方），若 $\max_{x\in[\lambda_2,\lambda_n]}|p(x)|\le\eta$，该误差至多 $(\lambda_n-\lambda_1)\tan^2\varphi\,\eta^2$。由于最小 Ritz 值 $\theta_1^{(m)}$ 是该空间全部非零向量 Rayleigh 商的最小值，

$$
0\le\theta_1^{(m)}-\lambda_1
\le(\lambda_n-\lambda_1)\tan^2\varphi\,\eta^2 .
$$

为了证明收敛速度，可以构造一个合适的 $p$ 而不需要实际求它的系数；标准 Lanczos 递推在 Krylov 空间中自动作更优的子空间极小化。

## 182.2 在非目标谱区间压住多项式

设 $\lambda_2<\lambda_n$，定义仿射坐标

$$
x(\lambda)=\frac{2\lambda-\lambda_n-\lambda_2}{\lambda_n-\lambda_2},\qquad
a=1+\frac{2(\lambda_2-\lambda_1)}{\lambda_n-\lambda_2}>1.
$$

于是非目标谱区间被映到 $[-1,1]$，$x(\lambda_1)=-a$。Chebyshev 多项式用 $T_0(x)=1,T_1(x)=x,T_{j+1}(x)=2xT_j(x)-T_{j-1}(x)$ 定义。三角恒等式给出 $T_j(\cos t)=\cos jt$，故在 $[-1,1]$ 上绝对值不超过1。若 $a>1$，令 $\zeta=a+\sqrt{a^2-1}>1$，它满足 $\zeta+\zeta^{-1}=2a$，递推及初始值给

$$
T_j(a)=\frac{\zeta^j+\zeta^{-j}}2,\qquad
T_j(-a)=(-1)^jT_j(a).
$$

因此 $T_j(a)>0$，取

$$
p_m(\lambda)=\frac{T_{m-1}(x(\lambda))}{T_{m-1}(-a)}
$$

就有 $p_m(\lambda_1)=1$ 且在非目标谱区间的绝对值至多 $1/T_{m-1}(a)$。

**定理（Krylov 极小 Ritz 值的 Chebyshev 界）。** 在上面的简单最小根、非零起始分量与非退化剩余谱区间假设下，

$$
0\le\theta_1^{(m)}-\lambda_1
\le\frac{(\lambda_n-\lambda_1)\tan^2\varphi}{T_{m-1}(a)^2}
\le4(\lambda_n-\lambda_1)\tan^2\varphi\,\zeta^{-2(m-1)}.
$$

**证明。** 将刚才构造的多项式代入第182.1节，得到第一条上界。第二条来自 $T_{m-1}(a)\ge\zeta^{m-1}/2$。若 Krylov 过程尚未停止，Lanczos 的 Ritz 值就是 $\theta_1^{(m)}$；若已停止，则 $\mathcal K_m$ 不再扩大，因起始分量非零，终点空间含 $v_1$（见第181章），所以界仍真。证毕。

若 $\lambda_2=\lambda_n$，无须上述分母：一次多项式 $p(\lambda)=(\lambda_2-\lambda)/(\lambda_2-\lambda_1)$ 已在非目标谱上为0而在目标值为1，故 $m\ge2$ 的 Krylov 极值精确。若 $n=1$，初始向量即已给出唯一特征值。这些情形都不应硬套含 $\lambda_n-\lambda_2$ 分母的公式。

## 182.3 谱隙和起始向量各自控制什么

当较低端两特征值间的间隔 $\lambda_2-\lambda_1$ 相对剩余谱宽很小，$a$ 接近1，$\zeta$ 也接近1，指数衰减会放缓；若 $|c_1|$ 很小，初始角度的正切平方很大，前面的常数使达到目标误差的步数增加。从多项式精确界出发，还可用 $T_j(a)=\cosh(j\log\zeta)$ 直接求需要的次数，避免把简单几何上界误当成最小迭代次数。

若已知一个认证值 $b$ 满足 $\lambda_1<b\le\lambda_2$ 和一个认证上界 $U\ge\lambda_n$（$U>b$），可以将上述区间改成 $[b,U]$，得到相同证明，常数 $a$ 变成 $1+2(b-\lambda_1)/(U-b)$，谱宽的分子采用 $U-\lambda_1$ 即可。即使不知道精确的 $\lambda_1$，实际多项式滤波也可直接通过 $T_j(x(A))q_1$ 产生向量（分母只是非零整体缩放）；理论上的归一化多项式用来解释误差，Lanczos 本身甚至不需要知道 $b,U$ 就能作子空间极小化。实际的后验认证仍可由第181章残差与第180章谱序号共同完成，而不是依赖未知真值的先验估计。

若 $c_1=0$，则任何矩阵多项式 $p(A)q_1$ 在 $v_1$ 上分量均为0，故没有上述极小值收敛保证。重最小特征值时，把 $c_1^2$ 改为起始向量投到整个最小特征空间的平方范数、$\lambda_2$ 改为下一不同特征值，上面的过滤误差计算仍适用，但只保证极小值与该谱空间接近，不保证生成该谱空间中所有方向。

## 习题

<div data-mb-exercise="ch182-ex01">

取 $A=\operatorname{diag}(1,4,7)$，$q_1=(1,1,1)^T/\sqrt3$，计算 $m=2$ 的 $a$、$p_m$ 在三个特征值的值、过滤向量 Rayleigh 商与 Chebyshev 上界。比较两者给出的误差。

</div>

<div data-mb-exercise="ch182-ex02">

若 $\lambda_1=0,\lambda_2=1,\lambda_n=5$、$\tan^2\varphi=1$，求 $\zeta$，利用定理的第二层几何上界求保证最小 Ritz 值误差不超过 $10^{-4}$ 所需的充分 $m$。

</div>

<div data-mb-exercise="ch182-ex03">

证明 $\lambda_2=\lambda_n>\lambda_1$ 且 $c_1\ne0$ 时，二级 Krylov 空间 $\mathcal K_2$ 即可精确包含第一特征向量。再给出一个 $c_1=0$ 时，即使所有 Ritz 残差最终为0也无法找出全矩阵最小特征值的例子。

</div>

<div data-mb-exercise="ch182-ex04">

证明若 $\lambda_1$ 有重数 $r$、$\lambda_r<\lambda_{r+1}$（$r<n$），起始向量在最小特征空间的投影平方范数为 $s>0$，则把 $\tan^2\varphi$ 换成 $(1-s)/s$、用下一不同根 $\lambda_{r+1}$ 代替 $\lambda_2$，在剩余谱有正宽度时定理的误差界仍成立。

</div>

<div data-mb-exercise="ch182-ex05">

假设实际最小 Ritz 值为 $\theta=0.01$，已认证原残差范数不超过0.02，且惯性计数已给出 $0.5\le\lambda_2$。不必知道 $c_1$ 或精确 $\lambda_1$，构造一个后验最小特征值区间，说明它与本章先验 Chebyshev 界分别解决什么问题。

</div>

[本章习题解答](SOLUTIONS.md#第一百八十二章)
