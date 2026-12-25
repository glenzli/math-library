# 第二百五十一章 BiCGSTAB 的局部残量稳定化与多项式递推

CGS 把 BiCG 的残量多项式平方，能够强化已衰减的谱分量，却也会放大不利的谱分量。另一种思路不是把每个因子机械平方，而是在一次 BiCG 型校正之后，根据真实的中间残量另选一个一阶极小化因子。这就是 BiCGSTAB（稳定化双共轭梯度）的核心机制。本章推导其短递推，并说明局部稳定化所保证的范围及剩余故障。

## 251.1 局部最小残量的附加校正

设实矩阵 $A$ 可逆。对于一个候选点 $z$ 的残量 $s=b-Az\ne0$，考虑沿 $s$ 方向继续作校正 $z+\omega s$，其残量为 $s-\omega As$。由于 $A$ 可逆，$t=As\ne0$，唯一极小平方残量的实数系数是

$$
\omega=\frac{t^Ts}{t^Tt}.
$$

将它代入可得

$$
\|s-\omega t\|_2^2
=\|s\|_2^2-\frac{(t^Ts)^2}{\|t\|_2^2}.
$$

这一步把残量正交投影到矩阵像方向的正交补，因此一定不会使中间残量增加。若 $t^Ts=0$，则 $\omega=0$，中间残量完全没有减少；这并不意味着 $s=0$。若 $s=0$，原方程已求解，应直接停止，不需要再计算分母。

注意这个极小化只针对当前中间残量，并不自动保证包括前一阶段校正在内的整个大步的残量范数非增。BiCGSTAB 的定义是将这样的局部因子和基准 BiCG 多项式结合，而不是直接对整个累积 Krylov 空间进行 GMRES 极小化。

## 251.2 稳定化多项式替代固定的平方

沿用第250章的基准 BiCG 多项式 $R_j,P_j$，它们满足

$$
R_{j+1}=R_j-\alpha_j tP_j,\qquad
P_{j+1}=R_{j+1}+\beta_jP_j,\qquad R_0=P_0=1.
$$

以下推导暂假设基准 BiCG 所需标量有定义，且每次非终止稳定化均有 $\omega_j\ne0$。引入稳定化多项式

$$
Q_j(t)=\prod_{i=0}^{j-1}(1-\omega_i t),\qquad Q_0=1 .
$$

希望实际稳定化残量和方向为

$$
g_j=Q_j(A)R_j(A)r_0,\qquad
u_j=Q_j(A)P_j(A)r_0.
$$

从 $g_0=u_0=r_0$ 开始，若已有正确的 $\alpha_j$，令

$$
v_j=Au_j,\quad s_j=g_j-\alpha_jv_j,\quad
t_j=As_j,\quad
\omega_j=\frac{t_j^Ts_j}{t_j^Tt_j}.
$$

由基准多项式递推得到 $s_j=Q_j(A)R_{j+1}(A)r_0$，再乘新的稳定化因子，便有

$$
g_{j+1}=s_j-\omega_jt_j
=Q_{j+1}(A)R_{j+1}(A)r_0 .
$$

相应近似解更新为 $z_{j+1}=z_j+\alpha_ju_j+\omega_js_j$，其中 $z_0=x_0$。从初始残量 $g_0=b-Az_0$ 出发，直接用解更新式和残量更新式归纳可得 $g_{j+1}=b-Az_{j+1}$。下一步方向由基准搜索多项式得

$$
u_{j+1}=g_{j+1}+\beta_j(u_j-\omega_jv_j).
$$

因为 $u_j-\omega_jv_j=Q_{j+1}(A)P_j(A)r_0$，此式确实生成所要求的 $Q_{j+1}(A)P_{j+1}(A)r_0$。剩下的问题是怎样用固定影子向量计算正确的基准系数，而不调用 $A^T$。

## 251.3 从固定影子内积恢复基准 BiCG 系数

记基准 BiCG 内积为 $\rho_j=\widetilde r_j^Tr_j$、$d_j=\widetilde p_j^TAp_j$，并记实际稳定化内积为

$$
\widehat\rho_j=\widetilde r_0^Tg_j,\qquad
\widehat d_j=\widetilde r_0^Tv_j .
$$

在无故障的基准递推下，$R_j$ 和 $P_j$ 都恰为 $j$ 次且最高次系数相同。这可归纳证明：$R_{j+1}$ 的最高次项来自 $-\alpha_j tP_j$，其中 $\alpha_j\ne0$；$P_{j+1}$ 加上的 $\beta_jP_j$ 次数更低，不改变最高次系数。另一方面 $Q_j$ 也是 $j$ 次多项式，因为各 $\omega_i\ne0$。

令 $\kappa_j$ 为 $Q_j$ 与 $R_j$ 的最高次系数之比。于是可分别写成

$$
Q_j=\kappa_j R_j+C_{j-1},\qquad
Q_j=\kappa_j P_j+D_{j-1},
$$

其中两个余多项式次数至多 $j-1$（$j=0$ 时余项为零）。基准 BiCG 的双正交说明 $r_j$ 垂直于 $\mathcal K_j(A^T,\widetilde r_0)$；双共轭也说明 $Ap_j$ 垂直于该空间。因此

$$
\begin{aligned}
\widetilde r_0^T Q_j(A)r_j
&=\kappa_j\widetilde r_j^Tr_j=\kappa_j\rho_j,\\
\widetilde r_0^T Q_j(A)Ap_j
&=\kappa_j\widetilde p_j^TAp_j=\kappa_j d_j .
\end{aligned}
$$

两个等号中低次余项均消失，例如 $\widetilde r_0^TC_{j-1}(A)r_j$ 等于 $C_{j-1}(A^T)\widetilde r_0$ 与 $r_j$ 的内积。由稳定化向量定义和多项式可交换性，左侧就是 $\widehat\rho_j,\widehat d_j$。这证明可以用

$$
\alpha_j=\frac{\widehat\rho_j}{\widehat d_j}
$$

替代基准 BiCG 的 $\rho_j/d_j$。同理，最高次系数的递推给出 $\kappa_{j+1}/\kappa_j=\omega_j/\alpha_j$，因为添加的两个新最高次因子分别为 $-\omega_j$、$-\alpha_j$。因此

$$
\beta_j=\frac{\rho_{j+1}}{\rho_j}
=\frac{\widehat\rho_{j+1}}{\widehat\rho_j}\frac{\alpha_j}{\omega_j}.
$$

这就闭合了普通 BiCGSTAB 的递推。每一大步主要使用两次 $A$ 作用以及固定影子向量的内积，无需显式构造转置作用或两个多项式的全部系数。

## 251.4 局部稳定化的收益和新增故障

如果 $\tfrac12(A+A^T)\succeq a I$、$\|A\|_2\le L$，且 $a>0$，则附加校正对任意中间残量给出统一界。直接代入最优残量恒等式，并使用 $s^TAs\ge a\|s\|_2^2$、$\|As\|_2\le L\|s\|_2$，得到

$$
\|g_{j+1}\|_2^2\le
(1-a^2/L^2)\|s_j\|_2^2 .
$$

这一界仅相对 $s_j$，不可以把 $s_j$ 未经证明替换成 $g_j$。一般矩阵并无上述正的数值域下界，局部最小化虽仍不会增大中间残量，但下降量可能为零。

例如 $A=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$、$r_0=e_1$、$\widetilde r_0=(1,1)^T$。此时 $\widehat\rho_0=\widehat d_0=1$，所以 $\alpha_0=1$，而 $s_0=(1,-1)^T$、$t_0=(1,1)^T$，两者正交。因此 $\omega_0=0$，稳定化没有下降，且普通 $\beta_0$ 公式分母为零。原矩阵可逆，当前原残量非零，不能宣称已收敛。与 CGS 和原 BiCG 相比，局部因子引入了新的非零条件。

在浮点实现中应分别处理 $s_j$ 已达目标、$g_{j+1}$ 已达目标、固定影子内积近零以及 $\omega_j$ 近零等情况。若只检查小分母大小，会把真正的成功终止和故障混淆。停止前应独立验证真实残量 $b-Az$；若需重启，更换影子或方向时应重新初始化一致的递推状态。

## 习题

<div data-mb-exercise="ch251-ex01">

取 $A=\operatorname{diag}(1,4)$、$r_0=\widetilde r_0=(2,1)^T$、$b=r_0$、$z_0=0$。计算第一步 BiCGSTAB 的 $\alpha_0,s_0,t_0,\omega_0,z_1,g_1$，并验证 $g_1$ 的真实残量关系。

</div>

<div data-mb-exercise="ch251-ex02">

若基准前两步的 $\alpha_0=2,\alpha_1=3$，稳定化系数 $\omega_0=1/2,\omega_1=1/5$，计算 $\kappa_1,\kappa_2$ 及比值。说明为什么这些最高次系数的比例不依赖基准 $\beta_0$ 的具体数值。

</div>

<div data-mb-exercise="ch251-ex03">

用实正交旋转矩阵 $A=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$、$r_0=e_1$、$\widetilde r_0=(1,1)^T$，计算首步 $\alpha_0$、中间残量 $s_0$ 及稳定化系数 $\omega_0$。辨别此时是已求解还是稳定化故障。

</div>

<div data-mb-exercise="ch251-ex04">

设 $A$ 的对称部下界为 $2I$，$\|A\|_2\le5$。证明最优局部稳定化使中间残量至少具有因子 $\sqrt{21}/5$ 的上界，并说明这不等于整个 BiCGSTAB 大步的同一收敛因子。

</div>

<div data-mb-exercise="ch251-ex05">

给定非零中间残量 $s=(1,2)^T$，且 $As=(2,1)^T$。求最优稳定化步长与更新后的残量范数，验证更新后残量垂直于 $As$。若相反有 $s^TAs=0$，为何即使原矩阵可逆也无法用这一维校正减少残量？

</div>

[本章习题解答](SOLUTIONS.md#第二百五十一章)
