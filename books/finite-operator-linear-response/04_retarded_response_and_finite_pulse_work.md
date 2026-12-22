# 第四章　给平衡态一个短脉冲，响应何时出现

前三章比较的是两个各自在固定温度下达到平衡的状态。现在把问题换一下：系统先处在热平衡，接着只在一段时间里加一个微弱外场，随后撤去外场。如果这一段时间内只有酉演化，不再给系统重新分配热权重，测量结果怎样依赖外场的时程？第一步是把未来的外场从表达式里排除掉；第二步是分清哪些能级差会在回波中出现，以及其中哪些能让一个完整脉冲向系统净做功。

## 4.1　实时导数是一个只看过去的卷积

取有限维自伴 Hamiltonian $H$、逆温度 $\beta>0$、初态 $\rho=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$。采用 $\hbar=1$ 的单位。设 $B=B^*$ 为外场耦合的矩阵，$A=A^*$ 为测量的矩阵，二者可以不同。给定 $0\le t\le T$ 上实的分段连续函数 $f$，定义

$$
H_\epsilon(t)=H-\epsilon f(t)B,\qquad
\mathrm{i}\dot U_\epsilon(t)=H_\epsilon(t)U_\epsilon(t),\quad U_\epsilon(0)=I .
$$

有限维线性常微分方程在各连续段求解并接起来即可；$H_\epsilon$ 自伴，求导可知 $U_\epsilon^*U_\epsilon=I$。记 $A(t)=e^{\mathrm{i}Ht}Ae^{-\mathrm{i}Ht}$，$B(t)$ 同理，记 $\langle A\rangle_{\epsilon,t}=\operatorname{Tr}(U_\epsilon(t)\rho U_\epsilon(t)^*A)$。交换子的顺序固定为 $[X,Y]=XY-YX$。

**定理 4.1（因果线性响应）。** 在上述条件下，外场振幅在零处的导数为

$$
\left.\frac{d}{d\epsilon}\langle A\rangle_{\epsilon,t}\right|_{\epsilon=0}
=\int_0^t f(s)K_{AB}(t-s)\,ds,\qquad
K_{AB}(u)=\mathrm{i}\operatorname{Tr}(\rho[A(u),B])\quad(u\ge0).
\tag{4.1}
$$

规定 $K_{AB}(u)=0$ 当 $u<0$，这个核即为因果的。若 $m_f(t)=\int_0^t|f(s)|\,ds$，有限 $\epsilon$ 时减去平衡常数项和上述一阶项，剩余量的绝对值不超过

$$
2\epsilon^2\|A\|\,\|B\|^2m_f(t)^2 .
\tag{4.2}
$$

这里 $\|\cdot\|$ 是算子范数。

**证明。** 在随自由系统转动的坐标中，令 $V_\epsilon(t)=e^{\mathrm{i}Ht}U_\epsilon(t)$，$X_\epsilon(t)=V_\epsilon(t)\rho V_\epsilon(t)^*$。微分只留下扰动：

$$
X_\epsilon(t)=\rho+\mathrm{i}\epsilon\int_0^t f(s)[B(s),X_\epsilon(s)]\,ds .
$$

以 $\|\cdot\|_1$ 记迹范数。$\|[B(s),X]\|_1\le2\|B\|\|X\|_1$，因为左、右乘矩阵对迹范数的放大不超过它的算子范数（可逐项估计奇异值分解中的秩一项）。$X_\epsilon(s)$ 始终是密度矩阵，故有 $\|X_\epsilon(s)\|_1=1$，以及 $\|X_\epsilon(s)-\rho\|_1\le2|\epsilon|\|B\|m_f(s)$。在积分中用 $\rho$ 替换 $X_\epsilon$ 后，剩下的迹范数不超过

$$
4\epsilon^2\|B\|^2\int_0^t |f(s)|m_f(s)\,ds
=2\epsilon^2\|B\|^2m_f(t)^2 .
$$

用 $A(t)$ 与之取迹即得 (4.2)。对于一阶项，迹的循环性给出 $\operatorname{Tr}(A(t)[B(s),\rho])=\operatorname{Tr}(\rho[A(t),B(s)])$。$\rho$ 与自由演化交换，把交换子整体向后平移 $s$，便得到 (4.1)。证毕。

这个符号和 $H_\epsilon=H-\epsilon f B$ 配套；如果 Hamiltonian 里的扰动项改为正号，核整体变号。即使没有外场前已经存在热涨落，外场的贡献仍必须由过去的 $f(s)$ 算起。还要注意 (4.2) 控制的是给定时间内的一阶近似，不能从中推出在任意时间上都同样准确。

## 4.2　对角元不使能级之间产生跃迁

在 $H$ 的任一标准正交特征基中写 $H_{jj}=E_j$、$\rho_{jj}=p_j$，并用 $\Delta_{jk}=E_k-E_j$ 表示有符号的能级差。由 $A(u)_{jk}=e^{-\mathrm{i}\Delta_{jk}u}A_{jk}$，交换子写成

$$
K_{AB}(u)=\mathrm{i}\sum_{j,k}(p_j-p_k)
 A_{jk}B_{kj}\,e^{-\mathrm{i}\Delta_{jk}u},\qquad u\ge0 .
\tag{4.3}
$$

这是把第二个迹项交换 $j,k$ 后相减得到的。等能级处有 $p_j=p_k$，无论对应矩阵元是否为对角元，都不进入此核。若 $B$ 与 $H$ 交换，则右侧全为零；实际上这时 $\rho$ 与 $H_\epsilon(t)$ 对所有 $t$ 都交换，整个态都不动。

当测量就是 $B$ 时，对于每个正的能级差 $d$ 定义权重

$$
g_d=\sum_{\Delta_{jk}=d}(p_j-p_k)|B_{jk}|^2 .
$$

$\beta>0$ 保证 $g_d\ge0$，相同能级差的贡献加在同一条谱线上。配对 $(j,k)$ 和 $(k,j)$ 得

$$
K_{BB}(u)=2\sum_{d>0}g_d\sin(du),\qquad u\ge0 .
\tag{4.4}
$$

若至少有一条权重非零，$K_{BB}$ 就是含有振荡项的有限和，而不是一个指数衰减函数。不同频率的交叉项的长时间平均趋于零，因此这种非零正弦和的均方时间平均为 $2\sum_d g_d^2>0$，不可能随时间趋于零。

**例题 4.2（只跨一个能级差）。** 取 $H=\operatorname{diag}(0,\Delta)$，$\Delta>0$，且 $B=\begin{pmatrix}0&1\\1&0\end{pmatrix}$。两态的概率差 $m=p_0-p_1=\tanh(\beta\Delta/2)$，所以 $g_\Delta=m$。若 $f=1$ 从 $0$ 打开并维持到观察时刻，$B$ 的一阶响应是
$2m(1-\cos(\Delta t))/\Delta$。它起初从零增长，随后又回到零；把外场保持不变，不等于系统从此一直趋近新的 Gibbs 平衡。

## 4.3　频域看见的是谱线，不是自带宽度的峰

为了能对持续振荡的核做变换，对 $\operatorname{Im}z>0$ 定义

$$
\chi_{AB}(z)=\int_0^\infty e^{\mathrm{i}zu}K_{AB}(u)\,du .
\tag{4.5}
$$

这对应时间因子 $e^{-\mathrm{i}\omega t}$ 的驱动约定；$z=\omega+\mathrm{i}\eta$ 的 $\eta>0$ 在积分里引入 $e^{-\eta u}$。逐项积分 (4.3)，得到

$$
\chi_{AB}(z)=\sum_{\Delta_{jk}\ne0}
\frac{(p_j-p_k)A_{jk}B_{kj}}{\Delta_{jk}-z},\qquad
\chi_{BB}(z)=\sum_{d>0}g_d
\left(\frac1{d-z}+\frac1{d+z}\right).
\tag{4.6}
$$

因此自响应的虚部为

$$
\operatorname{Im}\chi_{BB}(\omega+\mathrm{i}\eta)
=\sum_{d>0}g_d\left[
\frac{\eta}{(\omega-d)^2+\eta^2}
-\frac{\eta}{(\omega+d)^2+\eta^2}\right].
\tag{4.7}
$$

在 $\omega>0$ 时第一分母小于第二个，故此式非负。$\eta$ 趋于零时，离谱线的固定位置虚部趋于零；但在一条权重非零的谱线上，峰值发散。正确的极限是**测度意义**的：对任一连续紧支撑函数 $\varphi$ 作配对，

$$
\lim_{\eta\downarrow0}\int_{\mathbb R}\varphi(\omega)
       \operatorname{Im}\chi_{BB}(\omega+\mathrm{i}\eta)\,d\omega
=\pi\sum_{d>0}g_d\bigl(\varphi(d)-\varphi(-d)\bigr).
\tag{4.8}
$$

证明时单看中心为 $d$ 的一项，换元 $\omega=d+\eta v$，积分变成 $\int_{\mathbb R}\varphi(d+\eta v)/(1+v^2)\,dv$。控制收敛给出 $\pi\varphi(d)$，负频项同理。这里的峰宽来自数学上的阻尼参数；没有额外的耦合和耗散假设，不能把 $\eta$ 当成有限封闭系统本身的衰减率。

## 4.4　有限持续时间也能测出净吸收

设 $f\in C^1([0,T])$ 且 $f(0)=f(T)=0$，所以一次脉冲前后 Hamiltonian 都是 $H$。记 $\rho_\epsilon(t)=U_\epsilon(t)\rho U_\epsilon(t)^*$，净做功定义为系统能量变化
$W_\epsilon=\operatorname{Tr}(H(\rho_\epsilon(T)-\rho))$。

**命题 4.3（脉冲到谱线上的投影）。** 对固定 $f$，当 $\epsilon\to0$ 时，

$$
W_\epsilon
=\epsilon^2\sum_{d>0}d\,g_d
\left|\int_0^T f(t)e^{\mathrm{i}dt}\,dt\right|^2
+O(|\epsilon|^3).
\tag{4.9}
$$

而且不取弱场极限时也有 $W_\epsilon\ge0$。在二阶做功项中，某条谱线是否有贡献，要看脉冲在该频率上的投影；仅比较外场的最大强度是不够的。

**证明。** 由运动方程和迹的循环性，$\operatorname{Tr}(H_\epsilon\dot\rho_\epsilon)=0$，所以系统瞬时能量的导数只有 Hamiltonian 显式变动一项，等于 $-\epsilon f'\langle B\rangle_{\epsilon,t}$。对时间积分，常数项因 $\int_0^T f'=0$ 不贡献。一阶响应则由 (4.1)、(4.4) 得到。将其中 $-\int f'(t)\int_0^t \sin(d(t-s)) f(s)\,ds\,dt$ 对 $t$ 分部积分；端点项为零，内积分上限求导时也因 $\sin(0)=0$ 无贡献。余下的是 $d\int_{s<t} f(t)f(s)\cos(d(t-s))\,ds\,dt$。三角域对称化为正方形的一半，就得到 (4.9)；(4.2) 给出所需的一致余项。最后 $\rho_\epsilon(T)$ 与 $\rho$ 酉共轭，熵相同。从第三章的相对熵定义，

$$
D_{\mathrm{rel}}(\rho_\epsilon(T)\Vert\rho)
=-S(\rho_\epsilon(T))+\beta\operatorname{Tr}(\rho_\epsilon(T)H)
+\log\operatorname{Tr}e^{-\beta H}
=\beta W_\epsilon .
$$

非负性来自引理 3.2。这里的净做功是脉冲结束时存入系统的能量，不要求系统已经热化。证毕。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（没有线性项，仍可能响应）。** 在例题 4.2 的两能级例子中，外场在 $[0,T]$ 上固定为 $f=1$，但改测 $Z=\operatorname{diag}(1,-1)$。证明一阶响应为零；用二阶矩阵的指数计算任一 $0\le t\le T$ 时 $\langle Z\rangle_{\epsilon,t}$ 的闭式，写出 $\epsilon^2$ 的系数。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（交换测量与驱动方向）。** 仍取 $H=\operatorname{diag}(0,\Delta)$。令 $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$、$Y=\begin{pmatrix}0&-\mathrm{i}\\ \mathrm{i}&0\end{pmatrix}$。求 $K_{YX}$ 和 $K_{XY}$。若驱动 $X$ 且 $f=1$，求 $Y$ 从 $t=0$ 到观察时刻 $t$ 的一阶响应，比较其初期斜率与例题 4.2 的自响应。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（同一条谱线可以有两个来源）。** 取 $H=\operatorname{diag}(0,\Delta,2\Delta)$、$\beta\Delta=\log2$，能级编号 $0,1,2$。$B_{01}=1,\ B_{12}=2\mathrm{i}$，对应的下三角元取共轭，其余元取零。求自响应核和 $\chi_{BB}(z)$；改变 $B_{12}$ 的相位但保持其模时，这两个量是否改变？

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（峰高与峰面积）。** 对 (4.7) 的有限谱线，证明
$\int_0^\infty\operatorname{Im}\chi_{BB}(\omega+\mathrm{i}\eta)\,d\omega
=2\sum_{d>0}g_d\arctan(d/\eta)$。
求 $\eta\downarrow0$ 的极限；同时，若 $d_*$ 是一条正的谱线，求 $\eta\operatorname{Im}\chi_{BB}(d_*+\mathrm{i}\eta)$ 的极限。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（等高的两种脉冲）。** 在例题 4.2 的系统上比较 $0\le t\le T=2\pi/\Delta$ 内的 $f_1(t)=\sin(\Delta t)$ 和 $f_2(t)=\sin(2\Delta t)$。它们的最大幅度相同且都在端点撤场。计算两个脉冲净做功的 $\epsilon^2$ 系数；对于系数为零者，能由本章结果断言有限 $\epsilon$ 时净做功恒为零吗？

</div>

**延伸阅读。** [Kubo 的线性响应原论文](https://doi.org/10.1143/jpsj.12.570)把复响应和动态涨落联系起来。这里固定有限维、热平衡初态与规定的外场顺序，逐步把因果核、谱线和有限时间的净做功联系起来；下一章再看零频与重新达到热平衡的差别。
