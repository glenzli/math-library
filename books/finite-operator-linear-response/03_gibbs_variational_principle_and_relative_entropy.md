# 第三章　Gibbs 变分、相对熵与两种曲率

把矩阵 $A$ 放进指数并归一化，得到了 Gibbs 态 $\rho_A$。为什么在所有迹为一的半正定矩阵中，正是它符合给定的指数权重？若我们另选一个状态 $\sigma$，能不能把“选错了多少”写成一个明确为非负的量？在对角情形，这个量是两个概率分布的相对熵。若两个矩阵没有共同的特征基，把各自排序好的特征值逐个比较却不够，因为这样看不见特征向量的差别。

本章先证明包含这部分差别的矩阵相对熵仍然非负，再把它用到两件事上：确定 Gibbs 变分问题的唯一解；把上章计算的局部响应，接到有限微扰造成的全局差距上。

## 3.1 两组特征向量都要参与比较

令
$$
\mathcal D_n=\{\sigma\in\mathcal H_n:\ \sigma\succeq0,\ \operatorname{Tr}\sigma=1\}.
$$
若 $\sigma$ 的特征值为 $s_1,\ldots,s_n$，定义熵
$$
S(\sigma)=-\sum_{i=1}^n s_i\log s_i,\qquad 0\log0:=0.
$$
当 $\sigma$ 奇异，这里只是定义迹量 $\operatorname{Tr}(\sigma\log\sigma)=\sum_i s_i\log s_i$，不是说整个矩阵 $\log\sigma$ 仍是有限矩阵。

**定义 3.1（有限矩阵相对熵）。** 对任意 $\sigma\in\mathcal D_n$ 和正定的 $\rho\in\mathcal D_n$，令
$$
D_{\mathrm{rel}}(\sigma\Vert\rho)
=\operatorname{Tr}(\sigma\log\sigma)-\operatorname{Tr}(\sigma\log\rho).
\tag{3.1}
$$
顺序固定为先 $\sigma$、后 $\rho$；本章只在第二个态正定时用这个定义，不涉及第二个态奇异时的支撑扩展。

**引理 3.2（相对熵的非负性与等号）。** 在定义 3.1 的条件下，$D_{\mathrm{rel}}(\sigma\Vert\rho)\ge0$，且等号成立当且仅当 $\sigma=\rho$。

**证明。** 分别取标准正交特征基 $\{u_i\}$、$\{v_j\}$，令 $\sigma u_i=s_i u_i$、$\rho v_j=r_j v_j$（$r_j>0$）。两组基之间的重叠权重
$$
w_{ij}=|\langle u_i,v_j\rangle|^2
$$
非负，且每一行、每一列之和都为 $1$，这是正交基下向量范数的恒等式。展开迹得
$$
\operatorname{Tr}(\sigma\log\rho)=\sum_{i,j}w_{ij}s_i\log r_j.
$$
把 $\sum_i s_i\log s_i$ 写成双重和，再利用 $\sum w_{ij}(s_i-r_j)=0$，可知
$$
D_{\mathrm{rel}}(\sigma\Vert\rho)
=\sum_{i,j} w_{ij}\bigl[s_i\log(s_i/r_j)-s_i+r_j\bigr].
$$
括号内的量非负：除以 $r_j$ 后为 $x\log x-x+1$，在 $x=1$ 唯一取最小值 $0$，且在 $x=0$ 处连续延拓为 $1$。故取等当且仅当每个 $w_{ij}>0$ 的位置都满足 $s_i=r_j$。此时 $u_i$ 在 $\{v_j\}$ 中的非零分量只落在 $\rho$ 的特征值 $s_i$ 所对应的空间里，所以 $\rho u_i=s_i u_i=\sigma u_i$。对全部 $i$ 成立，因而两矩阵相等。反过来相等时式 (3.1) 显然为零。

若两个态有共同的特征基，这个证明退回到普通离散相对熵。但通常不能只拿各自的特征值做逐项比较；上式中的 $w_{ij}$ 把两组特征向量之间的错位也计入了。

## 3.2 为什么 Gibbs 态解了一个变分问题

令 $F(A)=\log\operatorname{Tr}e^A$、$\rho_A=e^{A-F(A)I}$，与第二章一致。因为 $\log\rho_A=A-F(A)I$，把 $\rho_A$ 作为相对熵的第二个参数立即得到以下结论。

**定理 3.3（Gibbs 变分公式）。** 对任意 $A\in\mathcal H_n$，
$$
F(A)=\max_{\sigma\in\mathcal D_n}\{\operatorname{Tr}(\sigma A)+S(\sigma)\}.
\tag{3.2}
$$
唯一的最大元是 $\rho_A$，且任意候选 $\sigma$ 的差额恰好是 $D_{\mathrm{rel}}(\sigma\Vert\rho_A)$。

**证明。** 由 $\operatorname{Tr}\sigma=1$ 及式 (3.1)，
$$
D_{\mathrm{rel}}(\sigma\Vert\rho_A)
=F(A)-\bigl[\operatorname{Tr}(\sigma A)+S(\sigma)\bigr].
$$
引理 3.2 说明此差非负，并且在 $\rho_A$ 处取且只取零。这同时给出最大值、取得最大值的态和所有其他候选的差额，无需假定候选态可逆，也无需限制候选态与 $A$ 交换。

这也给出相反方向的变分关系。

**命题 3.4（熵是对数配分函数的对偶）。** 对任意 $\sigma\in\mathcal D_n$，
$$
G(\sigma):=\sup_{A\in\mathcal H_n}\{\operatorname{Tr}(\sigma A)-F(A)\}=-S(\sigma).
\tag{3.3}
$$
若 $\sigma$ 正定，取 $A=\log\sigma$ 可达到上确界，所有达到者相差一个标量矩阵；若 $\sigma$ 奇异，则不存在有限矩阵 $A$ 使上确界达到。

**证明。** 定理 3.3 给出上界 $-S(\sigma)$，且取等必须有 $\sigma=\rho_A$。若 $\sigma$ 正定，$A=\log\sigma$ 生成它；$\rho_A=\sigma$ 等价于 $A=\log\sigma+F(A)I$，故只差标量。若 $\sigma$ 奇异，任一有限自伴 $A$ 的 Gibbs 态均为正定，因此不能取等。不过取
$$
\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/n,\qquad
A_\varepsilon=\log\sigma_\varepsilon,\qquad 0<\varepsilon<1.
$$
于是 $F(A_\varepsilon)=0$。$\sigma_\varepsilon$ 和 $\sigma$ 可在同一基下对角，$\operatorname{Tr}(\sigma\log\sigma_\varepsilon)=\sum_{i:s_i>0}s_i\log((1-\varepsilon)s_i+\varepsilon/n)$，当 $\varepsilon\downarrow0$ 时趋于 $-S(\sigma)$。所以虽不能取等，仍能逼近上界。

## 3.3 有限微扰造成的差距，等于曲率的积分

**定理 3.5（指数坐标中的差额）。** 对任意 $A,B\in\mathcal H_n$ 与实数 $t$，
$$
D_{\mathrm{rel}}(\rho_A\Vert\rho_{A+tB})
=F(A+tB)-F(A)-t\,DF(A)[B].
\tag{3.4}
$$
用第二章的 Hessian 可将它写成
$$
D_{\mathrm{rel}}(\rho_A\Vert\rho_{A+tB})
=t^2\int_0^1(1-u)\,D^2F(A+utB)[B,B]\,du.
\tag{3.5}
$$
因此 $t\to0$ 时，领先的二阶项是 $\tfrac12t^2D^2F(A)[B,B]$，余项为 $o(t^2)$。若 $t\ne0$，差额为零当且仅当 $B$ 是标量矩阵。

**证明。** 将 $\log\rho_A=A-F(A)I$ 和 $\log\rho_{A+tB}=A+tB-F(A+tB)I$ 代入式 (3.1)，得到式 (3.4)，其中 $\operatorname{Tr}(\rho_A B)=DF(A)[B]$。这一步的迹是用**旧状态** $\rho_A$ 求的；若把相对熵的两个态倒过来，最后的线性化点也会改变。对 $u\mapsto F(A+utB)$ 用带积分余项的一元 Taylor 公式，得到式 (3.5)。Hessian 连续，故积分在 $t\to0$ 时趋于 $\frac12D^2F(A)[B,B]$。若 $B$ 不是标量矩阵，定理 2.1 说明整个线段上自响应严格为正，所以 $t\ne0$ 时积分为正；标量方向的曲率为零，且不改变归一化状态。

**例题 3.6（两个不交换的二能级状态）。** 定义
$$
M_z=\begin{pmatrix}1&0\\0&-1\end{pmatrix},
\qquad M_x=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad A_0=aM_z,\quad A_1=bM_x .
$$
因 $M_z^2=M_x^2=I$，矩阵指数的偶次和奇次项分别相加，得到 $e^{aM_z}=\cosh(a)I+\sinh(a)M_z$，同理 $e^{bM_x}=\cosh(b)I+\sinh(b)M_x$。因此 $\rho_{A_0}=(I+\tanh(a)M_z)/2$、$\rho_{A_1}=(I+\tanh(b)M_x)/2$。它们的迹配对满足
$$
\operatorname{Tr}(\rho_{A_0} M_z)=\tanh a,\quad
\operatorname{Tr}(\rho_{A_0} M_x)=0,\quad
\operatorname{Tr}(\rho_{A_1} M_z)=0,\quad
\operatorname{Tr}(\rho_{A_1} M_x)=\tanh b .
$$
把式 (3.4) 用于从 $A_0$ 到 $A_1$ 的方向 $A_1-A_0$、令 $t=1$，再交换两态各算一次，得
$$
\begin{aligned}
D_{\mathrm{rel}}(\rho_{A_0}\Vert\rho_{A_1})&=\log(\cosh b/\cosh a)+a\tanh a,\\
D_{\mathrm{rel}}(\rho_{A_1}\Vert\rho_{A_0})&=\log(\cosh a/\cosh b)+b\tanh b.
\end{aligned}
$$
例如 $a=\log2,b=\log3$ 时，二者分别为 $\log(4/3)+(3/5)\log2$ 和 $\log(3/4)+(4/5)\log3$，并不相等（相减为 $\tfrac15\log(2^{23}/3^{14})>0$）。两者仍都严格为正，和引理 3.2 一致。

## 3.4 改用状态坐标时，曲率怎样相接

**推论 3.7（对偶坐标的局部平方项）。** 在正定态 $\rho$ 处，取状态方向 $U,V\in\mathcal H_n^0$，则式 (3.3) 的 $G=-S$ 满足
$$
DG(\rho)[U]=\operatorname{Tr}(U\log\rho),\qquad
D^2G(\rho)[U,V]=\operatorname{Tr}(U J_\rho(V)).
\tag{3.6}
$$
若 $\rho=\rho_A$，且 $U=D\rho_A[B]$、$V=D\rho_A[C]$，那么
$$
D^2G(\rho)[U,V]=D^2F(A)[B,C].
\tag{3.7}
$$

**证明。** 先在正定矩阵上对迹函数 $\operatorname{Tr}(\rho\log\rho)$ 应用乘积法则，得到 $\operatorname{Tr}(U\log\rho)+\operatorname{Tr}(\rho J_\rho(U))$。命题 2.2 给出后一项为 $\operatorname{Tr}U$，而状态方向的迹为零，所以得到第一式。再沿 $V$ 求导时，$U$ 是固定方向，得到第二式。又由式 (2.2) 和命题 2.2，$U=\Omega_\rho(B^\circ)$、$J_\rho(V)=C^\circ$，于是式 (3.7) 就是 Hessian 的迹公式。

这解释了两种看起来相反的算子：指数坐标里的微扰通过 $\Omega_\rho$ 变成状态变化，而状态坐标里的熵曲率用逆算子 $J_\rho$。等式比较的是**对应的两组方向**，不是宣称两种坐标里对同一个矩阵写下的 Hessian 相同。有限维相对熵和 Klein 不等式的背景见 [Ruskai 的综述](https://arxiv.org/abs/quant-ph/0205064)；本章不使用量子通道或数据处理不等式。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（纯态也可以比较）。** 取 $\rho=\operatorname{diag}(2/3,1/3)$，$\sigma=uu^*$，其中 $u=(1,1)^{\mathsf T}/\sqrt2$。计算 $S(\sigma)$ 和 $D_{\mathrm{rel}}(\sigma\Vert\rho)$。用 $A=\log\rho$ 代入式 (3.2)，核对候选 $\sigma$ 的变分差额。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（固定平均能量的最大熵）。** 设 $H=\operatorname{diag}(0,1)$，给定 $0<e<1$。在满足 $\operatorname{Tr}(\sigma H)=e$ 的 $\sigma\in\mathcal D_2$ 中，求使熵最大的唯一状态；要求不用假设候选 $\sigma$ 为对角矩阵。再讨论 $e=0,1$。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（两个顺序、同一个二阶项）。** 取 $A=0$、$B=\operatorname{diag}(1,-1)$。求 $D_{\mathrm{rel}}(\rho_A\Vert\rho_{A+tB})$ 与 $D_{\mathrm{rel}}(\rho_{A+tB}\Vert\rho_A)$ 的闭式，展开到 $t^4$ 项，并和第二章的 Hessian 比较。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（上确界在边界不能取到）。** 令 $\sigma=\operatorname{diag}(1,0)$。取 $A_t=\operatorname{diag}(t,0)$，算 $\operatorname{Tr}(\sigma A_t)-F(A_t)$ 的极限，并证明任一有限自伴 $A$ 都不能达到该极限值。这个现象是否与式 (3.2) 对每个 $A$ 都能取到最大值矛盾？

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（沿状态方向的小扰动）。** 对正定态 $\rho$ 和 $U\in\mathcal H_n^0$，证明
$$
D_{\mathrm{rel}}(\rho+tU\Vert\rho)
=\tfrac12 t^2\operatorname{Tr}(U J_\rho(U))+o(t^2).
$$
若 $U=D\rho_A[B]$ 且 $\rho=\rho_A$，说明这里的二阶系数为何和式 (3.5) 相同。注意这道题的第一态沿一条直线移动，式 (3.5) 的变动项则是 Gibbs 曲线上的第二态。

</div>
