# 第一百二十六章　Haar 酉阵的特征多项式：秩一递推与独立对数因子

第一百二十五章的固定幂迹高斯极限适用于 Fourier 正则性足够的线性统计。但特征多项式在单位圆上的对数具有奇性，其 Fourier 系数只有阶数倒数衰减，不满足此前的有界方差条件。我们将改用 Haar 酉阵的第一列与一个秩一酉变换，证明特征多项式的单点值具有独立因子的精确分布，再从这些因子获得发散的对数方差与高斯极限。

## 126.1　根据第一列构造秩一酉变换

令 $U_N$ 为 Haar 酉矩阵，$e_1=(1,0,\ldots,0)^\mathsf T$，$u=U_N e_1$。由左 Haar 不变性，$u$ 在 $\mathbb C^N$ 的单位球面服从均匀分布。除去概率为零的 $u=e_1$ 情况，令
$$
v=e_1-u,\qquad c=1-\overline{u_1},\qquad R(u)=I-\frac{vv^*}{c}.
\tag{126.1}
$$
因 $\|u\|=1$，若 $c=0$ 则 $u=e_1$，所以此时 $c\ne0$。

**引理 126.1（第一列的秩一剥离）。** 上式 $R(u)$ 是酉矩阵，且 $R(u)e_1=u$。存在一个 $\mathrm U(N-1)$ 上的 Haar 酉矩阵 $V$，独立于 $u$，满足
$$
U_N=R(u)\begin{pmatrix}1&0\\0&V\end{pmatrix}.
\tag{126.2}
$$

**证明。** 由 $v^*e_1=1-\overline{u_1}=c$，故 $R(u)e_1=e_1-v=u$。又 $\|v\|^2=2-u_1-\overline{u_1}=c+\bar c$。展开
$$
R(u)R(u)^*=I+vv^*\left[-\frac1c-\frac1{\bar c}+\frac{\|v\|^2}{|c|^2}\right]=I,
$$
所以它是酉阵。由于 $R(u)^*U_N$ 的第一列是 $e_1$，酉性要求其余列的首个分量为零，且右下块为酉阵，得到 (126.2)。

为证明独立与 Haar 分布，注意对任意确定 $W\in\mathrm U(N-1)$，将 $U_N$ 右乘 $\operatorname{diag}(1,W)$ 不变其分布，也不变 $u$，仅使右下块 $V$ 变成 $VW$。因此对有界可测函数 $f,g$，$\mathbb E f(u)g(V)=\mathbb E f(u)g(VW)$。再令 $W$ 按 Haar 概率积分，由 Fubini 与 Haar 左不变性得
$$
\mathbb E f(u)g(V)=\mathbb E f(u)\int g(W)d\operatorname{Haar}_{N-1}(W).
$$
故 $V$ 独立于 $u$ 且为 Haar 酉阵。$N=1$ 时右下空矩阵按行列式一的约定，无需额外随机量。证毕。

## 126.2　特征多项式在一点处的独立因子分解

定义 $D_N=\det(I-U_N)$。若 $N\ge1$，由第一百二十四章的联合角密度可知几乎必然没有特征值恰在一点。因此 $D_N$ 非零，$\log|D_N|$ 是有限实数。

**定理 126.2（单点特征多项式的独立乘积）。** 有分布恒等式
$$
D_N\overset d=\prod_{k=1}^N(1-Z_k),
\tag{126.3}
$$
其中 $Z_k$ 相互独立，分别按 $\mathbb C^k$ 的均匀单位球面上的第一坐标分布。$Z_1$ 为均匀单位圆变量；当 $k\ge2$，写 $Z_k=R_k e^{i\Theta_k}$，则 $\Theta_k$ 均匀且独立于 $R_k$，$R_k^2$ 服从 $\operatorname{Beta}(1,k-1)$ 分布。

**证明。** 记 $D=\operatorname{diag}(1,V)$，由 (126.2)，
$$
I-U_N=I-D+\frac{v v^*D}{c}.
$$
$I-D=\operatorname{diag}(0,I-V)$。对含一个秩一项的行列式可用任意方阵的恒等式 $\det(A+xy^*)=\det A+y^*\operatorname{adj}(A)x$；它由按列将秩一项展开，多列秩一部分的行列式恒零。这里 $\det(I-D)=0$，而 $\operatorname{adj}(I-D)$ 仅可能有左上角非零，恰为 $\det(I-V)$。故
$$
\det(I-U_N)
=\frac{\overline{v_1}v_1}{c}\det(I-V)
=(1-u_1)\det(I-V).
$$
由引理 126.1，这两因子独立。逐维重复，最终得到 (126.3)。

再识别每一维的第一坐标：均匀复球面向量可由 $k$ 个独立标准复高斯除以其 Euclidean 长度生成（归一化后仍酉旋转不变，球面的不变概率唯一）。对于 $k=1$ 是均匀相位。对于 $k\ge2$，第一坐标的模平方是
$$
\frac{E_1}{E_1+\cdots+E_k},
$$
其中 $E_i$ 是独立均值一指数变量。$E_1$ 与 $\sum_{i=2}^k E_i$ 分别为独立 $\operatorname{Gamma}(1,1)$ 和 $\operatorname{Gamma}(k-1,1)$，由 Gamma 和与比值变换（见第三十六章标量情形）知该比值为 Beta$(1,k-1)$。相位独立且均匀来自单复高斯相位与模独立，归一化只改变模。证毕。

这个分解完全绕开了相互排斥的 $N$ 个特征角。需要强调：式 (126.3) 是单点复数特征多项式的分布等式，并不声称这些独立因子可以同时表示所有不同的谱点位置上的联合过程。

## 126.3　每个因子的对数方差及高斯极限

记 $L_k=\log|1-Z_k|$，$L_N^{\mathrm{CUE}}=\log|D_N|$，由 (126.3)，$L_N^{\mathrm{CUE}}\overset d=\sum_{k=1}^N L_k$，右边独立。对固定 $0\le r<1$，
$$
\log|1-re^{i\theta}|=-\sum_{j\ge1}\frac{r^j}{j}\cos(j\theta).
\tag{126.4}
$$
这个式子来自零附近解析对数的幂级数；因 $r<1$ 级数绝对收敛，取实部与角度期望均合法。

**引理 126.3（对数因子的二阶及三阶控制）。** 对所有 $k\ge1$，$\mathbb E L_k=0$。当 $k\ge2$，
$$
\operatorname{Var}(L_k)=
\frac12\sum_{j\ge1}\frac{j!(k-1)!}{j^2(k+j-1)!}
=\frac1{2k}+O(k^{-2}),\qquad
\mathbb E|L_k|^3=O(k^{-3/2}).
\tag{126.5}
$$
当 $k=1$，方差为 $\pi^2/12$，第三绝对矩有限。

**证明。** 对 $r<1$，(126.4) 按角积分给均值零，Fourier 正交给角方差 $\frac12\sum_j r^{2j}/j^2$。此式也可推广到 $r=1$：取 $\theta\in[-\pi,\pi]$，当 $r\ge1/2$，
$$
|1-re^{i\theta}|^2=(1-r)^2+4r\sin^2(\theta/2)\ge 2\theta^2/\pi^2,
\quad |1-re^{i\theta}|\le2.
$$
所以对数绝对值由 $C+|\log|\theta||$ 控制（零角点除外），任意固定次幂都可积分。当 $r<1/2$ 时对数绝对值统一有界。由支配收敛可令 $r\uparrow1$，方差级数则由单调收敛给出极限 $\frac12\sum j^{-2}=\pi^2/12$，均值零、三阶绝对矩有限。

对 $k\ge2$，Beta 分布给
$$
\mathbb E R_k^{2j}=\frac{j!(k-1)!}{(k+j-1)!}.
$$
角期望平均后取 $\mathbb E$ 得二阶方差公式（非负级数可逐项积分）。其 $j=1$ 项是 $1/(2k)$，其余项因 $R_k\le1$ 成立
$$
\frac12\sum_{j\ge2}\frac{\mathbb E R_k^{2j}}{j^2}
\le\frac12\mathbb E R_k^4\sum_{j\ge2}\frac1{j^2}=O(k^{-2}),
$$
因为 $\mathbb E R_k^4=2/[k(k+1)]$。对第三绝对矩，在 $R_k\le1/2$ 的事件上 (126.4) 给 $|L_k|\le 2R_k$，所以贡献至多 $8(\mathbb E R_k^4)^{3/4}=O(k^{-3/2})$。而 $R_k>1/2$ 的概率由 Beta$(1,k-1)$ 的尾分布等于 $(3/4)^{k-1}$；此前角度对数三阶绝对矩有统一常数界，故后者贡献 $O((3/4)^{k-1})$。合并即得第三绝对矩估计。证毕。

**定理 126.4（单点对数特征多项式中央极限定理）。** 当 $N\to\infty$，
$$
\frac{\log|\det(I-U_N)|}{\sqrt{\frac12\log N}}
\xrightarrow{d}\mathcal N(0,1).
\tag{126.6}
$$
而且对数方差的精确表达与次阶常数为
$$
\operatorname{Var}(\log|\det(I-U_N)|)=
\frac12\sum_{j\ge1}\frac{\min(j,N)}{j^2}
=\frac12\log N+\frac{\gamma_{\rm E}+1}{2}+o(1),
\tag{126.7}
$$
其中 $\gamma_{\rm E}$ 是 Euler 常数。

**证明。** 独立乘积取对数后是独立零均值和，由引理 126.3 方差总和为 $v_N=\frac12\log N+O(1)$；而 $\sum_{k=1}^\infty\mathbb E|L_k|^3<\infty$。故 Lyapunov 条件 $\sum_{k\le N}\mathbb E|L_k|^3/v_N^{3/2}\to0$ 成立，对独立三角阵中央极限定理应用于这一组独立因子得中心化标准化高斯极限。由于 $v_N/(\log N/2)\to1$，Slutsky 定理给 (126.6)。

更精确的方差可独立使用圆形线性统计公式。$f(\theta)=\log|1-e^{i\theta}|$ 属于 $L^2$，由 (126.4) 的径向极限和支配收敛，其 Fourier 系数为 $\hat f(0)=0,\ \hat f(\pm j)=-1/(2j)$。又 $L_N(f)=\log|D_N|$（几乎必然所有特征角远离精确的零点），所以 (124.4) 直接给方差和式。将它分成
$$
\frac12\sum_{j=1}^N j^{-1}+\frac N2\sum_{j>N}j^{-2}.
$$
调和和为 $\log N+\gamma_{\rm E}+o(1)$，而积分夹逼给 $N\sum_{j>N}j^{-2}\to1$。得到 (126.7)。证毕。

这与第 125 章固定方差的 $H^{1/2}$ 线性统计不同；此处 Fourier 尾部使方差发散为对数级，而独立因子递推提供了直接的中央极限定理。结论也适用于单位圆任意固定点，因为全局相位乘法不改变 Haar 分布。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十六章)

<div data-mb-exercise="ch126-ex01">

**习题 126.1。** 当 $N=1$，将 $\log|\det(I-U)|$ 写成均匀角 $\Theta$ 的函数，通过 (126.4) 的边界 Fourier 级数求其均值和方差。

</div>

<div data-mb-exercise="ch126-ex02">

**习题 126.2。** 对单位向量 $u=e_2$（环境维数至少为二），将 (126.1) 中的 $R$ 显式写成前两个坐标上的矩阵及其余坐标上的恒等块，并核对它确实完成第一列变换。

</div>

<div data-mb-exercise="ch126-ex03">

**习题 126.3。** 取独立因子维数 $k=2$，求 $R_2^{2j}$ 的均值，并对 (126.5) 的方差级数作部分分式求和，给出 $\operatorname{Var}(L_2)$ 的闭式。

</div>

<div data-mb-exercise="ch126-ex04">

**习题 126.4。** 利用 (126.7) 的精确方差和式，计算方差减去 $(1/2)\log N$ 的极限常数，不依赖 Lyapunov 估计中的 $O(1)$ 余项。

</div>

<div data-mb-exercise="ch126-ex05">

**习题 126.5。** 对独立因子 $k\ge2$，取解析主支 $\log(1-Z_k)$ 的虚部 $\Theta_k'$（不是 $Z_k$ 的相位）。证明它的均值为零，方差与 $L_k$ 相等且协方差为零；说明这些结论并不足以断言二者独立。

</div>
