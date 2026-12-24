# 第三十八章　从实标架换成复标架，Morse 指标为什么恰好拼成一个外代数

实标架上的矩形迹高度把正交轴之间的旋转及向外倾斜分成两组方向。复标架还允许每根轴独立改变相位，而两轴间的转动也有实部和虚部两个分量。我们将逐项计算这种差别怎样改变 Morse 指标，并用另一条独立的球丛计算得到整个整系数上同调环，说明迹高度的计数恰好没有多出来的临界方向。

## 38.1 复标架的约束、实切空间及临界条件

给定 $1\le k\le n$，令复 Stiefel 流形为

$$
V_k(\mathbb C^n)=\{X\in\mathbb C^{n\times k}:X^*X=I_k\}.
$$

其中 $X^*$ 为共轭转置；我们把它视作实流形，矩阵空间内积取 $\langle Y,Z\rangle=\operatorname{Re}\operatorname{tr}(Y^*Z)$。在约束的微分映射 $Z\mapsto X^*Z+Z^*X$ 中，任一 Hermitian 矩阵 $B$ 可由 $Z=XB/2$ 实现，故约束正则，流形紧且实维数为 $2nk-k^2$。

把 $X$ 补成酉矩阵 $(X,X_\perp)$，切向量可唯一写为

$$
Z=X\Omega+X_\perp K,\qquad
\Omega^*=-\Omega,\quad K\in\mathbb C^{(n-k)\times k}.
$$

法空间为 $\{XS:S^*=S\}$，由切空间内积正交且维数恰当即可核对。考虑实值迹高度

$$
f_A(X)=-\operatorname{Re}\operatorname{tr}(A^*X).
$$

因此临界条件与[第 36 章实标架](36_stiefel_rectangular_height_and_mod_two_perfection.md)类似，恰为 $A=XS$、$S=X^*A$ 为 Hermitian，从而

$$
S^2=A^*A.
\tag{38.1}
$$

假设满列秩且奇异值互异，降序记为 $\sigma_1>\cdots>\sigma_k>0$。酉变换保留约束、内积及迹高度，可将 $A$ 化为上部对角 $D=\operatorname{diag}(\sigma_1,\ldots,\sigma_k)$、下部零的矩形矩阵。由 $S$ 与 $S^2=D^2$ 对易，$S$ 只能为对角矩阵，实特征值为 $s_i=\epsilon_i\sigma_i$，$\epsilon_i=\pm1$。且 $X=AS^{-1}$ 唯一，因此所有临界点为

$$
X_{\boldsymbol\epsilon}
=\begin{pmatrix}\operatorname{diag}(\epsilon_1,\ldots,\epsilon_k)\\0\end{pmatrix},
\qquad f_A(X_{\boldsymbol\epsilon})=-\sum_i\epsilon_i\sigma_i .
$$

共 $2^k$ 个；没有因复相位而额外出现一圈临界点，因为非零奇异值及 Hermitian 条件已锁定相位为正负两种。

## 38.2 相位额外增加一维，两轴转动则增加一倍

沿过临界点的曲线 $X(t)$，记 $Z=X'(0)$。二次求导约束，有

$$
X^*X''+(X'')^*X+2Z^*Z=0.
$$

利用 $A=XS$、$S^*=S$，高度的二次导数为

$$
\operatorname{Hess} f_A(Z,Z)
=-\operatorname{Re}\operatorname{tr}(SX^*X'')
=\operatorname{tr}(SZ^*Z).
$$

取临界点的对角 $S$，并把 $\Omega_{ii}=i\theta_i$ 写成独立的实相位速度，$\Omega_{ij}$（$i<j$）为独立复坐标，得到

$$
\boxed{\operatorname{Hess} f_A(Z,Z)=
\sum_i s_i\theta_i^2+
\sum_{i<j}(s_i+s_j)|\Omega_{ij}|^2+
\sum_{a=1}^{n-k}\sum_i s_i|K_{ai}|^2.}
\tag{38.2}
$$

第一项在实标架中没有；第二、三项的每一个复平方模则贡献两个实平方方向。满秩且奇异值互异使所有系数非零。对每个负号位置 $i$，对角相位给一维负方向，外转给 $2(n-k)$ 维负方向；所有 $j>i$ 的两轴转动又给 $2(k-i)$ 维，因为 $|s_i|>|s_j|$ 使 $s_i+s_j$ 与 $s_i$ 同号。

所以 Morse 指标精确为

$$
\boxed{\operatorname{ind}(X_{\boldsymbol\epsilon})=
\sum_{i:\epsilon_i=-1}[2(n-i)+1].}
\tag{38.3}
$$

Morse 计数多项式于是为 $\prod_{i=1}^k(1+t^{2(n-i)+1})$。所有负号的最大指标是这些奇整数的和 $2nk-k^2$，恰等于实维数；全正号为唯一最低临界点。全矩形及方阵情形都使用同一公式，$k=n$ 时最小指数权为一。

## 38.3 忘掉最后一列形成一个 Euler 类为零的球丛

为了核对 (38.3) 的拓扑计数，不先使用它作为同调结果。考虑投影

$$
\pi:V_k(\mathbb C^n)\longrightarrow V_{k-1}(\mathbb C^n).
$$

给定前 $k-1$ 支标架，最后一列可取其复正交补的任意单位向量。令 $E$ 为定义在基底上的这些正交补构成的复向量丛，复秩为 $r=n-k+1$。于是 $V_k$ 是其单位球面丛，纤维为 $S^{2r-1}$。基底上的前 $k-1$ 列本身已经给出一个全局有序框架，故其所张丛是平凡复丛，且

$$
E\oplus\underline{\mathbb C}^{k-1}\cong\underline{\mathbb C}^n.
$$

这里用 Chern 类的直和乘法公式，知 $c(E)=1$，特别顶 Chern 类 $c_r(E)=0$。复向量丛的底层实向量丛带复定向，Euler 类等于顶 Chern 类，因此有向球面丛的 Euler 类零。调用经典有向球面丛的 Gysin 正合序列，得到每个次数上的短正合列

$$
0\longrightarrow H^j(V_{k-1};\mathbb Z)
\xrightarrow{\pi^*} H^j(V_k;\mathbb Z)
\xrightarrow{\pi_!} H^{j-(2r-1)}(V_{k-1};\mathbb Z)
\longrightarrow0 .
\tag{38.4}
$$

从 $V_0$ 为一点归纳，右项为自由阿贝尔群，所以这些短列作为阿贝尔群分裂，全部整系数上同调无挠，其 Poincaré 多项式满足

$$
P_{V_k}(t)=(1+t^{2r-1})P_{V_{k-1}}(t)
=\prod_{i=1}^k(1+t^{2(n-i)+1}).
\tag{38.5}
$$

这恰与 Morse 指标的逐次数计数相等，因此满秩互异谱的迹高度关于整数秩是完美 Morse 函数。事实上上同调自由，有限 CW 型及通用系数定理也给整系数同调自由；Morse 链群的所有秩已经等于同调秩，故其整数边界没有非零项。于是各域上的 Morse 计数也均完美。

## 38.4 从球丛再进一步得到整系数杯积

(38.4) 在次数 $2r-1$ 上给 $\pi_!$ 满射到 $H^0(V_{k-1};\mathbb Z)=\mathbb Z$（基底连通）。选 $u_k\in H^{2r-1}(V_k;\mathbb Z)$ 使纤维积分为一。它限制到每个球纤维都为顶维生成元，与常数一一起给纤维的上同调基。由 Leray–Hirsch 定理，$\{1,u_k\}$ 是 $H^*(V_k;\mathbb Z)$ 在 $H^*(V_{k-1};\mathbb Z)$ 上的一组自由模基，基底类通过 $\pi^*$ 拉回。

此外 $u_k$ 的次数为奇数，由杯积的分次交换性，$2u_k^2=0$；而上同调无挠，所以 $u_k^2=0$。与基底的奇数次生成元的杯积也按分次交换性反号。逐步归纳得到整环

$$
\boxed{
H^*(V_k(\mathbb C^n);\mathbb Z)
\cong\bigwedge_{\mathbb Z}(u_1,\ldots,u_k),
\qquad |u_i|=2(n-i)+1 .}
\tag{38.6}
$$

这里 $u_i$ 表示各阶段选定的顶纤维生成元经后续忘列投影拉回后的类；选择并不唯一，但环结构同构不变。由自由模分解可知全部不重复生成元的有序乘积提供整数基，除了外代数的分次交换及平方零之外没有额外关系。特别 $V_n(\mathbb C^n)=U(n)$，整环是次数 $1,3,\ldots,2n-1$ 的外代数；这比单纯计算 Betti 数的信息更丰富。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 求 $V_2(\mathbb C^4)$ 的实维数、迹高度的全部四个临界指标及 Poincaré 多项式，写出其整上同调环。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 对 $V_3(\mathbb C^3)=U(3)$ 的互异奇异值高度函数，按指数权写出 Poincaré 多项式。计算 $H^4,H^6$ 的整数秩，并给出对应的生成元乘积。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 在 $V_3(\mathbb C^5)$ 上，只让第二个符号为负。计算 (38.2) 中来自本轴相位、外转及与较小奇异值轴的内转各多少实负方向，核对 (38.3)。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 对忘掉最后一列的纤维丛 $V_3(\mathbb C^5)\to V_2(\mathbb C^5)$，写出补丛复秩、球纤维维数，解释其 Euler 类为何为零。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 在 $V_2(\mathbb C^3)$ 的整上同调中，令 $u_1,u_2$ 取第 38.4 节生成元。计算 $u_2u_1$ 和 $u_1^2$，说明两个乘积关系所需的假设有何不同。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
