# 第五章　只在节点检查障碍，节点之间会怎样

让弦在每两个相邻节点之间保持直线，障碍条件就能缩成有限多个高度不等式。但弦通过节点检查，并不表示它一定在原障碍的上方：障碍可能在两个节点之间鼓起。可以把弦的弯曲分开看：无障碍解负责载荷造成的弯曲，凹上界负责障碍使弦抬起的高度。节点间的鼓包只改变后者；查明离散法实际用了哪条障碍，就能分别估计这两部分的误差。

## 5.1 改的是可行集，不只是自由度

沿用第四章的区间、空间、载荷与障碍，取分割 $\mathcal T$：
$$
0=x_0<x_1<\cdots<x_N=L,\qquad
\Delta_i=x_i-x_{i-1},\qquad h=\max_{1\le i\le N}\Delta_i .
$$
$V_{\mathcal T}\subset V$ 是在每段 $[x_{i-1},x_i]$ 上仿射的函数空间。$I_{\mathcal T}v$ 表示连续函数 $v$ 在各节点取同值的分片仿射插值。定义
$$
K_{\mathcal T}=\{v_{\mathcal T}\in V_{\mathcal T}:\ v_{\mathcal T}(x_i)\ge\psi(x_i)\text{ 对所有 }i=0,\ldots,N\}.
$$
节点约束等价于 $v_{\mathcal T}\ge I_{\mathcal T}\psi$ 在整个区间成立，因为两者在每段上的差是仿射的。这个集合非空：把上一章构造的可行函数 $\psi-b_\psi$ 插值即可。离散解 $u_{\mathcal T}$ 定义为 $J_f$ 在 $K_{\mathcal T}$ 上的最小点。它存在且唯一，因为 $J_f$ 仍是到 $w$ 的距离平方加常数，而 $K_{\mathcal T}$ 是有限维闭子空间中的非空闭凸集。若 $\psi$ 本身逐段仿射，则 $K_{\mathcal T}=K_\psi\cap V_{\mathcal T}$；一般的曲线障碍不保证有这样的关系。

节点值也给出易检查的互补系统。对每个内部节点 $x_i$，令 $\phi_i$ 为在该点取 $1$、其他节点取 $0$ 的分片仿射帽函数。若 $U_i=u_{\mathcal T}(x_i)$，则矩阵 $A_{ij}=a(\phi_i,\phi_j)$ 的非零候选项为
$$
A_{ii}=\frac1{\Delta_i}+\frac1{\Delta_{i+1}},\qquad
A_{i,i+1}=A_{i+1,i}=-\frac1{\Delta_{i+1}},
\quad F_i=\int_0^L f\phi_i\,dx .
$$
这些式子来自每段帽函数的斜率 $\pm1/\Delta_i$，不同段的不相邻帽函数没有重叠的导数支撑。$A$ 正定是因为 $U^{\mathsf T}AU=\|\sum_i U_i\phi_i\|_V^2$，且独立的节点值确定函数。故可直接用命题 1.4：$U_i\ge\psi(x_i)$、$(AU-F)_i\ge0$，两者的间隙与残量乘积为零。若没有内部节点，空间只含零函数，端点约束已满足。

## 5.2 离散解对应的是哪条凹上界

**定理 5.1（去载荷后两种离散化一致）。** 令 $w$ 为定理 4.1 的无障碍解、$g=\psi-w$。令 $z$ 为 $g$ 的最小连续凹上界，端点为零，如定理 4.2。则
$$
u_{\mathcal T}=I_{\mathcal T}w+z_{\mathcal T},
$$
其中 $z_{\mathcal T}$ 是 $I_{\mathcal T}g$ 的最小连续凹上界，端点为零。此 $z_{\mathcal T}$ 已经属于 $V_{\mathcal T}$；并且
$$
z_{\mathcal T}\le z,\qquad
\|z-z_{\mathcal T}\|_\infty\le \max_{[0,L]}(g-I_{\mathcal T}g)_+ .
$$

**证明。** 对任意 $v_{\mathcal T}\in V_{\mathcal T}$，其导数逐段为常数。每段上 $(I_{\mathcal T}w)'$ 是 $w'$ 的平均值，因此
$$
a(w-I_{\mathcal T}w,v_{\mathcal T})=0.
$$
所以在离散空间中，$J_f$ 的载荷项可用 $a(I_{\mathcal T}w,v_{\mathcal T})$ 代替。将 $v_{\mathcal T}$ 写为 $I_{\mathcal T}w+y_{\mathcal T}$ 后，离散问题正是让 $\|y_{\mathcal T}\|_V^2$ 最小，且 $y_{\mathcal T}\ge I_{\mathcal T}g$。

另考虑整个 $V$ 中以 $I_{\mathcal T}g$ 为障碍、零载荷的连续问题。它的唯一解 $\widetilde z$ 是该障碍的最小凹上界。由于 $I_{\mathcal T}g$ 逐段仿射，$I_{\mathcal T}\widetilde z$ 只需在节点比较便知也是连续问题的可行函数。逐段对 $\widetilde z'$ 取平均不会增大平方积分：在第 $i$ 段，$\Delta_i\left|\Delta_i^{-1}\int\widetilde z'\right|^2\le \int|\widetilde z'|^2$。故 $\|I_{\mathcal T}\widetilde z\|_V\le\|\widetilde z\|_V$。由连续问题的唯一性，$\widetilde z=I_{\mathcal T}\widetilde z$，已经属于离散空间。它就是 $z_{\mathcal T}$。

$z$ 在节点处不低于 $g$，且凹，故它不低于相邻节点处 $g$ 值的连线 $I_{\mathcal T}g$。由定理 4.2，$z\ge z_{\mathcal T}$。设 $\delta=\max(g-I_{\mathcal T}g)_+$。$z_{\mathcal T}+\delta$ 是 $g$ 的连续凹上界并且两端非负，再用定理 4.2 得 $z\le z_{\mathcal T}+\delta$。这就得到所求两边的比较。

## 5.3 从插值误差得到一个收敛率

**定理 5.2（能量误差与一致误差）。** 在定理 5.1 的设定下，记 $E_{\mathcal T}v=v-I_{\mathcal T}v$。则
$$
\begin{aligned}
\|u-u_{\mathcal T}\|_V
&\le\|(E_{\mathcal T}w)'\|_2+\|(E_{\mathcal T}g)'\|_2,\\
\|u-u_{\mathcal T}\|_\infty
&\le\|E_{\mathcal T}w\|_\infty+\max_{[0,L]}(E_{\mathcal T}g)_+ .
\end{aligned}
$$
若网格最大步长 $h\to0$，两种误差都趋于零，无须预设接触集在网格上的位置。如果 $\psi'$ 还绝对连续、$\psi''\in L^2(0,L)$，则
$$
\|u-u_{\mathcal T}\|_V\le\frac h{\sqrt6}\bigl(\|f\|_2+\|\psi''+f\|_2\bigr).
$$
若进一步 $f,\psi''\in L^\infty(0,L)$，则
$$
\|u-u_{\mathcal T}\|_\infty\le\frac{h^2}{8}\bigl(\|f\|_\infty+\|\psi''+f\|_\infty\bigr).
$$

**证明。** 只需补出两个凹上界之间的能量估计。一致误差已由定理 5.1 和 $u=w+z$ 得到。令 $b_g$ 为连接 $g$ 的端点值的仿射函数，$d=g-b_g$、$d_{\mathcal T}=I_{\mathcal T}g-b_g$ 均在 $V$ 中。零载荷的障碍集分别是 $d+K_{b_g}$、$d_{\mathcal T}+K_{b_g}$，故
$$
z=d+P_{K_{b_g}}(-d),\qquad
z_{\mathcal T}=d_{\mathcal T}+P_{K_{b_g}}(-d_{\mathcal T}),
$$
其中投影都用 $a$ 内积。推论 2.3 给出 $\|P_Kx-P_Ky\|_V^2\le a(P_Kx-P_Ky,x-y)$。展开平方可见
$$
\|(x-P_Kx)-(y-P_Ky)\|_V^2\le\|x-y\|_V^2.
$$
于是 $\|z-z_{\mathcal T}\|_V\le\|d-d_{\mathcal T}\|_V=\|(E_{\mathcal T}g)'\|_2$。结合 $u-u_{\mathcal T}=E_{\mathcal T}w+z-z_{\mathcal T}$ 就得第一条误差式。

对任意绝对连续且导数平方可积的 $v$，插值导数是 $v'$ 的逐段平均。平均运算在 $L^2$ 中不放大范数；对连续的被平均函数，当 $h\to0$ 时由一致连续性得一致收敛。用连续函数在 $L^2$ 的稠密性，先将任意 $v'$ 逼近到任意精度，再用上述压缩性控制误差，即得 $\|(E_{\mathcal T}v)'\|_2\to0$。因 $E_{\mathcal T}v$ 两端为零，$\|E_{\mathcal T}v\|_\infty\le\sqrt L\|(E_{\mathcal T}v)'\|_2$，所以本章两种误差都趋零。

若 $v'$ 绝对连续而 $v''\in L^2$，在任一长度 $\Delta$ 的网格段 $J$ 上，记 $q=v'$、$\overline q=\Delta^{-1}\int_J q$。恒等式及 Cauchy–Schwarz 给出
$$
\int_J|q-\overline q|^2=\frac1{2\Delta}\int_J\int_J|q(s)-q(t)|^2\,ds\,dt
\le\frac{\Delta^2}{6}\int_J|v''|^2 .
$$
确切地说，$|q(s)-q(t)|^2\le|s-t|\int_J|v''|^2$ 且 $\int_J\int_J|s-t|\,ds\,dt=\Delta^3/3$。求和得导数误差界。若 $M=\|v''\|_\infty<\infty$，在段 $[r,s]$ 上设 $B(x)=M(x-r)(s-x)/2$。$B\pm E_{\mathcal T}v$ 两端均为零、导数绝对连续且二阶导数几乎处处不大于零，故是凹函数（其导数不增），从而非负。因此 $|E_{\mathcal T}v|\le B\le M\Delta^2/8$。分别对 $w,g$ 应用这两个估计，用 $w''=-f$、$g''=\psi''+f$ 得到所列误差率。

## 5.4 四段折线可以漏掉一个小鼓包

**例题 5.3（同一批节点，两个不同障碍）。** 在 $[0,1]$ 上取 $f=0$ 和四等分网格。让障碍逐段仿射，节点高度依次为
$$
0,\quad \tfrac18,\quad \tfrac38,\quad \tfrac18,\quad 0.
$$
在中点取高度 $3/8$ 的尖顶折线，斜率从左侧的 $3/4$ 变为右侧的 $-3/4$。它分别在四分之一、四分之三处取 $3/16$，高于障碍的 $1/8$；在中点取等。它是最小凹上界，因为任何凹上界都不低于连接左端和中点的弦，也不低于连接中点和右端的弦。用离散矩阵检查，同一组内部高度 $(3/16,3/8,3/16)$ 得到反力向量 $(0,3/2,0)$，满足互补条件。

现在仅在 $[1/4,1/2]$ 加一个小折线鼓包，两端为零，在 $3/8$ 处高 $1/16$，别处不变。节点数据完全相同，所以离散解不变。但 $3/8$ 处原障碍的高度是 $1/4$，新的高度为 $5/16$，而离散解只到 $9/32$，低了 $1/32$。定理 5.2 控制的是随网格缩小的误差，不是说任一固定网格上的逐节点可行会自动变成处处可行。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（一个节点离开挡板）。** 在 $[0,1]$ 上取三等分网格、恒定载荷 $f=-3$，障碍为节点高度 $(0,1/2,0,0)$ 的分片仿射函数。计算刚度矩阵、载荷向量、离散解和离散反力。判断「两个内部节点都留在障碍上」为何失败。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（尖点没落在网格上）。** 在 $[0,L]$ 上取 $f=0$，让障碍是一条两端为零、在内部 $c$ 取正高度的尖顶折线。若 $c$ 在某网格段 $[r,s]$ 的内部，记 $a=c-r$、$b=s-c$，尖点左右的障碍斜率为 $m_->m_+$。分别计算能量误差平方和一致误差。说明在等分网格中，若 $a,b$ 都占该段固定正比例，为什么不能期待定理 5.2 的光滑数据误差率。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（加密网格，哪一条曲线单调）。** 若 $\mathcal T'$ 细化 $\mathcal T$，证明 $z_{\mathcal T}\le z_{\mathcal T'}\le z$；若同时 $f\ge0$，证明 $u_{\mathcal T}\le u_{\mathcal T'}\le u$。构造 $f<0$ 而第二个顺序倒转的例子。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（平方误差能逐段算出）。** 在 $[0,1]$ 上取 $f=0,\ \psi(x)=x(1-x)$，将区间等分为 $N\ge1$ 段。求连续解与离散解，计算两者的能量范数误差和一致误差。比较后者与定理 5.2 的常数。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（节点高度有误差）。** 固定同一网格和载荷，把障碍的内部节点高度改成另一组数，每处误差绝对值不超过 $\delta\ge0$，两个端点的障碍值不变。证明两个离散解的一致误差不超过 $\delta$。给出一个非零 $\delta$ 的例子达到此界。

</div>
