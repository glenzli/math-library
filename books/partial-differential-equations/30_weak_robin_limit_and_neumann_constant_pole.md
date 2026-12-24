# 第三十章　边界几乎不漏时，解中是哪一部分在发散

给一个封闭区域持续加入热量，只允许热从边界按温差的一小部分流走。把这个比例调到越来越小，稳态温度不再有统一上界；但温度曲线的空间起伏未必变得更大。本章把这个现象精确拆成两段：一个由总输入决定的常数项，和一个收敛到 Neumann 解的有界起伏。随后同样的兼容关系还给出最小特征值从零抬起的前两项。

## 30.1 总输入先确定常数方向

设 $\Omega\subset\mathbb R^d$ 有界、连通且边界光滑；记 $\Gamma=\partial\Omega$、$b\in L^\infty(\Gamma)$、$b\ge0$，且 $B=\int_\Gamma b\,\mathrm dS>0$。对 $f\in L^2(\Omega)$ 和 $\epsilon>0$，考虑[第十二章](12_weak_neumann_and_robin_boundary_conditions.md)的弱 Robin 方程
$$
 -\Delta u_\epsilon=f,\qquad
 \partial_nu_\epsilon+\epsilon b\,\gamma u_\epsilon=0 ,
 \tag{30.1}
$$
其中 $n$ 是外法向、$\gamma$ 是迹。用常数一测试弱方程，马上有 $\epsilon\int_\Gamma b\gamma u_\epsilon=F$，其中 $F=\int_\Omega f$。所以把解唯一地写成
$$
 u_\epsilon=\frac{F}{\epsilon B}+v_\epsilon,\qquad
 v_\epsilon\in V_b:=\left\{v\in H^1(\Omega):\int_\Gamma b\,\gamma v=0\right\}.
 \tag{30.2}
$$
剥掉的是边界加权平均，不一定是体积平均。边界大部分区域可以完全不漏，只要 $B>0$，这一步仍然有效。

**定理 30.1（常数极点及有界余项）。** 存在唯一 $v_0\in V_b$ 弱解
$$
 -\Delta v_0=f,\qquad \partial_nv_0=-\frac FB b.
 \tag{30.3}
$$
而且对 $0<\epsilon\le1$ 有 $\|v_\epsilon-v_0\|_{H^1}\le C\epsilon\|f\|_2$；常数 $C$ 只依赖区域和固定的权重。

**证明。** 对 $v\in V_b$，令 $\bar v$ 为体积平均。一般 Poincaré 不等式给 $\|v-\bar v\|_{H^1}\le C\|\nabla v\|_2$。再由 $B\bar v=-\int_\Gamma b\gamma(v-\bar v)$、迹的连续性，得 $|\bar v|\le C\|\nabla v\|_2$，所以梯度能量在 $V_b$ 上强制。将 (30.2) 代回弱式得
$$
 \int_\Omega \nabla v_\epsilon\cdot\nabla z+
     \epsilon\int_\Gamma b\gamma v_\epsilon\gamma z
 =\int_\Omega fz-\frac FB\int_\Gamma b\gamma z
 \qquad(z\in H^1(\Omega)).
 \tag{30.4}
$$
右侧在常数上为零。先限制在 $V_b$，以 Lax–Milgram 得到 $\epsilon\ge0$ 的唯一解及一致的 $H^1$ 界；把常数试探加回去就得全体试探的 (30.4)。$\epsilon=0$ 时正是 (30.3)。从两个方程相减，试探 $v_\epsilon-v_0$，用迹估计控制 $\epsilon\int b\gamma v_\epsilon\gamma(v_\epsilon-v_0)$，便得所需线性误差。$\square$

这解释了何时可直接取 Neumann 极限：当 $F=0$ 时没有极点，$v_0$ 的边界通量确为零；当 $F\ne0$ 时，无从求得同一右侧且零通量的 Neumann 解。此时不要把极点扣掉后的极限误叫作零通量，它保留了恰好排出总输入的非齐次通量。

## 30.2 Neumann 的零特征值怎样被边界漏损抬起

用 $|\Omega|=M$ 表示体积。Robin Laplace 的最小特征值记为 $\lambda_\epsilon$；当 $\epsilon=0$ 时，以常数函数为简单零特征值，其上方有正的 Neumann 谱隙。考虑平移算子 $-\Delta_\epsilon+1$：它在固定 $H^1$ 上的双线性型一致强制、随 $\epsilon$ 解析，紧逆给出靠近一的简单解析谱投影。非零旧常数在新谱投影中的投影可按体积平均归一，得到 $\int_\Omega U_\epsilon=M$ 且
$$
 U_\epsilon=1+\epsilon w+O(\epsilon^2)\quad\text{于 }H^1,\qquad \int_\Omega w=0 .
$$
对特征方程用常数一测试，有 $M\lambda_\epsilon=\epsilon\int_\Gamma b\gamma U_\epsilon$。故一阶系数为 $B/M$。在弱式中抽取一阶项，得
$$
 -\Delta w=B/M,\qquad \partial_n w=-b,\qquad\int_\Omega w=0.
 \tag{30.5}
$$
用 $w$ 测试这一弱方程，体积项消失而边界项留下，$\int_\Gamma b\gamma w=-\|\nabla w\|_2^2$。所以
$$
 \lambda_\epsilon=\epsilon\frac BM
         -\epsilon^2\frac{\|\nabla w\|_2^2}{M}
         +O(\epsilon^3).
 \tag{30.6}
$$
刚度增加时最小值确实从零升起；负二阶项表示起伏允许模态稍稍回避强漏损边界，较“硬把振型固定为常数”的线性估计更低。这里线性估计正是把常数试探代入 Rayleigh 商，且二阶项严格负，因为 (30.5) 的源 $B/M$ 为正，$w$ 不可能为常数。

在半径 $R$ 的球中若 $b=b_0>0$ 为常数，(30.5) 的 $w$ 为 $-b_0r^2/(2R)$ 加一个使体积平均为零的常数。由球上 $r^2$ 的平均值 $dR^2/(d+2)$，
$$
 \lambda_\epsilon=\epsilon\frac{d b_0}{R}
         -\epsilon^2\frac{d b_0^2}{d+2}+O(\epsilon^3).
 \tag{30.7}
$$
[下一章](31_strong_robin_limit_and_boundary_resolvent_correction.md)看相反的极限：边界约束越来越强时，不再冒出常数极点，而是出现一个可写在边界上的小修正。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　把极点写成一个算子。** 将 $f\mapsto u_\epsilon$ 视为 $L^2(\Omega)$ 上的逆。写出 (30.2) 中秩一极点的算子 $P_b$，求 $\|P_b\|_{2\to2}$；证明 $\epsilon(-\Delta_{\epsilon b})^{-1}\to P_b$ 按算子范数成立。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　均匀热源让球面上的温度正好等于极点。** 在半径 $R$ 的球内取 $f=1$、$b=b_0>0$，直接求 $u_\epsilon(r)$，并读出 $v_\epsilon$ 对 $\epsilon$ 有没有依赖。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　没有极点也不是没有 $O(\epsilon)$ 的误差。** 在区间 $(-R,R)$ 取 $f(x)=x$，两端权重同为 $b_0>0$，解 (30.1) 并求 $v_\epsilon-v_0$ 的首项。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　两个端点漏损不同，极限通量怎样分账。** 在 $(0,1)$ 取 $f=1$，端点权重为 $b_0,b_1>0$。对剥离常数后的极限 $v_0$，给出二次多项式、两端外通量和用来固定加法常数的条件。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　从区间的超越方程核对球公式的一维情况。** 在 $(-R,R)$ 两端都用 $\epsilon b_0$，把偶基态写成 $\cos(kx)$，由边界方程求 $k^2$ 的前两项，和 (30.7) 的 $d=1$ 比较。

</div>
