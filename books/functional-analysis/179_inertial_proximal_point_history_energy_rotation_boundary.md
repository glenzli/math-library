# 第一百七十九章 惯性近端点迭代的历史能量与旋转稳定性边界

近端点算法利用极大单调算子的预解消除非光滑性，但每步只根据当前位置求新点。如果先沿最近的位移外推，再计算预解，就得到一种带惯性的两步迭代。惯性有时能改善特定问题的速度；然而对于一般单调算子，尤其是含斜对称旋转部分的算子，外推会引入新的不稳定性。适合分析这种迭代的量不是单点平方距离，而是同时控制位置和历史速度的正二次型。本章证明一条统一的惯性范围，并用二维旋转说明其上端不能任意提高。

## 179.1 惯性外推和近端图关系

设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调且零点集 $Z\ne\varnothing$。给定 $x_{-1},x_0\in H$、固定步长 $\tau>0$ 与惯性系数 $0<\alpha<1/3$，记

$$
d_k=x_k-x_{k-1},\qquad y_k=x_k+\alpha d_k,\qquad
x_{k+1}=J_{\tau A}y_k.
$$

第139章的 Minty 定理保证预解在全空间单值可用；其图关系是

$$
w_{k+1}=\frac{\alpha d_k-d_{k+1}}{\tau}\in A x_{k+1}.
$$

固定任意 $z\in Z$，记 $e_k=x_k-z,\phi_k=\|e_k\|^2$。单调性给 $\langle y_k-x_{k+1},e_{k+1}\rangle\ge0$，故

$$
\|e_{k+1}\|^2+\|d_{k+1}-\alpha d_k\|^2\le\|y_k-z\|^2 .
$$

外推点平方距离的准确恒等式为

$$
\|y_k-z\|^2=(1+\alpha)\phi_k-\alpha\phi_{k-1}
+\alpha(1+\alpha)\|d_k\|^2 .
$$

它来自 $\phi_{k-1}=\|e_k-d_k\|^2$。展开左侧历史速度并用 $2\alpha\langle d_k,d_{k+1}\rangle\le\alpha(\|d_k\|^2+\|d_{k+1}\|^2)$，得到

$$
\phi_{k+1}\le(1+\alpha)\phi_k-\alpha\phi_{k-1}
+2\alpha\|d_k\|^2-(1-\alpha)\|d_{k+1}\|^2 .
$$

惯性带来的负历史距离不能直接丢掉，否则不会得到可求和的速度控制。

## 179.2 正历史能量与累积下降

定义

$$
E_k(z)=\phi_k-\alpha\phi_{k-1}+2\alpha\|d_k\|^2
=(1-\alpha)\|e_k\|^2+2\alpha\langle e_k,d_k\rangle+\alpha\|d_k\|^2.
$$

利用 $|2\alpha\langle e,d\rangle|\le2\alpha\|e\|^2+\alpha\|d\|^2/2$，得到

$$
(1-3\alpha)\|e_k\|^2+\tfrac\alpha2\|d_k\|^2
\le E_k(z)\le(1+\alpha)\|e_k\|^2+\tfrac{3\alpha}{2}\|d_k\|^2.
$$

因 $0<\alpha<1/3$，两组常数皆正。将上一节递推移项，得严格的历史能量下降式

$$
\boxed{E_{k+1}(z)+(1-3\alpha)\|d_{k+1}\|^2\le E_k(z).}
$$

因此 $E_k(z)$ 单调趋于非负极限，序列有界且

$$
\sum_{k=0}^\infty\|d_{k+1}\|^2\le E_0(z)/(1-3\alpha).
$$

图元素 $w_{k+1}$ 也趋于0，并且对任意 $N\ge1$ 有

$$
\sum_{k=0}^{N-1}\|w_{k+1}\|^2
\le\frac{2}{\tau^2}\left[
\frac{(1+\alpha^2)E_0(z)}{1-3\alpha}+\alpha^2\|d_0\|^2\right] .
$$

这是由平方范数的两项上界和速度平方可和性直接得出。因此前 $N$ 个新图点中最小图残差范数至多为括号所给常数的平方根乘 $N^{-1/2}$；实际每个图残差可从相邻三次位置计算。这里只给择优残差界，不能直接当成最后一步的位置误差率。

## 179.3 弱收敛及强单调时的速度

由 $d_k\to0$ 与 $E_k(z)$ 有限极限，得 $\phi_k-\alpha\phi_{k-1}\to\ell_z$。对于任意有界数列 $u_k$ 满足 $u_k=\alpha u_{k-1}+r_k$ 且 $0<\alpha<1$、$r_k\to r$，减去 $r/(1-\alpha)$ 后展开几何和，有限初始段随时间衰减，充分晚的每项扰动可统一控制，故 $u_k\to r/(1-\alpha)$。应用此事实，$\|x_k-z\|^2$ 对每个 $z\in Z$ 都有极限。

有界性给弱聚点。对任意弱收敛子列 $x_{k_j}\rightharpoonup\bar x$，相应图元素 $w_{k_j}\to0$，对所有 $(u,v)\in\operatorname{gra}A$ 的单调不等式 $\langle w_{k_j}-v,x_{k_j}-u\rangle\ge0$ 取极限，得 $(\bar x,0)$ 与整图单调相关；极大单调性给 $\bar x\in Z$。若有两个弱聚点 $p,q\in Z$，两距离平方之差

$$
\|x_k-p\|^2-\|x_k-q\|^2
=2\langle x_k,q-p\rangle+\|p\|^2-\|q\|^2
$$

有共同极限。沿两个弱子列取极限，相差 $2\|p-q\|^2$，故 $p=q$。任一子列均有进一步弱收敛子列，这证明整个序列弱收敛到某一零点。

若还假设 $A$ 为 $\mu$-强单调（$\mu>0$），则每个零点唯一，且第1节的平方距离不等式左侧可加入 $2\tau\mu\|e_{k+1}\|^2$，因为 $\langle y_k-x_{k+1},e_{k+1}\rangle\ge\tau\mu\|e_{k+1}\|^2$。因此

$$
E_{k+1}+(1-3\alpha)\|d_{k+1}\|^2+2\tau\mu\|e_{k+1}\|^2\le E_k.
$$

用历史能量上界，令

$$
\gamma_\mu=\min\left\{\frac{2\tau\mu}{1+\alpha},\frac{2(1-3\alpha)}{3\alpha}\right\},\qquad
q_\mu=(1+\gamma_\mu)^{-1/2}.
$$

即得 $\sqrt{E_{k+1}}\le q_\mu\sqrt{E_k}$。位置误差与历史速度均按同一几何因子受控，例如 $\|x_k-z\|\le q_\mu^k\sqrt{E_0/(1-3\alpha)}$。这是无需 Lipschitz 图斜率的强单调收敛证书；$\alpha=0$ 的普通近端点算法可直接用单位置预解收缩，不必引入退化历史范数。

## 179.4 旋转单调算子揭示惯性上端

考虑实平面等同复平面，$A x=i\omega x$，$\omega>0$。因为 $\langle i\omega(x-y),x-y\rangle=0$（取实内积），算子单调；$I+\tau A$ 对 $\tau>0$ 可逆，故由 Minty 条件极大单调，唯一零点为0。设 $t=\tau\omega$。惯性方程为

$$
(1+it)x_{k+1}=(1+\alpha)x_k-\alpha x_{k-1}.
$$

对 $0<\alpha<1$，特征多项式为 $(1+it)r^2-(1+\alpha)r+\alpha=0$，$t=0$ 时两根为1和 $\alpha$。取靠近1的根，用显式二次公式

$$
r(t)=\frac{1+\alpha+\sqrt{(1-\alpha)^2-4i\alpha t}}{2(1+it)}
$$

中的连续局部分支，平方根在 $t=0$ 取正值 $1-\alpha$，故可作 Taylor 展开。设 $r(t)=1+c_1t+c_2t^2+O(t^3)$，逐次代回多项式得到

$$
(1-\alpha)c_1+i=0,\qquad
(1-\alpha)c_2+c_1^2+2ic_1=0.
$$

所以 $c_1=-i/(1-\alpha)$，$c_2=(2\alpha-1)/(1-\alpha)^3$，从而

$$
\boxed{|r(t)|^2=1+\frac{3\alpha-1}{(1-\alpha)^3}t^2+O(t^3).}
$$

若 $1/3<\alpha<1$，则对充分小的正 $t$ 有 $|r(t)|>1$。初始历史取 $x_{-1}=r(t)^{-1},x_0=1$，递推精确给 $x_k=r(t)^k$，不趋向零点。这说明统一涵盖所有极大单调算子的惯性区间不能把上端随意提高到大于 $1/3$。临界 $\alpha=1/3$ 的行为不能从这个二阶系数直接判断；此处也不否认特定算子允许更大惯性，例如严格正定实标量问题可能有更宽的稳定范围。

## 习题

<div data-mb-exercise="ch179-ex01">

从预解图条件推导外推平方恒等式和惯性速度递推，不假设 $A$ 的单值性或 Lipschitz 性。

</div>

<div data-mb-exercise="ch179-ex02">

建立正历史能量的双侧界、下降式及前 $N$ 步择优图残差的显式 $N^{-1/2}$ 界。

</div>

<div data-mb-exercise="ch179-ex03">

严格证明全序列弱收敛，说明平方距离极限与弱聚点唯一性在论证中的各自作用。

</div>

<div data-mb-exercise="ch179-ex04">

若 $A$ 强单调，推导历史范数几何率及位置、速度误差界。给出 $\tau\mu=1/2,\alpha=1/4$ 的显式 $q_\mu$。

</div>

<div data-mb-exercise="ch179-ex05">

对平面旋转算子从特征多项式求根的前两阶展开，证明任意 $1/3<\alpha<1$ 均可选足够小 $t>0$ 使某初始历史发散。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十九章)
