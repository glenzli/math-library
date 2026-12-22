# 第五章　跳跃模型中的两笔熵账

一个粒子在几个可辨认的状态之间跳转。甲到乙的次数和乙到甲的次数可以都很大，但若两边恰好抵消，这条边就没有净流。要理解熵怎样随跳转变化，不能只数跳了多少次，还要比较两个方向的流量之比。这个比值又分成两部分：当下分布让哪边的人更密集，和转移率本身更偏向哪个方向。

## 5.1 用转移率把概率账结平

**定义 5.1（有限双向跳跃模型）。** 取有限非空顶点集 $V=\{1,\ldots,n\}$ 与无向边集 $E$。每条边 $\{i,j\}$ 上给定两个常数率 $k_{ij},k_{ji}>0$，方向是从左下标到右下标，单位为时间的倒数。非邻接位置间的率为零，不加入自跳率。令 $Q$ 的非对角元为 $k_{ij}$，对角元为 $Q_{ii}=-\sum_{j\ne i}k_{ij}$。对初始概率行向量 $p(0)$，主方程是
$$
\dot p(t)=p(t)Q,\qquad
\dot p_i(t)=\sum_{j:\{i,j\}\in E}\big(p_j(t)k_{ji}-p_i(t)k_{ij}\big).
$$
在每条无向边上任选一个固定方向，所得有向边集合记为 $\mathcal E$。对相邻顶点的任一方向，定义平均跳跃流 $F_{ij}(t)=p_i(t)k_{ij}$ 与净流 $J_{ij}(t)=F_{ij}(t)-F_{ji}(t)$。于是 $J_{ji}=-J_{ij}$，且 $\dot p_i=-\sum_{j:\{i,j\}\in E}J_{ij}$。对无向边求和时只用 $\mathcal E$，不把两个方向算两遍。

**命题 5.2（保概率与正性）。** 对定义 5.1 的任意初始概率向量，主方程在 $t\ge0$ 有唯一解 $p(t)=p(0)e^{tQ}$，且每个 $p(t)$ 仍是概率向量。若所有初始分量都正，则所有时刻都严格正；若图连通，即使部分初始分量为零，任意 $t>0$ 的所有分量也严格正。

**证明。** 矩阵指数解由有限维常系数线性方程的存在唯一性或直接求导并乘以 $e^{-tQ}$ 得到。取常数 $\omega>\max_i\sum_{j\ne i}k_{ij}$。矩阵 $M=I+Q/\omega$ 非负且各行和为 $1$。因为 $Q=\omega(M-I)$，
$$
e^{tQ}=e^{-\omega t}\sum_{m=0}^{\infty}\frac{(\omega t)^m}{m!}M^m.
$$
每个 $M^m$ 都是随机矩阵，前面的非负权重之和为 $1$，所以该和仍是随机矩阵。这个公式也可按一个速率 $\omega$ 的 Poisson 时钟理解：每响一次按 $M$ 更新状态，允许保持原处。级数的 $m=0$ 项为 $e^{-\omega t}I$，从而保留每个正的初始分量。若图连通，从任一初始有质量的位置 $i$ 到任意 $j$ 有一条长度为 $m$ 的正率路径，故 $(M^m)_{ij}>0$。在 $t>0$ 时相应级数项为正，给出严格正性。

## 5.2 流量之比有两个来源

**定义 5.3（系统熵、熵流与总熵产率）。** 对于概率向量 $p$，令
$$
S(p)=-\sum_{i\in V}p_i\log p_i
$$
（以 $0\log0=0$ 延拓）。对各分量都正的 $p$，令
$$
\Phi(p)=\sum_{(i,j)\in\mathcal E}J_{ij}\log\frac{k_{ij}}{k_{ji}},\qquad
\sigma(p)=\sum_{(i,j)\in\mathcal E}J_{ij}\log\frac{F_{ij}}{F_{ji}}.
$$
这里 $S$ 是无量纲 Shannon 熵，两个率的单位是时间的倒数；要写成物理熵单位，可乘 Boltzmann 常数 $k_{\mathrm B}$。把 $\Phi$ 解释成真实环境的熵变化率，还需要额外的物理模型把每次跳转的环境熵变化与所列转移率之比对应起来。下面的数学恒等式只需要主方程与双向正率，不默认这种物理解释。

**命题 5.4（逐边的熵收支）。** 在每个 $p(t)$ 各分量都正的时刻，
$$
\frac{\mathrm d}{\mathrm dt}S(p(t))
=\sum_{(i,j)\in\mathcal E}J_{ij}(t)\log\frac{p_i(t)}{p_j(t)},
\qquad
\sigma(p(t))=\frac{\mathrm d}{\mathrm dt}S(p(t))+\Phi(p(t))\ge0.
$$
$\sigma(p)=0$ 当且仅当每条边上的正反平均流量都相等；各式都不依赖最初的取向。

**证明。** 由总质量守恒，$\dot S=-\sum_i\dot p_i\log p_i$。将主方程代入，每条边的两项合为 $J_{ij}(\log p_i-\log p_j)$。其次，
$$
\log\frac{F_{ij}}{F_{ji}}
=\log\frac{p_i}{p_j}+\log\frac{k_{ij}}{k_{ji}},
$$
相加就给出收支恒等式。对正数 $a,b$，$(a-b)(\log a-\log b)\ge0$，且等号只在 $a=b$；这是对数函数严格递增的直接结果。令 $a=F_{ij},b=F_{ji}$ 并逐边用此不等式，得非负性和等号判据。若翻转某条边，净流和每个对数比值都改变符号，乘积不变。

概率守恒和熵收支不是同一笔账。系统熵 $S$ 可以降低；这不矛盾，因为非负的是加上 $\Phi$ 之后的 $\sigma$。

## 5.3 详细平衡时，哪个量一定下降

**定义 5.5（详细平衡与相对熵）。** 若严格为正的概率向量 $\pi$ 满足
$$
\pi_i k_{ij}=\pi_j k_{ji}\qquad(\{i,j\}\in E),
$$
称跳跃率关于 $\pi$ 满足详细平衡。对概率向量 $p$，记
$$
D(p\Vert\pi)=\sum_{i\in V}p_i\log(p_i/\pi_i),
$$
零质量项取零。设 $r_i=p_i/\pi_i$，由归一化也可将其写成 $\sum_i\pi_i(r_i\log r_i-r_i+1)$。函数 $r\mapsto r\log r-r+1$ 在 $r>0$ 的唯一最小点为 $r=1$，在 $r=0$ 的延拓值为 $1$，故 $D\ge0$ 且只在 $p=\pi$ 为零。

**定理 5.6（可逆跳跃的相对熵耗散）。** 在定义 5.1、5.5 的条件下，$\pi$ 为稳态。在各分量为正的时刻，
$$
-\frac{\mathrm d}{\mathrm dt}D(p(t)\Vert\pi)=\sigma(p(t))
=\sum_{(i,j)\in\mathcal E}c_{ij}(r_i-r_j)(\log r_i-\log r_j),
\qquad c_{ij}=\pi_i k_{ij}=\pi_j k_{ji}.
$$
若图连通，这个耗散只在 $p(t)=\pi$ 时为零。进一步，固定 $0\le\delta<1$，在满足 $|h_i|\le\delta$ 的状态（$h_i=r_i-1$）上定义
$$
\mathscr D(h)=\sum_{(i,j)\in\mathcal E}c_{ij}(h_i-h_j)^2,\qquad
\|h\|_\pi^2=\sum_i\pi_i h_i^2.
$$
有下列逐态成立的夹逼界：
$$
\frac{\mathscr D(h)}{1+\delta}\le\sigma(p)\le\frac{\mathscr D(h)}{1-\delta},\qquad
\frac{\|h\|_\pi^2}{2(1+\delta)}\le D(p\Vert\pi)
\le\frac{\|h\|_\pi^2}{2(1-\delta)}.
$$

**证明。** 在 $p=\pi$ 时，每条边的净流为零，所以主方程的右端为零。对 $D$ 求导，利用 $\sum_i\dot p_i=0$ 后得到
$$
\dot D=\sum_i\dot p_i\log r_i
=-\sum_{(i,j)\in\mathcal E}J_{ij}(\log r_i-\log r_j).
$$
详细平衡给出 $F_{ij}=c_{ij}r_i,\ F_{ji}=c_{ij}r_j$，于是对数比和净流都可代入上式，得所需 $\sigma$ 公式。若耗散为零，对数严格递增使相邻点的 $r_i$ 相等；如果图连通，所有 $r_i$ 都相等。由 $\sum_i\pi_i r_i=1$，这个常数只能是 $1$。

在 $1-\delta\le r\le1+\delta$ 上，对数的导数 $1/r$ 介于 $1/(1+\delta)$ 和 $1/(1-\delta)$ 之间。对每条边用中值定理比较 $(r_i-r_j)(\log r_i-\log r_j)$ 与 $(r_i-r_j)^2$，便得第一对界，若 $r_i=r_j$，该边各项均为零。对 $f(r)=r\log r-r+1$，有 $f(1)=f'(1)=0,\ f''(r)=1/r$；同一个导数界用在从 $1$ 到 $r_i$ 的 Taylor 公式中，再以 $\pi_i$ 加权，就给出第二对界。

**例题 5.7（靠近平衡，系统熵反而下降）。** 两状态的率为 $k_{12}=1,\ k_{21}=2$。取 $p_1(0)=p_2(0)=1/2$。从 $\dot p_1=2-3p_1$ 解得
$$
p_1(t)=\frac23-\frac16 e^{-3t},\qquad p_2(t)=1-p_1(t),
\qquad \pi=(2/3,1/3).
$$
以 $1\to2$ 为方向，$J_{12}=-\tfrac12e^{-3t}$。对 $t>0$，$p_1>p_2$，所以 $\dot S=J_{12}\log(p_1/p_2)<0$，但 $\Phi=J_{12}\log(1/2)>0$。详细平衡成立，定理 5.6 说明相对熵离平衡的差距严格缩小，总熵产率始终非负。均匀分布的 Shannon 熵最大，不代表它是这组转移率的平衡分布。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（均匀状态下，熵产也可严格为正）。** 三个状态只沿 $1\leftrightarrow2\leftrightarrow3$ 相邻，各率为 $k_{12}=2,k_{21}=1,k_{23}=3,k_{32}=1$。求详细平衡概率。若当前分布均匀，按 $1\to2,2\to3$ 取向，求净流、$\dot S$、$\Phi$ 与 $\sigma$。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（同一热浴下的自由能）。** 假设每个状态有能量 $E_i$，只接触温度 $T>0$ 的同一个热浴，且模型率满足 $k_{ij}/k_{ji}=\exp[-(E_j-E_i)/(k_{\mathrm B}T)]$。证明 Gibbs 读数 $\pi_i\propto\exp(-E_i/(k_{\mathrm B}T))$ 满足详细平衡。设 $\bar E(p)=\sum_i p_i E_i$，证明 $\Phi=-\dot{\bar E}/(k_{\mathrm B}T)$，并证明 $\bar E-k_{\mathrm B}T S(p)$ 不增。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（图不连通，严格结论停在哪里）。** 对称转移率 $k_{ij}=k_{ji}$ 时，说明为何 $\Phi=0$。若图连通，证明系统熵的变化率只在均匀分布时为零；再给出四个状态、恰有两个互不相连的二点分量的反例，使 $\dot S=0$ 而分布并不均匀，且四个概率全为正。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（两状态的累积熵产）。** 沿用例题 5.7，计算从 $0$ 到无穷的 $\int_0^\infty\sigma(p(t))\,\mathrm dt$ 和 $\int_0^\infty\Phi(p(t))\,\mathrm dt$，再以系统熵差核对两值。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（接近平衡时的耗散与熵差）。** 三状态的每一对都相邻且正反率都为 $k>0$，取 $p=(1/3+\varepsilon,1/3-\varepsilon,1/3)$，$0<|\varepsilon|<1/3$。求定理 5.6 中的 $\|h\|_\pi^2$、$\mathscr D(h)$，并用定理的定量夹逼求 $\varepsilon\to0$ 时的 $\sigma(p)/D(p\Vert\pi)$ 极限。

</div>
