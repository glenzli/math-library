# 第一百一十四章　多项式的转移算子与平衡概率的分类

上一章的 Brolin 定理证明所有有限非例外目标的迭代前像按重数等分布于 Green 测度。本章研究多项式诱导的计重前像平均算子，建立其基本性质及迭代公式，将 Brolin 定理表示为该算子的逐点收敛结论，继而分类所有满足平衡回拉关系的概率测度，并区分平衡性与推前不变性。

## 114.1 前像平均与基本恒等式

设复多项式 $p$ 的次数为 $d\ge2$。对任意有界连续函数 $f:\mathbb C\to\mathbb C$ 定义

$$
(\mathcal Lf)(z)=\frac1d\sum_{p(w)=z}m_w(z)f(w),
$$

各不同根 $w$ 按其零点重数 $m_w(z)$ 加权。第111章已经证明计重根和关于目标 $z$ 连续：在每个根周围选小不交圆盘，由 Rouché 保证目标在原目标的充分小邻域内变化时各盘内的计重根数不变。因此 $\mathcal L$ 将有界连续函数映为有界连续函数，且线性、保正（对实非负函数），满足

$$
\mathcal L1=1,\qquad \|\mathcal Lf\|_\infty\le\|f\|_\infty.
$$

该算子对前像按重数取归一化平均，并满足如下乘法恒等式：对任意有界连续函数 $f,g$，

$$
\boxed{\mathcal L((g\circ p)f)=g\,\mathcal Lf.}
$$

这是因为求和中的每一项均有 $g(p(w))=g(z)$。特别地，$\mathcal L(g\circ p)=g$。利用第112章的局部次数乘法公式，可知逐次应用前像平均算子与直接对迭代前像取计重平均相同，即

$$
\mathcal L^n f(z)=d^{-n}\sum_{p^{\circ n}(w)=z}m_w^{(n)}(z)f(w).
$$

上述恒等式要求对临界前像按其局部次数加权；若忽略重数，归一化常数的保持性质及迭代公式一般不成立。

## 114.2 平衡概率与不变概率

记 $\mu_p$ 为第110章的平衡概率。上一章及第111章给出 $p^*\mu_p=d\mu_p$，因此

$$
\int\mathcal L f\,d\mu_p=\int f\,d\mu_p
$$

对任意有界连续函数 $f$ 成立。若 Borel 概率测度 $\lambda$ 满足相同的积分恒等式，则称其为前像平均算子的平衡概率。对于紧支撑概率，该定义与第111章中的计重回拉测度等式 $p^*\lambda=d\lambda$ 等价。这里亦允许非紧支撑概率，因为 $\mathcal L f$ 为有界连续函数，故相应积分始终有意义。

任一平衡概率都是 $p$ 的不变概率：应用定义于 $f=g\circ p$，由乘法拉出恒等式得

$$
\int g(p(w))d\lambda(w)=\int\mathcal L(g\circ p)d\lambda=\int g\,d\lambda.
$$

Polish 空间上的概率测度由其对有界连续函数的积分唯一确定。因此 $p_\#\lambda=\lambda$。反向命题一般不成立：例如任意不动点 $a$ 的 Dirac 概率 $\delta_a$ 都是不变概率，但仅当全部计重前像仍集中于 $a$ 时，该概率才平衡。若存在另一前像点，则可取在该前像附近非负、并于 $a$ 处为零的连续函数，使两个积分不同。

因此，平衡条件不仅约束概率测度在正向映射下的不变性，还要求其满足计重前像平均的积分关系。

## 114.3 Brolin 定理与平衡概率的完整分类

第113章证明，对任意有限非例外点 $z$，归一化计重前像概率弱收敛至 $\mu_p$，因此对任意有界连续 $f$，

$$
\mathcal L^n f(z)\longrightarrow\int f\,d\mu_p.
$$

该结论对所有有限非例外目标成立，也适用于填充 Julia 集内部的目标。又有统一范数界 $\|\mathcal L^n f\|_\infty\le\|f\|_\infty$。

设 $\lambda$ 是平衡概率。由定义迭代，$\int f\,d\lambda=\int\mathcal L^n f\,d\lambda$。若 $p$ 没有有限例外点，Brolin 的极限对全部有限 $z$ 成立，由支配收敛，

$$
\int f\,d\lambda
=\lim_n\int\mathcal L^n f(z)d\lambda(z)
=\int f\,d\mu_p .
$$

故 $\lambda=\mu_p$。由于有界测试函数的逐点极限在全平面成立，上述证明无须事先假定 $\lambda$ 支撑于 Julia 集或任一紧集。

如果 $p$ 存在有限例外点 $b$（至多一个），其形式为 $p(z)=b+a_d(z-b)^d$。所有 $b$ 的前像仍为 $b$，故 $\mathcal L^n f(b)=f(b)$。设 $s=\lambda(\{b\})\in[0,1]$，同样支配收敛得

$$
\int f\,d\lambda=s f(b)+(1-s)\int f\,d\mu_p.
$$

所以

$$
\boxed{\lambda=s\delta_b+(1-s)\mu_p,\quad 0\le s\le1.}
$$

反之，每个上述凸混合概率均为平衡概率，因为 $\delta_b$ 与 $\mu_p$ 均满足平衡积分恒等式。因而所得分类完整。有限例外点属于填充 Julia 集内部，而 $\mu_p$ 支撑于 Julia 边界，故两基本测度相互奇异，混合参数因而唯一。

## 114.4 Julia 集上的转移算子与幂映射的 Fourier 作用

由于 $K_p$ 完全不变，且 $p$ 为开映射，$p^{-1}(\operatorname{int}K_p)=\operatorname{int}K_p$：若前像点位于内部，其开邻域映到内部；若像点在内部，开前像邻域也包含于 $K_p$。从 $J_p=K_p\setminus\operatorname{int}K_p$ 得 $p^{-1}(J_p)=J_p$，再由满射性得 $p(J_p)=J_p$。

因此 $\mathcal L$ 可直接在 $C(J_p)$ 上定义，所有前像仍在 $J_p$，不需要给函数在 Julia 集外任意赋值。由于有限例外点不在 Julia 集上，每个 $z\in J_p$ 都满足 Brolin 的前像极限。所以对 $f\in C(J_p)$，$\mathcal L^n f(z)\to\int f\,d\mu_p$ 对整个 $J_p$ 逐点成立。若需要从第113章的弱收敛测试得到这一结论，只需将 $f$ 从紧闭集 $J_p$ 延拓为平面上的有界连续函数；也可直接用紧集上的概率弱收敛。

对于 $p(z)=z^d$，Julia 集为单位圆 $\mathbb T$、$\mu_p$ 为归一化弧长。记圆周频率为 $e_k(w)=w^k$（$k\in\mathbb Z$）。从 $z=e^{i\theta}$ 的 $d$ 个前像求平均：

$$
\mathcal Le_k(z)=
\begin{cases}
z^{k/d},&d\mid k,\\
0,&d\nmid k.
\end{cases}
$$

该式由 $\frac1d\sum_{j=0}^{d-1}\exp(2\pi i kj/d)$ 等于整除条件的指示函数得到。反复应用，有 $\mathcal L^n e_k(z)=z^{k/d^n}$ 当 $d^n\mid k$，否则为零。对任意固定非零整数频率 $k$，该项在充分大的 $n$ 后恒为零，而常数函数保持不变。这给出了幂映射情形下转移算子迭代的显式结构，体现了 Brolin 等分布结论。

## 114.5 习题

<div data-mb-exercise="ch114-ex01">

证明计重转移算子 $\mathcal L$ 的连续性、保正性、范数控制、乘法拉出公式以及迭代公式。

</div>

<div data-mb-exercise="ch114-ex02">

证明平衡概率必为不变概率，说明逆命题为何不成立。取 $p(z)=z^2-1$ 的一个固定点，证明其点质量不平衡。

</div>

<div data-mb-exercise="ch114-ex03">

使用完整 Brolin 定理及支配收敛，证明没有有限例外点时的平衡概率唯一性；若有有限例外点，分类所有平衡概率（无需事先假定支撑紧）。

</div>

<div data-mb-exercise="ch114-ex04">

证明 Julia 集完全不变，从而 $\mathcal L$ 可以作为 $C(J_p)$ 上的算子，并证明其迭代对每个点的极限为平衡概率积分。

</div>

<div data-mb-exercise="ch114-ex05">

计算幂映射 $p(z)=z^d$ 在单位圆上的各整数频率的转移算子与其迭代。证明对任何三角多项式，充分大的迭代恰好返回其常数 Fourier 系数。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十四章)
