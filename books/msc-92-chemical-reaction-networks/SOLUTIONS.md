# 习题解答

## 第一章

<div data-mb-solution="reaction-incidence-and-conservation-answer" data-mb-for="reaction-incidence-and-conservation">

**练习 1.1 解。** 对正向边，反应向量是 $(1,0,1)-(2,1,0)=(-1,-1,1)$，反向列是它的相反数。因此
$$
N=\begin{pmatrix}-1&1\\-1&1\\1&-1\end{pmatrix}.
$$
结构性守恒向量满足 $-\ell_A-\ell_B+\ell_C=0$，所以全体是 $\{(u,v,u+v):u,v\in\mathbb R\}$，可用 $a+c$ 和 $b+c$ 生成全部线性守恒量。正反两边的速率分别为 $2a^2b=4$、$3ac=3$，故状态导数为 $N(4,3)^\top=(-1,-1,1)^\top$。它与前述守恒向量均正交。

</div>

<div data-mb-solution="reaction-zero-complex-answer" data-mb-for="reaction-zero-complex">

**练习 1.2 解。** 零复合物的单项式恒取 $1$，所以 $a'=k_+-k_-a$，而 $a(0)=0$。乘以 $\exp(k_-t)$ 后积分得
$$
a(t)=\frac{k_+}{k_-}\big(1-\exp(-k_-t)\big).
$$
在 $t>0$ 两个因子都严格为正，故 $a(t)>0$。初始斜率恰为 $k_+$，与零复合物边在零浓度时仍有正速率相符。

</div>

<div data-mb-solution="reaction-positive-coordinate-bound-answer" data-mb-for="reaction-positive-coordinate-bound">

**练习 1.3 解。** 反应向量为 $(-1,1)$，所以 $a+b=M$ 守恒。非负性及该守恒量保证 $0\le b(t)\le M$，且由命题 1.2，解全局存在。第一坐标满足 $a'=-kab$，因而
$$
a(t)=a_0\exp\left(-k\int_0^t b(s)\,\mathrm ds\right)
\ge a_0\exp(-kMt).
$$
这个等式也包括 $a_0=0$，可直接由积分因子得到。当 $b_0=0$，初态的边速率为零，常值轨迹 $(M,0)$ 满足方程。由局部唯一性和全局存在性，这就是该初态的全段解。

</div>

<div data-mb-solution="reaction-rate-dependent-invariant-answer" data-mb-for="reaction-rate-dependent-invariant">

**练习 1.4 解。** 两个反应向量分别为 $(-1,1,0)$ 和 $(-1,0,1)$，速率分别为 $k_1a$ 和 $k_2a$。于是 $(b-c)'=(k_1-k_2)a$。取 $k_1=k_2$ 时差值对所有初值都守恒。若 $k_1\ne k_2$，取 $a_0>0$，则初始导数非零，因此对所有初值守恒的充要条件是 $k_1=k_2$。对于系数向量 $\ell=(0,1,-1)$，有 $\ell^\top N=(1,-1)\ne0$，所以 $b-c$ 并非结构性守恒量。

</div>

<div data-mb-solution="reaction-global-without-positive-invariant-answer" data-mb-for="reaction-global-without-positive-invariant">

**练习 1.5 解。** 反应向量为 $(0,1)$，速率为 $ka$，所以 $a(t)=a_0$、$b(t)=b_0+ka_0t$。两式在每个 $t\ge0$ 都有限且非负，满足初值和方程。设结构性守恒向量为 $(\ell_A,\ell_B)$，它与 $(0,1)$ 正交，故 $\ell_B=0$，两个坐标不能同时严格为正。当 $a_0>0$ 时 $b(t)$ 线性增大而无界，当 $a_0=0$ 时整个状态恒定。

</div>

## 第二章

<div data-mb-solution="monomolecular-two-step-entry-answer" data-mb-for="monomolecular-two-step-entry">

**练习 2.1 解。** 第一列从 $A$ 出发，留在 $A$ 的权重为 $3/4$，到 $B$ 的权重为 $1/4$。按同一约定计算另外两列，
$$
P=\begin{pmatrix}3/4&0&3/4\\1/4&1/2&0\\0&1/2&1/4\end{pmatrix}.
$$
$(P^2)_{CA}$ 只有经过 $B$ 的中间项非零，值为 $(1/2)(1/4)=1/8$。矩阵指数级数其余各项非负，保留 $n=2$ 项可得
$$
M(t)_{CA}\ge\exp(-4t)\frac{(4t)^2}{2}\frac18=t^2\exp(-4t)>0\qquad(t>0).
$$

</div>

<div data-mb-solution="monomolecular-isolated-component-answer" data-mb-for="monomolecular-isolated-component">

**练习 2.2 解。** 两个弱连通分量是 $\{A,B\}$ 与 $\{C\}$，因此初态 $(2,0,4)$ 的闭相容类为 $\{(a,b,4):a,b\ge0,\ a+b=2\}$。第一分量的平衡需要两向通量相等，即 $3a=b$，解得 $a=1/2$、$b=3/2$。孤立点的值一直为 $4$，所以平衡是 $(1/2,3/2,4)$。改取 $(0,0,4)$ 后，第一分量的总量是零，非负性迫使 $a=b=0$，仅 $c$ 是正坐标。

</div>

<div data-mb-solution="monomolecular-directed-chain-answer" data-mb-for="monomolecular-directed-chain">

**练习 2.3 解。** 方程依次为 $a'=-a$、$b'=a-b$、$c'=b$。由第一式和初值得 $a=\exp(-t)$。将其代入第二式，乘以 $\exp(t)$ 后积分，得 $b=t\exp(-t)$。总量守恒给出 $c=1-(1+t)\exp(-t)$。三个式子均满足初值，且最后一式求导确为 $b$。平衡时第一式迫使 $a=0$，第二式再迫使 $b=0$，所以唯一的归一化平衡为 $(0,0,1)$，没有正平衡。

</div>

<div data-mb-solution="monomolecular-star-balance-answer" data-mb-for="monomolecular-star-balance">

**练习 2.4 解。** 在 $B$ 节点平衡需 $2a=b$，在 $C$ 节点平衡需 $3a=2c$。此时 $A$ 的方程也为零，因为三条坐标导数之和恒为零。代入 $a+b+c=9$，得 $(a,b,c)=(2,4,3)$，由定理 2.2 知它在闭相容类内唯一。$A\to B$ 和 $A\to C$ 的反应向量 $(-1,1,0)$、$(-1,0,1)$ 线性独立，另外两条边是它们的相反数，因此 $\dim S=2$。

</div>

<div data-mb-solution="monomolecular-simplex-contraction-answer" data-mb-for="monomolecular-simplex-contraction">

**练习 2.5 解。** 由强连通性和命题 2.1，$m>0$，$H=M-mJ$ 非负。$M$ 各列和为一，$mJ$ 各列和为 $dm$，所以 $H$ 各列和为 $q=1-dm\in[0,1)$。若 $\mathbf 1^\top u=0$，则 $Ju=0$，于是
$$
\|Mu\|_1=\|Hu\|_1
\le\sum_{i,j} H_{ij}|u_j|=q\|u\|_1.
$$
取 $u=x^0-\pi$ 展开，其中 $\pi$ 是定理 2.2 的单位总量平衡，故 $u$ 的坐标和为零。$M$ 保持坐标和，上式可迭代得到 $\|M^n u\|_1\le q^n\|u\|_1$。对任意 $t\ge1$ 写 $t=n+s$，$n$ 为正整数、$0\le s<1$。同一矩阵的指数满足 $M(t)=M(s)M^n$，且非负列随机矩阵 $M(s)$ 由同样的三角不等式在 $1$ 范数下不扩张。因 $M(t)\pi=\pi$，有
$$
\|M(t)x^0-\pi\|_1\le q^n\|u\|_1\longrightarrow0.
$$
当 $q=0$ 时，从 $n=1$ 起右侧为零，结论同样成立。

</div>

## 第三章

<div data-mb-solution="complex-stationary-with-node-imbalance-answer" data-mb-for="complex-stationary-with-node-imbalance">

**练习 3.1 解。** 两条边的反应向量在一维中分别为 $1$ 和 $-1$，速率为 $1$ 和 $a^2$，所以 $a'=1-a^2$ 的唯一正平衡为 $a=1$。此时两条速率均为 $1$，按 $\varnothing,A,2A$ 的次序，复合物净流入为
$$
Bv=(-1,2,-1)^\top.
$$
在任意正状态，零复合物的向外速率恒为 $1$ 且没有入边，故此节点的净流入始终为 $-1$。不存在正复合平衡。

</div>

<div data-mb-solution="complex-cycle-rate-condition-answer" data-mb-for="complex-cycle-rate-condition">

**练习 3.2 解。** 每个节点恰有一进一出，所以复合平衡等价于 $k_1a^2=k_2ab=k_3b^2$。对正 $a,b$，前后两组等式分别给出 $a/b=k_2/k_1$ 和 $a/b=k_3/k_2$。故必要条件为 $k_2^2=k_1k_3$。假设它成立，任取 $b>0$ 并令 $a=(k_2/k_1)b$，则三条边速率相等，因此该条件也充分。对常数组 $(1,2,4)$，比为 $a/b=2$，与总量 $6$ 相交得 $(4,2)$。由定理 3.2，正相容类中的动力学平衡就是这一点。中间常数改为 $3$ 后有 $3^2\ne1\cdot4$，所以不存在正复合平衡。

</div>

<div data-mb-solution="complex-entropy-at-state-answer" data-mb-for="complex-entropy-at-state">

**练习 3.3 解。** 在 $(1,2)$，边速率依次为 $(1,2,4)$，反应向量依次为 $(-1,1),(-1,1),(2,-2)$，故 $Nv=(5,-5)^\top$。此处 $\nabla V=(0,\log2)$，所以 $\nabla V\cdot Nv=-5\log2$。由节点比率法，$p=(1,2,4)$，三个参照速率均为一，因此同一导数为
$$
1\log(2/1)+2\log(4/2)+4\log(1/4)=-5\log2.
$$
总量为 $3$，同类平衡为 $(3/2,3/2)$。因 $V(1,2)=2\log2-1$、$V(3/2,3/2)=3\log(3/2)-1$，熵差为 $\log(32/27)>0$。

</div>

<div data-mb-solution="complex-boundary-equilibrium-answer" data-mb-for="complex-boundary-equilibrium">

**练习 3.4 解。** 正向边每发生一次将 $b$ 增加一单位，反向边减少一单位。以 $a=M-b$ 代入得 $b'=ab-b^2=b(M-2b)$，定义域 $b\in[0,M]$。平衡点是 $b=0$ 与 $b=M/2$，对应 $(M,0)$ 与 $(M/2,M/2)$。初值 $b=0$ 时，常函数 $b(t)=0$ 已满足方程，由多项式方程的唯一性，这是该初态的解。它始终位于边界点，因而无法到达位于内部的平衡。

</div>

<div data-mb-solution="complex-positive-flow-cycle-answer" data-mb-for="complex-positive-flow-cycle">

**练习 3.5 解。** 若有边从 $U$ 中的节点通到另一节点，就能把到达这个起点的路径再延长一条边，所以终点也在 $U$。因此没有边从 $U$ 出去。把 $U$ 内各节点的平衡式相加，内部边一进一出相抵，得到从补集进入 $U$ 的速率之和为零。正状态下每条边的质量作用速率严格为正，故没有从补集进入 $U$ 的边。原边 $y\to y'$ 的终点在 $U$，从而其起点 $y$ 也在 $U$。这意味着有一条 $y'\to y$ 的有向路径，取其中不重复顶点的一条，再与原边合成有向环。原边可任取，故图弱可逆。

</div>
