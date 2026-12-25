# 第二十四章　分到过多能量的宏观块，要付出多大概率代价

[上一章](23_partitioned_sphere_energy_dirichlet_and_vector_fluctuations.md)的向量中心极限定理处理的是块能量比例相差约 $N^{-1/2}$ 的情形。如果一批坐标占全部维数的一半，却分到了四分之三的总能量，偏差就是常数，不在中心极限的范围内。精确的 Dirichlet 密度仍能回答这个问题，而且它给出的相对熵有特定方向：把维数比例放到第一个参数，不能颠倒过来。

## 24.1　把密度的主指数与归一化分开

设 $N$ 个实坐标均匀分布于半径 $\sqrt N$ 的能量球面，将坐标划分成固定数目 $p\ge2$ 个非空块。记第 $j$ 块维数为 $d_{j,N}$、能量比例为 $P_{j,N}$，并假定
$$
       \beta_{j,N}=d_{j,N}/N\longrightarrow\beta_j>0,\qquad
       \sum_{j=1}^p\beta_j=1.
$$
写闭单纯形为 $\Delta=\{x\in[0,1]^p:\sum_j x_j=1\}$，$\Delta^\circ$ 为其中各坐标全正的相对开内部。用前 $p-1$ 个坐标的 Lebesgue 测度作参照；最后一个坐标由总和补足。上一章给出密度正比于 $\prod_j x_j^{d_{j,N}/2-1}$。在 $N$ 大到各 $d_{j,N}>2$ 后，写
$$
  \phi_N(x)=\sum_j\left(\frac{\beta_{j,N}}2-\frac1N\right)\log x_j,
     \quad
  \phi(x)=\frac12\sum_j\beta_j\log x_j,
     \quad
  Z_N=\int_{\Delta^\circ}e^{N\phi_N(x)}\,dx.
 \tag{24.1}
$$
二者在边界取 $-\infty$。用 $\log u\le u-1$，对任意 $x\in\Delta^\circ$，
$$
     \sum_j\beta_j\log(x_j/\beta_j)
             \le\sum_j(x_j-\beta_j)=0,
$$
且当且仅当 $x=\beta$ 时等号成立，所以 $\phi$ 的最大值为 $\phi(\beta)$。

**定理 24.1（分块能量的大偏差原理）。** 定义
$$
      I_\beta(x)=\phi(\beta)-\phi(x)=
           \frac12\sum_j\beta_j\log\frac{\beta_j}{x_j}
               \quad (x\in\Delta^\circ),
      \qquad
      I_\beta(x)=+\infty\quad(x\in\Delta\setminus\Delta^\circ).
 \tag{24.2}
$$
对于 $\Delta$ 的任意相对闭集 $F$ 和任意相对开集 $G$，
$$
  \limsup_{N\to\infty}N^{-1}\log\Pr(P_N\in F)
                      \le -\inf_F I_\beta,\qquad
  \liminf_{N\to\infty}N^{-1}\log\Pr(P_N\in G)
                      \ge -\inf_G I_\beta .
 \tag{24.3}
$$
这里 $\inf\varnothing=+\infty$，$\log0=-\infty$。在临近任何边界的方向上 $I_\beta\to+\infty$，因此有限次水平集是在 $\Delta^\circ$ 内的紧集。

**证明。** 在离边界有正距离的紧集上，$\phi_N$ 一致趋于 $\phi$。同时，取任意 $b\in(0,\min_j\beta_j/2)$，充分大的 $N$ 使 (24.1) 的每个系数至少为 $b$。因为所有对数非正，有 $\phi_N(x)\le b\log(\min_j x_j)$，同样的界适用于 $\phi$。所以在 $\min_jx_j<\delta$ 的部分，上确界至多 $b\log\delta$，可随 $\delta\downarrow0$ 任意降低。

若闭集 $F$ 见不到内部，它的概率为零；其他情形，先按 $\min_j x_j\ge\delta$ 与其补集分开，用紧集上一致收敛和边界估计，再令 $\delta\downarrow0$，得到 $\limsup_N\sup_F\phi_N\le\sup_F\phi$。由于单纯形体积有限，这也控制未归一化积分的上指数。若 $x$ 是 $G$ 中的内点，取一个闭小球包含于 $G\cap\Delta^\circ$，半径足够小使球上的 $\phi\ge\phi(x)-\eta$。对这个横坐标球的积分下界和一致收敛给下指数至少 $\phi(x)-\eta$。令 $\eta\downarrow0$ 再对 $x$ 取上确界；若 $G$ 中无内点，不需要估计。对整个单纯形应用同样的上下界得 $N^{-1}\log Z_N\to\phi(\beta)$。把该极限从两个未归一化的指数中减去，即得 (24.3)。边界增长和内部连续性再给水平集紧性。$\square$

## 24.2　只观察一组的总能量，哪种分配最有可能

任选非空、非全集的块指标集 $A$。记
$$
           W=\sum_{j\in A}P_j,\qquad b=\sum_{j\in A}\beta_j .
$$
若观察值规定 $W=w\in(0,1)$，最省代价的向量是
$$
 x_j^\ast(w)=
 \begin{cases}
   w\beta_j/b,& j\in A,\\
   (1-w)\beta_j/(1-b),& j\notin A.
 \end{cases}
 \qquad
 I_b(w)=\frac12\left[b\log\frac b w+(1-b)\log\frac{1-b}{1-w}\right].
 \tag{24.4}
$$
这里 $I_b(w)$ 是约束集合上的最小代价。事实上，在 $A$ 内将 $\beta_j=b\widehat\beta_j$、$x_j=w\widehat x_j$ 代入 (24.2)，在补集同样拆开，便得
$$
  I_\beta(x)=I_b(w)
       +\frac b2\sum_{j\in A}\widehat\beta_j\log\frac{\widehat\beta_j}{\widehat x_j}
       +\frac{1-b}{2}\sum_{j\notin A}
               \frac{\beta_j}{1-b}\log\frac{\beta_j/(1-b)}{x_j/(1-w)}.
 \tag{24.5}
$$
两个组内代价非负，且各在保留原有组内比例时消失。若 $c>b$、$c<1$，则 $I_b'(w)=(w-b)/(2w(1-w))>0$ 对 $w>b$ 成立，故 $\inf_{\{w\ge c\}} I_\beta=I_b(c)$。用闭事件 $\{W\ge c\}$ 取上界、在同一事件内取开事件 $\{W>c\}$ 给下界；该开事件中的下确界也是 $I_b(c)$，因为可让 $w\downarrow c$。从而
$$
                  \lim_{N\to\infty}N^{-1}\log\Pr(W\ge c)
                                      =-I_b(c).
 \tag{24.6}
$$

**例：两块各四分之一，一块占一半。** 取 $\beta=(1/4,1/4,1/2)$，$A=\{1,2\}$，$c=3/4$。把四分之三的能量分给前两块时，(24.4) 给最优边界向量 $(3/8,3/8,1/4)$，其指数代价为 $\tfrac14\log(4/3)$。若在同样的组总量下改为 $(1/2,1/4,1/4)$，代价为 $\tfrac18\log 2$，严格更大：其差为 $\tfrac18\log(9/8)>0$。两个向量外观都满足同一读数，但组内偏离维数比例还要另外付代价。这里点本身的概率均为零，代价比较说的是两点各自的足够小邻域的指数，而不是给某个精确向量赋予正概率。

在典型向量附近，写 $x=\beta+z$、$\sum_j z_j=0$，则有限项对数展开给
$$
                      I_\beta(\beta+z)
                           =\frac14\sum_j \frac{z_j^2}{\beta_j}
                                      +O(\|z\|^3).
 \tag{24.7}
$$
线性项因总和约束消失。平方项和上一章的退化正态相容，但用这个局部二次式取代固定偏差的整个 $I_\beta$，一般会得到不同的指数。已有指数之后，[下一章](25_rare_block_energy_conditioning_and_endpoint_fluctuations.md)转向事件已经发生时的读数：超过阈值通常只多一点，而不是仍有中心极限大小的组总量波动。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1　对称两块，右尾与左尾。** 取 $b=1/2$，用对称性及 (24.6) 求 $\Pr(W\ge3/4)$ 和 $\Pr(W\le1/4)$ 的对数渐近指数。比较用 (24.7) 的二次项代替真代价的数值。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2　距离某个非典型点多近才合适。** 给定 $x\in\Delta^\circ$，证明先让 $N\to\infty$，再让以 $x$ 为中心的相对球半径 $\delta\downarrow0$，得到 $\log\Pr(\|P_N-x\|_2<\delta)/N$ 的双重极限为 $-I_\beta(x)$，并证明半径充分小后内层的普通极限存在。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3　权重读数的最省代价分配。** 给定实权 $w_j$，至少两个不同，及 $\min w_j<s<\max w_j$。证明在 $\sum_jw_jx_j=s$ 下存在唯一内点最优解，且有 $x_j=\beta_j/(\lambda+\mu w_j)$、$\lambda+\mu s=1$。只要求给出这一约束系统，不要求解出乘子。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4　组内代价能否消失。** 对第一组基准比例 $(\beta_1,\beta_2)=(1/6,1/3)$、余下第三块的基准比例为 $1/2$ 的情形，若观察 $P_1+P_2=w$，求最佳 $P_1,P_2$ 的比例，再写出强制二者平分该组能量比最优分配多出的代价。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5　二次型的逆与中心极限。** 用前 $p-1$ 个坐标描述切空间，$z_p=-\sum_{j<p}z_j$。求 (24.7) 给出的 Hessian 矩阵，验证它的逆等于定理 23.4 中极限协方差的左上 $(p-1)\times(p-1)$ 子块。

</div>

[查看习题解答](SOLUTIONS.md#第二十四章)
