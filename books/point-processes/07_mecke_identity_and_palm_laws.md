# 第七章　从过程点看点图：Mecke 公式与 Palm 律

在一张随机点图上固定一个位置，问周围有几个点；或者先挑中图上的一份点，再问它周围还有几个点。两道问题的起点不同。第一种观察不要求指定位置有点，第二种必定带着一份被挑中的点，并且点越多的图越容易贡献观察。第五章在窗口里算过一个最近距离。若想处理更一般的邻居统计，需要一条能把“在图上的点求和”改写成“在事先给定的位置积分”的公式。

## 7.1 加一份点，或拿走被选中的一份

沿用定义 6.1 的点图空间 $\mathcal N$ 及其计数 $\sigma$-代数。若图 $\eta$ 在 $x$ 处已有至少一份点，则 $\eta-\delta_x$ 表示只移去其中一份；同址的其他份仍保留。$\eta+\delta_x$ 则始终有定义。

这些操作具有所需的联合可测性。对于有界 Borel 集 $B$，加点以后计数变成 $\eta(B)+\mathbf1_B(x)$。减点的定义域也是可测的，因为
$$
\eta(\{x\})=\lim_{n\to\infty}\eta(B(x,1/n)),
$$
其中 $B(x,r)$ 是开球，第一项有限，故递减极限成立。这里的被积核 $(x,y)\mapsto\mathbf1_{\{\|x-y\|<1/n\}}$ 联合 Borel 可测。具体而言，对非负可测的 $H(x,\eta,y)$，映射 $(x,\eta)\mapsto\int H(x,\eta,y)\eta(dy)$ 可测：先把 $y$ 限制在一个有界窗。对矩形指标函数此事由计数的可测性直接得出；由 $\pi$–$\lambda$ 定理，指标结论推广到乘积 $\sigma$-代数，因为有界窗内总计数有限，取补不会出现无穷减无穷。再用简单函数和单调收敛得到任意非负函数，最后增大窗。于是减点各有界集合上的计数 $\eta(B)-\mathbf1_B(x)$ 在其定义域上联合可测；在域外可将减点图置为空图。有了这些事实，以下各式在计数积分中按份取点，都是可测的非负量。

**定理 7.1（Mecke 加删点公式）。** 设 $N\sim\operatorname{PPP}(\mu)$，$\mu$ 是 $\mathbb R^d$ 上的局部有限 Borel 测度。对任意非负可测函数 $F:\mathbb R^d\times\mathcal N\to[0,+\infty]$，有
$$
\mathbb E\int_{\mathbb R^d}F(x,N-\delta_x)\,N(dx)
=\int_{\mathbb R^d}\mathbb EF(x,N)\,d\mu(x).
\tag{7.1}
$$
等价地，把测试函数换成 $F(x,\eta+\delta_x)$ 可得
$$
\mathbb E\int_{\mathbb R^d}F(x,N)\,N(dx)
=\int_{\mathbb R^d}\mathbb EF(x,N+\delta_x)\,d\mu(x).
\tag{7.2}
$$
两边都允许为无穷。不要求强度测度无原子。

**证明。** 先把左边积分限制在有界窗 $D$ 内，记 $a=\mu(D)$。若 $a=0$，两侧在此窗内均为零。若 $a>0$，设 $\rho=N|_{D^c}$。命题 6.3 告诉我们窗内图独立于 $\rho$，并且可以用泊松次数与独立位置生成。记 $p(dx)=\mathbf1_D(x)\,\mu(dx)/a$。给定窗内有 $n$ 份点，积分就是对 $n$ 个位置分别代入 $F$，每次删去被代入的一份；这 $n$ 项有相同的期望。由非负性使用 Tonelli，左侧等于
$$
\sum_{n\ge1}\frac{e^{-a}a^n}{n!}\ n
\int_{D^n}\mathbb E\!\left[F\!\left(x_1,\rho+\sum_{i=2}^n\delta_{x_i}\right)\right]
p(dx_1)\cdots p(dx_n).
$$
这里的对称性只用位置样本独立同分布，同址时仍从 $n$ 份中选一份。把 $a\,p(dx_1)$ 换成 $d\mu(x_1)$，并写 $m=n-1$，系数留下 $e^{-a}a^m/m!$。其余 $m$ 个位置重新组成一张按原律生成的窗内图，且仍独立于 $\rho$。因此该式等于 $\int_D\mathbb EF(x,N)\,d\mu(x)$。注意，删掉一份以后剩下的次数权重又成为原来的泊松权重，正是这里的 $n/n!=1/(n-1)!$ 所致。

令有界窗递增到全空间，在两侧用单调收敛即得式（7.1）。加回同一份点给出式（7.2）；反过来，在式（7.2）中用 $F(x,\eta-\delta_x)$（定义域外置零）也可恢复式（7.1）。

## 7.2 典型点不是在普通观测里随便挑一个点

对 $\mu$-几乎处处的 $x$，想描述“从过程点 $x$ 观察”时剩下的图。若 $\mu$ 无原子，事件 $\{N(\{x\})>0\}$ 的概率是零，不能将其当作通常的条件事件。应先让一块区域内每一份过程点各贡献一次，再用该区域的平均点数归一。

**定义 7.2（Palm 律）。** 对具有强度测度 $\mu(B)=\mathbb E N(B)$ 的随机点图，若一族概率律 $\Pi_x^!$ 在 $\mathcal N$ 上满足 $x\mapsto\Pi_x^!(U)$ 对每个可测集 $U$ 都可测，并且对任意非负可测 $F$ 有
$$
\mathbb E\int F(x,N-\delta_x)\,N(dx)
=\int\left[\int F(x,\eta)\,\Pi_x^!(d\eta)\right]\,d\mu(x),
$$
则称它为约化 Palm 律的一种选取。若左边改为 $\mathbb E\int F(x,N)\,N(dx)$，对应的律记作 $\Pi_x$，称为保留被观察点的 Palm 律。定义按份计数，在同址多份时同样适用。

**推论 7.3（泊松点的 Palm 律）。** 对 $N\sim\operatorname{PPP}(\mu)$，可取 $\Pi_x^!=\mathcal L(N)$，$\Pi_x=\mathcal L(N+\delta_x)$，其中 $\mathcal L$ 表示概率律。若 $D$ 是满足 $0<\mu(D)<\infty$ 的有界 Borel 集，按 $N(D)/\mu(D)$ 对原概率加权，再从窗内所有份中均匀选一份，记其位置为 $X$。则 $X$ 的分布为 $\mu(\,\cdot\,\cap D)/\mu(D)$，且 $X$ 与删掉被选中份后的图 $N-\delta_X$ 独立，后者具有原来的 $N$ 律。

**证明。** 前一句分别是式（7.1）和式（7.2）。约化律的可测性因为它不依赖 $x$；原 Palm 律的可测性由加点的联合可测性和对 $N$ 的积分得到。由于 $\mathbb E N(D)=\mu(D)$，指定的权重定义了一个概率律，并且此律下窗口为空的概率是零。把新概率记为 $\mathbb P_{\rm w}$。给定图 $\eta$ 时，可用概率核 $\eta(\,\cdot\,\cap D)/\eta(D)$ 表示均匀选择的位置，在空窗上任选固定位置；该核按有界集合计数是可测的。将它与加权后的图的律相乘得到联合律。对有界非负可测 $F$，该平均贡献乘以权重，给出
$$
\mathbb E_{\rm w} F(X,N-\delta_X)
=\frac{1}{\mu(D)}\mathbb E\int_D F(x,N-\delta_x)\,N(dx)
=\int_D\mathbb EF(x,N)\,\frac{d\mu(x)}{\mu(D)} .
$$
同址的份数在此核中都计入，删掉任何被选中份都移去同一个 $\delta_x$。取矩形指标 $F(x,\eta)=\mathbf1_B(x)\mathbf1_U(\eta)$，右侧分解为两边的边缘概率，证明了独立性和边缘律。

只把窗口条件为非空，再在这张图中均匀取点，**没有**使含两份点的图比只含一份点的图获得两倍权重。这个实验和推论 7.3 的实验不同，练习 7.1 将直接比较它们。

**例题 7.4（留下周围没有邻居的点）。** 设原图是 $\operatorname{PPP}(\mu)$，固定 $r>0$。对有界 Borel 集 $W$，只统计其中距其他任一份原图点都大于 $r$ 的点，记总数为 $I_r(W)$。求 $\mathbb E I_r(W)$；在全空间齐次强度 $\mu(dx)=\lambda\,dx$ 下化简。

**解。** 对每个候选位置 $x$，应在删掉该份点后检查闭球 $\overline B(x,r)=\{y:\|y-x\|\le r\}$ 是否为空。令 $F(x,\eta)=\mathbf1_W(x)\mathbf1_{\{\eta(\overline B(x,r))=0\}}$；它可测且对同址的另一份点也判为有邻居。由式（7.1）和泊松零点概率，
$$
\mathbb E I_r(W)=\int_W e^{-\mu(\overline B(x,r))}\,d\mu(x).
$$
若 $\mu(dx)=\lambda\,dx$，令 $v_d$ 为 $\mathbb R^d$ 的单位球体积，则均值为 $\lambda |W|e^{-\lambda v_d r^d}$。这是经邻居条件后的平均密度；邻居条件不是对每份点作独立抽签，因此第四章的独立抽稀定理不能用来断言留点图是泊松的。

## 7.3 两份不同的点怎样一起取出

**定理 7.5（二阶 Mecke 公式）。** 设 $N\sim\operatorname{PPP}(\mu)$，$G:\mathbb R^d\times\mathbb R^d\times\mathcal N\to[0,+\infty]$ 非负可测。以 $\sum^{\ne}_{x,y\in N}$ 表示对有序的两份不同记录求和；若两份记录同址，也要计入。则
$$
\mathbb E\sum_{x,y\in N}^{\ne}G(x,y,N-\delta_x-\delta_y)
=\int_{\mathbb R^d}\int_{\mathbb R^d}\mathbb E G(x,y,N)\,d\mu(y)\,d\mu(x).
\tag{7.3}
$$

**证明。** 先对第一份记录使用式（7.1），测试函数为
$$
F(x,\eta)=\int G(x,y,\eta-\delta_y)\,\eta(dy).
$$
这个函数非负可测；在第一份点删去后，内层积分只会遍历其余份，所以正确排除了重复选同一份。得到 $\int\mathbb EF(x,N)\,d\mu(x)$。对每个固定的 $x$，其被积量再对第二份应用式（7.1），等于 $\int\mathbb EG(x,y,N)\,d\mu(y)$，遂得到式（7.3）。

例如，仅取 $G(x,y,\eta)=\mathbf1_A(x)\mathbf1_B(y)$，得到同一图中落在 $A$、$B$ 的有序不同份对数的期望是 $\mu(A)\mu(B)$，哪怕两区重叠。若直接乘计数 $N(A)N(B)$，还会把交集内同一份点的自配对计入，故要另加均值 $\mu(A\cap B)$。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　设 $N\sim\operatorname{PPP}(\mu)$，有界窗 $D$ 的强度为 $a=\mu(D)>0$。对推论 7.3 的加权抽点实验，求删点前的窗内计数在加权概率下的分布，以及删掉被选中份后的窗内计数分布。另一个实验只是先条件化为 $N(D)>0$，再从当前图均匀取一份。比较两个实验中“被选中的是窗内唯一一份”的概率。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　实线上只在 $W=[0,L]$ 内布点，强度测度为 $\lambda\mathbf1_W(x)\,dx$，其中 $L,\lambda>0$。设 $0<r\le L/2$，求距其他原图点均大于 $r$ 的留点总数的期望。分别计算离两个端点不超过 $r$ 的部分和中间部分。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　设 $B$ 有界。计算 $N\sim\operatorname{PPP}(\mu)$ 在 $B$ 中位于同一位置、但属于不同份的无序点对数的期望。把答案写成 $B$ 中各正原子的质量的函数，并说明当 $\mu$ 无原子时为何抽样图几乎必然没有同址重数。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　沿用例题 7.4 的全空间过程与窗 $W$。求 $I_r(W)$ 的二阶阶乘矩 $\mathbb E[I_r(W)(I_r(W)-1)]$，写成关于两个位置的积分，再给出方差公式。注意，如果先固定的两份点本身相距不超过 $r$，它们不可能同时作为孤立点留下。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　设 $M$ 是任一随机局部有限点图，$\mu$ 是局部有限 Borel 测度。若 $M$ 与 $\mu$ 对所有非负可测 $F$ 都满足式（7.1），证明 $M$ 必为 $\operatorname{PPP}(\mu)$。提示：对不交有界集 $B_1,\ldots,B_m$，用 $F(x,\eta)=\mathbf1_{B_j}(x)\prod_i z_i^{\eta(B_i)}$，$0<z_i<1$，把公式写成联合概率生成函数的偏微分等式。

</div>
