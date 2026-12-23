# 第十七章　随机游走的分岔，可以用一张电路图计算

两座车站之间有一条直路，也有几条长一些的小路。把直路封掉后，一个每次随机选出口的行人，还能多容易地在回到出发站之前到达终点？只数连通路径答不出这个问题：多条路径可能共享同一段窄路，新增一条死胡同又只会让行人耽搁。有限可逆游走有一个合适的量来区分这些情况。把路的权重看成电导，先找出单位电流真正经过哪些边，就能把瓶颈、绕行和先到哪一站放进同一个计算。

## 17.1 电压条件与首次命中条件一样

设有限无自环连通无向图的边权 $w_{xy}=w_{yx}>0$，未连边时置零。写 $c_x=\sum_yw_{xy}$，随机游走的转移是 $P(x,y)=w_{xy}/c_x$。它关于 $\pi(x)=c_x/\sum_zc_z$ 可逆。反过来，若有限可逆链没有自环，取 $w_{xy}=\pi(x)P(x,y)$ 即得这种表示。若要讨论有停留概率的链，不能在算步数时直接丢掉自环；以下保持无自环设定。

定义带权拉普拉斯矩阵 $L$ 和势能 $\mathcal E$：
$$
(Lf)(x)=\sum_y w_{xy}(f(x)-f(y)),\qquad
\mathcal E(f)=f^\top Lf=\sum_{\{x,y\}\in E}w_{xy}(f(x)-f(y))^2 .
$$
边在求和中只计一次。固定不同端点 $a,b$，令 $\tau_x=\inf\{n\ge0:X_n=x\}$。从每点都有一条有限长的正概率路径通往 $a$，有限性给出一个统一长度和统一成功概率下界。在相继的同长时间块中，尚未命中时再失败的条件概率至多为某个小于一的常数，故 $\tau_a$ 几乎必然有限且有有限均值；对 $b$ 同理。

**命题 17.1（电压是命中概率）。** 函数 $u(x)=\Pr_x(\tau_a<\tau_b)$ 是满足 $u(a)=1,u(b)=0$ 且在内点 $Lu=0$ 的唯一函数；也是同样边界下势能最小的函数。

**证明。** 按首步分解，$u(x)=\sum_yP(x,y)u(y)$ 对内点成立，即 $Lu=0$。对同样边界的另一函数 $v=u+g$，有 $g(a)=g(b)=0$ 且 $g^\top Lu=0$。于是 $\mathcal E(v)=\mathcal E(u)+\mathcal E(g)$。能量为零要求 $g$ 沿每条边不变，由连通及边界只能为零，故最小值唯一；若 $v$ 自身也满足内点方程，同理它也极小，只能是 $u$。 $\square$

## 17.2 固定一单位流量时，最低代价叫有效电阻

记 $e_x$ 为顶点 $x$ 的单位坐标向量。$L$ 的核正是常数，故 $L\phi=e_a-e_b$ 有解，且只差一个常数。定义
$$
R(a,b)=\phi(a)-\phi(b)=\mathcal E(\phi)>0.
$$
第二个等号来自 $\phi^\top L\phi=\phi^\top(e_a-e_b)$；正性来自右端非零。把 $\phi$ 平移缩放到端点为 $1,0$，便得到命题 17.1 的 $u$；特别地，$\mathcal E(u)=1/R(a,b)$、$(Lu)(a)=1/R(a,b)$。因此电压差固定为一时，流出的电流是有效电导 $1/R(a,b)$。

把每条无向边任选一个定向，一个流 $\theta$ 允许在该坐标上取负数。其散度 $(\operatorname{div}\theta)(x)$ 是出流减入流，能量是 $\mathcal D(\theta)=\sum_e\theta_e^2/w_e$。单位流的意义是 $\operatorname{div}\theta=e_a-e_b$。

**定理 17.2（Thomson 原理）。** 在从 $a$ 到 $b$ 的单位流中，唯一的最低能量流是 $j_{xy}=w_{xy}(\phi(x)-\phi(y))$，最低能量就是 $R(a,b)$。

**证明。** 由定义 $\operatorname{div}j=L\phi=e_a-e_b$，且 $\mathcal D(j)=\mathcal E(\phi)=R(a,b)$。任意单位流可写为 $\theta=j+\alpha$，其中 $\operatorname{div}\alpha=0$。交叉项满足
$$
\sum_{e=(x,y)}\frac{j_e\alpha_e}{w_e}
=\sum_{e=(x,y)}(\phi(x)-\phi(y))\alpha_e
=\sum_x\phi(x)(\operatorname{div}\alpha)(x)=0 .
$$
所以 $\mathcal D(\theta)=R(a,b)+\mathcal D(\alpha)$。每条边权都正，只有 $\alpha=0$ 才取得等号。 $\square$

## 17.3 瓶颈、试探路径与回返之前的成功概率

若 $S$ 含 $a$ 不含 $b$，任意单位流在从 $S$ 到补集的有向总通量为一。用 Cauchy–Schwarz，对跨割边 $C=\partial S$ 有
$$
1\le\left(\sum_{e\in C}w_e\right)
       \left(\sum_{e\in C}\frac{\theta_e^2}{w_e}\right).
$$
因此 $R(a,b)\ge1/\sum_{e\in C}w_e$；若数个这样的割集的边两两不交，每个下界可相加，因为它们约束不同的能量项。另一方面，沿任一条 $a$ 到 $b$ 的简单路径送一单位流，就给出 $R(a,b)\le\sum_{\rm path}1/w_e$。这让某些图无需解方程也能把电阻夹出来。

同样可由流的极小值看出 Rayleigh 单调性：增大现有边权不会让给定流的代价增大；新增一条边时先令它的流量为零，旧流仍可行。这两种改动都不会增大有效电阻，但不能据此断言随机游走的步数都下降。

**命题 17.3（回到出发点前先命中另一端）。** 令 $\tau_a^+=\inf\{n\ge1:X_n=a\}$，则
$$
\Pr_a(\tau_b<\tau_a^+)=\frac{1}{c_aR(a,b)} .
$$

**证明。** 首步到 $y$ 后，成功概率是 $1-u(y)$，包括一步到 $b$ 的情况。加权平均为 $\sum_yP(a,y)(1-u(y))=(Lu)(a)/c_a$。上节已得 $(Lu)(a)=1/R(a,b)$。 $\square$

从命中概率到电网络的经典发展，见 [Doyle 与 Snell 的《Random Walks and Electric Networks》](https://math.dartmouth.edu/~doyle/docs/walks/walks.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 四点路径 $a,x,y,b$ 的三条边电导依次为 $2,3,6$。求两端有效电阻；若 $\phi(b)=0$ 且从 $a$ 注入单位电流，求另外三点电势。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 三角形 $a,b,x$ 的三条边 $ab,ax,xb$ 电导分别为 $1,2,3$。用首步计算 $\Pr_a(\tau_b<\tau_a^+)$，并由命题 17.3 得到 $R(a,b)$。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 把一块连通子图只通过共同顶点 $x$ 接到原图，且新子图中没有其它原图顶点。说明原图上任意两个不同顶点之间的有效电阻不变。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 图由 $a,x,b$ 和 $a,y,b$ 两条边长均为二的支路组成，四条边均为单位电导。找两个边不相交的割集给 $R(a,b)$ 下界，再构造流使它达到等号。只用一个割集会得到多少？

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 原图是单位电导的两边路径 $a,x,b$；然后加一条同为单位电导的 $ab$ 边。通过固定端点电压求新旧有效电阻，再求从 $a$ 出发首次返回 $a$ 之前先到达 $b$ 的概率在两图各是多少。

</div>
