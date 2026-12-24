# 第二十四章　乘法把双向量场压缩到单位元

上一章研究同一流形上的两套括号。这一章把约束换成一个实际映射：若流形本身是 Lie 群，要求群乘法保持括号，那么任一点的双向量不再能独立指定。把它移回单位元，乘法变成一个加法公式；再求一次导，就能判断哪些 Lie 代数数据可以还原成全局括号。先试加法平面：两个平移的微分都是恒等。一块处处相同的非零双向量经乘法会被加两次，不可能保持；反过来，随点线性变化的系数正好能相加。在非交换群上，同样的相加还得补上一次共轭。

## 24.1 把每一点的值搬回同一个空间

设 $G$ 是实有限维 Lie 群，单位元记为 $1_G$，Lie 代数为 $\mathfrak g=T_{1_G}G$。分别记左、右平移为 $L_g,R_g$。若双向量场 $\pi$ 满足
$$
 \pi_{gh}=(R_h)_*\pi_g+(L_g)_*\pi_h ,
 \tag{24.1}
$$
称它是**乘法双向量场**。这是要求群乘法把两个因子的双向量之和送到 $\pi$：在 $(g,h)$ 沿第一个因子微分得 $(R_h)_*$，沿第二个因子得 $(L_g)_*$。如果 $\pi$ 还是 Poisson 张量，就得到 **Poisson–Lie 群**。令 $g=h=1_G$，式 (24.1) 立刻给 $\pi_{1_G}=0$；因此连通的正维 Lie 群不可能把一个处处非退化的 Poisson 张量作为这种结构。

**引理 24.1（群余循环）。** 置 $P(g)=(R_{g^{-1}})_*\pi_g\in\bigwedge^2\mathfrak g$，并令 $\operatorname{Ad}_g$ 同时表示伴随表示及其诱导的外幂作用。式 (24.1) 等价于
$$
 P(gh)=P(g)+\operatorname{Ad}_g P(h).
 \tag{24.2}
$$
若 $G$ 连通，$P$ 由 $\delta=dP_{1_G}$ 唯一决定。同样结论适用于任意外幂阶数的乘法多向量场。

**证明。** 对 (24.1) 两边施加 $(R_{h^{-1}g^{-1}})_*$。第一项里的右平移相消，给 $P(g)$；将第二项的 $L_g$ 与右平移交换，余下在单位元的共轭 $L_gR_{g^{-1}}$，给 $\operatorname{Ad}_gP(h)$。反向把平移乘回即可。取 $h=\exp(tX)$ 并在 $t=0$ 求导，有
$$
 (dP)_g((L_g)_*X)=\operatorname{Ad}_g\delta(X).
 \tag{24.3}
$$
左平移后的向量张满每个切空间，因此同一 $\delta$ 的两个 $P$ 的差导数为零；连通性和 $P(1_G)=0$ 使差恒为零。推导只用了右平移及共轭的外幂，不依赖阶数二。

## 24.2 何时可以把单位元的导数积分回去

给 $\mathfrak g$ 在线性空间 $\bigwedge^2\mathfrak g$ 上的伴随作用以外积导子延拓，即 $\operatorname{ad}_X(A\wedge B)=[X,A]\wedge B+A\wedge[X,B]$。线性映射 $\delta:\mathfrak g\to\bigwedge^2\mathfrak g$ 若满足
$$
 \delta([X,Y])=\operatorname{ad}_X\delta(Y)-\operatorname{ad}_Y\delta(X),
 \tag{24.4}
$$
称为 Lie 代数的一余循环。

**命题 24.2（闭一形式及周期障碍）。** 任一乘法双向量在单位元的导数满足 (24.4)。反过来，当 $G$ 连通时，一余循环 $\delta$ 能积分为乘法双向量，当且仅当向量值一形式
$$
 \Theta_g((L_g)_*X)=\operatorname{Ad}_g\delta(X)
 \tag{24.5}
$$
在所有闭路上的积分都为零。特别地，连通单连通时总能积分。

**证明。** 写 $X^L,Y^L$ 为相应左不变场。因为 $g\exp(tX)$ 给 $X^L$ 的积分曲线，沿它对 $\operatorname{Ad}_g$ 求导就是在右侧乘 $\operatorname{ad}_X$，且 $[X^L,Y^L]=[X,Y]^L$。外微分在这两个场上等于
$$
 (d\Theta)(X^L,Y^L)_g
 =\operatorname{Ad}_g\bigl(\operatorname{ad}_X\delta(Y)
      -\operatorname{ad}_Y\delta(X)-\delta([X,Y])\bigr).
$$
若来自 $P$，则由 (24.3) 有 $\Theta=dP$，所以括号中的表达式为零，周期也都为零。反过来，若 (24.4) 成立，则上式显示 $\Theta$ 闭；再加周期为零，沿从 $1_G$ 到 $g$ 的任意分段光滑路径积分得到同一个 $P(g)$，并且局部有 $dP=\Theta$。若 $G$ 单连通，闭路可缩，积分为零由 Stokes 定理（逐分量）得到。

为证明得到的是正确的乘法，沿首段路径从 $1_G$ 到 $g$，再把一条从 $1_G$ 到 $h$ 的路径左移至从 $g$ 到 $gh$。由 (24.5) 有 $L_g^*\Theta=\operatorname{Ad}_g\Theta$，所以第二段积分是 $\operatorname{Ad}_gP(h)$。这正给 (24.2)，从而 $\pi_g=(R_g)_*P(g)$ 满足 (24.1)。

例如在加法环面 $G=\mathbb R^2/\mathbb Z^2$ 上，伴随作用平凡，任何 $\delta$ 都满足 (24.4)。但沿两个坐标圆周的周期分别就是 $\delta(e_1),\delta(e_2)$，所以只有零 $\delta$ 下传。不能从 Lie 代数上的公式直接跳过群的拓扑。

## 24.3 Jacobi 也只需在单位元检查一次

用 $\delta$ 在 $\mathfrak g^*$ 上定义反对称括号
$$
 \langle[\alpha,\beta]_\delta,X\rangle
 =\langle\alpha\wedge\beta,\delta(X)\rangle ,
$$
右侧采用通常的外幂配对，例如 $(\alpha\wedge\beta)(A\wedge B)=\alpha(A)\beta(B)-\alpha(B)\beta(A)$。若该括号满足 Jacobi，且 $\delta$ 已满足 (24.4)，就称 $(\mathfrak g,\delta)$ 为 **Lie 双代数**。这两个条件分别管乘法与 Jacobi，不能互相替代。

**定理 24.3（连通群上的 Jacobi 检测）。** 设 $G$ 连通、$\pi$ 乘法，$\delta$ 如引理 24.1。则 $\pi$ 为 Poisson 张量当且仅当 $[\cdot,\cdot]_\delta$ 是 Lie 括号。因此对固定的连通单连通群 $G$，Poisson–Lie 结构与 $\mathfrak g$ 上的 Lie 双代数结构一一对应；在一般连通群上还要加命题 24.2 的周期条件。

**证明。** 对由 $\pi$ 定义的函数括号，记三项 Jacobi 和为 $J_\pi(f,g,h)$。它对每个输入都是导子：在任一输入换成乘积并展开，唯一新增的交叉项成对相消，例如 $\{v,f\}\{u,g\}$ 与 $\{v,f\}\{g,u\}$。因此它由一个三向量场 $J_\pi$ 计算，局部系数只需在坐标函数上取值。对 $G\times G$ 上的两因子张量和，三向量为两个因子的 Jacobi 场之和：三坐标如果分属两个因子，混合括号为零，同侧括号的系数也只依赖该侧坐标。另一方面，(24.1) 表示群乘法拉回保持函数括号，故也保持迭代括号的三项和。于是 $J_\pi$ 是三阶乘法多向量。

由于 $\pi_{1_G}=0$，在单位元坐标下，$\pi$ 的一阶线性项正是 $\delta$；右平移的变化与 $\pi_{1_G}$ 相乘，不贡献一阶导数。取单位元处微分分别等于 $\alpha,\beta,\gamma$ 的局部坐标线性函数 $f,g,h$，则 $d\{g,h\}_{1_G}=[\beta,\gamma]_\delta$；同样理由给
$$
 dJ_\pi(f,g,h)_{1_G}
   =[\alpha,[\beta,\gamma]_\delta]_\delta
     +[\beta,[\gamma,\alpha]_\delta]_\delta
     +[\gamma,[\alpha,\beta]_\delta]_\delta .
$$
故对偶 Jacobi 恰好使 $J_\pi$ 在单位元的右平移模型的一阶导数为零。引理 24.1 的唯一性用于三阶就给 $J_\pi=0$。反向从 $J_\pi=0$ 得右侧为零。单连通对应再用命题 24.2 的存在性。概念的历史来源可见 [Drinfeld 的 Lie 群与 Lie 双代数原文](https://www.mathnet.ru/php/archive.phtml?jrnid=dan&option_lang=eng&paperid=45858&wshow=paper)。

## 24.4 一个二维的非交换例子

取直线的保向仿射群，写 $(t,b)$ 表示 $s\mapsto e^t s+b$，群乘法为 $(t,b)(u,c)=(t+u,b+e^t c)$。用 $H,E$ 分别表示单位元处伸缩和平移方向，$[H,E]=E$。伴随作用在 $H\wedge E$ 上乘 $e^t$，因为共轭将 $H$ 送到 $H-bE$，将 $E$ 送到 $e^t E$。于是
$$
 P(t,b)=\beta b\,H\wedge E
$$
满足 (24.2)，只需核对 $b+e^t c$。右不变的两个场是 $\partial_t+b\partial_b$、$\partial_b$，故张量为 $\beta b\,\partial_t\wedge\partial_b$。维数二没有非零三向量，所以它满足 Jacobi；当 $\beta\ne0$，两个半平面各是一片辛叶，而轴上每点是零维叶。下一章将区分，这类乘法张量中哪些能由一个固定的单位元双向量相减得到。

## 习题

<div data-mb-exercise="ch24-ex01">

确定加法群 $\mathbb R^2$ 上的所有乘法双向量，并列出非零情形的辛叶。

</div>

<div data-mb-exercise="ch24-ex02">

在正文的仿射群上，给定 $\delta(H)=\alpha H\wedge E$、$\delta(E)=\beta H\wedge E$。用 (24.5) 积分，给出所有乘法双向量的公式，核对它们都是 Poisson。

</div>

<div data-mb-exercise="ch24-ex03">

用加法圆柱 $G=(\mathbb R/\mathbb Z)\times\mathbb R$，坐标方向为 $e_\theta,e_s$。若 $\delta(e_\theta)=a\,e_\theta\wedge e_s$、$\delta(e_s)=b\,e_\theta\wedge e_s$，精确判断何时存在全局乘法张量；存在时写出该张量。

</div>

<div data-mb-exercise="ch24-ex04">

证明任一 Poisson–Lie 群的取逆映射 $\iota(g)=g^{-1}$ 是反 Poisson 的，即 $\iota_*\pi_g=-\pi_{g^{-1}}$。哪些点取逆后仍在张量的零集合中？

</div>

<div data-mb-exercise="ch24-ex05">

在加法 $\mathbb R^3$ 上，设 $\delta(e_1)=e_1\wedge e_2$、$\delta(e_2)=e_2\wedge e_3$、$\delta(e_3)=0$。构造其乘法双向量，并在三个坐标函数上检查 Jacobi。它为什么不反驳命题 24.2？

</div>
