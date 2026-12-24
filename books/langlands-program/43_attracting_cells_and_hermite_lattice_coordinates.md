# 第四十三章　一列 Hermite 坐标怎样写出吸引胞腔

上一章按商空间的两个 Jordan 块给格分类，那是整个线性群看见的类型。这一章固定第一条坐标轴，改问一个格与轴怎样相交、向第二条轴怎样投影。这两个指数一般不按大小排列，也不能替代初等因子。它们的好处是：一列多项式就把每个吸引集合完全参数化，之后可以在这些集合上计算紧支撑上同调。

## 43.1　与轴相交及向轴投影

仍记 $\mathcal O=\mathbb C[[t]]$、$\mathcal K=\mathbb C((t))$，取 $L_0=\mathcal O e_1\oplus\mathcal O e_2$。对于 $L\in X_r$，定义非负整数 $i,j$ 由
$$
    L\cap\mathcal O e_1=t^i\mathcal O e_1,\qquad
    p_2(L)=t^j\mathcal O e_2,
$$
其中 $p_2$ 是第二坐标投影。商空间有正合列
$$
 0\longrightarrow\mathcal O e_1/(L\cap\mathcal O e_1)
 \longrightarrow L_0/L\longrightarrow \mathcal O e_2/p_2(L)
 \longrightarrow0 .
\tag{43.1}
$$
核的计算直接来自：若向量的第二坐标来自 $p_2(L)$，可减去 $L$ 中具有该坐标的向量，使它只剩第一坐标。取维数得 $i+j=r$。记 $\mathcal A_{i,j}$ 为这样的格的集合。

选择 $p_2$ 的生成元 $t^je_2$ 的任一提升，减去 $t^i\mathcal O e_1$ 中的一项，就把格唯一写成
$$
        L(h)=\big\langle t^i e_1,\ h(t)e_1+t^j e_2\big\rangle_{\mathcal O},
         \qquad h(t)\in\mathbb C[t],\ \deg h<i .
\tag{43.2}
$$
当 $i=0$ 规定 $h=0$。任一 $L$ 中的向量减去第二生成元的恰当倍数后在第一轴上，所以这两向量生成 $L$；两个提升的差正是第一轴上的格。反之，式 (43.2) 给的格具有题设的交与投影，并由正合列知余长度是 $r$。

上述坐标也给代数同构 $\mathcal A_{i,j}\simeq\mathbb A^i$。在截断空间 $L_0/t^rL_0$ 中，先把固定的第一轴交子空间除掉，再看投影到固定第二轴子空间的图像。此时子空间由一个线性算子的图描述；算子与乘 $t$ 交换，因此由第二轴子空间的循环生成元 $\overline{t^je_2}$ 的像决定。目标第一轴商被 $t^i$ 消去，而源恰由同次幂消去，任意 $h\bmod t^i$ 都合格。图的坐标和恢复线性算子的坐标是 Grassmann 簇上的标准正则图坐标。若 $j=r$，第二轴子空间为零且 $i=0$，同样得到一点。

## 43.2　吸引集合与半无限轨道

令一参数子群 $\lambda(s)=\operatorname{diag}(s,1)$ 作用于格。对 $s\ne0$，第一生成元乘了可逆常数，第二生成元的 $h$ 被换成 $s h$；所以 $s\to0$ 在 $\mathcal A_{i,j}$ 图上退到对角格 $L(0)$。每个格所属的 $\mathcal A_{i,j}$ 唯一，且这些对角格彼此不同，故每个吸引集合恰为相应的 $\mathcal A_{i,j}$。特别地，固定点只有这些对角格：若 $s h=h$ 对一切 $s\ne0$ 成立，则 $h=0$。

在整个仿射 Grassmannian 中，令 $U(\mathcal K)$ 为上三角幺幂群，其元素把 $e_2$ 送到 $e_2+x e_1$，$x\in\mathcal K$。把它作用于对角格，第二生成元第一坐标变为 $t^jx$；要求生成元落在 $L_0$ 中，只需 $t^jx\in\mathcal O$，再按 $t^i$ 取余。于是
$$
          \mathcal A_{i,j}=X_r\cap U(\mathcal K)\,L(0).
\tag{43.3}
$$
右方的全空间轨道常称半无限轨道；这里我们只用有界部分的具体仿射坐标，不赋予全轨道一个有限维的维数。

## 43.3　闭过滤和普通上同调

在截断空间中，第一轴交空间的维数是 $r-i$。要求它至少为 $r-m$ 是 Grassmann 簇上的闭条件：等价于向第二轴投影的秩不超过 $m$，用矩阵子式表达。因此 $\bigcup_{i\le m}\mathcal A_{i,r-i}$ 是 $X_r$ 的闭子集。按 $m=0,\ldots,r$ 递增，得到仿射铺砌，每个复维数 $0,\ldots,r$ 恰有一个胞腔。由第四十一章用过的紧支撑长正合列，$X_r$ 的普通奇次有理上同调为零，而且
$$
          \sum_{d\ge0}\dim_{\mathbb Q} H^{2d}(X_r,\mathbb Q)q^d
                       =1+q+\cdots+q^r .
\tag{43.4}
$$
这里 $X_r$ 射影，普通与紧支撑上同调相同。这个结果与 $\mathbf P^r$ 的 Betti 数一致，却**不**断言 $X_r\simeq\mathbf P^r$，也不从普通 Betti 数推出任何一点的交叉上同调。第三十七章中的 $r=2$ 已经提供了奇异的反例。

例如 $r=2$ 且 $(i,j)=(1,1)$，第二生成元是 $h e_1+t e_2$、$h\in\mathbb C$。若 $h\ne0$，生成矩阵有一个单位元，初等因子为 $(2,0)$；若 $h=0$，格是 $t L_0$，初等因子为 $(1,1)$。同一个吸引胞腔会跨过两种线性群轨道；反过来，开轨道也会和多个吸引胞腔相交。两种分层回答的是不同问题。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 从格 $L=\langle t^3e_1,\ (1+2t+t^3)e_1+t^2e_2\rangle_{\mathcal O}$ 读出 $(i,j)$、余长度、唯一多项式 $h$ 及 $\lambda(s)$ 下的极限格。另求初等因子。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 给 $i,j>0$，用 $h$ 在 $t=0$ 处的阶和 $i,j$ 求式 (43.2) 的初等因子。取 $(i,j)=(3,2)$，列出 $h=1+t,t^2,0$ 的三种结果；相同结果是否说明格相同？

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 设 $r=3$，写出四个吸引胞腔的维数及对角格。有哪些次数的普通有理上同调是一维？$X_3$ 的 Euler 示性数是多少？

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 把 $\lambda(s)$ 改为 $\operatorname{diag}(1,s)$。证明新的吸引胞腔可以用交换两坐标后完全相同的公式参数化；对固定格 $t^i\mathcal Oe_1\oplus t^j\mathcal Oe_2$，比较原吸引胞腔与新吸引胞腔的维数。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 给 $r=4$，描述 $tX_2$ 分别与 $\mathcal A_{1,3}$、$\mathcal A_{2,2}$、$\mathcal A_{0,4}$ 的交，并求维数。这里 $tX_2=\{tL':L'\in X_2\}$。

</div>

[本章习题解答](SOLUTIONS.md#第四十三章)
