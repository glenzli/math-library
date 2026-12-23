# 第二十七章　离开一个区域前，该从哪一扇门开始计时

两片广场之间隔着几条通道。从第一片出发，常见的做法是按长期访问频率在广场内部抽一个起点；但这可能选中离出口很远的那一端。若问题是「一次从这片广场出去，在再回到广场前抵达另一片的机会有多大」，应该区分各出发点真正贡献的成功流量。第十七章用电势描述了两点间的绕行。本章把边界改成两组站点，找到一份按成功流量选起点的分布。用这份分布计时，可把到达另一片以前每个站的访问总次数，准确写成长期访问权重乘命中电势，再除以一个统一的容量；这也说明为什么换成普通的广场内平均往往会算错。

## 跨一个区域的容量来自哪些边界点

设 $P$ 是有限状态空间 $\Omega$ 上不可约、关于概率 $\pi$ 可逆的转移矩阵，可有自环。取非空不交的 $A,B$，定义 $\tau_D=\inf\{n\ge0:X_n\in D\}$、$\tau_D^+=\inf\{n\ge1:X_n\in D\}$。有限不可约性保证各目标的命中时间有几何时间块尾界：为各起点任选一条到目标的正概率路径，取统一的最长步数和最小成功概率；未命中时重复这一个时间块便给尾界。

写 $\mathcal L=I-P$，$\langle f,g\rangle_\pi=\sum_x\pi(x)f(x)g(x)$，对实函数有 Dirichlet 能量
$$
\mathcal E(f,g)=\langle f,\mathcal Lg\rangle_\pi
=\frac12\sum_{x,y}\pi(x)P(x,y)(f(x)-f(y))(g(x)-g(y)).
$$
令 $h(x)=P_x(\tau_A<\tau_B)$。它在 $A$ 为一、$B$ 为零，其余由首步分解得 $\mathcal Lh=0$。定义
$$
e_{A,B}(a)=\pi(a)P_a(\tau_B<\tau_A^+),\qquad
\operatorname{cap}(A,B)=\sum_{a\in A}e_{A,B}(a),\qquad
\nu_{A,B}(a)=\frac{e_{A,B}(a)}{\operatorname{cap}(A,B)}.
\tag{27.1}
$$
最后一个是 $A$ 上的平衡分布；它不是说日常每次在 $A$ 内出现的状态都按此分布。

**命题 27.1（集合容量的电势表达）。** $\operatorname{cap}(A,B)>0$，等于 $\mathcal E(h,h)$，也是所有 $A$ 上取一、$B$ 上取零的函数的最小能量。交换 $A,B$ 不改容量。

**证明。** 从 $a\in A$ 出发，首步后先到 $B$ 而非 $A$ 的概率是 $1-h(X_1)$，故 $\pi(a)(\mathcal Lh)(a)=e_{A,B}(a)$；自环确实算一次立即回返。内点的 $\mathcal Lh$ 为零，$B$ 上的 $h$ 为零，因此 $\langle h,\mathcal Lh\rangle_\pi$ 就是总流量。若 $f$ 另满足边界，写 $f=h+g$，$g$ 在 $A\cup B$ 上为零，所以 $\mathcal E(g,h)=0$，能量差为 $\mathcal E(g,g)\ge0$。能量零只允许常函数（正权的边连通），而 $h$ 两个边界值不同，所以容量为正。交换边界后电势是 $1-h$，能量相同。

与 [第十七章的电导](17_electrical_energy_and_effective_resistance.md) 一样，使用原始边权或者归一化的 $\pi(x)P(x,y)$ 会差一个整体常数。本章始终用后者；用容量去除一个同样按 $\pi$ 归一的站点权重时，不应偷偷换回原始电导。

## 交换一次绿函数，得到整张访问次数表

令 $C=\Omega\setminus B$，$P_{CC}$ 为离开 $C$ 就杀死的转移矩阵，定义
$$
G_B(x,y)=\mathbb E_x\sum_{n=0}^{\tau_B-1}\mathbf1\{X_n=y\}
 =[(I-P_{CC})^{-1}](x,y),\qquad x,y\in C .
\tag{27.2}
$$
生存到第 $n$ 步并在 $y$ 的概率就是 $(P_{CC}^n)(x,y)$，几何时间块界保证其和有限。可逆性在每次乘法中保持，因此 $\pi(x)G_B(x,y)=\pi(y)G_B(y,x)$。这里计数含初始站，但不含抵达 $B$ 的那一步。

**定理 27.2（平衡起点的占用恒等式）。** 对任意实函数 $g$，
$$
\mathbb E_{\nu_{A,B}}\!\left[\sum_{n=0}^{\tau_B-1}g(X_n)\right]
  =\frac{\sum_{x\notin B}\pi(x)h(x)g(x)}{\operatorname{cap}(A,B)}.
\tag{27.3}
$$
特别地，平均全部步数为 $\sum_x\pi(x)h(x)/\operatorname{cap}(A,B)$；平均留在 $A$ 的步数为 $\pi(A)/\operatorname{cap}(A,B)$。

**证明。** 在 $C$ 上令 $m=(I-P_{CC})h$。因为边界 $B$ 的 $h$ 为零，$m$ 在 $C\setminus A$ 为零，在 $A$ 的值是 $e_{A,B}(a)/\pi(a)$。用 (27.2)，左侧乘容量后等于 $\langle m,G_Bg\rangle_{\pi|_C}$。把自伴的 $I-P_{CC}$ 挪到第二个因子，得到 $\langle h,(I-P_{CC})G_Bg\rangle_{\pi|_C}=\langle h,g\rangle_{\pi|_C}$。最后分别代入 $g=1$ 和 $g=\mathbf1_A$。若 $g=\mathbf1_{\{x\}}$，右侧直接给单站期望访问次数。

上式的起始条件不能任意更换。举一条四站线路 $a_1-a_2-x-b$，相邻互相跳的概率依次为 $1/4,1/4,1/2$，漏掉的概率用自环补足。矩阵对称，所以在四站均匀。取 $A=\{a_1,a_2\},B=\{b\}$，解得 $h(x)=1/3$，成功流量全部在 $a_2$，容量为 $(1/4)(1/4)(2/3)=1/24$。由 (27.3)，从 $a_2$ 出发到 $B$ 平均需 $14$ 步，内含在 $A$ 的 $12$ 步和在 $x$ 的 $2$ 步。从 $a_1$ 起步，却还要等平均四步才先到 $a_2$，故是 $18$ 步；从 $\pi$ 条件于 $A$ 的等权起点则是 $16$。下一章的 [迹链和内部时钟](28_trace_chains_schur_complements_and_clocks.md) 把这两种计步分开。

## 习题

<div data-mb-exercise="ch27-ex01">

三站线路 $a-x-b$ 的双向边跳概率为 $1/4,1/2$，其余为自环。取 $A=\{a\},B=\{b\}$，计算 $h(x)$、容量和从 $a$ 到 $B$ 的平均步数，分别列出在 $a,x$ 的期望访问数。

</div>

<div data-mb-exercise="ch27-ex02">

在本章四站例子中，求 $\nu_{A,B}$ 与反向 $\nu_{B,A}$。从 $b$ 出发第一次命中 $A$ 平均需几步？为什么容量对称并不意味着两个方向平均步数相同？

</div>

<div data-mb-exercise="ch27-ex03">

求第一题中以 $b$ 为杀死边界的二维 Green 矩阵，用它核对 $g(a)=2,g(x)=7$ 时从 $a$ 出发的累计奖励，另用 (27.3) 算一次。

</div>

<div data-mb-exercise="ch27-ex04">

证明固定 $A$、扩大不相交的 $B$ 会使容量不减。将四站例子的 $B$ 扩成 $\{x,b\}$，求新容量及从新平衡分布起的平均到达时间。

</div>

<div data-mb-exercise="ch27-ex05">

由 (27.3) 给出以 $\pi(A)$、$1-\pi(B)$ 为分子的平均到达时间下上界。何时下界或上界取等？分别画一条三站线路，使下界或上界取等，并说明两个等号不必同时成立。

</div>

## 延伸阅读

[Anton Bovier 与 Frank den Hollander, *Metastability: A Potential-Theoretic Approach*](https://doi.org/10.1007/978-3-319-24777-9) 发展了用容量、平衡势和出入口流量研究罕见跨区过程的方法。
