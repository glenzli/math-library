# 第六十四章　二次单项式环的坐标过滤：为什么系数域的分解永远线性

前面讨论的 Betti 数是把图的商环视为多项式环上的模时得到的。现在换一个层次：把这个商环自身作为系数环，求其剩余域的极小自由分解。由于商环通常含有零因子，分解可能无穷长，而且其第 $i$ 项未必只由次数 $i$ 的生成元组成。对于由二次单项式定义的标准分次交换代数，有一个非常具体的线性分解判据：只需观察各变量生成的坐标理想，它们之间的冒号理想仍由变量生成。这个封闭性允许同时对同调次数和坐标理想大小作归纳，避免循环依赖，从而证明所有坐标商都是线性模，尤其剩余域的分解为线性。

## 64.1 两种不同的 Betti 数与坐标冒号

设 $S=K[x_1,\ldots,x_n]$，$I\subset S$ 为由二次单项式生成的理想（允许 $I=0$），令 $R=S/I$。记 $\mathfrak m=(\bar x_1,\ldots,\bar x_n)\subset R$，其中横线表示商环中的变量像。以前的 $\beta_{i,j}^S(R)$ 是 $R$ 在 $S$ 上的 Betti 数。本章研究的是
$$
 \beta_{i,j}^R(M)=\dim_K\operatorname{Tor}_i^R(M,K)_j,
 \qquad K=R/\mathfrak m .
$$
两者的系数环不一样，不能混用。对由次数零元素生成的模 $M$，若 $\beta_{i,j}^R(M)=0$ 对所有 $j\ne i$，则称 $M$ 有线性分解。若剩余域 $K$ 有线性分解，就称 $R$ 为 Koszul 代数。

对 $E\subseteq\{1,\ldots,n\}$ 定义坐标理想 $J_E=(\bar x_i:i\in E)$。取 $v\notin E$，其冒号理想满足
$$
 (J_E:\bar x_v)
 =J_E+(\bar x_i:x_ix_v\in I).
$$
为证明此式，用未被 $I$ 中任何生成元整除的单项式作为 $R$ 的向量空间基。若这样的单项式 $m$ 不含 $E$ 中的变量，则乘 $x_v$ 后如非零，仍不含 $E$ 中变量；它要落在 $J_E$ 中，必在 $R$ 中变成零。因为 $m$ 原来不含任何禁止二次因子，乘 $x_v$ 后出现一个禁止二次因子的充要条件是 $m$ 含某个 $x_i$，使 $x_ix_v\in I$。这包括 $i=v$ 且 $x_v^2\in I$ 的情形。对不同单项式乘 $x_v$ 的非零结果彼此不同，不会因线性组合产生新的抵消。于是得到上述冒号公式。

因此在全部坐标理想构成的有限族中，删去某个生成变量之后所得的冒号理想仍在该族中。这种关闭性正是坐标 Koszul 过滤的核心，不要求冒号所含变量数一定减少。

## 64.2 双重归纳证明所有坐标商为线性模

对 $v\notin E$，通过乘 $\bar x_v$ 有正合列
$$
 0\longrightarrow R/(J_E:\bar x_v)(-1)
 \longrightarrow R/J_E
 \longrightarrow R/J_{E\cup\{v\}}\longrightarrow0.
$$
其中左端的移位使箭头保次数，商环的零次单项式仍为生成元。对每个同调次数 $i$，应用 $\operatorname{Tor}^R(-,K)$，相邻部分为
$$
 \operatorname{Tor}_i^R(R/J_E,K)
 \longrightarrow \operatorname{Tor}_i^R(R/J_{E\cup\{v\}},K)
 \longrightarrow \operatorname{Tor}_{i-1}^R(R/(J_E:\bar x_v)(-1),K).
$$
如果两端只在内部次数 $i$ 可能非零，中间也只能在内部次数 $i$ 非零。

**定理。** 对任意坐标集合 $E$，$R/J_E$ 均是线性模，特别地 $R$ 为 Koszul 代数。

**证明。** 对同调次数 $i$ 作外层归纳。$i=0$ 时，所有坐标商由次数零的单位生成，且 $\operatorname{Tor}_0^R(R/J_E,K)=K$，只在次数零非零。设已经对所有坐标商证明了同调次数小于 $i$ 的结论。固定 $i>0$，再对 $|E|$ 作内层归纳。空集合对应 $R$ 自身，自由模在正同调次数没有 Tor。若 $E'$ 非空，选 $v\in E'$，令 $E=E'\setminus\{v\}$。上面长正合列的左端由内层归纳只在次数 $i$ 可能非零。右端的冒号仍是坐标理想，虽然其变量数可能大于 $|E'|$，但其同调次数为 $i-1$，故可用外层归纳；再加上移位一，也只在内部次数 $i$ 可能非零。由正合性，中间的 $R/J_{E'}$ 在同调次数 $i$ 的 Tor 只可能集中于内部次数 $i$。双重归纳完成。取 $E=\{1,\ldots,n\}$ 即得剩余域 $K$ 的线性分解。证毕。

这个证明同时覆盖普通旗复形的面环、上章的 Artinian 图代数，以及任意二次单项式定义的标准分次交换代数。它保证的是剩余域在这些代数自身上的分解线性；并不意味着这些代数作为多项式环商时有线性的或底域无关的自由分解。

## 64.3 线性分解给出 Hilbert 倒数

设 $R$ 是上述 Koszul 代数，记
$$
 b_i=\dim_K\operatorname{Tor}_i^R(K,K),\qquad
 P_K^R(s)=\sum_{i\ge0}b_is^i.
$$
分次极小自由分解第 $i$ 项为 $R(-i)^{b_i}$。固定内部次数 $d$ 时，只有 $i\le d$ 的项参与交错和，故即便分解无限长也能逐次数得到形式幂级数恒等式
$$
 1=H_R(t)\sum_{i\ge0}(-1)^ib_it^i.
$$
因此
$$
 \boxed{\displaystyle P_K^R(s)=\frac1{H_R(-s)}.}
$$

对[Artinian 图代数 $A_H$](62_artinian_graph_algebra_multigraded_koszul_residual_formula.md)，Hilbert 多项式是原图独立集多项式 $I_H(t)$，故
$$
 P_K^{A_H}(s)=\frac1{I_H(-s)}.
$$
对全团分割加叶面环 $R_\pi$，以前得到 $H_{R_\pi}(t)=I_H(t)/(1-t)^r$，其中 $r$ 是团块数。它也是二次单项式环，所以
$$
 P_K^{R_\pi}(s)=\frac{(1+s)^r}{I_H(-s)}.
$$
注意两个公式中的 Tor 都是剩余域在相应环自身上的 Tor。加叶图各团分割的面环作为多项式环模的 Betti 表不变，但由于自身 Hilbert 级数分母不同，剩余域作为这些不同环的模的 Poincaré 级数一般不同。

## 习题

<div data-mb-exercise="ch64-ex01">

令 $R=K[x,y,z]/(x^2,xy,yz)$，$J=(\bar z)$。计算 $(J:\bar x)$ 与 $(J:\bar y)$，直接核对两者都是坐标理想。

</div>

<div data-mb-exercise="ch64-ex02">

双重归纳证明中为何不能只对坐标理想的生成元个数归纳？给出一个冒号坐标理想严格比扩张后理想包含更多变量的例子，并说明同调次数归纳如何解决。

</div>

<div data-mb-exercise="ch64-ex03">

对 $R=K[x,y]/(x,y)^2$，计算 Hilbert 级数、剩余域 Poincaré 级数及 $\beta_{i,j}^R(K)$ 的闭式，并说明自由分解是否有限长。

</div>

<div data-mb-exercise="ch64-ex04">

对 $A_H$，其中原图为三点路径，计算 $P_K^{A_H}(s)$ 的形式幂级数，并写出同调次数零至四的 $b_i$。

</div>

<div data-mb-exercise="ch64-ex05">

设原图为三点完全图，比较逐点加叶与单个三点团加叶两者的 $P_K^R(s)$，计算其 $b_1$。解释为何这不违反两者作为多项式环商的 Betti 不变。

</div>
