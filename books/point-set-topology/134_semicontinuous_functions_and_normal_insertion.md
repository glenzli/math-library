# 第一百三十四章　半连续函数与正规空间的插入定理

连续函数的值可以在每个点附近同时从上下两侧控制。如果只要求从一侧控制，就得到上半连续和下半连续函数。例如闭集的指示函数只具有上半连续性，而开集的指示函数具有下半连续性。给定一个上半连续下界与一个下半连续上界，是否存在一个真正连续的函数夹在它们之间？本章首先建立近似插入构造，通过正规性的闭开分离在有限阈值上逐层填入连续函数，再用一致收敛消去误差，得到正常空间的重要插入定理。

## 134.1 半连续性与基本运算

对拓扑空间 $X$ 上的有限实值函数 $f$，称它上半连续，若对于每个 $a\in\mathbb R$，集合
$$
\{x:f(x)<a\}
$$
开；等价地 $\{x:f(x)\ge a\}$ 闭。称它下半连续，若对每个实数 $a$，集合 $\{x:f(x)>a\}$ 开，等价地 $\{x:f(x)\le a\}$ 闭。同一个函数若同时具有上下半连续性，则连续，因为实开区间 $(a,b)$ 的原像是 $\{f>a\}\cap\{f<b\}$；连续函数当然也同时满足两者。

例如若 $A$ 是闭集，其实值指示函数 $\mathbf1_A$ 上半连续：当 $0<a\le1$ 时 $\{\mathbf1_A<a\}=X\setminus A$ 开，其他阈值只给空集或全空间。若 $U$ 是开集，则 $\mathbf1_U$ 下半连续。有限个上半连续函数的最大值仍上半连续，因为 $\{\max(f,g)<a\}=\{f<a\}\cap\{g<a\}$；有限个下半连续函数的最小值仍下半连续，证明对偶。连续函数也可以用于这些最大、最小运算。

## 134.2 有限阈值的近似插入

在本章中正规仍按 $T_1$ 空间中的闭集分离定义。设 $f$ 上半连续、$g$ 下半连续，且
$$
a\le f(x)\le g(x)\le b\quad\text{对每个 }x\in X,
$$
其中 $a,b$ 为有限实数。

**引理134.1。** 若 $X$ 正规，则对任意 $\varepsilon>0$，存在连续 $h:X\to[a,b]$ 满足
$$
f(x)-\varepsilon\le h(x)\le g(x)+\varepsilon
\qquad(x\in X).
\tag{134.1}
$$

**证明。** 若 $a=b$，直接取常值即可。否则选正整数 $N$ 使 $\delta=(b-a)/N\le\varepsilon$，记 $r_j=a+j\delta$（$1\le j\le N$）。定义闭集 $A_j=\{f\ge r_j\}$ 与开集 $B_j=\{g>r_j-\delta\}$。由于 $f\le g$，$A_j\subseteq B_j$。闭集 $A_j$ 与闭集 $X\setminus B_j$ 不交，故由 Urysohn 引理可取连续 $u_j:X\to[0,1]$，在 $A_j$ 上为一、在 $B_j$ 外为零。置
$$
h=a+\delta\sum_{j=1}^N u_j.
$$
它连续，且因每项在 $[0,1]$ 内，有 $a\le h\le a+N\delta=b$。

固定 $x$，若 $r_j\le f(x)$，则 $x\in A_j$，所以 $u_j(x)=1$。这些指标共有 $\lfloor(f(x)-a)/\delta\rfloor$ 个，因此
$$
h(x)\ge a+\delta\left\lfloor\frac{f(x)-a}{\delta}\right\rfloor
\ge f(x)-\delta.
$$
另一方面，若 $u_j(x)>0$，则 $x\in B_j$，故 $j<(g(x)-a)/\delta+1$。满足该严格不等式的正整数个数至多为 $(g(x)-a)/\delta+1$。所有项又不超过一，因此
$$
h(x)\le a+\delta\left(\frac{g(x)-a}{\delta}+1\right)=g(x)+\delta.
$$
综合 $\delta\le\varepsilon$，得所需近似条件。$\square$

该构造即使在某点 $f(x)=g(x)$ 时仍然适用：我们在有限阈值间预留了 $\delta$ 的间隔，最后通过精化消除它，而不要求一开始就存在严格正的上下界差。

## 134.3 逐步约束并消除误差

**定理134.2（Katětov–Tong 连续插入定理）。** 在正规 $T_1$ 空间中，若有限实值函数 $f$ 上半连续、$g$ 下半连续，且 $f\le g$ 点态成立，则存在连续实值函数 $h$，使
$$
f(x)\le h(x)\le g(x)\qquad(x\in X).
$$

**证明。** 先假设 $f,g$ 有共同的有限上下界 $a,b$。取 $\varepsilon_n=2^{-n}$（$n\ge1$）。由引理134.1 得连续 $h_1:X\to[a,b]$ 满足 $f-\varepsilon_1\le h_1\le g+\varepsilon_1$。

设已构造 $h_n$ 且 $f-\varepsilon_n\le h_n\le g+\varepsilon_n$。定义新的上下界
$$
f_n=\max(f,h_n-\varepsilon_n),\qquad
g_n=\min(g,h_n+\varepsilon_n).
$$
前者上半连续，后者下半连续。四个相关大小关系如下：$f\le g$ 由假设成立；$f\le h_n+\varepsilon_n$、$h_n-\varepsilon_n\le g$ 来自旧的近似不等式；$h_n-\varepsilon_n\le h_n+\varepsilon_n$ 显然。因此 $f_n\le g_n$。且 $a\le f_n\le g_n\le b$。

对新上下界使用引理134.1 和误差 $\varepsilon_{n+1}$，得到连续 $h_{n+1}:X\to[a,b]$，满足
$$
f_n-\varepsilon_{n+1}\le h_{n+1}\le g_n+\varepsilon_{n+1}.
$$
因为 $f_n\ge f,g_n\le g$，所以新近似仍有 $f-\varepsilon_{n+1}\le h_{n+1}\le g+\varepsilon_{n+1}$。同时因 $f_n\ge h_n-\varepsilon_n,g_n\le h_n+\varepsilon_n$，
$$
|h_{n+1}-h_n|\le\varepsilon_n+\varepsilon_{n+1}.
$$
右边与 $x$ 无关且其关于 $n$ 的级数收敛。故 $(h_n)$ 一致 Cauchy，并逐点收敛于有限实值函数 $h$；通过上述误差尾和估计可知收敛一致，因此 $h$ 连续。再令 $n\to\infty$，从近似上下界得到精确插入不等式。

若 $f,g$ 不具有共同的有限界，取严格递增同胚 $\varphi:\mathbb R\to(-1,1)$，例如 $\varphi(t)=2\arctan(t)/\pi$。由于严格单调性的阈值原像性质，$\varphi\circ f$ 仍上半连续、$\varphi\circ g$ 仍下半连续，且有序并共同有界。根据已经证明的有界情形，存在连续函数 $k$ 位于两者之间。对每个点，两个端值都在 $(-1,1)$ 中，因此 $k(x)$ 也在此区间中；从而 $h=\varphi^{-1}\circ k$ 连续，并因逆函数严格递增而仍满足 $f\le h\le g$。$\square$

## 134.4 插入性质反过来推出正规性

**推论134.3。** $T_1$ 空间正规，当且仅当任意有界上半连续函数与有界下半连续函数，若前者点态不超过后者，则存在连续插入函数。

**证明。** 正规推出插入性质已由定理134.2 得到。反过来取两个不交闭集 $A,B$。令 $f=\mathbf1_A$、$g=\mathbf1_{X\setminus B}$。前者上半连续，后者下半连续，且因为 $A$ 与 $B$ 不交，有 $f\le g$。由插入假设得连续 $h$ 满足 $f\le h\le g$。在 $A$ 上，两个界均为一，故 $h=1$；在 $B$ 上两个界均为零，故 $h=0$。于是开集 $\{h>2/3\}$ 与 $\{h<1/3\}$ 分别包含 $A,B$ 且不交，证明 $X$ 正规。$\square$

这一必要性也解释了为什么一般非正规空间无法保证所有半连续上下界之间都能插入连续函数。本章不要求插入函数唯一；只要求存在连续选择，并且即使局部上下界重合，也与两界同时相容。

## 习题

<div data-mb-exercise="ch134-ex01">

**134.1** 在通常实线上取闭集 $A=[0,1]$，开集 $U=(0,1)$。分别验证 $\mathbf1_A$ 上半连续、$\mathbf1_U$ 下半连续，并说明它们为什么都不连续。

</div>

<div data-mb-exercise="ch134-ex02">

**134.2** 若 $f,g$ 上半连续，证明 $\max(f,g)$ 上半连续；若两者均下半连续，证明 $\min(f,g)$ 下半连续。写出相应阈值集合的等式。

</div>

<div data-mb-exercise="ch134-ex03">

**134.3** 在引理134.1 中取 $a=0,b=1,N=4$。若某点满足 $f(x)=0.6,g(x)=0.7$，明确确定哪些 $u_j(x)$ 必为一、哪些允许非零，据此核对该点的上下误差估计。

</div>

<div data-mb-exercise="ch134-ex04">

**134.4** 在定理134.2 的逐次近似中，证明由误差 $\varepsilon_n=2^{-n}$ 及相邻差界可推出 $\|h_m-h_n\|_\infty\le 3\cdot2^{-n}$（$m>n$）。

</div>

<div data-mb-exercise="ch134-ex05">

**134.5** 在通常实线中令 $f=\mathbf1_{\{0\}}$、$g=\mathbf1_{(-1,1)}$。证明它们满足插入定理的条件，并给出一个明确的连续插入函数。

</div>
