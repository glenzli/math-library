# 第一百二十章 一致膨胀 Julia 集上的逆分支与局部维数

第119章通过 Koenigs 线性化确定了排斥周期点处的 Green 测度局部维数。若 Julia 集上的导数具有一致膨胀性，则可沿任意轨道构造定义于统一半径圆盘上的全纯逆分支，并利用 Koebe 定理控制其畸变。本章在该假设下建立局部维数公式，所得结论既适用于周期轨道，也适用于 Lyapunov 指数存在的非周期轨道。

## 120.1 一致膨胀及固定半径的逆分支

设多项式 $p$ 的次数为 $d\ge2$，$J$ 为 Julia 集，$\mu$ 为 Green 平衡概率测度。利用第110、115、118章，$J$ 非空紧且完全不变，是 $\mu$ 的支撑，平衡关系成立。本章额外假定存在 $m\ge1$ 和 $\lambda>1$，使

$$
F=p^{\circ m},\quad D=d^m,\qquad |F'(z)|\ge\lambda\quad(z\in J).
$$

例如，若存在常数 $C>0,\Lambda>1$，使 $|(p^{\circ n})'(z)|\ge C\Lambda^n$ 对所有 $z\in J,n\ge1$ 成立，则取充分大的 $m$ 即满足该条件。以下仅使用上述有限迭代条件。

取 $q$ 满足 $1/\lambda<q<1$。由连续性，$F'$ 在 $J$ 的某邻域上模严格大于 $1/q$。在每个 $a\in J$ 处利用全纯反函数定理，取一个包含 $a$ 的单叶开邻域 $U_a$ 并包含于该导数控制区域。缩小到另一个邻域 $V_a$，满足 $\overline{V_a}\subset U_a$ 且为紧集。因为 $F$ 在 $U_a$ 上是全纯同胚，紧集 $F(\overline{V_a})$ 到 $F(U_a)$ 的补集有正距离（若补集为空，则可任取有限正距离界）。用有限多个 $V_a$ 覆盖 $J$，于是存在统一 $\delta>0$，使对每个 $z\in J$ 都有逆分支 $h_z$，定义在 $B(Fz,2\delta)$，满足

$$
h_z(Fz)=z,\quad F\circ h_z=I,\quad |h_z'(w)|\le q.
$$

由圆盘的凸性，沿线段积分可得 $h_z(B(Fz,2\delta))\subset B(z,2q\delta)$。因此各逆分支的定义域半径可统一选取，并满足严格压缩的像域估计。若仅知轨道各点处导数非零，而无一致膨胀控制，则上述结论不能直接成立。

## 120.2 复合逆分支的像域双边估计

对任意 $x\in J$，记 $x_j=F^{\circ j}(x)$。上述分支可依次复合：$h_{x_{j-1}}$ 将以 $x_j$ 为中心的 $2\delta$ 圆盘映入以 $x_{j-1}$ 为中心的同半径圆盘。因此复合映射

$$
H_{x,n}=h_{x_0}\circ h_{x_1}\circ\cdots\circ h_{x_{n-1}}
$$

在 $B(x_n,2\delta)$ 上单叶全纯，$F^{\circ n}\circ H_{x,n}=I$，且 $H_{x,n}(x_n)=x$、$|H'_{x,n}(x_n)|=|(F^{\circ n})'(x)|^{-1}$。定义

$$
r_n(x)=\frac{\delta}{|(F^{\circ n})'(x)|},\qquad
V_{x,n}=H_{x,n}(B(x_n,\delta)).
$$

由第36章 Koebe 四分之一定理，$V_{x,n}$ 包含 $B(x,r_n/4)$。另一方面，将定义域 $B(x_n,2\delta)$ 归一化为单位圆盘，应用第37章 Koebe 增长上界 $|u(\zeta)|\le|\zeta|/(1-|\zeta|)^2$，在 $|\zeta|<1/2$ 时得到 $|H_{x,n}(w)-x|<4r_n$。故

$$
B(x,r_n/4)\subset V_{x,n}\subset B(x,4r_n).
$$

两常数与轨道及迭代次数无关。记 $M=\max_{z\in J}|F'(z)|$，由链式法则

$$
\frac{r_n}{M}\le r_{n+1}\le \frac{r_n}{\lambda}.
$$

特别地，$r_n\to0$，且相邻尺度的对数之差一致有界。

## 120.3 单叶逆分支质量与圆盘质量估计

由于 $\mu$ 也是 $F$ 的 Green 测度，且每个 $H_{x,n}$ 是 $F^{\circ n}$ 的单叶无临界逆分支，由第119章的平衡关系得

$$
\mu(V_{x,n})=D^{-n}\mu(B(x_n,\delta)).
$$

存在 $b>0$ 使 $\mu(B(z,\delta))\ge b$ 对所有 $z\in J$ 成立：用有限个 $B(z_i,\delta/2)$ 覆盖 $J$，每个中心属于支撑，取其质量的最小值即可。由此

$$
bD^{-n}\le\mu(V_{x,n})\le D^{-n}.
$$

为在相同圆盘尺度上比较两侧质量，固定整数 $k$ 使 $\lambda^k\ge4$。当 $n\ge k+1$ 时，有 $4r_{n+k}\le r_n$ 及 $r_n\le r_{n-k}/4$。由第120.2节的圆盘包含关系和测度的单调性，

$$
bD^{-(n+k)}\le\mu(B(x,r_n(x)))\le D^{-(n-k)}.
$$

因此在上述离散尺度上有 $\log\mu(B(x,r_n))=-n\log D+O(1)$，误差项一致有界。若任意 $r$ 位于 $r_{n+1}$ 与 $r_n$ 之间，两个端点尺度的对数质量之差一致有界，对数半径之差亦然。令 $n=n(x,r)$ 满足 $r_{n+1}<r\le r_n$，则

$$
\log\mu(B(x,r))=-n\log D+O(1),\qquad
\log r=-\log|(F^{\circ n})'(x)|+O(1).
$$

## 120.4 局部维数与导数增长率公式

若点 $x\in J$ 的 Lyapunov 指数存在，即

$$
\chi(x)=\lim_{n\to\infty}\frac1n\log|(p^{\circ n})'(x)|,
$$

则 $\chi(x)\ge(\log\lambda)/m>0$。在第120.3节的公式中除以所选迭代数并取极限，得到

$$
\lim_{r\downarrow0}\frac{\log\mu(B(x,r))}{\log r}
=\frac{\log D}{m\chi(x)}
=\frac{\log d}{\chi(x)}.
$$

这给出了非周期点也适用的公式，不需要在每个点附近构造线性化坐标。若导数指数没有极限，定义 $A_n(x)=n^{-1}\log|(F^{\circ n})'(x)|$，则 $\log\lambda\le A_n(x)\le\log M$。由120.3的两式，对于 $r_{n+1}<r\le r_n$，有
$$
\frac{\log\mu(B(x,r))}{\log r}
=\frac{\log D}{A_n(x)}+O(n^{-1}),
$$
其中误差一致有界于常数乘 $n^{-1}$，因为分母归一化后有严格正的下界。由于全部 $r_n$ 均可作为考察半径，按局部维数上、下极限的定义即得
$$
\underline d_\mu(x)=\frac{\log D}{\limsup_{n\to\infty}A_n(x)},\qquad
\overline d_\mu(x)=\frac{\log D}{\liminf_{n\to\infty}A_n(x)}.
$$
下一章将结合第116章的遍历 Lyapunov 公式求出几乎处处维数。应注意本章论证始终使用一致膨胀；若 Julia 集上有临界点或存在中性周期，则统一逆分支的步骤不能直接照搬。

## 习题

<div data-mb-exercise="ch120-ex01">

对 $p(z)=z^d$，在 Julia 集上计算 $F=p^{\circ m}$ 的导数模，并由第120章公式求所有点的局部维数。

</div>
<div data-mb-exercise="ch120-ex02">

证明第120.1节中有限覆盖构造所给出的统一逆分支定义域，并根据逆导数界推导圆盘像域包含关系。

</div>
<div data-mb-exercise="ch120-ex03">

若 $\lambda=2,D=4$ 且 $b=\frac1{10}$，写出在 $r_n(x)$ 尺度下统一圆盘质量的具体双边界。证明其对数误差与 $n$ 无关。

</div>
<div data-mb-exercise="ch120-ex04">

证明在本章的一致膨胀假设下，Lyapunov 指数可沿 $p^{\circ mn}$ 的子序列计算：若沿此子序列的单步归一化增长存在极限，则完整序列亦具有相同极限。

</div>
<div data-mb-exercise="ch120-ex05">

证明第120.4节在指数不存在时的上下局部维数公式，并说明局部测度维数为什么不必等于 Julia 集作为集合的维数。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十章)
