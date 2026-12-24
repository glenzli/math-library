# 第一百二十章 一致膨胀 Julia 集的逆分支与局部维数

第119章已在排斥周期点上通过 Koenigs 线性化获得 Green 测度局部维数。若 Julia 集上的导数具有一致膨胀性，便可沿任意轨道构造固定尺度上的复解析逆分支，并使用 Koebe 定理控制其变形。本章建立这一较强假设下的局部维数公式，它既包含周期点，也能用于几乎处处的非周期轨道。

## 120.1 一致膨胀及固定半径的逆分支

设多项式 $p$ 的次数为 $d\ge2$，$J$ 为 Julia 集，$\mu$ 为 Green 平衡概率测度。利用第110、115、118章，$J$ 非空紧且完全不变，是 $\mu$ 的支撑，平衡关系成立。本章额外假定存在 $m\ge1$ 和 $\lambda>1$，使

$$
F=p^{\circ m},\quad D=d^m,\qquad |F'(z)|\ge\lambda\quad(z\in J).
$$

例如若有常数 $C>0,\Lambda>1$ 使 $|(p^{\circ n})'(z)|\ge C\Lambda^n$ 对所有 $z\in J,n\ge1$ 成立，取充分大的 $m$ 就满足该条件。以下只用所列的有限迭代假设。

取 $q$ 满足 $1/\lambda<q<1$。由连续性，$F'$ 在 $J$ 的某邻域上模严格大于 $1/q$。在每个 $a\in J$ 处利用全纯反函数定理，取一个包含 $a$ 的单叶开邻域 $U_a$ 并包含于该导数控制区域。缩小到另一个邻域 $V_a$，满足 $\overline{V_a}\subset U_a$ 且为紧集。因为 $F$ 在 $U_a$ 上是全纯同胚，紧集 $F(\overline{V_a})$ 到 $F(U_a)$ 的补集有正距离（若补集为空，则可任取有限正距离界）。用有限多个 $V_a$ 覆盖 $J$，于是存在统一 $\delta>0$，使对每个 $z\in J$ 都有逆分支 $h_z$，定义在 $B(Fz,2\delta)$，满足

$$
h_z(Fz)=z,\quad F\circ h_z=I,\quad |h_z'(w)|\le q.
$$

圆盘凸性及沿线段积分得到 $h_z(B(Fz,2\delta))\subset B(z,2q\delta)$。因此这些分支不仅存在于统一的目标半径，还把该半径严格缩小。这一步若只知道每个轨道点导数非零而没有一致控制，就不能得出同样结论。

## 120.2 复合逆分支的双边欧氏包含

对任意 $x\in J$，记 $x_j=F^{\circ j}(x)$。上述分支依次相容：$h_{x_{j-1}}$ 将以 $x_j$ 为中心的 $2\delta$ 圆盘映入以 $x_{j-1}$ 为中心的同半径圆盘。故复合

$$
H_{x,n}=h_{x_0}\circ h_{x_1}\circ\cdots\circ h_{x_{n-1}}
$$

在 $B(x_n,2\delta)$ 上单叶全纯，$F^{\circ n}\circ H_{x,n}=I$，且 $H_{x,n}(x_n)=x$、$|H'_{x,n}(x_n)|=|(F^{\circ n})'(x)|^{-1}$。定义

$$
r_n(x)=\frac{\delta}{|(F^{\circ n})'(x)|},\qquad
V_{x,n}=H_{x,n}(B(x_n,\delta)).
$$

由第36章 Koebe 四分之一定理，$V_{x,n}$ 包含 $B(x,r_n/4)$。另一方面，把定义域 $B(x_n,2\delta)$ 归一化为单位圆盘，再应用第37章 Koebe 增长上界 $|u(\zeta)|\le|\zeta|/(1-|\zeta|)^2$，在 $|\zeta|<1/2$ 得 $|H_{x,n}(w)-x|<4r_n$。所以

$$
B(x,r_n/4)\subset V_{x,n}\subset B(x,4r_n).
$$

两常数与轨道及迭代次数无关。记 $M=\max_{z\in J}|F'(z)|$，由链式法则

$$
\frac{r_n}{M}\le r_{n+1}\le \frac{r_n}{\lambda}.
$$

特别 $r_n\to0$，相邻尺度的对数差是有界的。

## 120.3 逆分支质量与圆盘质量

因为 $\mu$ 也是 $F$ 的 Green 测度，且每个 $H_{x,n}$ 给 $F^{\circ n}$ 的单值无临界逆分支，第119章的平衡关系给

$$
\mu(V_{x,n})=D^{-n}\mu(B(x_n,\delta)).
$$

存在 $b>0$ 使 $\mu(B(z,\delta))\ge b$ 对所有 $z\in J$ 成立：用有限个 $B(z_i,\delta/2)$ 覆盖 $J$，每个中心属于支撑，取其质量的最小值即可。由此

$$
bD^{-n}\le\mu(V_{x,n})\le D^{-n}.
$$

为把两种圆盘包含在同一个尺度比较，固定整数 $k$ 使 $\lambda^k\ge4$。对 $n\ge k+1$，有 $4r_{n+k}\le r_n$，以及 $r_n\le r_{n-k}/4$。利用第120.2节和单调性即获

$$
bD^{-(n+k)}\le\mu(B(x,r_n(x)))\le D^{-(n-k)}.
$$

因而在这些自然尺度上 $\log\mu(B(x,r_n))=-n\log D+O(1)$，其中误差统一有界。若任意 $r$ 夹在 $r_{n+1}$ 与 $r_n$ 之间，则两侧的对数质量差在统一常数范围内；对数半径亦然。换句话说，令 $n=n(x,r)$ 满足 $r_{n+1}<r\le r_n$，则

$$
\log\mu(B(x,r))=-n\log D+O(1),\qquad
\log r=-\log|(F^{\circ n})'(x)|+O(1).
$$

## 120.4 点态维数的导数增长公式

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

这给出了非周期点也适用的公式，不需要在每个点附近构造线性化坐标。若导数指数没有极限，仍可用第120.3节得到上下局部维数分别为 $\log D$ 除以归一化 $F$ 导数增长的上、下极限（分母具有严格正常数下界，所以倒数次序相反）。下一章将结合第116章的遍历 Lyapunov 公式求出几乎处处维数。应注意本章论证始终使用一致膨胀；若 Julia 集上有临界点或存在中性周期，则统一逆分支的步骤不能直接照搬。

## 习题

<div data-mb-exercise="ch120-ex01">

对 $p(z)=z^d$，在 Julia 集上计算 $F=p^{\circ m}$ 的导数模，并由第120章公式求所有点的局部维数。

</div>
<div data-mb-exercise="ch120-ex02">

详细证明第120.1节的有限覆盖产生统一逆分支定义域；解释逆导数界为何能转为圆盘包含。

</div>
<div data-mb-exercise="ch120-ex03">

若 $\lambda=2,D=4$ 且 $b=\frac1{10}$，写出在 $r_n(x)$ 尺度下统一圆盘质量的具体双边界。证明其对数误差与 $n$ 无关。

</div>
<div data-mb-exercise="ch120-ex04">

证明 Lyapunov 指数可只沿 $p^{\circ mn}$ 的子序列求得：若该子序列的每步归一化增长有极限，则完整序列也有相同极限。假设仍为本章一致膨胀条件。

</div>
<div data-mb-exercise="ch120-ex05">

证明第120.4节在指数不存在时的上下局部维数公式，并说明局部测度维数为什么不必等于 Julia 集作为集合的维数。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十章)
