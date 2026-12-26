# 第二章　返回无限次仍可能有零时间密度

在一座返回塔里，轨道每次离开基底以后，要沿着当前柱中的楼层向上走，到顶端才换到另一根柱的底部。如果某些柱很高，轨道会花很久才能见到下一次返回。只要每根柱仍有有限高度，返回可以反复发生。若柱高的平均值无穷，返回次数相对于总时间却会趋于零。这一章要验证整座塔是保测而遍历的，并区分从总步数和从返回次数计算的两种统计读数。

## 2.1 为什么普通时间平均归零

**定理 2.1（无穷体积下的可积时间平均）。** 在定理 1.3 的条件下，进一步设 $\mu(X)=\infty$。则对每个 $f\in L^1(\mu)$，$S_nf(x)/n\to0$ 几乎处处。

**证明。** 由 $\sigma$-有限性，选一列 $B_j\uparrow X$ 的有限测度集，且 $\mu(B_j)\to\infty$。取任一正且有限测度集 $B$，令 $g=\mathbf1_B$。按 Hopf 比值定理，$S_ng$ 最终为正，且对每个 $j$，

$$
\frac{S_n\mathbf1_{B_j}(x)}{S_ng(x)}\longrightarrow\frac{\mu(B_j)}{\mu(B)}\quad\text{几乎处处}.
$$

只涉及可数多个 $j$，故可同时在满测集上使用这些极限。$S_n\mathbf1_{B_j}\le n$，于是 $\liminf n/S_ng\ge\mu(B_j)/\mu(B)$ 对每个 $j$ 成立。令 $j\to\infty$ 得 $S_ng/n\to0$。再对 $f,g$ 应用比值定理，在共同的满测集上 $S_nf/S_ng$ 收敛到有限常数。乘上 $S_ng/n$ 即得 $S_nf/n\to0$。$\square$

对两个正的有限测度集合 $A,B$，这表明 $S_n\mathbf1_A/n$ 和 $S_n\mathbf1_B/n$ 都趋于零，但以访问 $B$ 的次数作分母时仍得到 $\mu(A)/\mu(B)$。保守性确保访问确实反复发生。

## 2.2 把有限基底的轨道拉长

令 $(Y,\mathcal B,\nu)$ 为概率空间，$S:Y\to Y$ 是保测遍历映射。设 $r:Y\to\{1,2,\ldots\}$ 可测，称 $r(y)$ 为从基底位置 $y$ 竖起的柱高。定义塔空间与测度

$$
X_r=\{(y,j):y\in Y,\ 0\le j<r(y),\ j\in\mathbb Z\},\qquad
\mu(A)=\sum_{j\ge0}\nu(A_j),\quad A_j=\{y:(y,j)\in A\}.
$$

可测塔集指每个 $A_j$ 都可测的子集。定义 $T$ 在柱内向上一层，在塔顶回到变换后的基底

$$
T(y,j)=\begin{cases}
(y,j+1),&j+1<r(y),\\
(Sy,0),&j+1=r(y).
\end{cases}
$$

**命题 2.2（塔测度与动力性质）。** 塔测度是 $\sigma$-有限的，$\mu(X_r)=\int_Y r\,d\nu$。塔变换 $T$ 保测、保守且遍历。

**证明。** 各层测度至多为 $1$，故 $\sigma$-有限。总质量为 $\sum_{j\ge0}\nu(r>j)$，由 $r(y)=\sum_{j\ge0}\mathbf1_{\{r(y)>j\}}$ 和单调收敛，得总质量为 $\int r\,d\nu$。

给定可测塔集 $A$，$T^{-1}A$ 在第 $j$ 层的截面是 $A_{j+1}$ 和 $\{r=j+1\}\cap S^{-1}(A_0)$ 的不交并。第一项是从柱中向上进入 $A$ 的位置，第二项是从柱顶进入基底截面的位置。它们可测，故 $T$ 可测，并且

$$
\mu(T^{-1}A)=\sum_{j\ge0}\nu(A_{j+1})+\nu(S^{-1}(A_0))
=\sum_{j\ge1}\nu(A_j)+\nu(A_0)=\mu(A).
$$

再证保守性。对任一个塔集 $A$，固定层号 $j$。由概率空间上的回返引理，几乎每个 $y\in A_j$ 都有无穷多个正整数 $k$ 使 $S^k y\in A_j$。对每个这样的 $k$，从 $(y,j)$ 开始，在

$$
r(y)+r(Sy)+\cdots+r(S^{k-1}y)
$$

次塔迭代后恰在 $(S^k y,j)$。这是因为首柱先减去已走过的 $j$ 层，抵达最后一柱时再走 $j$ 层，而最后一柱确实包含层 $j$。因此从 $A$ 的这一层出发几乎处处会无穷次回到 $A$，再将各层的例外零集取可数并即可。

最后若 $\mu(A\mathbin{\triangle}T^{-1}A)=0$，则每层上几乎处处沿一个塔步保持 $\mathbf1_A$ 的值。除去相应的可数个基底零集，沿同一柱可以逐层推得 $\mathbf1_A(y,j)=\mathbf1_A(y,0)$ 对 $j<r(y)$ 同时成立。在顶端再用一步，得到 $\mathbf1_{A_0}(y)=\mathbf1_{A_0}(Sy)$ 几乎处处。基底遍历，所以 $A_0$ 零测或余集零测。同一个选择对每层都有效，因此塔集 $A$ 零测或余集零测，$T$ 遍历。$\square$

若 $\int r\,d\nu$ 有限，可把塔测度除以它得到不变概率，再计算稳态等待时间。下面选取不可积柱高，基底仍有质量 $1$，适合直接作比值定理的参照集合。

## 2.3 倍增基底与可计算的无穷塔

取 $Y=[0,1)$ 上的 Lebesgue 概率测度，$S(y)=2y\bmod 1$。对 Borel 集 $A$，$S^{-1}A$ 分为两个缩放比例为 $1/2$ 的副本，故 $S$ 保测。它也遍历。若 $\nu(A\mathbin{\triangle}S^{-1}A)=0$，反复使用保测性得到 $A$ 和 $S^{-m}A$ 在零测集外相同。对二进制区间 $I_{i,m}=[i2^{-m},(i+1)2^{-m})$，$S^m$ 在其上仿射映到整条 $[0,1)$，所以

$$
\nu(A\cap I_{i,m})=\nu(S^{-m}A\cap I_{i,m})=2^{-m}\nu(A).
$$

两个有限测度 $E\mapsto\nu(A\cap E)$、$E\mapsto\nu(A)\nu(E)$ 于是对全部二进制区间相同。这些区间生成 Borel $\sigma$ 代数，所以由有限测度的唯一性，两者对全部 Borel 集相同。取 $E=A$ 得 $\nu(A)=\nu(A)^2$，故基底遍历。

取 $r(0)=1$，而 $r(y)=\lceil1/y\rceil$ 对 $0<y<1$ 成立。每根柱高都有限，且 $\int_0^1r(y)\,dy\ge\int_0^1y^{-1}\,dy=\infty$，故命题 2.2 给出一座无穷测度的保守遍历塔。

令 $B=\{(y,0):y\in Y\}$ 为基底，$A=\{(y,0):0\le y<1/2\}$ 为基底的左半段。$\mu(B)=1$，$\mu(A)=1/2$。定理 1.3 给出

$$
S_n\mathbf1_B\longrightarrow\infty,\qquad
\frac{S_n\mathbf1_A}{S_n\mathbf1_B}\longrightarrow\frac12\quad\text{几乎处处}.
$$

按定理 2.1，$S_n\mathbf1_B/n\to0$。因此基底回返虽无限发生，却在全部步数中占零比例。只看基底返回的次序，由塔顶的定义，看到的正是倍增映射的轨道。

## 习题

<div data-mb-exercise="hopf-02-relative-visit">

**2.1　以进入 $B$ 的次数作单位。** 设 $T$ 是 $\sigma$-有限无穷测度上的保守遍历保测映射，$0<\mu(B)<\infty$，$A$ 可测。求 $S_n\mathbf 1_{A\cap B}/S_n\mathbf1_B$ 的几乎处处极限，同时求 $S_n\mathbf 1_{A\cap B}/n$ 的几乎处处极限。解释 $A$ 可以有无穷测度的原因。

</div>

<div data-mb-exercise="hopf-02-dyadic-preimages">

**2.2　两步倍增的原像。** 在倍增映射下计算 $[1/4,1/2)$ 的两步原像，逐段核对原像的测度总和。若某个 $A$ 满足 $\nu(A\mathbin{\triangle}S^{-1}A)=0$，求其与每个四等分区间的交的测度。

</div>

<div data-mb-exercise="hopf-02-tower-level-sizes">

**2.3　每一层有多大。** 对第 2.3 节柱高 $r$，求第 $j$ 层的测度（$j\ge0$），再算前 $M$ 层的总测度（第 $0$ 至第 $M-1$ 层）。由这些数再次判断整塔测度是否有限。

</div>

<div data-mb-exercise="hopf-02-tower-return-times">

**2.4　沿具体柱子走七步。** 对第 2.3 节的塔，从 $(3/8,1)$ 出发，列出在时间 $0$ 至 $7$ 内到达基底的各个时刻和对应基底坐标。

</div>

<div data-mb-exercise="hopf-02-integrable-layer-weights">

**2.5　给高层逐次减半权重。** 在该塔中取 $f(y,j)=2^{-j}$、$g=\mathbf1_B$。验证 $f$ 可积并算 $\int f\,d\mu$，再求 $S_nf/S_ng$ 和 $S_nf/n$ 的几乎处处极限。可将 $\sum_{j\ge1}(1/2)^j/j$ 写成几何级数的积分。

</div>
