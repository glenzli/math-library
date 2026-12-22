# 第十一章　可数整流集：为什么放大后能看到一条直线

一条光滑曲线放大到足够近，几乎就像一条直线。但若眼前的集合由可数条 Lipschitz 曲线拼出，某一段旁边可能还有无穷多段紧紧贴过来。仅仅知道自己所在的曲线有导数，不能立刻得到整堆曲线的切线。我们先把一条曲线上的长度读数放大，算出它怎样变成直线上的均匀长度；再用一个覆盖论证把别的分支的额外长度控制为小量。最后要留意结论的范围：它在几乎每个点成立，交叉点或尖点放大后的样子可以不同。

## 11.1 整流的定义和近似切线的读法

设 $E\subset\mathbb R^n$ 为 Borel 集。若忽略一个 $\mathcal H^1$ 零测子集后，$E$ 可被可数个 Lipschitz 参数像覆盖，则称 $E$ **可数一维整流**。按第八章，参数可取实线的 Borel 子集；这与只用有界闭区间作为参数域等价。为看后一方向，把子集上的每一个 $L$-Lipschitz 坐标函数 $f_j$ 用
$$
\widetilde f_j(t)=\inf_s\bigl(f_j(s)+L|t-s|\bigr)
$$
延拓到实线，其中 $s$ 在原参数子集中取值。若参数集非空，固定一个 $s_0$ 并用 Lipschitz 不等式和三角不等式可将下确界夹在有限上下界之间；在原子集上该式取回原值，对任意 $t,t'$ 由三角不等式知它仍是 $L$-Lipschitz。把坐标合起来（常数至多变为 $\sqrt nL$），再限制到由 $[-k,k]$ 给的可数个闭区间，即得上述形式。

这里另外假设 $E$ 的长度**局部有限**，即 $\mathcal H^1(E\cap K)<\infty$ 对每个紧集 $K$ 成立。设 $L$ 为过原点的一维线性子空间，定义
$$
C(x,L,\alpha)=\{y:\operatorname{dist}(y-x,L)\le\alpha |y-x|\}\qquad(0<\alpha<1).
$$
说 $x+L$ 是 $E$ 在 $x$ 的**近似切线**，意指长度在 $x$ 有正的下密度 $\liminf_{r\downarrow0}\mathcal H^1(E\cap B(x,r))/(2r)>0$，并且对每个这样的 $\alpha$，
$$
\lim_{r\downarrow0}\frac{\mathcal H^1((E\cap B(x,r))\setminus C(x,L,\alpha))}{r}=0.
\tag{11.1}
$$
这不要求附近每一点都靠着直线，只要求可忽略的那部分长度落在锥外。正的下密度排除了本来没有一阶长度的点；还保证方向唯一。若有两条不同的候选直线，可取足够窄的双锥使它们除顶点外不交。于是球内除单点外的长度至多是两个锥外长度之和，为 $o(r)$，与正下密度矛盾。

## 11.2 单个双 Lipschitz 块：放大导数，再放大长度

**引理 11.1（一个参数片的放大）。** 设 $\gamma$ 是定义在有界闭区间上的 Lipschitz 曲线，Borel 参数集 $A$ 上的限制双 Lipschitz，且 $\gamma$ 在 $A$ 各点可微而速度非零。令 $G=\gamma(A)$。对 $\mathcal H^1$ 几乎处处的 $x=\gamma(t)$，令 $v=\gamma'(t)$、$L=\mathbb Rv$。则
$$
\lim_{r\downarrow0}\frac{\mathcal H^1(G\cap B(x,r))}{2r}=1,
\tag{11.2}
$$
而且对任一连续紧支撑的测试函数 $\varphi$，
$$
\lim_{r\downarrow0}\frac1r\int_G
\varphi\!\left(\frac{y-x}{r}\right)d\mathcal H^1(y)
=\int_L\varphi\,d\mathcal H^1.
\tag{11.3}
$$

**证明。** 记双 Lipschitz 下界为 $m>0$，并将 $h(s)=\mathbf1_A(s)|\gamma'(s)|$ 在参数区间外延拓为零。由一维 Lebesgue 微分定理，几乎每个 $t\in A$ 都是 $h$ 的 Lebesgue 点，即
$$
\lim_{\delta\downarrow0}\frac1{2\delta}
 \int_{t-\delta}^{t+\delta}|h(s)-|v||\,ds=0.
$$
异常参数集的像由命题 3.2 仍为 $\mathcal H^1$ 零测。可以另外删去两个区间端点。对这样的 $t$，若 $\gamma(s)\in G\cap B(x,r)$，则 $|s-t|<r/m$，所以所有相关 $s$ 都进入可微性控制的区域。给 $0<\varepsilon<|v|$，足够靠近 $t$ 时有
$$
(|v|-\varepsilon)|s-t|\le|\gamma(s)-x|
\le(|v|+\varepsilon)|s-t|.
$$
因此像球的 $A$ 中原像，同时包含半径 $r/(|v|+\varepsilon)$ 的参数区间在 $A$ 中的部分，又包含于半径 $r/(|v|-\varepsilon)$ 的参数区间。由第十章的单射块长度公式，这些集合的像测度等于相应的 $h$ 积分。除以 $2r$ 后，上、下极限便夹在 $|v|/(|v|+\varepsilon)$ 与 $|v|/(|v|-\varepsilon)$ 之间；让 $\varepsilon\downarrow0$ 得 (11.2)。可微性还给 $\operatorname{dist}(\gamma(s)-x,L)=o(|s-t|)$，而 $m|s-t|\le|\gamma(s)-x|$，故对每个固定锥宽，球足够小时 $G$ 全在锥内。

证明 (11.3) 时，可对 (10.4) 分正负部使用带权积分，再作代换 $s=t+ru$，将左边写成
$$
\int_{\mathbb R}
\varphi\!\left(\frac{\gamma(t+ru)-\gamma(t)}r\right)h(t+ru)\,du
$$
（原区间以外的被积项定义为零）。若 $\varphi$ 的支撑含在半径 $A_0$ 的球内，双 Lipschitz 下界使左侧只需看 $|u|\le A_0/m$，极限被积项 $\varphi(vu)$ 也有有界支撑。取一个覆盖这两种支撑的固定有界 $u$ 区间。在其上，可微性使差商一致趋于 $vu$，故测试函数项一致收敛。Lebesgue 点性质使 $h(t+ru)$ 在同一区间内以 $L^1$ 意义趋于常数 $|v|$（把积分再用 $s=t+ru$ 换回即可）；而测试函数有界，所以积分趋于 $\int_{\mathbb R}\varphi(vu)|v|\,du$，这就是 $L$ 上的长度积分。这里选出的好点与测试函数无关，每个这样的点都同时满足所有 (11.3)。

## 11.3 为什么其他分支靠得再近，也不会压过这条线

下面用一个小球选取事实：对中心位于有界集且半径有统一上界的一族欧氏开球，可选出至多可数个互不相交的球 $B_j$，使原球族的并含在 $\bigcup_j5B_j$ 中，$5B_j$ 表示同中心、五倍半径。证明是逐次选择半径大于剩余半径上确界一半的球，并去掉和它相交的球。每个被去掉的球半径至多为所选球两倍，故整个球含在五倍球中。只要选取无限继续，所选半径必趋零，因为这些球都位于某个有界区域且互不相交；若还有一个正半径的球永远不被处理，以后的选取半径都至少是它的一半，矛盾。

**引理 11.2（块外的长度沿块几乎处处可忽略）。** 设 $G$ 是一份有界参数域的双 Lipschitz 像，$\nu$ 是局部有限 Borel 测度，且 $\nu(G)=0$。假设 $G$ 及其参数域是 Borel 的。则对 $\mathcal H^1$ 几乎每个 $x\in G$，
$$
\lim_{r\downarrow0}\frac{\nu(B(x,r))}{r}=0.
\tag{11.4}
$$

**证明。** 设双 Lipschitz 下、上界分别为 $m,M>0$。$G$ 可以由可数个紧子集覆盖到只差一个 $\mathcal H^1$ 零测集：在有界的 Borel 参数集内用 Lebesgue 内正则性取紧近似，再送到 $G$，未覆盖部分因 Lipschitz 仍为零测。故只需固定紧集 $K\subset G$。令 $D$ 是 $K$ 中使 $\limsup_{r\downarrow0}\nu(B(x,r))/r>\eta$ 的点，其中 $\eta>0$ 固定。若 $\delta>0$，对每个 $x\in D$ 可取中心为 $x$、半径 $\rho<\delta$ 的小球，满足 $\nu(B(x,\rho))>\eta\rho$。按上面的小球选取法，取相互不交的 $B_j=B(x_j,\rho_j)$，其五倍球覆盖 $D$。

在 $G\cap 5B_j$ 内任意两像点间的距离至多 $10\rho_j$，逆映射下的参数集因而直径至多 $10\rho_j/m$。该参数集可装进同长度的实区间，命题 3.2 给 $\mathcal H^1(G\cap5B_j)\le 10M\rho_j/m$。写 $K_\delta=\{y:\operatorname{dist}(y,K)<\delta\}$，便有
$$
\mathcal H^1(D)
\le \frac{10M}{m}\sum_j\rho_j
\le \frac{10M}{m\eta}\sum_j\nu(B_j)
\le \frac{10M}{m\eta}\nu(K_\delta).
$$
各小球不交且都在 $K_\delta$。当 $\delta\downarrow0$，最后一项趋向 $\nu(K)=0$（$K$ 闭且邻域的测度局部有限）。所以 $D$ 为零测；取 $\eta$ 依次为 $1,1/2,\ldots$ 即得 (11.4)。即便坏点集合的可测性未先检查，上述估计也直接说明其外测度为零。

## 11.4 回到整个可数整流集

**定理 11.3（一维整流集的密度与切线）。** 若 $E$ 是局部有限的 Borel 可数一维整流集，则对 $\mathcal H^1$ 几乎每个 $x\in E$，存在唯一近似切线 $x+L$，且
$$
\lim_{r\downarrow0}\frac{\mathcal H^1(E\cap B(x,r))}{2r}=1.
\tag{11.5}
$$
将式 (11.3) 的 $G$ 换成 $E$ 后也成立。

**证明。** 先用定义取 Lipschitz 区间像的可数覆盖，再对每个参数区间用引理 10.1 去掉像长为零的坏集，并拆成双 Lipschitz Borel 像。在这些像与 $E$ 的交中扣掉先前出现的像，得到可数互不相交的 Borel 片 $G_i$。扣除后的每片仍来自同一参数图的 Borel 子集，因为可用连续 $\gamma$ 拉回所有切分条件；它仍是双 Lipschitz。$E$ 中没被覆盖的部分为零测。

对每片用引理 11.1 得到自己的密度、锥条件和测试函数极限。在引理 11.2 中取 $\nu(B)=\mathcal H^1(B\cap(E\setminus G_i))$。这份测度局部有限，并且在 $G_i$ 上为零，所以对该片几乎每个 $x$，额外部分的长度在半径 $r$ 内是 $o(r)$。因此加回额外部分不改密度和锥条件；对测试函数也只多了至多 $\|\varphi\|_\infty\nu(B(x,A_0r))/r=o(1)$（$A_0$ 为支撑半径）。可数片的异常点仍为零测，唯一性已在 (11.1) 后证明。

这个结论不说每一个点放大都成为一整条均匀直线。例如两条过原点的相交线段在原点同时留下两种方向；即使某个异常点仍满足密度一与锥条件，也可能只在切线一侧留下双重长度。练习 11.1 给出了后一种现象。更一般的近似切平面理论可参看 [Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, 第 15 章](https://www.cambridge.org/core/books/abs/geometry-of-sets-and-measures-in-euclidean-spaces/rectifiable-sets-and-approximate-tangent-planes/DA4247DD12C4C8F5C8E724FFE0194A88)。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 令 $E=\{(t^2,t^3):-1\le t\le1\}$。在原点求 (11.5) 的密度及近似切线，并计算 (11.3) 左边在此点的实际极限。为什么它不必等于整条切线上的均匀长度？

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 在平面中取 $E=([-1,1]\times\{0\})\cup(\{0\}\times[-1,1])$。求原点的长度密度，证明原点没有近似切线，并指出在四个最外端点的密度是多少。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 令 $E$ 是 $[-1,1]\times\{0\}$ 与所有 $[-1,1]\times\{1/j\}$（$j\ge1$）的并。证明它可数一维整流，但对底边的任意内点、任意充分小半径，球内长度是无穷。这为什么不违反定理 11.3？

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 设 $A\subset[0,1]$ 是正 Lebesgue 测度的紧集，但没有内部区间。令 $E=\{(t,t^2):t\in A\}$。证明 $E$ 的长度及其几乎处处的近似切线可以通过原图参数直接算出。为什么参数集没有内部区间不妨碍密度为一？

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 设 $E,F$ 均为局部有限的 Borel 可数一维整流集。证明在 $E\cap F$ 的 $\mathcal H^1$ 几乎每一点，二者的近似切线都存在且相同。因此若两条整流曲线在某些点以不同近似切线横交，这批点的共同长度为零。

</div>
