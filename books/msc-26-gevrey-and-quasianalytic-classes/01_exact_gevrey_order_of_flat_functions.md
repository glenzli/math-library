# 第一章　一个平坦接缝有多光滑

想把一段完全平的轮廓光滑地接到一段正的轮廓上，可以让函数在接缝处的每一阶导数都消失。但普通过分光滑的描述只保证各阶导数存在，无法比较不同接缝在高阶微分下会增长多快。将各阶导数的上界写成阶乘的幂，就能把接缝另一侧的衰减速度与这一增长率联系起来，并判断给定模型究竟属于哪一个最小的光滑阶。

## 1.1 把阶乘增长写进光滑性定义

设 $I\subseteq\mathbb R$ 为非空开区间，$s\ge1$。称实函数 $f\in C^\infty(I)$ 属于 **Gevrey 类** $G^s(I)$，若对每个非空紧子区间 $K\subset I$，存在 $C,A>0$ 使

$$
\sup_{x\in K}|f^{(n)}(x)|\le C A^n(n!)^s \qquad(n=0,1,2,\ldots).
$$

这里 $f^{(0)}=f$，并取 $0!=1$。若先把 Taylor 系数写成 $f^{(n)}(x)/n!$，相同条件给出的阶乘幂为 $(n!)^{s-1}$。在本册的 $s$ 约定下，解析类的阶为一。若 $1\le s_1\le s_2$，则 $(n!)^{s_1}\le(n!)^{s_2}$，所以 $G^{s_1}(I)\subseteq G^{s_2}(I)$。若 $f^{(n)}(x_0)=0$ 对所有 $n\ge0$ 成立，称 $f$ 在 $x_0$ **平坦**。

**命题 1.1（阶一与实解析性）。** $G^1(I)$ 恰等于 $I$ 上的实解析函数族，即在每一点附近等于自身收敛幂级数的函数。

**证明。** 若有 $G^1$ 估计，在任一 $x_0\in I$ 的小闭区间上应用带余项的 Taylor 公式。截到 $n-1$ 阶的余项由 $C A^n|x-x_0|^n$ 控制。只要 $A|x-x_0|<1$，余项随 $n\to\infty$ 消失，得到解析展开。反过来，实解析函数在每个 $x_0$ 的展开能在一个以 $x_0$ 为中心的复圆盘上定义全纯函数，与实轴局部原函数一致。在较小复闭盘内，全纯函数有有限的最大模。取实轴上更小的区间，使其中任一点都能画同一个半径的 Cauchy 圆，便得到局部一致的 $C A^n n!$ 导数界。对任一紧子区间取有限个这样的实开区间覆盖，分别取所有 $C$ 和所有 $A$ 的最大值，即得到所需估计。$\square$

## 1.2 一个平坦模型的导数上界

固定 $\alpha>0$，令 $F_\alpha:\mathbb R\to\mathbb R$ 为

$$
F_\alpha(x)=
\begin{cases}e^{-x^{-\alpha}},&x>0,\\0,&x\le0.\end{cases}
$$

**定理 1.2（平坦模型的上界）。** $F_\alpha$ 在整个实轴光滑，在 $0$ 平坦，并有全实轴上一致的 $G^{1+1/\alpha}$ 阶导数界。

**证明。** 在复右半平面用实轴正方向对应的对数支定义 $z^{-\alpha}=\exp(-\alpha\log z)$。选 $0<\eta<1/2$，使 $\alpha\arctan(\eta/(1-\eta))\le\pi/3$。对实数 $x>0$ 和 $|z-x|\le\eta x$，有 $|\arg z|\le\arctan(\eta/(1-\eta))$，且 $|z|\le(1+\eta)x$。因而

$$
\operatorname{Re}(z^{-\alpha})=|z|^{-\alpha}\cos(\alpha\arg z)
\ge c x^{-\alpha},\qquad c=\tfrac12(1+\eta)^{-\alpha}>0.
$$

对复函数 $e^{-z^{-\alpha}}$ 在 Cauchy 圆 $|z-x|=\eta x$ 上应用系数估计，于正实轴得到

$$
|F_\alpha^{(n)}(x)|\le n!(\eta x)^{-n}e^{-c x^{-\alpha}}.
$$

固定任一 $n$，右端乘以 $x^{-1}$ 仍在 $x\downarrow0$ 时趋于零。由此可归纳证明零延拓光滑：从连续性开始，每一阶在正侧趋于零，且该阶在零处的右差商趋于零，左差商恒零，故下一阶存在且为零。这样同时得到所有导数在接缝处消失。

当 $n\ge1$ 时，令 $y=cx^{-\alpha}$，则 $x^{-n}e^{-c x^{-\alpha}}=c^{-n/\alpha}y^{n/\alpha}e^{-y}$。右端关于 $y>0$ 的最大值在 $y=n/\alpha$，等于 $c^{-n/\alpha}(n/(\alpha e))^{n/\alpha}$。又 $\log(n!)\ge\int_1^n\log t\,dt\ge n\log n-n$，故 $(n/e)^n\le n!$。合并得到

$$
|F_\alpha^{(n)}(x)|\le \bigl[\eta^{-1}(c\alpha)^{-1/\alpha}\bigr]^n(n!)^{1+1/\alpha}.
$$

这在正实轴上成立，负侧与接缝处各阶导数为零。$n=0$ 时 $|F_\alpha|\le1$，故有全实轴上的一致导数界。$\square$

## 1.3 从平坦性反推出最小阶

较低 Gevrey 阶的导数上界更强。对在零处平坦的函数，这些上界可以作用到任意阶 Taylor 余项上，从而限制函数在接缝右侧的实际衰减。

**引理 1.3（平坦函数的衰减约束）。** 设 $f$ 在包含 $0$ 的开区间上属于 $G^s$，在 $0$ 平坦。若 $s=1$，则 $f$ 在 $0$ 的某个邻域内恒零。若 $s>1$，则存在 $C,c,\delta>0$，使

$$
|f(x)|\le C\exp(-c |x|^{-1/(s-1)})\qquad(0<|x|<\delta).
$$

**证明。** 取 $0$ 附近一个紧子区间及其中的导数界 $C_0 A^n(n!)^s$。对任意 $n\ge1$，平坦性使 Taylor 多项式各项均为零，余项给出 $|f(x)|\le C_0(A|x|)^n(n!)^{s-1}$。当 $s=1$ 且 $A|x|<1$ 时直接令 $n\to\infty$。当 $s>1$ 时，利用 $n!\le n^n$。对 $|x|$ 足够小，取 $n=\lfloor(2A|x|)^{-1/(s-1)}\rfloor\ge1$，则 $A|x|n^{s-1}\le1/2$，所以 $|f(x)|\le C_0 2^{-n}$。再由 $n\ge\tfrac12(2A|x|)^{-1/(s-1)}$，得到所述指数界。$\square$

**推论 1.4（精确 Gevrey 阶）。** 在 $0$ 的任一开邻域上，$F_\alpha$ 的最小 Gevrey 阶是 $1+1/\alpha$。

**证明。** 定理 1.2 给出该阶的上界。若 $F_\alpha$ 属于阶 $1$，引理 1.3 迫使它在零点附近恒零，与正侧 $F_\alpha>0$ 矛盾。若它属于 $1<s<1+1/\alpha$，令 $\beta=1/(s-1)>\alpha$，则对充分小的 $x>0$ 有 $e^{-x^{-\alpha}}\le C e^{-c x^{-\beta}}$。取对数得到 $c x^{-\beta}-x^{-\alpha}\le\log C$，左侧却随 $x\downarrow0$ 趋于正无穷，矛盾。$\square$

例如 $e^{-1/x}$ 的零延拓精确属于阶二，$e^{-1/x^2}$ 的零延拓精确属于阶 $3/2$。后者在接缝正侧衰减更快，也确实落入导数要求更严格的较小阶。

## 1.4 从一侧接缝得到紧支撑函数

若 $f,g\in G^s(I)$，则 $fg\in G^s(I)$。在同一个紧子区间上取导数界 $C_f A^k(k!)^s$ 与 $C_g B^k(k!)^s$，Leibniz 公式给出

$$
|(fg)^{(n)}(x)|\le C_f C_g(n!)^s\sum_{k=0}^n\binom nk^{1-s}A^k B^{n-k}
\le C_f C_g(n!)^s(A+B)^n.
$$

末步用到 $s\ge1$。平移与反射只改变估计所用的紧子区间，保持相同 Gevrey 阶。因而 $x\mapsto F_\alpha(x)F_\alpha(1-x)$ 是 $G^{1+1/\alpha}(\mathbb R)$ 中的非零紧支撑函数，在 $(0,1)$ 为正，在区间外为零。对阶一的函数，所有导数同时为零的点组成闭集。命题 1.1 表明每一点都能用 Taylor 级数恢复函数，所以这个集合也是开集。由实轴的连通性，阶一函数在一个点平坦便在全轴消失。下一章把阶乘幂换成一般权重，判断允许紧支撑的条件。

## 习题

<div data-mb-exercise="gevrey-01-analytic-factorials">

**1.1　把 Taylor 系数换成导数界。** 对 $f(x)=1/(1-x)$，$|x|<1$，求 $f^{(n)}$，并对 $[-r,r]$（$0<r<1$）写出显式的阶一估计常数 $C,A$。

</div>

<div data-mb-exercise="gevrey-01-flat-composition">

**1.2　实变量幂改变平坦阶。** 求 $F_{1/2}$ 在原点的精确 Gevrey 阶，再求 $x\mapsto F_{1/2}(x^4)$ 在原点的精确阶。

</div>

<div data-mb-exercise="gevrey-01-affine-rescale">

**1.3　移动和缩放接缝。** 设 $\tau>0$、$b\in\mathbb R$。证明 $x\mapsto F_\alpha(\tau(x-b))$ 在 $b$ 的精确 Gevrey 阶仍为 $1+1/\alpha$，并写出导数上界常数怎样缩放。

</div>

<div data-mb-exercise="gevrey-01-compact-exact-order">

**1.4　把两个接缝接到一起。** 设 $G(x)=F_\alpha(x)F_\alpha(1-x)$。证明 $G$ 的支撑为 $[0,1]$。利用正侧 $F_\alpha(1-x)$ 的下界，证明 $G$ 在零点的精确 Gevrey 阶仍为 $1+1/\alpha$。

</div>

<div data-mb-exercise="gevrey-01-derivative-stability">

**1.5　再求一次导数。** 证明若 $f\in G^s(I)$，则 $f'\in G^s(I)$。从一组给定的紧区间估计常数 $C,A$ 出发，写出 $f'$ 的一组可用常数。

</div>
