# 从对角线附近得到切微丛

在平面上，给定起点 $x$ 和附近的点 $y$，就可以用位移 $y-x$ 来表示 $y$。在一张拓扑流形的图里也可以做同样的减法。两张图可能给出很不一样的位移，但 $y=x$ 在每一张图里都给出零。要利用这个共同点，需要一种只记录零位移附近结构的丛。零位移对应点对空间中的对角线 $(x,x)$。

## 零截面附近的局部乘积

**定义 1.1（微丛）。** 设 $B,E$ 为 Hausdorff 空间，$n$ 为非负整数。秩为 $n$ 的微丛是数据 $\xi=(B,E,i,j)$，其中 $B$ 是底空间，$E$ 是总空间，$i:B\to E$ 和 $j:E\to B$ 连续且 $j\circ i=\operatorname{id}_B$。对每个 $b\in B$，要求存在 $b$ 的开邻域 $U\subset B$、包含 $i(U)$ 的开集 $V\subset j^{-1}(U)$，以及同胚 $\theta:V\to W$。这里 $W\subset U\times\mathbb R^n$ 是包含 $U\times\{0\}$ 的开集，并且

$$
 \theta(i(u))=(u,0)\quad(u\in U),\qquad \pi_1\circ\theta=j|_V,
$$

其中 $\pi_1$ 是到 $U$ 的投影。称 $i$ 为零截面。它是拓扑嵌入，因为连续的 $j|_{i(B)}$ 是 $i$ 到其像的逆。$\mathbb R^0$ 约定为单点，秩零时上述图册使零截面的像在 $E$ 中开。

也可以把局部模型写成整个乘积 $U_0\times\mathbb R^n$。对 $b\in U$，利用 $W$ 在 $(b,0)$ 处开，选 $b$ 的开邻域 $U_0\subset U$ 和 $r>0$，使 $U_0\times B_r(0)\subset W$。在它的原像上用同胚 $v\mapsto v/(r-\lVert v\rVert)$ 把开球 $B_r(0)$ 展到 $\mathbb R^n$，逆为 $w\mapsto rw/(1+\lVert w\rVert)$。两个映射都固定零，这样保留了投影和零截面。在 $n=0$ 时它们都是单点上的恒等映射。

例如，总空间 $B\times\mathbb R^n$、截面 $b\mapsto(b,0)$、第一投影给出平凡微丛。若 $O\subset E$ 是包含 $i(B)$ 的任意开集，把 $E$ 换成 $O$ 并限制 $j$ 仍得一个微丛。确实，原局部模型的定义域换成 $V\cap O$ 后，像 $\theta(V\cap O)$ 仍开且包含 $U\times\{0\}$。这个限制操作使我们可以比较大小不同的零截面邻域。

**定义 1.2（同构芽）。** 对微丛 $\xi=(B,E,i,j)$、$\xi'=(B',E',i',j')$ 和底空间同胚 $f:B\to B'$，一个覆盖 $f$ 的同构的代表是同胚 $H:O\to O'$，其中 $O\subset E$、$O'\subset E'$ 分别是整个零截面像的开邻域，且

$$
 H\circ i=i'\circ f,\qquad j'\circ H=f\circ j|_O.
$$

若两个代表在某个共同的零截面开邻域上逐点相同，就认为它们表示同一个芽。这是等价关系，传递性用两次相等成立的开邻域的交。逆同胚给出覆盖 $f^{-1}$ 的逆芽。若 $H$ 的像为 $O'$，下一代表 $K$ 的定义域为 $A\subset E'$，就在 $H^{-1}(O'\cap A)$ 上取 $K\circ H$。该定义域含原零截面，且复合的像开并含目标零截面。若更换两个代表，先缩到第一对相等处，再取第二对相等处的原像，两个复合便相同。对逆代表，只需取两个原代表相等的开邻域的像。因而复合与逆都只依赖芽。底空间相同且 $f=\operatorname{id}_B$ 时，这就是底空间上的微丛同构。

## 对角线的坐标差

现在令 $M$ 为 $n$ 维拓扑流形，取 Hausdorff、第二可数且无边界的约定。对角截面 $\Delta_M:M\to M\times M$ 由 $x\mapsto(x,x)$ 给出。第一投影 $\pi_1:M\times M\to M$ 把一对点送回起点。在一张图内，只要把第二点改写成相对于第一点的坐标差，就能同时把投影和截面化成定义 1.1 的形式。

**命题 1.3（切微丛）。** 四元组 $\tau_\mu M=(M,M\times M,\Delta_M,\pi_1)$ 是秩 $n$ 的微丛。

**证明。** 第一投影复合对角映射为恒等。设 $\varphi:U\to A\subset\mathbb R^n$ 是一张坐标图，$A$ 开。定义

$$
 \begin{aligned}
 D_\varphi&=\{(x,v)\in U\times\mathbb R^n:\varphi(x)+v\in A\},\\
 \Theta_\varphi:U\times U&\longrightarrow D_\varphi,\\
 (x,y)&\longmapsto (x,\varphi(y)-\varphi(x)).
 \end{aligned}
$$

加法和 $\varphi$ 连续，故 $D_\varphi$ 开。它包含 $U\times\{0\}$。连续映射 $(x,v)\mapsto (x,\varphi^{-1}(\varphi(x)+v))$ 在 $D_\varphi$ 上有定义。代入两式，相加与相减互消，故它是 $\Theta_\varphi$ 的逆。第一坐标保持为 $x$，且 $\Theta_\varphi(x,x)=(x,0)$。坐标图覆盖 $M$，所以每一点都有所需局部模型。$\square$

在另一图 $\psi:U'\to A'\subset\mathbb R^n$ 中，先在重叠部分 $U\cap U'$ 上考虑同一对点。写 $a=\varphi(x)$，$v=\varphi(y)-\varphi(x)$，并令 $h=\psi\circ\varphi^{-1}$，其定义域为 $\varphi(U\cap U')$。图间转换为

$$
 (a,v)\longmapsto \bigl(h(a),h(a+v)-h(a)\bigr),
 \qquad a,a+v\in\varphi(U\cap U').
$$

这是因为 $x$ 的新坐标是 $h(a)$，而 $y$ 的是 $h(a+v)$。用 $h^{-1}$ 的同一公式可以换回去。三张图公共部分内，若下一换图为 $g$，则新起点是 $g(h(a))$，新位移是 $g(h(a+v))-g(h(a))$，与直接用 $g\circ h$ 相同。因此这些局部模型正好描述同一个 $M\times M$ 上的数据。

**例 1.4（指数坐标中的位移）。** 在 $M=\mathbb R$ 上取坐标 $\varphi(x)=x$ 和 $\psi(x)=e^x$。第一张图中的 $(a,v)$ 变为第二张图中的 $(b,w)=(e^a,e^a(e^v-1))$。它的像恰是 $b>0$ 且 $w>-b$，因为此时可取 $a=\log b$、$v=\log(1+w/b)$。固定底点后，比较一次位移 $2v$ 与两次同样的位移 $v$。新坐标中的差为

$$
 b(e^{2v}-1)-2b(e^v-1)=b(e^v-1)^2.
$$

它对任意非零 $v$ 为正，因此即使缩到零附近，新位移对 $v$ 也不满足线性加法。微丛的局部乘积自带零截面，允许这样的换图。

## 同胚怎样搬运切微丛

**命题 1.5。** 同维拓扑流形之间的同胚 $f:M\to N$ 诱导覆盖 $f$ 的切微丛同构芽。恒等同胚诱导恒等芽，两个同胚的复合诱导相应芽的复合。

**证明。** 取总空间同胚 $f\times f:M\times M\to N\times N$，其逆为 $f^{-1}\times f^{-1}$。它把 $(x,x)$ 送到 $(f(x),f(x))$，而第一投影给 $f(x)$，所以满足定义 1.2 的两个等式。恒等与复合的断言在代表上成立，因为 $\operatorname{id}_M\times\operatorname{id}_M$ 就是恒等，且 $(g\times g)\circ(f\times f)=(g\circ f)\times(g\circ f)$。取芽保留这些等式。$\square$

这个同构只使用点对的搬运。若 $M$ 另有光滑结构，可以尝试把点对的第二点改由一个小切向量给出。换图公式也给出了可比较的量，位移在零处的导数正是切向量的换图矩阵。

**延伸阅读。** 微丛的原始文献为 Milnor 的 *Microbundles: Part I*。本章关于邻域代表与芽的约定也可与 Hobohm 讲义第 1.1 节的定义 1.2、1.6 与命题 1.7 对照。[Milnor，*Topology* 3，增刊 1，第 53–80 页](https://doi.org/10.1016/0040-9383(64)90005-9) [Hobohm，*Homotopy Invariance for Microbundles*，第 1.1 节](https://www.maths.gla.ac.uk/~mpowell/cara-microbundles.pdf#page=1)

## 练习

<div data-mb-exercise="tmb01-interval-chart">

**1.1。** 对 $M=(0,1)$ 用恒等坐标，写出 $\Theta_\varphi$ 的像和逆。找出包含对角线的一个局部模型，要求在整个开区间上显式地给出每个底点所取的对称位移范围。解释为何同一正半径不能用遍整个区间。

</div>

<div data-mb-exercise="tmb01-ignore-distant-component">

**1.2。** 取单点底空间，分别以 $\mathbb R$ 和 $\mathbb R\sqcup S^1$ 为总空间，两者都取实数部分的 $0$ 为零截面。给出微丛同构的一个代表，并说明两总空间不存在同胚。

</div>

<div data-mb-exercise="tmb01-three-charts">

**1.3。** 在实线上取三张图 $x$、$e^x$、$e^{2x}$。写出后两张图间的位移变换。计算从第一张经第二张换到第三张的结果，与直接换图核对。

</div>

<div data-mb-exercise="tmb01-cubic-homeomorphism">

**1.4。** 令 $f:\mathbb R\to\mathbb R$ 为 $f(x)=x^3$。计算 $f\times f$ 在两侧都取恒等坐标时的位移表达式。说明底点为零的那一纤维上，所得芽有连续逆，且这个逆在零处不可微。

</div>

<div data-mb-exercise="tmb01-boundary-obstruction">

**1.5。** 令 $M=[0,\infty)$，仍取 $(M,M\times M,\Delta_M,\pi_1)$。假设它在底点 $0$ 附近有秩一微丛图，限制到该点的纤维，再比较从纤维邻域中删去零点前后的连通性，导出矛盾。

</div>
