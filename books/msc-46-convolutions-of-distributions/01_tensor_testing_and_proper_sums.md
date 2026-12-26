# 第一章　两个分布如何共享同一个有限测试窗口

两个单位冲激分布分别位于 $a$ 和 $b$ 时，卷积应把它们放在 $a+b$。于是对一个紧支撑函数 $\varphi$，自然想让第一个分布读取横坐标、第二个读取纵坐标，最后读取 $\varphi(x+y)$。困难在于，$x+y$ 落在一个有限区间内，并不意味着 $x,y$ 都落在有限区间内。比如 $(n,-n)$ 会不断逃远，却总被同一个输出窗口看见。判断哪些距离在当前测试中真正相关，是构造卷积所需的条件。

## 先在矩形窗口内分别读取两个变量

实值测试函数空间记为 $\mathcal D(\mathbb R^d)=C_c^\infty(\mathbb R^d)$；本文的分布是其上的实线性泛函，在支撑落入任意固定紧集 $K$ 的测试上，绝对值受 $C\max_{|\alpha|\le m}\|\partial^\alpha\varphi\|_\infty$ 控制，其中 $C,m$ 可依 $K$ 而变。记 $T[\varphi]$ 为配对。支撑 $\operatorname{supp}T$ 是分布局部不恒零的闭集。若测试函数支撑与 $\operatorname{supp}T$ 不交，配对为零：将测试函数用有限个落在局部零区的光滑截断分开，各项均为零。此处有限分解可用有限子覆盖中的非负光滑凸起，使和在测试支撑的邻域处正，再按这个和归一化。

对 $T,S\in\mathcal D'(\mathbb R)$，令
$$
(T\otimes S)[\psi]=T\big[x\longmapsto S[y\longmapsto\psi(x,y)]\big],
\qquad \psi\in\mathcal D(\mathbb R^2).
$$
设 $\psi$ 的支撑在矩形 $K_1\times K_2$ 内。差商在 $K_2$ 上连同任意固定有限阶的 $y$ 导数一致收敛到对应的 $x$ 导数；这由 $\psi$ 的更高阶偏导连续性和一维差商的积分公式给出。应用 $S$ 在 $K_2$ 上的有限阶估计，内层读数是支撑落在 $K_1$ 的光滑函数，且可在读数前对 $x$ 求导。因此定义合法。分别取 $T,S$ 在两窗口的阶 $m,n$，便有
$$
|(T\otimes S)[\psi]|\le C_T C_S
   \max_{i\le m,\ j\le n}\|\partial_x^i\partial_y^j\psi\|_\infty.
$$
每个紧集都装入一个矩形，故这个配对又是二维分布。

**命题 1.1（交换读数与支撑）。** 交换上述两个迭代读数的次序，结果不变。并且 $\operatorname{supp}(T\otimes S)\subseteq\operatorname{supp}T\times\operatorname{supp}S$。

**证明。** 对形如 $p(x)q(y)$ 的测试，两个次序都给 $T[p]S[q]$。要把等式推到一般测试，在每个变量取同一紧支撑、总积分为一的非负平滑核 $\rho_\varepsilon$，其支撑缩在 $[-\varepsilon,\varepsilon]$ 内。函数
$$
\int_{\mathbb R^2}\psi(u,v)\rho_\varepsilon(x-u)\rho_\varepsilon(y-v)\,du\,dv
$$
支撑落在扩大后的同一个紧矩形内（取 $\varepsilon\le1$）。对固定 $\varepsilon$，它及任意指定有限阶偏导可一致地用积分的 Riemann 和逼近：$(u,v)$ 落在固定紧矩形，连续的被积函数及指定偏导在相关的紧参数集上一致连续，矩形外全为零。每个 Riemann 和是有限个分离变量项的和。然后令 $\varepsilon\downarrow0$，将偏导移到 $\psi$ 后，积分与 $\partial^\alpha\psi$ 的差由其在尺度 $\sqrt2\varepsilon$ 上的连续模控制。因此两种次序都由同一批分离变量项逼近，利用矩形估计得到等式。

若 $\psi$ 的支撑避开 $\operatorname{supp}T\times\operatorname{supp}S$，用有限个有界开矩形覆盖其支撑，并使每个矩形至少有一个方向避开相应支撑。仍用有限个光滑截断将 $\psi$ 分开；若矩形的纵向避开 $\operatorname{supp}S$，先读 $S$ 即为零。若横向避开 $\operatorname{supp}T$，内层读数支撑也避开 $\operatorname{supp}T$，故外层为零。于是配对为零，得到所求包含。$\square$

## 加法只需要读到实际支撑

令 $F=\operatorname{supp}T$、$G=\operatorname{supp}S$。称加法在 $F\times G$ 上为**真映射**，若对每个紧集 $K\subset\mathbb R$，
$$
C_K=\{(x,y)\in F\times G:x+y\in K\}
$$
都是紧集。这在 $F,G$ 中有一个紧集时成立：若 $F$ 紧，配对窗口落在 $F\times(K-F)$ 中；若 $G$ 紧，交换角色即可。在两者都下有界时也成立：若 $x\ge a,\ y\ge b$ 且 $x+y\le M$，则 $x\le M-b,\ y\le M-a$。这些包含结合 $C_K$ 为闭集给出紧性。零分布的空支撑不造成例外。

在这一条件下，对支撑落入 $K$ 的 $\varphi$，选二维测试函数 $\chi$ 在 $C_K$ 的一个邻域恒等于 $1$，定义
$$
(T*S)[\varphi]=(T\otimes S)[(x,y)\longmapsto\chi(x,y)\varphi(x+y)].
$$
$C_K$ 为空时可选 $\chi=0$。对两种截断，其差乘 $\varphi(x+y)$ 后在 $F\times G$ 的每一点附近为零：在 $x+y\in K$ 处截断相同，其余地方 $\varphi(x+y)$ 局部为零。由命题 1.1 得配对相同。对两个测试用同一个包含各支撑的 $K$，可见定义是线性的。固定 $K$ 及 $\chi$，矩形估计和乘积求导给出该配对所需的有限阶界；故它是一个分布。

**命题 1.2（和集、交换与单位）。** 当加法在 $F\times G$ 上为真映射时，$F+G$ 闭，$\operatorname{supp}(T*S)\subseteq F+G$，且 $T*S=S*T$。以 $\delta_a[\varphi]=\varphi(a)$ 定义点冲激，则 $(\delta_a*T)[\varphi]=T[\varphi(\,\cdot+a)]$，特别是 $\delta_0*T=T$。

**证明。** 若 $x_j+y_j\in F+G$ 收敛到 $s$，把这些和放入一个固定紧区间，$C_K$ 的紧性允许选出 $(x_j,y_j)$ 的收敛子列，因此 $s\in F+G$。若 $\varphi$ 的支撑不交 $F+G$，可以选空窗口的截断零，配对也为零。交换 $(x,y)$ 的坐标会交换两个支撑并保留和，命题 1.1 给出交换性。对于 $\delta_a$，迭代式变成 $T[y\mapsto\chi(a,y)\varphi(a+y)]$。被减掉的 $(1-\chi(a,y))\varphi(a+y)$ 在 $\operatorname{supp}T$ 的每一点附近为零，故截断不改变 $T$ 的读数。$\square$

对比不满足条件的例子：两个常数 $1$ 都当作分布时，若 $0\le\varphi$ 且 $\int\varphi>0$，截断不能仅凭有限输出窗一次确定。若将横、纵变量截在 $[-R,R]$，普通长方形积分经 $t=x+y$ 变为 $\int\varphi(t)(2R-|t|)_+\,dt$，随 $R\to\infty$ 发散。用非负的平滑截断（在方形上等于一）所得读数不小于它。这说明在该例中截断极限也不提供这个卷积；并不是输出函数 $\varphi$ 的支撑取得不够小。

## 求导不会扩大需要读的窗口

用 $DT[\varphi]=-T[\varphi']$ 表示分布导数。因为测试区中 $T$ 为零时它对该区内导数也为零，$\operatorname{supp}DT\subseteq F$。取同一截断计算 $(DT)*S$，先在横坐标求导有两项：一项是 $\chi\varphi'(x+y)$，另一项是 $(\partial_x\chi)\varphi(x+y)$。后者在 $F\times G$ 的每一点附近为零，因此不贡献。用同样的纵坐标计算得到
$$
D(T*S)=(DT)*S=T*(DS).
$$
这样既说明三项全部有定义，也定位了为何截断的导数没有留下边界项。把这个恒等式应用于一个已知响应核，就能把核的微分方程传给带任意分布输入的解。

## 习题

<div data-mb-exercise="distribution-convolution-delta-derivative">

**1.1** 令 $\delta_b'[\varphi]=-\varphi'(b)$。计算 $(\delta_a\otimes\delta_b')[\psi]$，并求 $\delta_a*\delta_b'$。

</div>

<div data-mb-exercise="distribution-convolution-positive-combs">

**1.2** 设 $T=S=\sum_{n=0}^\infty\delta_n$（在每个测试窗口只读有限项）。验证卷积有定义，求每个非负整数点的冲激系数。

</div>

<div data-mb-exercise="distribution-convolution-sparse-proper">

**1.3** 设 $F=\{2^j:j\ge0\}$、$G=\{-3\cdot2^k:k\ge0\}$。证明加法在 $F\times G$ 上是真映射，即使两支撑分别向相反方向无界。提示：固定 $k$，把 $j\le k+1$ 和 $j\ge k+2$ 分开。

</div>

<div data-mb-exercise="distribution-convolution-coordinate-factor">

**1.4** 对分布定义 $xT[\varphi]=T[x\mapsto x\varphi(x)]$，和变量上的乘法类似。证明 $t(T*S)=(xT)*S+T*(yS)$；其中右边的 $x,y$ 都是对应输入变量的一维坐标。

</div>

<div data-mb-exercise="distribution-convolution-opposite-combs">

**1.5** 令 $T_N=\sum_{n=0}^N\delta_n$、$S_N=\sum_{n=0}^N\delta_{-n}$。证明两列各自逐测试收敛，但是 $T_N*S_N$ 不逐测试收敛，给出一个能看出失败的紧支撑测试函数。

</div>
