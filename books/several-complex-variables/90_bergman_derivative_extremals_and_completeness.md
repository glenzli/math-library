# 第九十章　Bergman 导数极值与有界凸域的完备性

Bergman 核通过平方可积全纯函数的取值最大化来表达域的几何。第十三章已经从核的对数 Hessian 得到正定度量；如果再给全纯函数添加一个在测量中心取零的条件，就能把这一度量改写成导数的最大化问题。这个改写揭示了它与 Carathéodory 距离的关系，使我们不用计算整个域的重现核，也能证明某些域上的度量完备。与此同时，Hartogs 延拓会让有些人为删去的边界对 Bergman 核不可见。

## 90.1　取值为零的子空间

设 $D\subset\mathbb C^n$ 为有界域，$A^2(D)$ 为平方可积全纯函数的 Hilbert 空间。记其范数为 $\|h\|_2$、核为 $K_D$，并依第十三章将
$$
    g_{D,z}(v)=\partial_{\bar s}\partial_s
               \log K_D(z+sv,z+sv)\big|_{s=0}
$$
称为 Bergman Hermitian 平方范数。令
$$
 \begin{aligned}
 I_0(z)&=\sup_{\|h\|_2\le1}|h(z)|^2,\\
 I_1(z;v)&=\sup_{\|h\|_2\le1,\ h(z)=0}|\partial_v h(z)|^2 .
 \end{aligned}
\tag{90.1}
$$
这里 $\partial_v h(z)=\frac{d}{ds}h(z+sv)|_{s=0}$。两种泛函有界（取值估计和 Cauchy 公式），其极值由 Hilbert 空间的 Riesz 表示达到。

**命题 90.1。** $I_0(z)=K_D(z,z)>0$，且
$$
                  g_{D,z}(v)=\frac{I_1(z;v)}{I_0(z)}.
\tag{90.2}
$$

**证明。** 第一式由核重现与 Cauchy–Schwarz 不等式得到，并在归一核向量 $K_D(\cdot,z)/\sqrt{K_D(z,z)}$ 处取等。为证明第二式，取 $A^2(D)$ 的一组归一基 $e_j$。记序列 $\xi=(e_j(z))$、$\zeta=(\partial_v e_j(z))$。如第十三章所证，两者属于 $\ell^2$，并且
$$
        g_{D,z}(v)=
             \frac{\|\xi\|^2\|\zeta\|^2-|\langle\zeta,\xi\rangle|^2}
                  {\|\xi\|^4}.
$$
若 $h=\sum_j a_j e_j$，则 $h(z)=\sum_j a_j\xi_j$、$\partial_vh(z)=\sum_j a_j\zeta_j$，系数 $a$ 的范数为 $\|h\|_2$。取 $\ell^2$ 内积对第一变量线性的约定，两个泛函的表示向量分别为 $\bar\xi$ 和 $\bar\zeta$。条件 $h(z)=0$ 就是 $a$ 属于 $\bar\xi$ 的正交补。导数泛函在该子空间上的平方范数等于 $\bar\zeta$ 在这一补空间上的正交投影的平方范数，亦即
$$
           I_1(z;v)=\|\zeta\|^2-
                              |\langle\zeta,\xi\rangle|^2/\|\xi\|^2.
$$
以 $I_0=\|\xi\|^2$ 去除即得 (90.2)。证毕。

## 90.2　Carathéodory 的圆盘测量嵌入 Bergman 范数

任取全纯 $f:D\to\Delta$，先与圆盘自同构复合使 $f(z)=0$，若这条归一化成立，则函数
$$
                   h(w)=f(w)\frac{K_D(w,z)}{\sqrt{K_D(z,z)}}
$$
属于 $A^2(D)$，$\|h\|_2\le1$（因为 $|f|<1$ 且核向量已归一），并且 $h(z)=0$。它的方向导数为 $\partial_vh(z)=\partial_vf(z)\sqrt{K_D(z,z)}$。故 (90.2) 给出 $g_{D,z}(v)\ge|\partial_v f(z)|^2$。对于未经归一的 $F:D\to\Delta$，取 $f=\phi_{F(z)}\circ F$，其中 $\phi_a$ 是第七十六章的圆盘自同构，就得到
$$
     \sqrt{g_{D,z}(v)}
              \ \ge\frac{|\partial_v F(z)|}{1-|F(z)|^2}.
\tag{90.3}
$$
右侧正是把 $v$ 送到圆盘后在 (76.1) 的尺度下的无穷小长度；对所有 $F$ 取上确界，即得 Bergman 范数支配相应的 Carathéodory 范数。

定义 Bergman 路径距离
$$
             b_D(x,y)=\inf_\gamma\int_0^1
                           \sqrt{g_{D,\gamma(t)}(\dot\gamma(t))}\,dt ,
\tag{90.4}
$$
路径在 $D$ 内分段 $C^1$，连接 $x,y$；连通开集的两点可由折线连接，所以距离有限。沿每条路径对 (90.3) 积分，有 $L_g(\gamma)\ge \rho_\Delta(F(x),F(y))$。先取路径下确界再取 $F$ 的上确界，得到
$$
                         b_D(x,y)\ge c_D(x,y).
\tag{90.5}
$$
因此它可分离点。对有界域，(80.5) 中线性圆盘试验已经证明 $c_D(x,y)\ge\|x-y\|/(2M)$，其中 $M>\sup_D\|z\|$。反向局部控制来自 $g$ 的光滑性：每个闭坐标球紧含于 $D$，其上 $\sqrt{g_{D,z}(v)}\le C\|v\|$，取球内线段即可。这证明 $b_D$ 的局部拓扑与原 Euclidean 拓扑一致。

## 90.3　从支撑半平面到完备性

**定理 90.1。** 非空有界凸域 $D$ 的 Bergman 路径距离完备，且从任意固定 $x\in D$ 出发，$b_D(x,z)\to+\infty$ 当 $z$ 趋于任意边界点。

**证明。** 对任意 $p\in\partial D$，第八十章的支撑超平面构造给全纯仿射函数 $F:D\to H$，其中 $H=\{\operatorname{Re}w>0\}$，且 $F(z)\to0$ 当 $z\to p$。对固定 $x\in D$，用 (80.2) 的 $T_{F(x)}$ 得 $\psi=T_{F(x)}\circ F:D\to\Delta$，其中 $\psi(x)=0$，而 $|\psi(z)|\to1$ 当 $z\to p$。由 (90.5) 与 (76.3)，
$$
        b_D(x,z)\ge c_D(x,z)\ge
                  \operatorname{arctanh}|\psi(z)|\longrightarrow+\infty .
$$
若 $\{z_k\}$ 是关于 $b_D$ 的 Cauchy 列，由 (90.5) 及线性试验下界知其 Euclidean Cauchy，故收敛至 $\overline D$ 某点。若极限不在域内，就只能在边界，但边界无穷远会使该列与固定项距离无界，违反 Cauchy 列的有界性。因此极限属于 $D$，由前述局部线段上界即得到 $b_D$ 收敛。证毕。

相比之下，若 $D=\mathbb B^n\setminus\{0\}$（$n\ge2$），Hartogs 延拓将 $D$ 上的全纯函数唯一延拓到全单位球。单点体积为零，故限制 $A^2(\mathbb B^n)\to A^2(D)$ 是满射等距，核以及 Bergman 度量均在 $D$ 上等于球的限制。球度量在原点光滑正定，沿一条短的径向线趋向被删去的原点时仍只有有限长度，所以存在留在 $D$ 内的 Bergman Cauchy 列而没有 $D$ 内极限。因此有界性自身不能保证完备。

## 习题

<div data-mb-exercise="ch90-ex01">

**练习 90.1。** 对 $D=\Delta$、$z=0$，用单项式归一基直接计算 $I_0(0)$ 与 $I_1(0;v)$，验证 (90.2) 给出的 Bergman 平方范数。

</div>

<div data-mb-exercise="ch90-ex02">

**练习 90.2。** 若 $D_1\subset D_2$ 为有界域，证明在 $D_1$ 上 $I_{0,D_1}\ge I_{0,D_2}$、$I_{1,D_1}\ge I_{1,D_2}$。解释为什么不能简单从这两个不等式直接推导 Bergman 度量的序。

</div>

<div data-mb-exercise="ch90-ex03">

**练习 90.3。** 在单位球的原点使用线性圆盘试验，结合 (13.3) 比较 Carathéodory 范数与 Bergman 范数，并给出两者的精确比值。

</div>

<div data-mb-exercise="ch90-ex04">

**练习 90.4。** 在 $\mathbb B^n\setminus\{0\}$（$n\ge2$）中，取 $z_k=e_1/(k+1)$。用 (13.3) 直接估计任意两项间的 Bergman 距离，并证明该列不收敛于穿孔域。

</div>

<div data-mb-exercise="ch90-ex05">

**练习 90.5。** 证明非空有界凸域中，关于 $b_D$ 的有限半径闭球是 Euclidean 紧集。

</div>

[本章习题解答](SOLUTIONS.md#第九十章)
