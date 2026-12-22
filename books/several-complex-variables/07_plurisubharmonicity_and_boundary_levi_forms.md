# 第七章　沿复直线量弯曲：多重次调和与 Levi 形式

实凸域的边界可用实超平面支持，但许多多复变现象只看某些方向：一次让 $z$ 沿 $v$ 移动，另一次沿 $iv$ 移动，将这两个实方向作为同一张复平面来测量。这个做法把圆盘上的次调和函数推广到多复变，也给边界一个独立于定义函数的读数。读数严格为正时，可以构造一个在此边界点取峰值的局部全纯函数；在一个反向弯曲的模型里，却能用 Hartogs 积分迫使所有全纯函数跨过去。

## 7.1 每张复直线上的 Laplace 算子

记 $z_j=x_j+iy_j$，定义 $\partial_{z_j}=\tfrac12(\partial_{x_j}-i\partial_{y_j})$、$\partial_{\bar z_j}=\tfrac12(\partial_{x_j}+i\partial_{y_j})$。

**定义 7.1（多重次调和与 Levi 形式）。** 对开集 $D$ 上的实值 $C^2$ 函数 $u$，若它在每条复仿射直线上的限制是次调和的，称 $u$ **多重次调和**。这个光滑情形中的次调和指平面 Laplace 算子非负。定义
$$
\mathcal L_u(p;v)=\sum_{j,k=1}^n u_{z_j\bar z_k}(p)\,v_j\overline{v_k},
\qquad v\in\mathbb C^n.
$$
由于 $u$ 为实值且二阶偏导可交换，这是实值 Hermitian 二次型。

**命题 7.2（复 Hessian 判据与拉回）。** $u$ 多重次调和当且仅当每个 $\mathcal L_u(p;\cdot)$ 为半正定。若 $F:E\to D$ 全纯，$u$ 为 $C^2$，则
$$
\mathcal L_{u\circ F}(p;v)=\mathcal L_u(F(p);dF_pv).
\tag{7.1}
$$
因此多重次调和在全纯拉回下保留。若对每个 $p$，$\mathcal L_u(p;\cdot)$ 都正定，称 $u$ 严格多重次调和。

**证明。** 令 $\zeta=t+is$，考察 $g(\zeta)=u(p+\zeta v)$。由于 $p+\zeta v$ 全纯，$\partial_\zeta$ 只击中 $z_j$，$\partial_{\bar\zeta}$ 只击中 $\bar z_k$。链式法则得
$$
\tfrac14\Delta_{\zeta}g(0)=\partial_\zeta\partial_{\bar\zeta}g(0)=\mathcal L_u(p;v).
$$
让 $p,v$ 遍历全部复直线上的点和方向，即得判据。将直线参数 $p+\zeta v$ 换成 $F(p+\zeta v)$，求混合导数时，$\partial_{\bar\zeta}$ 不会作用到全纯的 $F'_j$；剩下的正是 (7.1)。若 $F$ 是局部双全纯映射，$dF_p$ 可逆，因此正定与半正定都保持。

**例 7.3（常见函数如何判定）。** $u(z)=\|z\|^2$ 的 Levi 形式是 $\|v\|^2$，故严格多重次调和；$u=\Re f$（$f$ 全纯）的混合导数全部为零。更一般地，设 $f_j$ 都全纯、$\epsilon>0$，令 $S=\epsilon+\sum_j|f_j|^2$，则链式法则给
$$
\mathcal L_{\log S}(p;v)=
\frac{S(p)\sum_j|df_{j,p}(v)|^2-
\bigl|\sum_j\overline{f_j(p)}\,df_{j,p}(v)\bigr|^2}{S(p)^2}\ge0.
$$
最后一步是 Cauchy–Schwarz；因此 $\log S$ 多重次调和。这些公式只检验复直线上的两个实方向之和，不等于说 $u$ 作为实函数的整个 Hessian 半正定。

## 7.2 边界上只比较复切方向

设 $p\in\partial D$，在 $p$ 附近存在实值 $C^2$ 定义函数 $\rho$，使 $D=\{\rho<0\}$、$\partial D=\{\rho=0\}$，且在边界上 $d\rho\ne0$。在 $p$ 处，复切向量满足
$$
\partial\rho_p(v):=\sum_j\rho_{z_j}(p)v_j=0.
$$
因为 $\rho$ 为实值，这恰当且仅当把 $v$ 和 $iv$ 看作实向量，它们都切于边界：对应的实方向导数分别是 $2\Re\partial\rho_p(v)$ 与 $2\Re(i\partial\rho_p(v))$。

**命题 7.4（边界的 Levi 形式与定义函数无关）。** 若 $\rho,\widetilde\rho$ 是同一个域在 $p$ 附近的两套定义函数，且内部都规定为负，则二者给出同一个复切空间。它们的 Levi 形式在该空间上相差一个正的倍数。故可定义：其限制半正定时称 $p$ **Levi 拟凸**，正定时称 $p$ **强拟凸**。

**证明。** 用实局部坐标把最后一个坐标取成 $\rho$，这是由 $d\rho(p)\ne0$ 和逆函数定理保证的。在这些坐标里，$\widetilde\rho(x',t)$ 在 $t=0$ 为零，因而
$$
\widetilde\rho(x',t)=t g(x',t),\qquad
g(x',t)=\int_0^1\partial_t\widetilde\rho(x',s t)\,ds .
$$
这里 $g$ 为 $C^1$；在 $p$ 处它非零（两定义函数都是真正的法向坐标），并且为正（边界内侧两定义函数同为负）。于是 $d\widetilde\rho_p=g(p)d\rho_p$，复切空间相同。

对一个复切向量 $v$，在原来的复坐标中，$\rho(p+\zeta v)=O(|\zeta|^2)$，因为沿这张复直线的两个一阶方向都消失。而 $g(p+\zeta v)=g(p)+o(1)$。所以把 $\widetilde\rho=g\rho$ 限制到这张直线，二阶项只是 $\rho$ 二阶项的 $g(p)$ 倍。由命题 7.2 的二维 Laplace 公式，得 $\mathcal L_{\widetilde\rho}(p;v)=g(p)\mathcal L_\rho(p;v)$。此处只需 $g$ 连续地趋近 $g(p)$，没有对 $C^1$ 的 $g$ 取二阶偏导。

从 (7.1) 也可见，局部双全纯坐标变换将复切方向及其 Levi 正负性一起搬过去。它测量的是复切方向上的二阶几何，而不是将所有实主曲率逐一比较。

## 7.3 强拟凸点有局部峰函数

**定理 7.5（局部峰函数）。** 设 $p$ 是具有 $C^2$ 定义函数的强拟凸边界点。在 $p$ 的某个邻域内，存在一个全纯函数 $F$，使 $F(p)=1$，且在该邻域内的 $\overline D\setminus\{p\}$ 上有 $|F|<1$。此外在 $D$ 的同一局部图幅内，有全纯函数在趋近 $p$ 时无界。

**证明。** 先令 $p=0$。强拟凸只保证复切方向正定；为控制全空间，改用
$$
\rho_K=\rho+K\rho^2,
$$
其中 $K>0$ 足够大。缩小邻域使 $1+K\rho>0$，所以 $\rho_K$ 与 $\rho$ 定义同一域。因 $\rho(0)=0$，
$$
\mathcal L_{\rho_K}(0;v)=\mathcal L_\rho(0;v)+2K|\partial\rho_0(v)|^2 .
$$
选一条辅助向量 $\nu$ 使 $\partial\rho_0(\nu)=1$，把任意向量写成 $v=v_T+\xi\nu$，其中 $v_T$ 复切、$\xi=\partial\rho_0(v)$。切向正定性给 $\mathcal L_\rho(0;v_T)\ge a\|v_T\|^2$，其中 $a>0$。Hermitian 型的混合项和纯法向项的绝对值分别可由 $2C\|v_T\||\xi|$、$C|\xi|^2$ 控制。用
$$
2C\|v_T\||\xi|\le \frac a2\|v_T\|^2+\frac{2C^2}{a}|\xi|^2
$$
吸收混合项，取足够大的 $K$ 后得到 $\mathcal L_{\rho_K}(0;v)>0$ 对一切 $v\ne0$。若复切空间是零空间，同一估计只剩法向项，也成立。

将改过的定义函数仍记为 $\rho$。实二阶 Taylor 展开写成
$$
\rho(z)=2\Re P(z)+\mathcal L_\rho(0;z)+o(\|z\|^2),\qquad
P(z)=\sum_j\rho_{z_j}(0)z_j+
\frac12\sum_{j,k}\rho_{z_jz_k}(0)z_jz_k .
$$
$P$ 是全纯多项式，$P(0)=0$。因中间的 Levi 型在全空间正定，可缩小邻域，使它和余项之和至少为 $c\|z\|^2$，其中 $c>0$。在 $\overline D$ 上 $\rho(z)\le0$，故非零点有 $2\Re P(z)\le-c\|z\|^2<0$。于是 $F=e^{P}$ 满足所写峰值性质；$1/P$ 在域内同一小邻域全纯，且趋近 $p$ 时模长趋于无穷。这是一个**局部**结论，不把 $1/P$ 当成已经在整个 $D$ 上定义的函数。

## 7.4 一个符号反过来的模型

**例 7.6（弯曲方向反转，延拓被迫发生）。** 在 $\mathbb C^2$ 中，取
$$
D_+=\{(z,w):\Re w+|z|^2<0\},\qquad
D_-=\{(z,w):\Re w-|z|^2<0\}.
$$
两域在原点的复切方向都是 $v_w=0$。对非零复切方向，$D_+$ 的 Levi 形式为 $|v_z|^2>0$，$D_-$ 的为 $-|v_z|^2<0$。在 $D_+$ 上，$1/w$ 是一个在原点不可延拓的全纯函数；在 $D_-$ 上，每个全纯函数都可以延拓到原点的某个邻域。

**证明。** 两种 Levi 读数直接由 $\Re w$ 的混合导数为零、$|z|^2$ 的混合导数为一得出。因为 $D_+$ 内 $\Re w<0$，$w$ 不为零；沿 $(0,-t)$、$t\downarrow0$ 时 $1/w$ 无界。

对 $D_-$，取 $r>0$ 与 $0<s<r^2$。若 $|\zeta|=r, |w|<s$，则 $(\zeta,w)\in D_-$。给 $f\in\mathcal O(D_-)$，令
$$
F(z,w)=\frac1{2\pi i}\int_{|\zeta|=r}\frac{f(\zeta,w)}{\zeta-z}\,d\zeta,\qquad |z|<r,\quad |w|<s.
$$
按第五章命题 5.2 的参数全纯性（交换变量并缩放圆盘），$F$ 在这个双圆盘上全纯。若 $\Re w<0$，整个闭 $z$ 圆盘都在 $D_-$，一变量 Cauchy 公式给 $F=f$。双圆盘与 $D_-$ 的交集连通：保持 $z$，把 $w$ 沿直线移到 $-s/2$，实部始终小于 $|z|^2$；然后在这个负实部上移动 $z$。由恒等原理，$F$ 在整个交集上等于 $f$。故 $F$ 是真实的局部延拓。

这个例子与定理 7.5 给出了两种可逐步检验的局部机制。更一般的 Levi 问题是从合适的拟凸性得到全局全纯域性质；这里没有证明它，也不从单点的一个半正定型推出全域结论。进一步可读 [Lebl 的多复变讲义中有关 Levi 形式和多重次调和的章节](https://www.jirka.org/scv/scv.pdf#page=75)。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 计算 $u(z)=\log(1+\|z\|^2)$ 的 Levi 形式，证明它严格多重次调和。对 $z\ne0$，分别给出平行于 $z$ 与 Hermitian 正交于 $z$ 的单位方向的读数。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 设 $D=\{(z,w):|z|^2+|w|^4<1\}$。证明其边界光滑，处处 Levi 拟凸，并指出哪些边界点不是强拟凸的。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 证明具有 $C^2$ 边界的实凸域在每个边界点处 Levi 拟凸。可先在实坐标中把边界写成凸函数的图，并说明实 Hessian 对沿复直线的 Laplace 算子给出什么符号。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 在原点附近取 $\rho(z,w)=|z|^2+2\Re w-\alpha|w|^2$，其中 $\alpha>0$，并取负值侧。计算复切方向和整个复空间的 Levi 形式，判断原点是否强拟凸。再对 $\rho+K\rho^2$ 选出使全部方向正定的 $K$，写下定理 7.5 中的全纯多项式 $P$。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 对整数 $m\ge2$，令 $D_m=\{(z,w):\Re w<|z|^{2m}\}$。证明原点的边界 Levi 形式在复切空间上为零，而 $D_m$ 上每个全纯函数仍能越过原点。解释这个结果为何不与定理 7.5 矛盾。

</div>
