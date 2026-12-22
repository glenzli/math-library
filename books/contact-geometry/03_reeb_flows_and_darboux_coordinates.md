# 第三章　Reeb 流怎样给出 Darboux 坐标

在前两章的坐标中，接触平面由 $dz-y\,dx=0$ 指定，Reeb 方向恰好是竖直的。现在不先假定有这样的坐标：给定一个一般的接触形式，先找一张被 Reeb 方向穿过的横截面。沿流搬动这张截面时，接触形式不变；真正需要整理的只剩横截面上的一个二形式。这个做法既解释了局部标准形，也让我们看见改动接触形式的大小为何会改动 Reeb 轨道。

## 3.1 一般接触形式的 Reeb 场

设 $M$ 是维数为 $2n+1$ 的光滑流形，$n\ge1$。若光滑一形式 $\alpha$ 满足 $\alpha\wedge(d\alpha)^n$ 处处不为零，就称它为**接触形式**，记 $\xi=\ker\alpha$。当 $n=1$ 且 $M$ 为欧氏开集时，这就是定义 1.1。下文的收缩把向量放在形式的第一个输入，即 $(\iota_X d\alpha)(v)=d\alpha(X,v)$。

**命题 3.1（接触平面上的非退化性与 Reeb 场）。** 接触条件等价于 $\alpha$ 处处非零且 $d\alpha|_\xi$ 在每个点非退化。每个接触形式恰有一个光滑向量场 $R_\alpha$ 满足
$$
\alpha(R_\alpha)=1,\qquad \iota_{R_\alpha}d\alpha=0.
\tag{3.1}
$$

**证明。** 对一个非零的 $\alpha_p$，选择 $T$ 使 $\alpha_p(T)=1$，再取 $\xi_p$ 的一组基 $(e_1,\ldots,e_{2n})$。把 $\alpha\wedge(d\alpha)^n$ 代入 $(T,e_1,\ldots,e_{2n})$，只有 $\alpha$ 作用在 $T$ 的项不消失，得到 $(d\alpha|_{\xi_p})^n(e_1,\ldots,e_{2n})$。在偶数维空间上，一个交替二形式 $\omega$ 的最高次楔幂非零当且仅当 $\omega$ 非退化。若有非零核向量，把它放在基中，所有楔积项都有一个因子看见这个核向量，故最高次幂为零。反过来，非退化时可选 $e,f$ 使 $\omega(e,f)=1$；对任一向量，可以减去 $e,f$ 的适当倍数，使它与这两者关于 $\omega$ 正交。因此 $\operatorname{span}(e,f)$ 与它的辛正交补直和，补上的限制仍非退化（若在补上有核，它也与整个空间正交）。重复得到一组标准成对的基，最高次幂按所选成对基的顺序代入，得到 $n!$。再注意若 $\alpha_p=0$，接触体积当然为零，便得到所称等价性。

给定局部光滑向量场 $T$ 使 $\alpha(T)=1$，寻找 $R_\alpha=T+Y$，其中 $Y\in\xi$。在 $\xi$ 上解
$$
d\alpha(Y,v)=-d\alpha(T,v)\qquad(v\in\xi).
$$
非退化性使解唯一，局部光滑基中的系数矩阵可逆，故解光滑。现在 $d\alpha(R_\alpha,v)=0$ 已对所有 $v\in\xi$ 成立；由于 $T=R_\alpha-Y$，交替性又给 $d\alpha(R_\alpha,T)=0$，于是对整个切空间成立。两个满足 (3.1) 的场之差在 $\xi$ 内，并与 $\xi$ 关于 $d\alpha$ 正交，必为零。局部解由唯一性拼成全局 Reeb 场。

**命题 3.2（Reeb 流保接触形式本身）。** 若 $\phi_t$ 为 $R_\alpha$ 的局部流，则在有定义的地方，$\phi_t^*\alpha=\alpha$，因而也保持 $\xi$ 和 $d\alpha$。

**证明。** 对一形式，Lie 导数的 Cartan 公式为
$$
\mathcal L_X\alpha=\iota_Xd\alpha+d(\alpha(X)).
\tag{3.2}
$$
确实，在一个向量场 $V$ 上，右边展开为 $X(\alpha(V))-V(\alpha(X))-\alpha([X,V])+V(\alpha(X))$，正是 Lie 导数的求值。代入 (3.1) 得 $\mathcal L_{R_\alpha}\alpha=0$。流的复合律和 Lie 导数的定义给 $\tfrac{d}{dt}\phi_t^*\alpha=\phi_t^*(\mathcal L_{R_\alpha}\alpha)=0$；在 $t=0$ 拉回是原形式，因此得到所述恒等式。这里用的是光滑向量场的局部流，不包含完备性的断言。

## 3.2 相同的平面场，不一定有相同的 Reeb 方向

在同一个有余定向的接触平面场上，指定形式 $\alpha$ 还指定了哪一侧为正；另一个同余定向的形式写成 $f\alpha$，其中 $f>0$ 光滑。由乘积法则，
$$
(f\alpha)\wedge[d(f\alpha)]^n=f^{n+1}\alpha\wedge(d\alpha)^n,
$$
因为任何包含 $df\wedge\alpha$ 的项都再与外面的 $\alpha$ 楔积，因而为零。所以缩放不改接触平面场。

**命题 3.3（缩放后的 Reeb 场）。** 对 $\widehat\alpha=f\alpha$，有
$$
R_{\widehat\alpha}=f^{-1}R_\alpha+Z,\qquad
Z\in\xi,\quad d\alpha(Z,v)=f^{-2}df(v)\quad(v\in\xi).
\tag{3.3}
$$
若 $M$ 连通，两个 Reeb 场处处平行当且仅当 $f$ 为常数。

**证明。** 归一化 $\widehat\alpha(R_{\widehat\alpha})=1$ 强迫 $\alpha(R_{\widehat\alpha})=f^{-1}$，故它只能写成 (3.3) 的第一式。若 $v\in\xi$，有
$$
d(f\alpha)(f^{-1}R_\alpha+Z,v)=-f^{-1}df(v)+f d\alpha(Z,v).
$$
置零给出所求条件。由非退化性可唯一解出 $Z$；对于已经解出的向量，$d(f\alpha)$ 还在它自己作为第二个输入时为零，和 $\xi$ 一起覆盖所有方向，故它确是新的 Reeb 场。两场处处平行等价于 $Z=0$，等价于 $df$ 在 $\xi$ 上恒为零。此时写 $df=g\alpha$，$g=df(R_\alpha)$。求外微分并限制于 $\xi$，得 $0=g\,d\alpha|_\xi$，由 $n\ge1$ 与非退化性知 $g=0$。因此 $df=0$，在连通流形上 $f$ 常数。反过来，常数缩放在 (3.3) 中给 $Z=0$。

## 3.3 沿 Reeb 流把形式整理成标准形

**定理 3.4（接触形式的 Darboux 坐标）。** 每个 $p\in M$ 有局部坐标 $(x_1,y_1,\dots,x_n,y_n,z)$，在整个坐标邻域上
$$
\alpha=dz-\sum_{i=1}^n y_i\,dx_i,\qquad R_\alpha=\partial_z .
\tag{3.4}
$$
在三维时，下面的证明只用局部流、逆函数定理和微积分；更高维时，横截面上的一步使用辛 Darboux 定理。

**证明。** 取通过 $p$、与 $R_\alpha(p)$ 横截的局部嵌入超曲面 $S$，例如在坐标图中选切空间不含 $R_\alpha(p)$ 的坐标超平面。定义 $\Psi(t,q)=\phi_t(q)$，其中 $q\in S$，$t$ 在 $0$ 附近。它在 $(0,p)$ 的微分把时间方向送到 $R_\alpha(p)$，把 $S$ 的方向送到 $T_pS$，故可逆。缩小到一个乘积开邻域，得到 $\Psi$ 到其像的微分同胚。$\Psi^*\alpha$ 在时间方向上取值 $1$；在 $S$ 的方向上，由命题 3.2 的流不变性，取值等于 $\beta=\alpha|_{TS}$，与 $t$ 无关。因此
$$
\Psi^*\alpha=dt+\beta,\qquad
\Psi^*(\alpha\wedge(d\alpha)^n)=dt\wedge(d\beta)^n.
$$
右式中不含 $dt$ 的项是 $S$ 上的 $2n+1$ 形式，因维数原因消失。由接触条件可知 $d\beta$ 在 $S$ 上闭且非退化。

当 $n=1$ 时，先在 $S$ 上取中心为 $p$ 的坐标 $(u,v)$，写 $d\beta=h(u,v)\,du\wedge dv$，其中 $h$ 非零。缩到坐标矩形，再设
$$
x=u,\qquad y(u,v)=\int_0^v h(u,s)\,ds .
$$
由于 $\partial_v y=h\ne0$，逆函数定理给出局部坐标；而 $dx\wedge dy=h\,du\wedge dv=d\beta$。当 $n>1$ 时，对 $(S,d\beta)$ 直接应用辛 Darboux 定理（见《辛几何》第六章定理 6.4），取坐标使 $d\beta=\sum_i dx_i\wedge dy_i$。两种情形都得到闭一形式 $\eta=\beta+\sum_i y_i\,dx_i$。缩小横截面坐标图成以 $0$ 为中心的星形区域。若 $\eta=\sum_j\eta_j(q)\,dq^j$，令
$$
F(q)=\int_0^1\sum_j q^j \eta_j(sq)\,ds .
$$
由闭性 $\partial_k\eta_j=\partial_j\eta_k$，对 $q^k$ 求导后的被积函数是 $\eta_k(sq)+s\sum_j q^j \partial_j\eta_k(sq)=\tfrac{d}{ds}[s\,\eta_k(sq)]$，故 $\partial_k F=\eta_k(q)$。因此 $dF=\eta$，并且把时间坐标换为 $z=t+F(q)$ 后，
$$
dt+\beta=dz-\sum_i y_i\,dx_i.
$$
新坐标可逆，因为横截面坐标不变，时间只加上横截面的一个函数。$\partial_t$ 仍对应新坐标中的 $\partial_z$，给所求 Reeb 表达。结论是严格的形式恒等式，不只是两侧平面场相同。

## 3.4 相同的局部形式，仍可有不同的闭轨道

**例题 3.5（三维环面上的旋转方向）。** 在 $T^3=(\mathbb R/2\pi\mathbb Z)^3$ 上用角坐标 $x,y,z$，置 $\alpha=\cos z\,dx+\sin z\,dy$。判断它是否为接触形式，求 Reeb 场与哪些高度上的轨道闭合。

**解。** 直接微分，$d\alpha=dz\wedge(-\sin z\,dx+\cos z\,dy)$，故
$$
\alpha\wedge d\alpha=-dx\wedge dy\wedge dz ,
$$
处处非零。向量 $R=\cos z\,\partial_x+\sin z\,\partial_y$ 满足 $\alpha(R)=1$，也同时被 $dz$ 与 $-\sin z\,dx+\cos z\,dy$ 消去，因而由命题 3.1 知它是 Reeb 场。每个轨道保持 $z$ 不变，在该水平环面上按速度 $(\cos z,\sin z)$ 作平移。一条轨道闭合当且仅当有 $t>0$ 使 $t(\cos z,\sin z)$ 的两分量都是 $2\pi$ 的整数倍。当 $\cos z=0$ 时闭合；在 $\cos z\ne0$ 时，这等价于 $\sin z/\cos z\in\mathbb Q$。这包括 $\sin z=0$。同一张三维环面既有周期轨道，也有不闭合轨道，而定理 3.4 在每个点都成立。局部把流画成平行直线，并不决定绕完整个流形后是否会回到出发点。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 在 $\mathbb R^3$ 上取 $\beta=(1+x^2)\,dz-y\,dx$。直接验证它是接触形式，求 $R_\beta$ 和局部流，并判断何时 $R_\beta$ 与 $\partial_z$ 平行。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 对标准形式 $\alpha=dz-y\,dx$，把它乘以 $e^x$。用 (3.3) 求缩放后的 Reeb 场与轨道，说明为什么这次改变不是仅给原来轨道换速度。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 在 $(t,u,v)$ 坐标中取 $\beta=dt+v\,du+(u+e^u)\,dv$。求 Reeb 场，并构造明确的新坐标 $(x,y,z)$ 使 $\beta=dz-y\,dx$。验证新坐标的逆，而不只是写成一个形式恒等式。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 若 $\psi:M\to N$ 是微分同胚且 $\psi^*\beta=\widehat\alpha$，用 (3.1) 证明 $\psi_*R_{\widehat\alpha}=R_\beta$。对标准形式 $\alpha=dz-y\,dx$，取 $\psi(x,y,z)=(x,e^zy,e^z)$，其目标为 $\mathbb R^2\times(0,\infty)$ 并配有同一标准公式。在例中计算缩放因子与 $\psi_*R_\alpha$，说明不加帽的 $R_\alpha$ 为什么不按同一等式变换。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 在 $\mathbb C^{n+1}$ 用 $z_j=x_j+iy_j$，把 $\alpha=\frac12\sum_j(x_j\,dy_j-y_j\,dx_j)$ 限制于单位球面 $S^{2n+1}$。证明其为接触形式，求 Reeb 流和共同的最小正周期。提示：用欧氏内积和乘 $i$ 的线性映射 $J$ 表示 $d\alpha$。

</div>
