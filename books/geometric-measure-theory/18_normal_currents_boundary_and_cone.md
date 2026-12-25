# 第十八章　用微分形式测量一段几何，怎样把它连到一个点

一条有向曲线不只是一串点：一段走两次要算两次，沿同一段走回去则应该抵消。用一形式沿曲线积分，正能记录方向与重数。更一般地，可以把这样的积分规则本身当作几何对象，叫作流。它的边界由外微分读出，质量由单位测试形式检验。本章把这些定义放进一个可直接计算的空间同伦：将整段几何逐渐缩到一点，并量出途中扫过的填充物。

## 18.1　流读出的是积分规则，而不是唯一一张参数图

在 $\mathbb R^d$ 中，令 $\mathcal D^k$ 为光滑紧支集的 $k$-形式空间。一个 **$k$-流** $T$ 是 $\mathcal D^k$ 上的连续线性泛函；连续性指在同一个紧集内，测试形式连同各阶导数一致趋零时，其读数趋零。若 $S$ 是紧有向 $k$ 维光滑子流形，允许带边界，则
$$
[S](\omega)=\int_S\omega
$$
是一个例子。带方向的分片光滑图形也可逐片积分相加。于是同一几何可以换参数，重合区域可以带上不同次数，反方向的积分可以抵消。

边界定义为
$$
(\partial T)(\eta)=T(d\eta),\qquad \eta\in\mathcal D^{k-1}.
$$
在 $k=0$ 时取 $\partial T=0$。这一定义使 $\partial^2T=0$，也使普通子流形的积分流满足 $\partial[S]=[\partial S]$，其中边界取向用外法向先行的约定。这正是 Stokes 定理，不必先给一般的流指定一张几何边界。

**定义 18.1。** 一个 $k$-形式的余质量，是在单位正交 $k$-标架上的取值绝对值的上确界；记 $\|\omega\|_*$ 为这个量在所有点上的上确界。零形式以绝对值定义。流的质量是
$$
\mathbf M(T)=\sup\{|T(\omega)|:\omega\in\mathcal D^k,\ \|\omega\|_*\le1\}.
$$
质量有限且边界质量有限的流叫**正规流**。例如一段有向直线段的质量是其长度：对任意测试一形式积分至多为长度；取沿该段方向的常一形式，乘上在该段邻域等于一的光滑紧支集截断，就能达到上界。

流的支集是它不能对其邻域上所有测试形式都取零的点集。若支集 $K$ 紧，可以对一个不紧支的光滑形式取值：先乘任一在 $K$ 的邻域等于一的紧支集函数。结果与截断无关，因为两种截断的差在 $K$ 附近为零，其支集可用有限张使流消失的开集和单位分解来检验。若 $\mathbf M(T)<\infty$，这样的取值也满足
$$
|T(\omega)|\le\mathbf M(T)\sup_{x\in K}\|\omega_x\|_*:
$$
可让截断介于零与一，且支集任意靠近 $K$，再用余质量的连续性取极限。以下都考虑紧支集正规流。

## 18.2　推前和同伦：整片几何扫过的流

对光滑映射 $F:\mathbb R^d\to\mathbb R^e$，定义
$$
(F_\#T)(\omega)=T(F^*\omega).
$$
用紧支流对非紧支形式的取值，上式即使 $F$ 不恰当也合法。由 $dF^*=F^*d$，有 $\partial(F_\#T)=F_\#(\partial T)$。设 $L$ 是 $\|DF\|$ 在 $\operatorname{supp}T$ 上的上界，则
$$
\mathbf M(F_\#T)\le L^k\mathbf M(T).
$$
因为 $DF$ 将任意单位简单 $k$-向量的体积至多放大 $L^k$ 倍，拉回形式在支集上的余质量至多放大相同倍数。对零维流将这个因子读成 $1$，即常值映射仍可作用在点质量上。

**命题 18.2（扫描同伦公式）。** 令 $H:[0,1]\times\mathbb R^d\to\mathbb R^e$ 光滑，且 $H_t(x)=H(t,x)$。记扫描流为 $P_H(T)$，定义为
$$
P_H(T)(\omega)=T(K_H\omega),\qquad
(K_H\omega)_x(v_1,\ldots,v_k)
=\int_0^1\omega_{H(t,x)}(\partial_tH,D_xH\,v_1,\ldots,D_xH\,v_k)\,dt .
$$
则
$$
H_{1\#}T-H_{0\#}T=\partial P_H(T)+P_H(\partial T). \tag{18.1}
$$
此外，若在 $K=\operatorname{supp}T$ 上有 $\|\partial_t H\|\le A(t)$、$\|D_x H\|\le B(t)$，则
$$
\mathbf M(P_H(T))\le\mathbf M(T)\int_0^1 A(t)B(t)^k\,dt .
\tag{18.2}
$$

**证明。** 将 $H^*\omega$ 写作 $\alpha(t)+dt\wedge\beta(t)$，其中时间因子在前。$K_H\omega=\int\beta(t)\,dt$，而 $H^*d\omega$ 的 $dt$ 系数是 $\partial_t\alpha-d_x\beta$。因此 $K_Hd\omega+dK_H\omega=\alpha(1)-\alpha(0)=H_1^*\omega-H_0^*\omega$。在一个 $k$-形式上用 $T$ 取值，第一项成为 $\partial P_H(T)$，第二项成为 $P_H(\partial T)$，故得（18.1）。这个符号取决于时间方向先放，不是把时间项无记号地插进最后一个槽。

对质量，将单位 $k$-标架先经 $D_xH$，再加一个 $\partial_tH$，所得 $(k+1)$-体积不超过 $A(t)B(t)^k$。对测试形式用余质量估计，再以 $T$ 的质量约束积分，即得（18.2）。扫描流支集落在 $H([0,1]\times K)$ 内；由（18.1）与对 $\partial T$ 的同样质量估计，其边界也有限，故仍是紧支集正规流。$\square$

## 18.3　接到一点就给一个有量的填充

固定 $p\in\mathbb R^d$，令 $H_t(x)=p+t(x-p)$，并写 $C_p(T)=P_H(T)$。若 $k\ge1$ 且 $\partial T=0$，常值映射的推前在正次数为零，故式（18.1）给 $\partial C_p(T)=T$。若 $\operatorname{supp}T\subset\overline B(p,R)$，有 $A(t)=R,B(t)=t$，因此
$$
\mathbf M(C_p(T))\le \frac{R}{k+1}\mathbf M(T).
$$
这就是 Euclidean 锥填充的估计。若 $k=0$，常值映射仍保留全体点质量之和：写 $T(1)$ 为常函数在这个紧支流上的取值，则 $\partial C_p(T)=T-T(1)[p]$，不能在零维把这一项删去。

例如半径 $R$ 的平面圆周逆时针定向，连到圆心扫描得到向上定向的圆盘。此时锥的质量是 $\pi R^2$，正好等于界中的 $\tfrac R2(2\pi R)$。这个例子是直的锥；没有声称任意曲线的同样锥都达到上界。正规流与整数流的经典起点可参看 [Federer 和 Fleming 的原作](https://doi.org/10.2307/1970227)。

## 18.4 整数重数如何保留走过的次数

一条线段可以来回走，也可以同向走三遍。普通正规流还允许把这条线段乘以 $\tfrac12$。为了用流来寻找给定有向边界的最小曲面，需要指定哪些重数可以作为竞争者。

设 $1\le k\le d$。若 $E\subset\mathbb R^d$ 是可数 $k$ 维整流的 Borel 集，则除去 $\mathcal H^k$ 零测集后，$E$ 可由可数张 $k$ 维 Lipschitz 参数像覆盖。这里的 $\mathcal H^k$ 采用[第八章](08_normalized_hausdorff_and_smooth_area.md)的归一化，即在 $k$ 平面上就是 $k$ 维体积。对有限 $\mathcal H^k$ 测度的这类集合，几乎处处存在近似切平面。[第十一章](11_rectifiable_sets_and_approximate_tangents.md)证明了一维情形，一般维数用 [Lang，《Introduction to Geometric Measure Theory》，定理 1.17](https://people.math.ethz.ch/~lang/diab05_notes_rev.pdf#page=12)。

**定义 18.3（整数重数整流流与整数流）。** 若紧支集 $k$-流 $T$ 可写成
$$
T(\omega)=\int_E \omega_x\bigl(\xi(x)\bigr)\theta(x)\,d\mathcal H^k(x),
\tag{18.3}
$$
其中 $\xi(x)$ 是可测的单位简单 $k$-向量，代表 $E$ 的近似切平面的一个定向，$\theta\in L^1(\mathcal H^k\!\llcorner E;\mathbb Z)$ 为整数重数，则称 $T$ 是**整数重数整流流**。可在 $\{\theta\ne0\}$ 上取 $E$，此时 $\mathcal H^k(E)\le\int_E|\theta|\,d\mathcal H^k$。整数重数整流的零流就是有限和 $\sum_j n_j[p_j]$，这里 $n_j\in\mathbb Z$，$[p_j](f)=f(p_j)$。当 $T$ 与 $\partial T$ 都是整数重数整流流时，称 $T$ 是**整数流**（integral current），记 $T\in\mathbf I_k(\mathbb R^d)$。本章的 $\mathbf I_k$ 均限紧支集，$k=0$ 时沿用 $\partial T=0$。

公式（18.3）的质量为 $\int_E|\theta|\,d\mathcal H^k$。余质量界直接给出上界。为得到下界，取可测的单位余质量 $k$-形式场，它在 $\xi$ 上取值 $\operatorname{sign}\theta$。用相对有限测度 $|\theta|\,\mathcal H^k\!\llcorner E$ 的 $L^1$ 逼近把这个场换成连续紧支场，并按点除以其余质量与 $1$ 的较大者，保持余质量至多一。再对连续场卷积，得到同一余质量界下的光滑测试形式，取值趋于 $\int_E|\theta|\,d\mathcal H^k$。因此整数流是正规流，而整数重数整流流的边界还需要单独检查。

以下使用紧支整数流的 **Lipschitz 推前定理**。若 $F:\mathbb R^d\to\mathbb R^e$ 局部 Lipschitz，$T\in\mathbf I_k(\mathbb R^d)$，则 $F_\#T\in\mathbf I_k(\mathbb R^e)$，支集包含在 $F(\operatorname{supp}T)$ 内，且 $\partial F_\#T=F_\#\partial T$。若 $F$ 的全局 Lipschitz 常数为 $L$，则 $\mathbf M(F_\#T)\le L^k\mathbf M(T)$，零次仍用因子 $1$。这延续 §18.2 的光滑推前。一般 Lipschitz 面积公式在同一像点累加原像处有符号的整数重数，因此推前保持整数重数。[Lang，同书，第 2 讲的 Lipschitz 推前](https://people.math.ethz.ch/~lang/diab05_notes_rev.pdf#page=19) [第 3 讲定义 3.1–3.2](https://people.math.ethz.ch/~lang/diab05_notes_rev.pdf#page=22)

## 18.5 锥填充何时也是整数流

**命题 18.4（整数锥填充）。** 设 $1\le m\le d$，$B\in\mathbf I_{m-1}(\mathbb R^d)$，$\operatorname{supp}B\subseteq\overline B(p,R)$。若 $m\ge2$，假设 $\partial B=0$。若 $m=1$，假设 $B(1)=0$。则 $C_p(B)\in\mathbf I_m(\mathbb R^d)$，支集在 $\overline B(p,R)$ 中，且
$$
\partial C_p(B)=B,\qquad
\mathbf M(C_p(B))\le \frac{R}{m}\mathbf M(B).
\tag{18.4}
$$

**证明。** 先在 $[0,1]\times\mathbb R^d$ 作乘积流 $[0,1]\times B$。把 $B$ 的整流参数图 $y\mapsto\psi(y)$ 改成 $(t,y)\mapsto(t,\psi(y))$，时间方向的单位向量垂直于空间方向，故面积公式中的伸缩因子仍是 $\psi$ 的空间 Jacobian。由此在乘积整流集上沿 $\partial_t\wedge\xi$ 定向，重数为原来的 $\theta(x)$。零次 $B$ 只需逐点乘一条带系数的区间。时间方向在前，由 §18.2 的同伦公式，乘积边界为
$$
[1]\times B-[0]\times B-[0,1]\times\partial B .
$$
三项都是整数重数整流流，所以乘积是整数流。它经光滑映射 $(t,x)\mapsto p+t(x-p)$ 推前，就是 §18.3 的扫描锥。推前保持整数性，锥的支集和质量界随即由该节的计算得到。边界为 $B$。在正次数中起点的常值推前为零，在零次数中则是因 $B(1)=0$ 才为零。

这两种相容条件也是必要的。若 $m\ge2$ 且 $\partial T=B$，则 $\partial B=\partial^2T=0$。若 $m=1$ 且 $T$ 紧支，用在 $\operatorname{supp}T$ 邻域等于一的截断函数 $\chi$，则 $B(1)=B(\chi)=T(d\chi)=0$。例如单个正点质量虽然按约定边界为零，却无紧支有向一维填充。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**18.1** 在 $\mathbb R^d$ 取 $a\ne b$、从 $a$ 到 $b$ 的有向线段流 $T$。直接由定义求 $\partial T$ 和 $\mathbf M(T)$。若把方向反过来，哪一项变号，哪一项不变？

</div>

<div data-mb-exercise="ch18-ex02">

**18.2** 对 $\lambda>0$ 令 $F_\lambda(x)=\lambda x$。证明任意紧支集正规 $k$-流满足 $\mathbf M(F_{\lambda\#}T)=\lambda^k\mathbf M(T)$。当 $\lambda=0$ 时分别求 $k\ge1$ 与 $k=0$ 的推前。

</div>

<div data-mb-exercise="ch18-ex03">

**18.3** 设 $T$ 为平面上半径 $R$ 的正向圆周流。用极坐标直接核对 $C_0(T)$ 等于圆盘积分流，并从测试形式的定义证其质量是 $\pi R^2$。核对锥估计为何正好达到等号。

</div>

<div data-mb-exercise="ch18-ex04">

**18.4** 设 $T=\sum_{j=1}^m c_j[p_j]$ 是有限点质量的带符号和。显式构造 $C_p(T)$，计算其边界。证明若想在欧氏空间里用某个紧支集正规一维流填出 $T$，充要条件是 $\sum_jc_j=0$。

</div>

<div data-mb-exercise="ch18-ex05">

**18.5** 取三个不共线的点 $p,a,b$，令 $T=[a,b]$。求 $C_p(T)$ 的方向、质量与完整边界。把三条边分别写出来，核对为什么此处不能省掉（18.1）里的 $P_H(\partial T)$。

</div>

<div data-mb-exercise="ch18-ex06">

**18.6** 在实线上取沿正向的区间流之和 $T=\sum_{j\ge1}[2^{-j},\,2^{-j}+2^{-j-2}]$。求 $\mathbf M(T)$，证明它是整数重数整流流。构造一列绝对值不超过一的光滑测试函数，证明 $\mathbf M(\partial T)=+\infty$。

</div>
