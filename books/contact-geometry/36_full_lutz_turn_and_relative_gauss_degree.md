# 第三十六章　完整 Lutz 扭转与平面场的相对 Gauss 次数

在一条横截核心的邻域内，想改动接触形式，同时让补丁粘回原处，可以把两个系数当作平面向量来画。向量转过一整圈，出发和到达时看起来还是原来的方向；转动途中却出现了子午盘的切向边缘。平面场本身是否也绕出了一个新的同伦类，需要用它的三维法向重新算一次，不能只数系数平面里的圈。

把这个实体环面嵌到标准三球面中，同一次转圈还会改变三球面能够容纳的 Legendrian 零结。先算未改动时一个显式零结的接触标架，再沿一条 Hopf 圆粘入补丁，就能在同一个三球面上比较这两种现象。

## 36.1 端点固定的完整 Lutz 扭转

取[上一章的坐标](35_radial_contact_tori_and_reeb_slopes.md)，并以 $\alpha_0=dz+r^2d\theta$ 为未改动的形式。标准系数的振幅和辐角为
$$
a(r)=\sqrt{1+r^4},\qquad \beta_0(r)=\arctan(r^2).
$$
选光滑非减函数 $\chi$，它在核心附近为零，在外边界附近为一。给定整数 $k\ge0$，令
$$
\beta_k(r)=\beta_0(r)+2\pi k\chi(r),\qquad
f_k=a\cos\beta_k,\quad g_k=a\sin\beta_k,\qquad
\alpha_k=f_k dz+g_k d\theta .
\tag{36.1}
$$
因为整圈不改变系数，$\alpha_k$ 在两端邻域都等于 $\alpha_0$，特别是轴上光滑。对其余各处，令系数平面上两向量取行列式，得到
$$
f_k g_k'-f_k'g_k=a^2\beta_k'
=2r+2\pi k(1+r^4)\chi'(r)>0\qquad(r>0).
\tag{36.2}
$$
所以没有某一层必然要退化才能粘好；恰好相反，系数转得更快时接触密度增大。$k=1$ 给出实体环面上的一次完整 Lutz 扭转模型。

因为 $\beta_k$ 严格增加，且 $\beta_k(R)\in(2\pi k,2\pi k+\pi/2)$，在 $0<r<R$ 恰好有 $2k$ 个径向层使 $g_k=0$，它们由 $\beta_k=m\pi$（$1\le m\le 2k$）给出。若 $k\ge1$，取第一次出现的 $\beta_k=\pi$：从轴到这里，内部 $g_k>0$，而在边界 $g_k=0,f_k\ne0$。于是子午盘同上一章的盘一样有径向特征叶和相切的 Legendrian 边缘。其他零层给出相切边缘，但较大的子午盘已经在内部遇到了更小的零层，不应再说其全部内点都只有径向的正则特征叶。

## 36.2 平面场法向的相对 Gauss 次数

固定乘积欧氏标架来识别一形式与法向量。令 $e_z$ 为纵向单位向量、$e_\theta=(-\sin\theta,\cos\theta,0)$ 为角向单位向量。对任一子午盘，$\ker\alpha_k$ 的有向单位法向为
$$
n_k(r,\theta)=
\frac{(g_k(r)/r)e_\theta+f_k(r)e_z}{\sqrt{(g_k(r)/r)^2+f_k(r)^2}}
=\big(\sin b_k(r)\cos(\theta+\pi/2),\
       \sin b_k(r)\sin(\theta+\pi/2),\
       \cos b_k(r)\big).
\tag{36.3}
$$
这里 $b_k$ 是 $(f_k,g_k/r)$ 的一个连续辐角，取 $b_k(0)=0$；没有把它强行限制在 $[0,\pi]$。单位球面的有向面积形式记为 $\omega$。用 (36.3) 求两个切向的有向面积，可得 $n_k^*\omega=b_k'\sin b_k\,dr\wedge d\theta$。因此
$$
\frac1{4\pi}\int_{D^2_R} n_k^*\omega
=\frac{\cos b_k(0)-\cos b_k(R)}2 .
\tag{36.4}
$$
盘上这一项未必是整数，因为边界的法向并不固定为同一个点。真正的整数是相对次数：用 $n_k$ 贴一份反向的 $n_0$，共享的边界法向保持不动，得到一个从球面到球面的映射。其次数是两盘积分之差。由于中心与外边界上两法向相同，这个差为零。注意，三维法向先后向上向下又折回，积分的符号会抵消；系数平面的转圈数 $k$ 并不是这个球面次数。

## 36.3 相对次数为零与平面场同伦

将两盘分别放在 $D^2_R\times[0,1]$ 的底面和顶面；侧面一律用共有的边界法向，不随时间改变。侧面拉回的面积为零，因此整个边界球面的次数仍为零。由 $S^2\to S^2$ 的同伦类由次数分类，这个边界映射可延拓到三维球 $D^2_R\times[0,1]$。读出时间变量，就是子午盘法向之间固定边界的同伦。也可在两形式相同的外环带里先选一个较小半径做此论证，然后在外环带保留原法向，从而固定边界的整个邻域。

原来两法向均不依赖 $z$，所以把盘同伦在纵向复制，即得两种余定向平面场在实体环面上相对外边界同伦。这并不提供全程接触的同伦，也没有凭这次计算判断未修改形式的整体紧性。此处能明确看到的是：有过旋盘的这次局部修改，不必改变底层平面场的相对同伦类。

## 36.4 标准三球面上零结的标架绕数

在余定向接触三维流形 $(M,\xi)$ 中，若一张光滑嵌入盘 $D$ 沿整个边界满足 $T_pD=\xi_p$，称它为**过旋盘**。存在这样的盘时称接触结构**过旋**，其余情形称为**紧**。盘边界 $K=\partial D$ 是 Legendrian 零结。用[第十三章的接触推离](13_legendrian_knot_framings_and_lagrangian_projection.md)计算 $\operatorname{tb}(K)$ 时，可取沿盘指向内侧的非零横切向量，因为它属于 $\xi|_K$。这个方向给出的正是盘标架。具体地，沿盘向内推得一条平行圈，再把该圈沿盘的法向略抬起，就得到与盘无交的副本，因而链绕数为零。故过旋盘的边界必有 $\operatorname{tb}(K)=0$。接触同胚会把满足切平面等式的盘送到满足同一等式的盘，所以紧性是接触同胚不变量。

取 $z_j=x_j+iy_j$，在单位三球面 $S^3\subset\mathbb C^2$ 上写
$$
\alpha_{\mathrm{std}}=\left.\sum_{j=1}^2(x_j\,dy_j-y_j\,dx_j)\right|_{S^3},\qquad
\xi_{\mathrm{std}}=\ker\alpha_{\mathrm{std}}.
$$
设 $V$ 为径向向量场、$\omega=\sum_j dx_j\wedge dy_j$。由 $\alpha_{\mathrm{std}}=(\iota_V\omega)|_{S^3}$ 与 $d\alpha_{\mathrm{std}}=2\omega|_{S^3}$，接触体积等于 $\iota_V(\omega\wedge\omega)$ 的限制，给出复定向四球的边界方向。另外，切向条件和接触条件分别令 $\sum_j\bar z_j v_j$ 的实部与虚部为零，故 $\xi_{\mathrm{std}}$ 是这一复线方程的解空间。向量
$$
W(z_1,z_2)=(-\bar z_2,\bar z_1)
$$
从不为零，$(W,iW)$ 给出全局的正接触标架。

**定理 36.1（Bennequin 界在标准三球面上的用法）。** 若 $K\subset(S^3,\xi_{\mathrm{std}})$ 是有向 Legendrian 结，$\Sigma$ 是它的一张定向 Seifert 曲面，则
$$
\operatorname{tb}(K)+|\operatorname{rot}(K)|\le-\chi(\Sigma).
\tag{36.5}
$$
旋转数用延伸到 $\Sigma$ 的正接触标架定义。特别地，标准三球面是紧的。

**证明。** 这里使用 Bennequin 的横截结不等式作为外部输入。在标准三球面中，任意有向正横截结 $T$ 和它的 Seifert 曲面 $\Sigma_T$ 都满足 $\operatorname{sl}(T)\le-\chi(\Sigma_T)$。见 [Geiges，*Contact geometry*，定理 3.20 的证明，第 71 页](https://www.mi.uni-koeln.de/~geiges/contact05.pdf#page=71)。

用 $(W,iW)$ 代替[第十四章](14_transverse_knots_and_self_linking.md)的接触标架，其正横截推开的法商计算仍给 $\operatorname{sl}(T_+(K))=\operatorname{tb}(K)-\operatorname{rot}(K)$。该计算只用沿推开族的接触标架和 Reeb 方向，移动曲面时用结的小同位搬运 $\Sigma$，所以示性数不变。沿原结反向参数化，旋转数反号。接触推离方向也可反号，它与原推离方向在定向法平面中相差半圈，链绕数在原结与副本同时反向时保持不变。因此把横截界分别用到 $K$ 和反向的 $K$ 上，得到 $\operatorname{tb}(K)\pm\operatorname{rot}(K)\le-\chi(\Sigma)$，即 (36.5)。若 $K$ 是过旋盘的边界，盘给 $\chi(\Sigma)=1$，但它的接触链绕数是零，违反 (36.5)。

**例题 36.2（实大圆达到零结的上界）。** 取 $K(t)=(\cos t,\sin t)$，$t\in\mathbb R/2\pi\mathbb Z$，两坐标视为复数。$K$ 及其切向量 $T=\dot K$ 都是实的，故 $\alpha_{\mathrm{std}}(T)=0$。实大圆是半球盘
$$
D=\{z\in S^3:y_2=0,\ y_1\ge0\}
$$
的边界。沿 $K$，盘的向内方向是 $\partial_{y_1}$。$(\partial_{y_1},-\partial_{y_2})$ 是正的法标架，因为在 $t=0$，外法向、$T$ 和这两根法向依次写成 $(\partial_{x_1},\partial_{x_2},\partial_{y_1},-\partial_{y_2})$，相对复定向为正，且此符号沿结恒定。第一根向量是盘标架，沿它推离的链绕数为零。

接触方向 $iT=-\sin t\,\partial_{y_1}+\cos t\,\partial_{y_2}$，在这副正法标架中的坐标为 $(-\sin t,-\cos t)$，绕行次数是 $-1$。在有盘标架的管状邻域内，法向绕行一周给推离副本增加一个正子午圈，因此链绕数就是相对盘标架的绕行次数。又因 $W(K(t))=T(t)$，切向在全局接触标架中方向恒定。于是
$$
\operatorname{tb}(K)=-1,\qquad \operatorname{rot}(K)=0.
\tag{36.6}
$$
式 (36.5) 在这张盘上取等号。

## 36.5 三球面的过旋接触结构构造

取正横截的 Hopf 核心 $C=\{(e^{iz},0):z\in\mathbb R/2\pi\mathbb Z\}$。在含 $C$ 的实体环面上，令 $w=re^{i\theta}$ 并用坐标
$$
\Psi(z,w)=\frac{(e^{iz},w)}{\sqrt{1+|w|^2}},\qquad |w|\le R.
$$
这给出到其像的微分同胚，逆坐标是 $e^{iz}=z_1/|z_1|$ 与 $w=z_2/|z_1|$。拉回标准接触形式得到
$$
\Psi^*\alpha_{\mathrm{std}}=\frac{1}{1+r^2}(dz+r^2\,d\theta).
\tag{36.7}
$$
事实上两复坐标的模平方分别为 $(1+r^2)^{-1}$ 与 $r^2(1+r^2)^{-1}$，各乘对应角度的微分。这个式子在轴上以 $r^2d\theta=\operatorname{Re}(w)\,d\operatorname{Im}(w)-\operatorname{Im}(w)\,d\operatorname{Re}(w)$ 光滑延伸。

**命题 36.3。** 在内侧用 $(1+r^2)^{-1}\alpha_1$ 代替 (36.7)，外侧保留 $\alpha_{\mathrm{std}}$，得到 $S^3$ 上的接触结构 $\xi_1$。它与 $\xi_{\mathrm{std}}$ 作为余定向平面场同伦。$\xi_1$ 过旋，故两者既不接触同胚，也无法由一条光滑接触结构族相连。

**证明。** 由第 36.1 节，两份形式在边界领内一致，且内侧仍是接触形式，因为乘正函数 $h$ 时接触体积乘 $h^2$。同节给出第一次满足 $\beta_1(r_*)=\pi$ 的半径。在 $z=z_0$ 的子午盘 $r\le r_*$ 上，边缘处 $g_1=0$ 且 $f_1<0$，所以接触平面在那里等于盘切平面。这张盘随 $\Psi$ 嵌入 $S^3$，其边缘是 $\operatorname{tb}=0$ 的 Legendrian 零结。

第 36.3 节在实体环面内给出固定外领的余定向平面场同伦。将它在环面外粘为常值，就得到三球面上的同伦。若存在接触同胚，过旋盘会进入定理 36.1 所证为紧的标准三球面。若存在一条光滑接触结构族，[Gray 稳定性](07_gray_stability_of_contact_structures.md)会在闭三球面上给出这样的接触同胚。盘边缘的标架于是把这两种接触结构区分开来。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 从 (36.1) 直接验证 (36.2)，并求 $\alpha_k\wedge d\alpha_k$ 相对 $dz\wedge dx\wedge dy$ 的密度。为什么不存在核心光滑性的问题？

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 取 $k=2$。写出四个使子午盘边缘切于接触平面的径向层的角度条件，并判定这些层上的 Reeb 纵向速度符号。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 用 (36.3) 的两个坐标导数计算 $n_k^*\omega$。若只积分从轴到第一次 $g_k=0$ 的子午盘，$k\ge1$ 时 (36.4) 的值是多少？与整盘之相对次数为零是否冲突？

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 令 $\beta_t=\beta_0+2\pi t\chi$，$t\in[0,1]$，用同一振幅造接触形式。为什么虽然每个 $t$ 都给出接触形式，这个路径却不是固定外边界的余定向平面场同伦？

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 对两个在边界相同的盘法向，用立柱侧面固定的构造说明：它们可相对边界同伦当且仅当粘合球的次数为零。侧面为什么不贡献次数？应用于 $n_k$ 和 $n_j$。

</div>

<div data-mb-exercise="ch36-ex06">

**练习 36.6。** 例题 36.2 中令 $K_\epsilon(t)=\cos\epsilon\,K(t)+\sin\epsilon\,iT(t)$，其中 $0<\epsilon<\pi/2$ 足够小。直接求 $K_\epsilon$ 与半球盘 $D$ 的交点和交号，用交数核对 (36.6) 的接触链绕数。

</div>

<div data-mb-exercise="ch36-ex07">

**练习 36.7。** 对例题 36.2 的零结分别做 $a$ 次正稳定化与 $b$ 次负稳定化，其中 $a,b$ 为非负整数。用[第十八章](18_explicit_legendrian_stabilization_and_transverse_numbers.md)的变化公式判定哪些 $(a,b)$ 仍让 (36.5) 在盘上取等号。

</div>

<div data-mb-exercise="ch36-ex08">

**练习 36.8。** 用全局接触向量场 $W$ 推开正横截的 Hopf 核心 $C$ 并计算其自链绕数。可在 $S^3\setminus C$ 中用 $z_2/|z_2|$ 读出正子午圈。

</div>

<div data-mb-exercise="ch36-ex09">

**练习 36.9。** 令 $C_m$ 以 $(z_1,z_2)\mapsto(e^{2\pi i/m}z_1,e^{2\pi i/m}z_2)$ 生成作用，$m\ge2$。证明 $\alpha_{\mathrm{std}}$ 下降到光滑商 $S^3/C_m$，并利用过旋盘的提升证明商接触结构是紧的。

</div>

<div data-mb-exercise="ch36-ex10">

**练习 36.10。** 在练习 36.9 的商中，取 $C$ 的像作核心。用 $\varphi=m\arg z_1$ 和 $u=e^{-i\arg z_1}z_2$ 写出核心邻域的商坐标和接触形式，找出一个径向重标后可直接用 (36.1) 的模型。由此构造商中与原结构余定向同伦的过旋接触结构。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
