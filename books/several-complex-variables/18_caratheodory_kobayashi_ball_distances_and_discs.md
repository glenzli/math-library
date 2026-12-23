# 第十八章　全纯映射不拉长距离，球里怎样把这个距离量出来

欧氏距离从外面量一个区域，可是一次全纯换坐标通常不保欧氏距离。我们用两种相反的办法改造尺子：一是把区域送进单位圆盘，从圆盘上读数；二是把一段段全纯圆盘放进区域，用它们连接两点。两种办法一般只保证一大一小；对单位球，却能找到匹配的一段圆盘和一把读数的尺，使两边在同一个值上合拢。

## 18.1 先在单位圆盘上定标

用 $\mathbb D=\{\zeta\in\mathbb C:|\zeta|<1\}$，令
$$
\phi_a(\zeta)=\frac{a-\zeta}{1-\overline a\,\zeta},\qquad
\rho(a,b)=\operatorname{artanh}|\phi_a(b)|
=\tfrac12\log\frac{1+|\phi_a(b)|}{1-|\phi_a(b)|}.
$$
这里固定归一化 $\rho(0,t)\sim |t|$。$\phi_a$ 把 $a$ 送到 $0$，是它自己的逆；恒等式 $1-|\phi_a(\zeta)|^2=(1-|a|^2)(1-|\zeta|^2)/|1-\bar a\zeta|^2$ 保证其像留在圆盘。

**命题 18.1（圆盘距离及 Schwarz–Pick 收缩）。** $\rho$ 是距离，任意全纯 $f:\mathbb D\to\mathbb D$ 都满足 $\rho(f(a),f(b))\le\rho(a,b)$。

**证明。** 将 $\phi_{f(a)}\circ f\circ\phi_a$ 代入一变量 Schwarz 引理，取参数 $\phi_a(b)$，得到 $|\phi_{f(a)}(f(b))|\le|\phi_a(b)|$，取递增的 $\operatorname{artanh}$ 即得收缩。对圆盘自同构与其逆各应用一次，得等距。非负、分离及对称由公式可见。验证三角不等式时，可用自同构把中间点送到零。若另外两点模长为 $r,s$、相位差余弦为 $u$，则它们的伪双曲比的平方为
$$
\frac{r^2+s^2-2rsu}{1+r^2s^2-2rsu}\le
\left(\frac{r+s}{1+rs}\right)^2 .
$$
分母减分子为 $(1-r^2)(1-s^2)>0$，所以比值在 $u=-1$ 取得最大值；若 $r$ 或 $s$ 为零，等号直接成立。再用 $\operatorname{artanh}((r+s)/(1+rs))=\operatorname{artanh}r+\operatorname{artanh}s$，即得所需不等式。

## 18.2 向内测量和向外铺圆盘

给连通域 $D\subset\mathbb C^n$，定义 Carathéodory 伪距离
$$
c_D(z,w)=\sup_{f:D\to\mathbb D}\rho(f(z),f(w)).
$$
上确界遍历全纯的 $f$。一条**圆盘链**由全纯映射 $g_j:\mathbb D\to D$ 与参数对 $(\alpha_j,\beta_j)\in\mathbb D^2$ 组成，满足 $g_1(\alpha_1)=z$、$g_j(\beta_j)=g_{j+1}(\alpha_{j+1})$、$g_m(\beta_m)=w$。定义 Kobayashi 伪距离
$$
k_D(z,w)=\inf_{\text{从 }z\text{ 到 }w\text{ 的圆盘链}}
\sum_{j=1}^{m}\rho(\alpha_j,\beta_j).
\tag{18.1}
$$
相邻两个链段不需要共用同一个参数点，只需要在 $D$ 里的端点重合。

**命题 18.2（两把尺的方向）。** $c_D,k_D$ 是有限伪距离，且 $c_D\le k_D$。全纯映射 $D\to E$ 对两者均收缩，双全纯映射对两者均等距。在圆盘上，$c_{\mathbb D}=k_{\mathbb D}=\rho$。

**证明。** 在 $D$ 内任一点附近选一小球，其内每个点可用一段过球心的仿射全纯圆盘连接。由圆盘链相连给出等价关系，局部事实说明每个等价类都是开集，故连通性保证任意两点可连。这样 $k_D$ 有限；逆转链和拼接链给对称与三角不等式。任取全纯 $f:D\to\mathbb D$，沿链的复合 $f\circ g_j$ 由命题 18.1 收缩，于是
$$
\rho(f(z),f(w))\le\sum_j \rho(\alpha_j,\beta_j).
$$
上确界和下确界给 $c_D\le k_D$；$c_D$ 的三角不等式来自各个读数的三角不等式。对 $D\to E$，将 $E$ 的测量函数与该映射复合，得到 $c_E$ 的收缩；将 $D$ 内的链逐段送入 $E$ 得到 $k_E$ 的收缩。对双全纯映射可再用其逆。在圆盘上用恒等函数得到 $c_{\mathbb D}\ge\rho$，用一个恒等圆盘得到 $k_{\mathbb D}\le\rho$，故三者相等。

若 $D$ 有界，不同两点至少在某一坐标不同；缩小该坐标投影即可得到区分它们的圆盘值全纯函数，故这两个伪距离都分离点。只要域连通、却不有界时，就不能默认它们仍是真距离（见练习 18.1）。定义与历史背景见 [Kobayashi 1967](https://doi.org/10.2969/jmsj/01940460)。

## 18.3 球上的精确读数

记 $\mathbb B^n=\{z:\|z\|_2<1\}$，内积 $\langle z,a\rangle$ 对 $z$ 线性。对 $a\ne0$，记 $P_a$ 为到 $\mathbb C a$ 的正交投影，$Q_a=I-P_a$，$s_a=\sqrt{1-\|a\|_2^2}$，取
$$
\Phi_a(z)=\frac{a-P_a z-s_aQ_a z}{1-\langle z,a\rangle},
\qquad \Phi_0(z)=-z.
\tag{18.2}
$$

**定理 18.3（球的移点自同构、距离和达到链下界的圆盘）。** $\Phi_a$ 是把 $a$ 送到 $0$ 的双全纯对合。对球内任意 $a,b$，
$$
c_{\mathbb B^n}(a,b)=k_{\mathbb B^n}(a,b)
=\operatorname{artanh}\|\Phi_a(b)\|_2,\qquad
1-\|\Phi_a(b)\|_2^2
=\frac{(1-\|a\|_2^2)(1-\|b\|_2^2)}{|1-\langle b,a\rangle|^2}.
\tag{18.3}
$$
若 $a\ne b$，存在一段全纯圆盘达到式（18.1）的下界。

**证明。** 酉变换保持内积与范数，可把 $a$ 放到 $r e_1$ 处，其中 $0<r<1$。此时把 $z$ 写成 $(z_1,z')$，式（18.2）为
$$
v_1=\frac{r-z_1}{1-r z_1},\qquad
v'=\frac{-\sqrt{1-r^2}\,z'}{1-r z_1}.
$$
展开模平方得 $|1-rz_1|^2-|r-z_1|^2=(1-r^2)(1-|z_1|^2)$；再减 $(1-r^2)\|z'\|^2$，即得式（18.3）的第二个等式，像仍在球内。又 $1-rv_1=(1-r^2)/(1-rz_1)$；把 $v$ 再代回，第一坐标由圆盘对合恢复为 $z_1$，第二组坐标也恢复为 $z'$。$a=0$ 时两个等式直接成立。

用 $\Phi_a$ 等距归一后只需量 $0$ 到 $w=\Phi_a(b)$。若 $w\ne0$，令 $e=w/\|w\|_2$。线性函数 $z\mapsto\langle z,e\rangle$ 取值在 $\mathbb D$，提供下界 $c_{\mathbb B^n}(0,w)\ge\rho(0,\|w\|_2)$。一段圆盘 $\zeta\mapsto\zeta e$ 通过这两个点，提供上界 $k_{\mathbb B^n}(0,w)\le\rho(0,\|w\|_2)$。中间本就有 $c\le k$，两边于是相等。用同一个 $\Phi_a$ 把直线圆盘送回原球，即得一般两点的一段最优圆盘。$w=0$ 时距离为零。

## 习题

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 在 $\mathbb C^n$ 上直接用一段圆盘证明 $k_{\mathbb C^n}$ 恒为零，再说明 $c_{\mathbb C^n}$ 是多少。不要假定定义要求圆盘映射的像有统一大小。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 在 $\mathbb B^2$ 中令 $a=(r,0), b=(0,r)$，$0<r<1$。算出 $\Phi_a(b)$、$k_{\mathbb B^2}(a,b)$，并找出达到该值的圆盘。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 设全纯 $g:\mathbb D\to\mathbb B^n$ 满足 $g(0)=0$，且对某个 $0<r<1$ 有 $g(r)=r e$，$\|e\|_2=1$。证明 $g(\zeta)=\zeta e$。先看沿 $e$ 的分量，再用趋近于一的圆周控制其他分量。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 对不同的 $a,b$，令 $e=\Phi_a(b)/\|\Phi_a(b)\|_2$。构造球到圆盘的左逆，证明 $j(\zeta)=\Phi_a(\zeta e)$ 不仅在指定两点取等，而且对所有圆盘内点对都保持距离。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 若全纯 $F:\mathbb B^2\to\mathbb B^2$ 固定原点，证明 $\|F(z)\|_2\le\|z\|_2$。给一个非线性 $F$ 在某条穿过原点的直线上处处取等。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
