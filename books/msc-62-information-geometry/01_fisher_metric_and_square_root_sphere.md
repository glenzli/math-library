# 第一章　概率开平方以后，距离怎样计算

一台仪器的读数有三个等级，其中某个等级出现的概率只有百分之一。改良仪器以后，这个等级的概率增加了千分之一，同时另一等级的概率要相应减少。虽然绝对改变量很小，罕见等级的概率本身却增加了一成。同样的千分之一加到一个常见等级上，相对于原来出现的机会就小得多。若要从似然的变化定义两个概率模型之间的距离，需要先在每个概率模型处量出这样的小幅变化。

## 1.1　概率变化的局部内积

固定 $m\ge2$，在状态集 $\{1,\ldots,m\}$ 上考虑正概率向量组成的开单纯形 $\Delta^\circ=\{p_i>0,\ \sum_i p_i=1\}$。给定 $p\in\Delta^\circ$，一个一阶变化 $u=(u_i)$ 必须满足 $\sum_i u_i=0$。反过来，对任意这样的 $u$，$p+tu$ 在 $t$ 足够接近零时仍是正概率向量，所以这些向量恰构成 $p$ 处的切空间。

当观测到状态 $i$ 时，在方向 $u$ 上的对数似然导数是 $u_i/p_i$。它在 $p$ 下的均值为 $\sum_i u_i=0$。两方向 $u,v$ 的这种导数的协方差为
$$
g_p(u,v):=\sum_{i=1}^m\frac{u_i v_i}{p_i}.
$$
这是切向量空间上的内积，称作 Fisher 内积。它还会从两个相近概率律的相对熵中出现。记 $D(p\|q)=\sum_i p_i\log(p_i/q_i)$，其中对数取自然底。对固定的 $p,u$，展开 $-\log(1+tu_i/p_i)$ 并按 $p_i$ 加权，得到
$$
D(p\|p+tu)=-t\sum_i u_i+\frac{t^2}{2}\sum_i\frac{u_i^2}{p_i}+O(t^3)
=\frac{t^2}{2}g_p(u,u)+O(t^3).
\tag{1.1}
$$
这里只有有限项，且在 $t$ 足够小时所有 $|tu_i/p_i|$ 都小于 $1/2$，所以三阶余项的界可相加。同一个概率变化的二阶代价含有 $1/p_i$，这解释了为什么罕见读数的同样绝对变化代价较大。

**定义 1.1（Fisher 长度与距离）。** 对连接 $p,q$ 的分段 $C^1$ 正概率曲线 $c\colon[0,1]\to\Delta^\circ$，其长度为
$$
\operatorname{len}_F(c)=\int_0^1\sqrt{g_{c(t)}(c'(t),c'(t))}\,\mathrm dt.
$$
用 $d_F(p,q)$ 表示这类曲线长度的下确界。曲线的切速度在每个光滑段上都有零坐标和。两个点之间至少可以用连接它们的概率向量线段作比较，因为沿线段所有坐标仍为正。

## 1.2　把内积变成普通球面长度

**定理 1.2（正概率单纯形上的 Fisher 距离）。** 对任意 $p,q\in\Delta^\circ$，
$$
d_F(p,q)=2\arccos\!\left(\sum_{i=1}^m\sqrt{p_iq_i}\right).
\tag{1.2}
$$
两点间有一条正概率曲线达到这个下确界。

**证明。** 令 $u(t)$ 的第 $i$ 个坐标为 $\sqrt{c_i(t)}$，那么 $u(t)$ 位于单位球面，且所有坐标为正。它的导数满足 $4\|u'(t)\|^2=\sum_i(c_i'(t))^2/c_i(t)$，所以 $c$ 的 Fisher 长度等于 $u$ 的普通曲线长度的两倍。反过来，将这样一条单位球面曲线逐坐标平方，便恢复一条正概率曲线。因此只需在正坐标球面上计算两点间最短长度。

令 $a=\sqrt p,b=\sqrt q$ 为逐坐标平方根向量，$\varphi=\arccos(a^\top b)$。若 $a=b$，常值路径给出零距离。否则，由正坐标及 Cauchy–Schwarz 得 $0<\varphi<\pi/2$。任取一条从 $a$ 到 $b$ 的正坐标球面曲线 $u(t)$，记 $\alpha(t)=\arccos(a^\top u(t))$。当 $\alpha(t)>0$ 且 $u$ 可微时，$u'(t)$ 垂直于 $u(t)$，所以
$$
|\alpha'(t)|=\frac{|a^\top u'(t)|}{\sin\alpha(t)}\le\|u'(t)\|.
$$
不等式来自用 $a-(a^\top u(t))u(t)$ 代替分子中的 $a$，这个向量的范数恰为 $\sin\alpha(t)$。给定 $0<\epsilon<\varphi$，取 $\alpha(t)=\epsilon$ 的最后一个时刻。其后的夹角至少是 $\epsilon$，可以分段积分得到 $\varphi-\epsilon\le\int_0^1\|u'(t)\|\,\mathrm dt$。令 $\epsilon\downarrow0$，可知任何这样的曲线长度至少为 $\varphi$。

另一方面，令 $v=(b-\cos\varphi\,a)/\sin\varphi$，它是垂直于 $a$ 的单位向量。曲线 $u(t)=\cos(t\varphi)a+\sin(t\varphi)v$ 以常速 $\varphi$ 从 $a$ 走到 $b$。改写为
$$
u(t)=\frac{\sin((1-t)\varphi)}{\sin\varphi}a
     +\frac{\sin(t\varphi)}{\sin\varphi}b .
$$
两系数非负且至少一个正，所以全程各坐标为正。它给出长度恰为 $\varphi$ 的球面路径，因此逐坐标平方后实现式（1.2）。

## 1.3　Bernoulli 参数与边界距离

对两状态分布 $p=(1-s,s)$，其中 $0<s<1$，**例题 1.3** 令 $z=\arcsin\sqrt{s}$，则 $\sqrt p=(\cos z,\sin z)$。两个参数 $s,t$ 的距离为 $2|\arcsin\sqrt s-\arcsin\sqrt t|$。这也可由单参数速度的平方 $g_p((-1,1),(-1,1))=1/[s(1-s)]$ 直接积分得到。当 $s\downarrow0$ 或 $s\uparrow1$，$g_p((-1,1),(-1,1))$ 会发散，但距离可以收敛到有限数值。例如当 $s\downarrow0$ 且 $t\uparrow1$ 时，距离趋于 $\pi$。边界允许作为极限来描述，定义 1.1 的路径仍要求每个坐标为正。

另一种常用比较量是 $H(p,q)^2=\tfrac12\sum_i(\sqrt{p_i}-\sqrt{q_i})^2$，称作 Hellinger 距离的平方。单位球面上的两向量的内积是 $1-H^2$，因而
$$
H(p,q)^2=1-\cos(d_F(p,q)/2).
$$
这个关系把平方根坐标的直线距离和沿球面走的长度联系起来。在指数族等子模型里，曲线还要遵守参数所施加的限制，因而不能默认沿整个单纯形中的这条最短曲线行走。

## 习题

<div data-mb-exercise="information-geometry-01-01">

**1.1　在三个等概率状态间转移质量。** 令 $p=(1/3,1/3,1/3)$、$u=(1,-1,0)$。求 $g_p(u,u)$，并直接把 $D(p\|p+tu)$ 化为一个对数，再核对二阶项。

</div>

<div data-mb-exercise="information-geometry-01-02">

**1.2　两个 Bernoulli 参数相距多远。** 取参数 $1/4$ 与 $3/4$，求其 Fisher 距离和 Hellinger 距离的平方。

</div>

<div data-mb-exercise="information-geometry-01-03">

**1.3　最短路径的中点。** 令 $p=(1/2,1/4,1/4)$、$q=(1/4,1/2,1/4)$。写出定理 1.2 中所构造的路径的中点，并说明它的第三个坐标与概率向量算术中点的第三个坐标怎样比较。

</div>

<div data-mb-exercise="information-geometry-01-04">

**1.4　用另一种参数读出同一内积。** 对 Bernoulli 模型令 $s(\eta)=e^\eta/(1+e^\eta)$。计算参数 $\eta$ 以单位速度变化时的 Fisher 速度平方，并与正文的 $1/[s(1-s)]$ 核对。对 $\eta$ 从 $0$ 走向 $+\infty$ 的路径求长度。

</div>

<div data-mb-exercise="information-geometry-01-05">

**1.5　到概率边界还要走多远。** 令 $u$ 是一种边界概率律，给出正概率律 $p^{(n)}=(1-1/n)u+(1/n)(1/m,\ldots,1/m)$。证明 $p^{(n)}$ 在 $d_F$ 下是 Cauchy 列，却没有正概率极限。说明若允许边界极限，式（1.2）为何仍能给任意两份概率律指定连续的距离。

</div>
