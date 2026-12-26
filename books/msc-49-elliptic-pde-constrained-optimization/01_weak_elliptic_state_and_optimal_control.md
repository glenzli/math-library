# 第一章　先解出状态，再寻找最便宜的分布力

在一根两端固定的细弦上施加分布力，改变一个位置的力，通常会改变整根弦的位移。若希望位移接近一条预先给出的曲线，必须先从力算出位移，再比较各个力的成本。把状态方程写成积分等式，可以允许力只有平方可积性。控制的平方成本则会约束逼近过程，防止状态越来越接近目标时，所需的力却一路增大。

## 1.1 端点条件和能量空间

令 $I=(0,1)$、$H=L^2(I;\mathbb R)$，内积为 $(w,z)_H=\int_0^1 w(x)z(x)\,dx$。状态空间 $V$ 由闭区间 $[0,1]$ 上的实绝对连续函数组成，要求 $v'\in H$ 且 $v(0)=v(1)=0$。取 $\|v\|_V=\|v'\|_H$。由绝对连续函数的积分表达，

$$
|v(x)|=\left|\int_0^x v'(s)\,ds\right|\leq\|v'\|_H,\qquad \|v\|_H\leq\|v\|_V.
$$

若 $v'=0$ 几乎处处，$v(0)=0$ 迫使 $v=0$，故导数范数正定。导数映射把 $V$ 线性等距送到 $H$ 的闭子空间 $\{w\in H:\int_0^1w(s)\,ds=0\}$。反向对该子空间中的任意 $w$ 取 $v(x)=\int_0^x w(s)\,ds$，便满足两端条件并有 $v'=w$。因此 $V$ 是 Hilbert 空间。把其函数视为 $H$ 元素时，这个嵌入是单射，因为连续函数若几乎处处为零则处处为零。

取 $c\in L^\infty(I;\mathbb R)$ 且 $c\geq0$ 几乎处处。在 $V\times V$ 上定义能量内积

$$
\mathfrak a(y,v)=\int_0^1\bigl(y'(x)v'(x)+c(x)y(x)v(x)\bigr)\,dx.
$$

它对称、双线性，且

$$
\|v\|_V^2\leq \mathfrak a(v,v)\leq(1+\|c\|_\infty)\|v\|_V^2.
$$

所以能量范数与导数范数等价，也完备。给定载荷 $w\in H$，称 $y\in V$ 为方程 $-y''+cy=w$ 的零 Dirichlet 弱解，若

$$
\mathfrak a(y,v)=(w,v)_H\qquad\text{对每个 }v\in V .
$$

端点条件已经写进 $V$。对紧支撑光滑测试函数取此恒等式，还得到内点方程在分布意义下成立。

## 1.2 载荷与位移之间的有界映射

**命题 1.1（状态算子）。** 对任意 $w\in H$ 存在唯一弱解 $S w\in V$，$S:H\to V$ 线性，且 $\|Sw\|_H\leq\|Sw\|_V\leq\|w\|_H$。把 $Sw$ 看成 $H$ 的元素时，$S:H\to H$ 还是有界自伴、非负的算子。

**证明。** 在 $V$ 的能量内积下，泛函 $v\mapsto(w,v)_H$ 有界，因为 $|(w,v)_H|\leq\|w\|_H\|v\|_H\leq\|w\|_H\mathfrak a(v,v)^{1/2}$。用书系《泛函分析》第六章定理 6.2 的实 Hilbert 空间 Riesz 表示，找到唯一 $Sw$ 使所需内积等式成立。唯一性与右端的线性性给出 $S$ 线性。以 $v=Sw$ 测试，得

$$
\|Sw\|_V^2\leq \mathfrak a(Sw,Sw)
=(w,Sw)_H\leq\|w\|_H\|Sw\|_V.
$$

若 $Sw=0$，范数界直接成立。否则约去 $\|Sw\|_V$ 即得。对 $w,z\in H$，由对称性，

$$
(Sw,z)_H=\mathfrak a(Sz,Sw)=\mathfrak a(Sw,Sz)=(w,Sz)_H .
$$

此外 $(Sw,w)_H=\mathfrak a(Sw,Sw)\geq0$，故自伴性和非负性成立。

在 $c=0$ 时还能写出格林核

$$
G(x,s)=\min\{x,s\}\bigl(1-\max\{x,s\}\bigr).
$$

给 $w\in H$，令 $A(x)=\int_0^x s w(s)\,ds$、$B(x)=\int_x^1 (1-s)w(s)\,ds$，那么

$$
\int_0^1 G(x,s)w(s)\,ds=(1-x)A(x)+x B(x).
$$

右端函数 $y$ 两端均为零。求导时，$(1-x)A'(x)$ 与 $xB'(x)$ 恰消去，留下 $y'=-A+B$，故 $y''=-w$ 几乎处处。这里 $A,B$ 绝对连续，所以 $y'$ 的绝对连续代表在积分分部中合法。对任意 $v\in V$，$\int y'v'=\int wv$，端点项因 $v$ 零迹消失。因此 $y=Sw$。还可看出当 $c=0$、$w\geq0$ 几乎处处且 $w$ 非零时，$Sw$ 在每个内点都严格为正，因为 $G(x,s)>0$ 对 $x,s\in(0,1)$ 成立。

## 1.3 约束在一条方程里，优化在控制空间里

固定载荷背景 $f\in H$、目标位移 $y_d\in H$、参数 $\alpha>0$ 和非空闭凸控制集 $C\subseteq H$。对控制 $u\in C$，状态为 $y(u)=S(f+u)$。把状态代入跟踪成本，得到

$$
J(u)=\frac12\|S(f+u)-y_d\|_H^2+\frac{\alpha}{2}\|u\|_H^2 .
$$

第一项衡量位移跟踪误差，第二项给控制幅度收费。强凸性在这里可以从两个平方范数直接读出来。

**定理 1.2（唯一最优控制和定量下界）。** 上述模型有唯一最优控制 $u_*\in C$。对任意 $u\in C$，

$$
J(u)-J(u_*)\geq\frac12\|S(u-u_*)\|_H^2+\frac{\alpha}{2}\|u-u_*\|_H^2.
$$

**证明。** 对任意 $u,v\in C$ 和 $\theta\in[0,1]$，展开内积的平方给出精确恒等式

$$
\begin{aligned}
(1-\theta)J(u)+\theta J(v)-J((1-\theta)u+\theta v)
=\frac{\theta(1-\theta)}{2}
\bigl(\|S(u-v)\|_H^2+\alpha\|u-v\|_H^2\bigr).
\end{aligned}
$$

记 $j_*=\inf_{u\in C}J(u)$，取 $J(u_n)\to j_*$ 的极小化列。以 $\theta=1/2$ 使用恒等式，因中点属于 $C$，可知

$$
\frac{\alpha}{8}\|u_n-u_m\|_H^2
\leq\frac{J(u_n)+J(u_m)}{2}-j_*\longrightarrow0 .
$$

故控制列在 $H$ 中 Cauchy，由 $C$ 闭有极限 $u_*\in C$。状态算子有界使 $J$ 连续，所以极限实现极小值。若两个不同控制同为极小者，取中点会由上式得到严格较小值，矛盾。最后在精确恒等式中令一个端点为 $u_*$，另一个为 $u$。对 $0<\theta<1$，使用 $J((1-\theta)u_*+\theta u)\geq J(u_*)$，除以 $\theta$ 再令 $\theta\downarrow0$，便得到定量下界。

## 1.4 一条正弦目标与一个追不到的目标

取 $c(x)=c_0\geq0$ 常数、$f=0$、$C=H$，希望跟踪 $y_d=d\phi$，其中 $d\in\mathbb R$、$\phi(x)=\sin(\pi x)$。记 $\Lambda=\pi^2+c_0$，由分部积分或弱状态方程可直接验证 $S\phi=\Lambda^{-1}\phi$。将任意控制写成 $u=A\phi+w$，其中 $(w,\phi)_H=0$。自伴性给 $Sw$ 也与 $\phi$ 正交，因此

$$
J(u)=\frac12\bigl[(A/\Lambda-d)^2+\alpha A^2\bigr]\|\phi\|_H^2
+\frac12\bigl(\|Sw\|_H^2+\alpha\|w\|_H^2\bigr).
$$

后一部分在 $w=0$ 时最小，第一部分对 $A$ 完成平方，得 $u_*=\frac{d\Lambda}{1+\alpha\Lambda^2}\phi$。目标位移的振幅若固定，状态的最佳振幅就是 $d/(1+\alpha\Lambda^2)$，由跟踪与用力成本共同决定。

如果将控制成本系数取为 $\alpha=0$，最低跟踪误差可能只有下确界。设 $c=f=0$、$C=H$ 且 $y_d=1$。多项式 $y_n(x)=1-(2x-1)^{2n}$ 在两端为零，故取 $u_n=-y_n''$ 即有 $S u_n=y_n$。用 $z=2x-1$ 积分得 $\|y_n-1\|_H^2=1/(4n+1)$，所以成本趋于零。任何零成本的状态都必须几乎处处等于 $1$，连续性又会使它处处等于 $1$，与端点零值矛盾。这个例子中，跟踪项本身无法提供定理 1.2 的控制范数估计。

## 习题

<div data-mb-exercise="elliptic-control-01-01">

**1.1** 取 $c=0$、$w=1$，求弱状态 $y=Sw$ 以及 $\int_0^1 |y'|^2$。用弱方程中的测试向量 $v=y$ 核对这个能量。

</div>

<div data-mb-exercise="elliptic-control-01-02">

**1.2** 分别令 $y_i$ 是系数 $c_i\geq0$、载荷 $w_i\in H$ 下的弱状态，其中 $c_i\in L^\infty(I;\mathbb R)$。证明

$$
\|y_1-y_2\|_V\leq \|w_1-w_2\|_H+\|c_1-c_2\|_\infty\|y_2\|_H.
$$

</div>

<div data-mb-exercise="elliptic-control-01-03">

**1.3** 令 $c=c_0\geq0$ 为常数、$C=H$，写 $\phi_j(x)=\sin(j\pi x)$。若 $f=f_1\phi_1+f_2\phi_2$ 且 $y_d=d_1\phi_1+d_2\phi_2$，求最优控制。证明其余正交方向不会改善成本，无须使用所有正弦函数的完备性。

</div>

<div data-mb-exercise="elliptic-control-01-04">

**1.4** 若 $\ell,r\in L^\infty(I;\mathbb R)$ 且 $\ell\leq r$ 几乎处处，证明 $C=\{u\in H:\ell\leq u\leq r\text{ 几乎处处}\}$ 非空、闭且凸。闭性可以使用正部函数 $s_+=\max(s,0)$ 的 Lipschitz 性。

</div>

<div data-mb-exercise="elliptic-control-01-05">

**1.5** 在第 1.4 节的正弦目标模型中，将可行集改为 $C=\{A\phi:L\leq A\leq R\}$，其中 $L,R$ 是有限实数且 $L\leq R$。求受约束的最优系数 $A_*$。

</div>
