# 第十三章　Riemann 映射定理

上半平面和单位圆盘的轮廓不同，仍能用分式线性变换一一对应。若把圆盘换成一块边缘很不规则的平面区域，能不能也找到这样的全纯坐标？关键条件不是边界是否光滑，而是域内的闭路能否始终留在域内缩成一点。

证明的第一步是用这个拓扑条件选出全域单值平方根。借它先把域单射地送进圆盘，再用上一章的正规族找出在指定点伸展最快的映射。只要圆盘内还漏着一点，就还能让伸展更快，因而最优映射不能漏点。

## 13.1 为什么有的平方根能在整个域上定义

**定义 13.1（单连通域）。** 若域 $\Omega\subseteq\mathbb C$ 内每条连续闭路 $\gamma:[0,1]\to\Omega$ 都能在固定基点下缩为常值路径，就称 $\Omega$ 单连通。具体地，记 $a=\gamma(0)=\gamma(1)$，要求存在连续映射 $H:[0,1]^2\to\Omega$，满足
$$
H(s,0)=\gamma(s),\qquad H(s,1)=a,\qquad H(0,t)=H(1,t)=a
$$
对所有 $s,t\in[0,1]$ 成立。例如，凸域内可取 $H(s,t)=(1-t)\gamma(s)+ta$。

**命题 13.2（单连通域上的原函数）。** 设 $\Omega$ 单连通，$f:\Omega\to\mathbb C$ 全纯。则存在全纯函数 $P:\Omega\to\mathbb C$ 满足 $P'=f$。

**证明。** [第三章](03_primitives_and_cauchy_formula.md)定理 3.5 给出了每个包含于 $\Omega$ 的开圆盘上的原函数。先用它们为连续路径 $\gamma:[0,1]\to\Omega$ 定义增量，不要求路径可微。取分割 $0=t_0<\cdots<t_m=1$，使每段的像落在某个包含于 $\Omega$ 的开圆盘 $B_j$ 内。这样的分割存在：路径的像紧，选取统一足够小的圆盘半径，再用 $\gamma$ 的一致连续性。若 $\Omega=\mathbb C$，圆盘半径可直接固定为 $1$。令 $P_j$ 是 $f$ 在 $B_j$ 上的一个原函数，定义沿路径的增量为
$$
I_f(\gamma)=\sum_{j=1}^m\bigl(P_j(\gamma(t_j))-P_j(\gamma(t_{j-1}))\bigr).
$$
细分时，原先同一圆盘里的项相互抵消，保留原增量。比较任意两种分割，取公共细分；在每个小段，两种原函数所在的圆盘都包含这段像，圆盘交集非空且凸。两原函数的差在交集上的导数为零，因而为常数，所以它们给出同样的两端差。这样定义与分割及圆盘无关。分割也表明反向走时增量取负，依次走两条相接路径时两增量相加。若整条路径落在单个这样的圆盘，增量就是该圆盘原函数的端点差。

任取闭路 $\gamma$，令 $H$ 为定义 13.1 中的收缩。$H$ 的像紧，故存在 $\delta>0$，使以像中任一点为中心、半径为 $\delta$ 的开圆盘都留在 $\Omega$。由 $H$ 的一致连续性，可把参数方形分成足够细的方格，使每个小格的整个像都落在一个这样的圆盘里。沿每个小格的四条有向边取像路径的增量，四项之和为零，因为都可用同一原函数而端点两两抵消。对所有小格求和时，共享边出现两次且方向相反，故只剩参数方形外边界的增量。除 $\gamma$ 所在边之外，其余三边的像都是常值路径，故 $I_f(\gamma)=0$。

固定 $a\in\Omega$。域内任意两点可用折线连接：从 $a$ 出发可达的点集及其相对补集都在 $\Omega$ 中开，因为每个点都有一个留在域内的小圆盘。由连通性，可达点集就是 $\Omega$。定义 $P(z)=I_f(\gamma)$，其中 $\gamma$ 是任意从 $a$ 到 $z$ 的连续路径。两条这样的路径一正一反相接组成闭路，增量为零，所以 $P$ 与选择无关。在任意 $z$ 附近取小圆盘，先走到 $z$ 再沿线段走到 $w$，可知 $P(w)-P(z)$ 等于该圆盘原函数的两端差。因此 $P'(z)=f(z)$ 对所有 $z$ 成立。

**推论 13.3（无零点全纯函数的对数与根）。** 设 $\Omega$ 单连通，$g:\Omega\to\mathbb C$ 全纯且处处非零。则存在全纯函数 $L$ 使 $e^L=g$；每个整数 $m\ge2$ 都有全纯函数 $h$ 使 $h^m=g$。

**证明。** 对全纯函数 $g'/g$ 用命题 13.2，取其原函数 $Q$。固定 $a\in\Omega$，在这一个点用极坐标选 $\lambda$ 使 $e^\lambda=g(a)$，置 $L(z)=Q(z)-Q(a)+\lambda$。则
$$
(ge^{-L})'=e^{-L}(g'-gL')=0.
$$
域连通，故 $ge^{-L}$ 是常数；它在 $a$ 处等于 $1$。因此 $e^L=g$，再取 $h=e^{L/m}$ 即可。

若不要求单连通，对数不一定存在。例如若在 $\mathbb C\setminus\{0\}$ 上有 $e^{L(z)}=z$，则求导给出 $L'(z)=1/z$，但是 $1/z$ 沿单位圆周的积分是 $2\pi i$（[第二章](02_complex_line_integrals_and_cauchy.md)例 2.7），而原函数的导数沿闭路积分必须为零。

## 13.2 最大的导数在哪个映射上取得

**定义 13.4（双全纯映射）。** 若 $F:\Omega\to V$ 是全纯双射，其逆 $F^{-1}:V\to\Omega$ 也全纯，则称 $F$ 为两个平面域之间的双全纯映射。由于[第十章](10_open_mapping_and_schwarz_pick.md)推论 10.3 给出的全纯局部逆，单射全纯函数在其开像集上总有全纯逆。在本章，称两个域共形等价，就是说它们之间存在双全纯映射。

**定理 13.5（Riemann 映射定理）。** 设 $\Omega\subsetneq\mathbb C$ 为单连通域，$a\in\Omega$。则存在唯一的双全纯映射 $F:\Omega\to\mathbb D$，满足
$$
F(a)=0,\qquad F'(a)>0.
$$
这里 $F'(a)>0$ 表示复导数是正实数。定理只断言内部的映射，不要求它延拓到边界。

**证明。** 依次解决候选是否存在、最大导数是否取得、最大者是否满射。

**先构造一个单射候选。** 取 $p\in\mathbb C\setminus\Omega$。由推论 13.3，$\Omega$ 上有全纯 $s$ 满足 $s(z)^2=z-p$。$s$ 处处非零，且相同的 $s$ 值平方后必得到相同的 $z$，故 $s$ 单射。若同时有 $v,-v\in s(\Omega)$，平方同样迫使两原像相同，于是 $v=-v$，与 $v\ne0$ 矛盾。因此 $s(\Omega)$ 与 $-s(\Omega)$ 不相交。设 $b=s(a)$。由开映射定理，存在 $\eta>0$ 使 $D(b,\eta)\subset s(\Omega)$，取负可得 $D(-b,\eta)$ 与 $s(\Omega)$ 不相交。于是
$$
g(z)=\frac{1}{s(z)+b}
$$
在 $\Omega$ 上全纯且单射，并且 $|g(z)|\le 1/\eta$。函数 $(\eta/3)(g-g(a))$ 把 $a$ 送到 $0$，其模至多 $2/3$。它仍单射，导数在 $a$ 非零，乘一个单位复数即可使该处导数为正实数。

**取达到最大导数的候选。** 记 $\mathcal S$ 为所有全纯单射 $f:\Omega\to\mathbb D$ 中满足 $f(a)=0$、$f'(a)>0$ 的函数族。上一步说明 $\mathcal S$ 非空。选择 $r>0$ 使 $\overline{D(a,r)}\subset\Omega$，Cauchy 系数界给出每个 $f$ 都满足 $f'(a)\le 1/r$，所以
$$
M=\sup\{f'(a):f\in\mathcal S\}
$$
是有限的正实数。取 $f_n\in\mathcal S$，使 $f_n'(a)\to M$。因 $|f_n|\le 1$，由[第十二章](12_normal_families_and_hurwitz.md)定理 12.4 可抽出局部一致收敛的子列，记其限为 $F$。定理 12.2 给出 $F$ 全纯且 $F'(a)=M$，并且 $F(a)=0$。逐点取极限得 $|F|\le 1$；若在内点取到 $1$，最大模原理就迫使 $F$ 恒定，与 $F'(a)>0$ 矛盾。于是 $F(\Omega)\subset\mathbb D$。又由推论 12.7，非恒定的 $F$ 仍单射，故 $F\in\mathcal S$。

**漏点时可以增大导数。** 假设存在 $c\in\mathbb D\setminus F(\Omega)$。因 $F(a)=0$，有 $0<|c|<1$。记
$$
\phi_c(w)=\frac{w-c}{1-\overline c\,w},
$$
即第十章的圆盘自同构。函数 $u=\phi_c\circ F$ 处处非零，且 $|u|<1$。由推论 13.3，存在全纯 $v$ 满足 $v^2=u$，因而 $|v|<1$；若 $v$ 在两点取同值，平方后 $u$ 在两点同值，故 $v$ 也单射。令 $d=v(a)$，则 $d^2=u(a)=-c$，所以 $|d|=\sqrt{|c|}$。 正规化 $v$：取 $G=\phi_d\circ v$，则 $G:\Omega\to\mathbb D$ 全纯且单射，且 $G(a)=0$。微分 $v^2=u$ 得 $2d\,v'(a)=\phi_c'(0)F'(a)$，而 $\phi_c'(0)=1-|c|^2$、$\phi_d'(d)=1/(1-|d|^2)$。从而
$$
|G'(a)|
=\frac{1-|c|^2}{2\sqrt{|c|}\,(1-|c|)}F'(a)
=\frac{1+|c|}{2\sqrt{|c|}}F'(a)
>F'(a).
$$
末一不等式等价于 $(1-\sqrt{|c|})^2>0$。乘以适当的单位复数后，$G$ 就属于 $\mathcal S$，其导数比 $M$ 还大，这与 $M$ 的定义矛盾。因此 $F(\Omega)=\mathbb D$。定义 13.4 所述局部逆保证全域的逆全纯。

**唯一性。** 若 $F_1,F_2$ 都满足要求，$A=F_2\circ F_1^{-1}$ 是固定 $0$ 的圆盘自同构。分别对 $A$ 与 $A^{-1}$ 使用 Schwarz 引理，得 $|A'(0)|\le1$ 且 $1/|A'(0)|\le1$。所以 $|A'(0)|=1$；等号情形说明 $A$ 是旋转。由于 $A'(0)=F_2'(a)/F_1'(a)>0$，旋转系数只能为 $1$，故 $F_1=F_2$。

若 $\Omega=\mathbb C$，任何 $\Omega\to\mathbb D$ 的全纯函数都是有界整函数，由[第四章](04_holomorphic_power_series_and_liouville.md)的 Liouville 定理必为常数，因此真子域条件不能删去。

## 13.3 这张坐标在基点处放大了多少

**定义 13.6（共形半径）。** 在定理 13.5 的条件下，以 $F$ 表示 $\Omega$ 到 $\mathbb D$ 在 $a$ 处的正规化映射，称
$$
\rho_\Omega(a)=\frac{1}{F'(a)}
$$
为 $\Omega$ 在 $a$ 的共形半径。等价地，它是逆映射 $F^{-1}$ 在圆心的正导数。

**推论 13.7（导数界不要求候选单射）。** 设 $\Omega,a,F$ 如定理 13.5。任意全纯函数 $h:\Omega\to\mathbb D$ 若满足 $h(a)=0$，则 $|h'(a)|\le F'(a)$；取等号当且仅当 $h=\lambda F$，其中 $|\lambda|=1$。

**证明。** 对 $h\circ F^{-1}:\mathbb D\to\mathbb D$ 在 $0$ 应用 Schwarz 引理。它固定 $0$，导数是 $h'(a)/F'(a)$；其导数取单位模的情形恰为旋转，给出所述等号条件。

**例 13.8（上半平面）。** 对 $\mathbb H=\{z:\operatorname{Im}z>0\}$ 和 $a=x+iy\in\mathbb H$（$x,y\in\mathbb R$、$y>0$），取
$$
F(z)=i\frac{z-a}{z-\overline a}.
$$
由 $|z-\overline a|^2-|z-a|^2=4y\operatorname{Im}z>0$，可知 $|F(z)|<1$。反过来，给定 $w\in\mathbb D$，令 $u=w/i$，解出 $z=(a-u\overline a)/(1-u)$。此 $z$ 的虚部为 $y(1-|u|^2)/|1-u|^2>0$，因此这就是全纯逆。又 $F(a)=0$，$F'(a)=i/(a-\overline a)=1/(2y)$，故 $\rho_{\mathbb H}(a)=2y$。在这个例子里，共形半径是基点到边界直线距离的两倍，不是同一个数。

**例 13.9（带割线的平面）。** 令 $S=\mathbb C\setminus(-\infty,0]$。右半平面到 $S$ 的平方映射是全纯双射：对 $z\in S$，写 $z=|z|e^{i\theta}$，其中 $-\pi<\theta<\pi$，唯一实部为正的平方根是 $|z|^{1/2}e^{i\theta/2}$。它是平方映射的全纯逆，记作 $s(z)$。右半平面凸，它的闭路可收缩；经平方映射带回，$S$ 的闭路也可收缩。将右半平面用 $(u-1)/(u+1)$ 送到 $\mathbb D$：分母不为零，且 $|u+1|^2-|u-1|^2=4\operatorname{Re}u>0$；逆式 $(1+w)/(1-w)$ 在圆盘上实部为正。两次变换复合给出
$$
F(z)=\frac{s(z)-1}{s(z)+1}.
$$
在 $a=1$ 处，$s(1)=1$、$s'(1)=1/2$，由链式法则 $F'(1)=1/4$，所以 $\rho_S(1)=4$。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1（把水平带域送进圆盘）。** 设 $h>0$，$S_h=\{z\in\mathbb C:|\operatorname{Im}z|<h\}$。先用指数函数把 $S_h$ 双全纯地映到右半平面，再求 $S_h$ 到单位圆盘在 $0$ 处的正规化映射与 $\rho_{S_h}(0)$。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2（域扩大，共形半径怎样变）。** 设 $\Omega_1\subseteq\Omega_2\subsetneq\mathbb C$ 都是单连通域，$a\in\Omega_1$。证明 $\rho_{\Omega_1}(a)\le \rho_{\Omega_2}(a)$，而且等号当且仅当两域相等。再设 $\Omega=\Omega_1$，$d=\operatorname{dist}(a,\mathbb C\setminus\Omega)$。证明 $\rho_\Omega(a)\ge d$；若 $\Omega\subseteq D(a,R)$，证明 $\rho_\Omega(a)\le R$，并分别指出两个界的等号情形。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3（环域不能跳过单连通假设）。** 对实数 $0<r<R<\infty$，令 $A=\{z:r<|z|<R\}$。不直接引用单连通性不变，证明不存在 $A$ 到 $\mathbb D$ 的双全纯映射。若存在这种映射，可尝试把 $1/z$ 在 $A$ 上的原函数问题移到 $\mathbb D$ 上。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4（换坐标的尺度因子）。** 设 $g:\Omega_1\to\Omega_2$ 是两个平面单连通真子域之间的双全纯映射。对 $a\in\Omega_1$ 证明
$$
\rho_{\Omega_2}(g(a))=|g'(a)|\,\rho_{\Omega_1}(a).
$$
再对 $b\in\mathbb C$、$R>0$ 和 $a\in D(b,R)$，计算 $\rho_{D(b,R)}(a)$。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5（从内部增加区域）。** 设 $\Omega_n$（$n\ge1$）是递增的一列单连通域，$\Omega=\bigcup_n\Omega_n\subsetneq\mathbb C$，且 $a\in\Omega_1$。证明 $\Omega$ 单连通。记 $F_n,F$ 分别为 $\Omega_n,\Omega$ 到 $\mathbb D$ 在 $a$ 处的正规化映射。证明 $\rho_{\Omega_n}(a)\uparrow\rho_\Omega(a)$，并证明 $F_n\to F$ 在 $\Omega$ 的每个紧集上一致成立（对该紧集，只讨论定义域已包含它的充分大的 $n$）。

</div>
