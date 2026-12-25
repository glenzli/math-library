# 第一百七十二章　边界 Levi 形式的传递与复切横截性

适当全纯映射的边界行为不只决定其值域是否靠近目标域的边界，也限制其微分如何作用在复切方向上。如果映射在边界有足够正则性，那么两个定义函数的比例会在边界引入一个实标量，Levi 形式恰按这个标量传递。本章先从局部微分求出这个公式，并分开讨论标量非零（横截性）及边界严格拟凸性各自承担什么作用。然后在单位球上用 Schwarz 引理证明标量严格为正，不必预先引入更强的边界正则性理论。

## 172.1　定义函数与边界比例

设 $\Omega\subset\mathbb C^n$、$\Omega'\subset\mathbb C^N$ 为具有光滑边界的域，关注 $x\in\partial\Omega$ 与 $y=F(x)\in\partial\Omega'$ 的邻域。令 $\rho,\rho'$ 为 $C^3$ 实值局部定义函数，域分别由 $\rho<0,\rho'<0$ 刻画，并且各边界上 $d\rho,d\rho'$ 非零。这里假设映射 $F:\Omega\to\Omega'$ 在 $x$ 的闭域邻域有 $C^3$ 延拓到开邻域（开邻域外侧不要求全纯），且局部将源边界送入目标边界。

在 $x$ 附近，可以用 $\rho$ 作为一枚实坐标（实隐函数定理），其余坐标记为 $\xi$，令 $t=\rho$。在这些坐标中 $q=\rho'\circ F$ 是 $C^3$ 实函数且 $q(\xi,0)=0$。由微积分基本定理，

$$
                 q(\xi,t)=t\int_0^1\frac{\partial q}{\partial t}(\xi,st)\,ds.
$$

因此在源边界邻域有一个 $C^2$ 实函数 $h$ 使

$$
                            \rho'\circ F=h\,\rho.
\tag{172.1}
$$

这样的 $h$ 在边界上的值由内侧比例的连续延拓唯一确定；源域内两定义函数均负，所以 $h$ 在内侧严格正，在边界不小于零。边界上的 $h(x)>0$ 是附加的横截性条件，也即目标定义函数的复合对源定义函数有非零一阶法向变化，因为边界上微分为

$$
                   d(\rho'\circ F)_x=h(x)d\rho_x.
\tag{172.2}
$$

因此映射的实微分在该点没有把整个源环境切空间都送进目标边界的实切空间。不能单从两定义函数符号一致就推出 $h(x)>0$；例如实坐标中将负半轴映入负半轴的函数 $q(t)=t^3$，边界比例是 $t^2$，在零点等于零。这说明即使边界对应关系成立，仍需要控制法向的一阶行为。

## 172.2　复切向量与 Levi 链式法则

沿用第 7、41 章的约定，复切空间为

$$
 T_x^{1,0}\partial\Omega
      =\{v\in\mathbb C^n:\partial\rho_x(v)=0\},\qquad
 \partial\rho_x(v)=\sum_j \rho_{z_j}(x)v_j .
$$

在闭域边界上，全纯映射的 Cauchy–Riemann 方程以及需要的一阶、二阶导数关系由内侧连续延拓保持。于是由 (172.1) 在边界求 $(1,0)$ 微分，

$$
                     \partial\rho'_y(F'(x)v)
                                        =h(x)\partial\rho_x(v),
                     \qquad v\in\mathbb C^n .
\tag{172.3}
$$

特别地，复 Jacobian 矩阵 $F'(x)$ 把源复切空间映入目标复切空间。对一个 $C^2$ 实函数 $\rho$ 的 Levi 形式，写

$$
    \mathcal L_\rho(x;v)=
       \sum_{j,k}\frac{\partial^2\rho}
              {\partial z_j\partial\bar z_k}(x)v_j\bar v_k.
$$

在域内，因 $F$ 全纯，对 $\rho'\circ F$ 作复混合导数时不会出现 $F$ 本身的混合导数，所以由链式法则

$$
    \mathcal L_{\rho'\circ F}(x;v)
       =\mathcal L_{\rho'}(F(x);F'(x)v).
\tag{172.4}
$$

该式在边界同样成立，因为两边所需导数连续至边界。另一方面利用 (172.1) 计算左侧：

$$
 \begin{aligned}
 \mathcal L_{h\rho}(x;v)
 &=h(x)\mathcal L_\rho(x;v)+\rho(x)\mathcal L_h(x;v)\\
 &\quad+\partial h_x(v)\overline{\partial\rho_x(v)}
                   +\partial\rho_x(v)\overline{\partial h_x(v)} .
 \end{aligned}
$$

若 $x\in\partial\Omega$、$v$ 为复切向量，最后三项均消失，得到

$$
       \mathcal L_{\rho'}(F(x);F'(x)v)
            =h(x)\mathcal L_\rho(x;v)
            \qquad (v\in T_x^{1,0}\partial\Omega).
\tag{172.5}
$$

这说明 Levi 传递只对复切向量有这么简洁的比例；对于一般向量，忽略定义函数比例 $h$ 的导数项会产生错误。

**定理 172.1。** 在以上局部条件下，若源边界在 $x$ 处严格拟凸（即 $\mathcal L_\rho(x;v)>0$ 对一切非零复切向量成立）且 $h(x)>0$，则 $F'(x)$ 作为复线性映射 $\mathbb C^n\to\mathbb C^N$ 是单射。

**证明。** 若 $F'(x)v=0$，由 (172.3) 及 $h(x)>0$ 推出 $\partial\rho_x(v)=0$，所以 $v$ 为复切向量。再由 (172.5)，$h(x)\mathcal L_\rho(x;v)=0$。若 $v$ 非零，严格拟凸性将使左侧为正，矛盾。因此 $v=0$，证明单射。特别地，若 $N=n$，复 Jacobian 行列式在该边界点非零。证毕。目标边界甚至不必在所有复切方向严格正，本定理只通过 (172.5) 使用目标 Levi 形式在像方向的数值。

## 172.3　球映射的横截性下界

令 $F:\mathbb B^n\to\mathbb B^N$ 为适当全纯映射，并假设 $F$ 有闭球的 $C^3$ 邻域延拓。由 (171.1)，它把球面送入球面。取标准定义函数

$$
            \rho(z)=|z|^2-1,\qquad
            \rho'(w)=|w|^2-1 .
$$

设 $a=F(0)\in\mathbb B^N$，记 $\Phi_a$ 为第 18 章的球自同构，将 $a$ 送到原点。令 $G=\Phi_a\circ F$，则 $G(0)=0$。我们先证明 $|G(z)|\le|z|$：对 $z=r\zeta$、$|\zeta|=1$ 和任意目标单位向量 $u$，函数 $\lambda\mapsto\langle G(\lambda\zeta),u\rangle$ 是一元圆盘到闭模小于一的全纯函数，且在 $0$ 为零，所以由一元 Schwarz 引理有 $|\langle G(r\zeta),u\rangle|\le r$。在单位 $u$ 取上确界即得所求。

第 18 章球自同构的精确边界距离恒等式给

$$
 1-|G(z)|^2=\frac{(1-|a|^2)(1-|F(z)|^2)}
                              {|1-\langle F(z),a\rangle|^2}.
$$

从而

$$
 \frac{1-|F(z)|^2}{1-|z|^2}
 \ge \frac{|1-\langle F(z),a\rangle|^2}{1-|a|^2}
 \ge \frac{1-|a|}{1+|a|}>0.
\tag{172.6}
$$

第一不等式来自 $1-|G(z)|^2\ge1-|z|^2$；第二不等式来自 $|1-\langle F(z),a\rangle|\ge1-|a|$。内侧的这项比值就是 (172.1) 中 $h$，它连续延拓到球面，所以 $h$ 在一切边界点均有同一个严格正下界。这也给出了该类球映射的统一横截性。

由于 $\rho(z)=|z|^2-1$ 的 Levi 形式为 $|v|^2$，将 (172.5) 用于球面，得到

$$
                  |F'(x)v|^2=h(x)|v|^2
                                     \quad
                  (|x|=1,\ \langle v,x\rangle=0).
\tag{172.7}
$$

所以在复杂方向意义下，微分在球面的复切超平面上恰为一个等距乘标量的映射。与 (172.3) 结合可知 $F'(x)$ 在全部复环境切空间单射；特别当 $N=n$ 时，其行列式在所有边界点非零。本章没有要求 $F$ 延拓后在球外也全纯；仅用内侧的全纯性和边界处足够光滑的二阶信息。

## 172.4　Whitney 映射的直接验证

回到第 171 章的 Whitney 型映射 $W(z)=(z',z_nz',z_n^2)$。从 (171.10) 可知其球边界定义函数比例 $h(z)=1+|z_n|^2$。对球面 $|z|=1$ 及复切向量 $v$（即 $\langle v,z\rangle=0$），直接微分得

$$
              W'(z)v=(v',\,v_n z'+z_n v',\,2z_n v_n).
$$

记 $\langle v',z'\rangle=-v_n\bar z_n$，计算平方模得

$$
 \begin{aligned}
 |W'(z)v|^2
 &=|v'|^2+|v_n|^2|z'|^2+|z_n|^2|v'|^2
          +2\operatorname{Re}(v_n\bar z_n\langle z',v'\rangle)
          +4|z_n|^2|v_n|^2\\
 &=(1+|z_n|^2)|v'|^2
            +(1-|z_n|^2+4|z_n|^2-2|z_n|^2)|v_n|^2\\
 &=(1+|z_n|^2)|v|^2 .
 \end{aligned}
$$

这恰为 (172.7)。该映射虽在球面上满秩，却不一定在内部单射（在 $z'=0$ 的轴线上有二次映射折叠）。因此边界微分的满秩不能不经进一步论证就断言整个映射是双全纯自同构。下一章将说明在同维情况下如何结合 Hartogs 延拓排除内部临界点。

## 习题

<div data-mb-exercise="ch172-ex01">

**练习 172.1。** 局部设 $q(\xi,t)$ 是 $C^3$ 实函数且 $q(\xi,0)=0$。证明它可写成 $q=t h$，其中 $h$ 为 $C^2$，求 $h(\xi,0)$。

</div>

<div data-mb-exercise="ch172-ex02">

**练习 172.2。** 在 (172.1) 的假设下逐项计算 $\mathcal L_{h\rho}$，并指出哪些项在边界复切向量上消失，推导 (172.5)。

</div>

<div data-mb-exercise="ch172-ex03">

**练习 172.3。** 若 $F:\mathbb B^n\to\mathbb B^N$ 全纯且 $F(0)=0$，利用任意一元复直线及目标线性泛函证明 $|F(z)|\le|z|$。若另有边界延拓及定义函数比例 $h$，证明在球面上 $h\ge1$。

</div>

<div data-mb-exercise="ch172-ex04">

**练习 172.4。** 对球自同构 $\Phi_a$，计算其精确的定义函数比例 $h(x)$（$|x|=1$），并核对 (172.6) 的统一下界。

</div>

<div data-mb-exercise="ch172-ex05">

**练习 172.5。** 对齐次 Veronese 型球映射 $V_d$ 求定义函数比例在球面上的值，并用 (172.7) 求其在复切向量上的微分范数。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十二章)
