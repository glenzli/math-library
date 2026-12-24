# 第四十四章　同一条椭球 Reeb 轨道为何能读出不同指数，怎样用全局标架固定比较

在复二维椭球面上，两条坐标圆的横向返回都是普通平面旋转。由上一章的公式，似乎只需把两个半径平方的比值代入即可求出指数。但接触平面不是一个随轨道天然固定的抽象平面：沿一周所使用的辛标架可能还额外转了一圈。坐标轴附近可以直接使用另一复坐标，而整个三球面上的接触分布有另外一份光滑全局标架；二者在闭轨道上并不按同一方式延伸。我们将把两份标架明确写出来，逐步计算每次遍历的指数、作用量与平均指数，并说明这些整数差并非返回矩阵的错误。

## 44.1 坐标轴的局部辛标架

沿用[第六章](06_contact_type_hypersurfaces_and_periodic_reeb_orbits.md)的椭球

$$
 \Sigma_{a,b}=\{(z_1,z_2)\in\mathbb C^2:|z_1|^2/a+|z_2|^2/b=1\},
 \qquad a,b>0.
$$

取 $\lambda=\frac12\sum_j(x_jdy_j-y_jdx_j)$，$\alpha=\lambda|_{\Sigma_{a,b}}$。Reeb 流与两轴周期为

$$
 \phi_t(z_1,z_2)=(e^{2it/a}z_1,e^{2it/b}z_2),
 \qquad T_1=\pi a,\quad T_2=\pi b.
 \tag{44.1}
$$

设第一轴圆为 $\gamma_1(t)=(\sqrt a e^{2it/a},0)$，第二轴类似。第一轴上的接触平面 $\xi=\ker\alpha$ 是第二复坐标方向，取常辛标架 $e_2=(0,1),Je_2=(0,i)$；第二轴用 $e_1=(1,0),Je_1=(i,0)$。这两份沿各自轴圆的标架是局部的，我们稍后与一份全局标架比较。

Reeb 流保持 $\alpha$ 和 $d\alpha$，所以限制在 $\xi$ 的导数是辛线性同构。对第 $k$ 次遍历（$k\ge1$），在上述沿轴常标架内将时间归一化到 $[0,1]$，得到

$$
 \Psi^{\rm ax}_{1,k}(s)=R(2\pi k a s/b),\qquad
 \Psi^{\rm ax}_{2,k}(s)=R(2\pi k b s/a).
 \tag{44.2}
$$

**命题 44.1（沿轴常标架的指数）。** 若 $ka/b\notin\mathbb Z$，则 $\gamma_1$ 的第 $k$ 次遍历非退化且相对于上述标架

$$
 \mu_{\rm ax}(\gamma_1^k)=2\lfloor ka/b\rfloor+1.
 \tag{44.3}
$$

交换 $a,b$ 得 $\gamma_2$ 的相应公式。

**证明。** 根据 (44.2)，末端固定向量非零恰好在 $ka/b$ 为整数时发生；其他情形中旋转路径所有交叉都正则，代入[第四十三章](43_regular_crossing_forms_and_conley_zehnder_index.md)的 (43.4) 即得。证毕。

当 $a/b$ 无理，两个轴圆任意次遍历都符合非退化条件，这将是我们在本章讨论迭代指数的主要情形。

## 44.2 从三球面构造全局接触平面的辛标架

在单位三球面 $S^3\subset\mathbb C^2$，记其标准接触形式 $\alpha_0=\lambda|_{S^3}$。用 Hermite 内积 $\langle w,v\rangle_{\mathbb C}=\bar w_1v_1+\bar w_2v_2$。向量 $v$ 切于 $S^3$ 当且仅当该内积的实部为零；$\alpha_0(v)=0$ 当且仅当其虚部为零。于是

$$
 \xi_{0,w}=\{v\in\mathbb C^2:\bar w_1v_1+\bar w_2v_2=0\}.
$$

取 $E(w)=(-\bar w_2,\bar w_1)$，则 $E(w)$ 光滑非零，属于 $\xi_{0,w}$ 且 $|E(w)|=1$。所以 $(E,JE)$ 是全局辛标架：$d\alpha_0(E,JE)=1$。

从球面到椭球定义径向映射

$$
 H(w)=h(w)w,\qquad
 h(w)=\left(|w_1|^2/a+|w_2|^2/b\right)^{-1/2}.
 \tag{44.4}
$$

它是光滑微分同胚，逆为 $z\mapsto z/|z|$。

**命题 44.2（径向像的全局辛标架）。** 有

$$
 H^*\alpha=h^2\alpha_0,
$$

因此在 $z=H(w)$ 定义

$$
 \mathcal E(z)=h(w)^{-1}dH_w(E(w)),\qquad
 \mathcal F(z)=h(w)^{-1}dH_w(JE(w))
 \tag{44.5}
$$

得到椭球接触平面的全局辛标架。

**证明。** 对切向量 $v$，$dH_w(v)=h v+dh_w(v)w$。利用 $\lambda_z(u)=\frac12\operatorname{Im}\langle z,u\rangle_{\mathbb C}$ 得

$$
 \lambda_{H(w)}(dH_w(v))
 =\frac12\operatorname{Im}(h^2\langle w,v\rangle_{\mathbb C}+h\,dh_w(v)|w|^2)
 =h^2\lambda_w(v),
$$

因第二项为实数。故 $dH$ 将 $\xi_0$ 同构到 $\xi$。取外微分，在 $\xi_0$ 的两向量上 $d(h^2)\wedge\alpha_0$ 项为零，故 $H^*d\alpha|_{\xi_0}=h^2 d\alpha_0|_{\xi_0}$。式 (44.5) 的缩放正好消去这个因子，所以 $d\alpha(\mathcal E,\mathcal F)=1$。证毕。

这份标架的意义是：不只给出闭轨道上的向量，还在整个椭球保持连续的辛基。因为椭球与 $S^3$ 微分同胚，所有轴圆可缩；该标架特别能沿任一缩圈圆盘延拓。用全局标架截取的闭轨道指数，可以避免把仅局部定义的标架未经检查当作圆盘延拓标架。

## 44.3 全局标架如何多出一次旋转

在第一轴上，$w=(e^{i\vartheta_1},0)$，$\vartheta_1=2t/a$。此时 $E(w)=(0,e^{-i\vartheta_1})$，$h=\sqrt a$，且 $dh$ 在第二坐标方向为零（函数 $|w_1|^2/a+|w_2|^2/b$ 在该方向的一阶变化为零）。由 (44.5)，$\mathcal E=(0,e^{-i\vartheta_1}),\ \mathcal F=(0,ie^{-i\vartheta_1})$。即全局标架相对于沿轴常标架旋转 $-\vartheta_1$。

在第二轴上，$w=(0,e^{i\vartheta_2})$，$E(w)=(-e^{-i\vartheta_2},0)$，因此两份标架的关系为 $-e^{-i\vartheta_2}$ 乘法（另有不随时间改变的负号，在线性路径前后抵消）。

**定理 44.3（全局标架中的迭代指数）。** 对非退化的第 $k$ 次遍历，有

$$
 \begin{aligned}
 \mu_{\rm glob}(\gamma_1^k)&=2k+2\lfloor ka/b\rfloor+1,\\
 \mu_{\rm glob}(\gamma_2^k)&=2k+2\lfloor kb/a\rfloor+1.
 \end{aligned}
 \tag{44.6}
$$

各结果分别在 $ka/b\notin\mathbb Z$ 和 $kb/a\notin\mathbb Z$ 条件下成立。

**证明。** 第一轴的移动标架从 $C(0)=I$ 变为 $C(t)=R(-2t/a)$。同一流导数相对于移动标架变为
$C(t)^{-1}R(2t/b)C(0)=R(2t/a+2t/b)$。取 $t=k\pi a\,s$ 得归一化路径 $R(2\pi k(1+a/b)s)$。第二轴同样计算得 $R(2\pi k(1+b/a)s)$；常负号抵消。末端与 (44.2) 相同，因为添加的 $2\pi k$ 是整圈。由 (43.4)，第一条指数为 $2\lfloor k(1+a/b)\rfloor+1$，即第一式；第二式对称。证毕。

若 $a=b$，轴轨道第一次遍历就退化，此时 (44.6) 的非退化假设不成立。虽然形式代入会产生整数，不能把它称为该退化轨道的普通 Conley–Zehnder 指数。

## 44.4 作用量、平均指数与迭代的变化

因 $\alpha(R_\alpha)=1$，第 $k$ 次遍历的作用量为 $kT_i$。当 $a/b$ 无理时，沿全局标架定义平均指数

$$
 \widehat\mu_i=\lim_{k\to\infty}\frac{\mu_{\rm glob}(\gamma_i^k)}k.
$$

**推论 44.4（平均指数及误差）。** 对两条轴圆分别有

$$
 \widehat\mu_1=2(1+a/b),\quad \widehat\mu_2=2(1+b/a),\qquad
 \left|\mu_{\rm glob}(\gamma_i^k)-k\widehat\mu_i\right|<1.
 \tag{44.7}
$$

而且相对于作用量的平均指数比率相同：

$$
 \frac{\widehat\mu_1}{T_1}
 =\frac{\widehat\mu_2}{T_2}
 =\frac2\pi\left(\frac1a+\frac1b\right).
 \tag{44.8}
$$

**证明。** 由 (44.6) 及 $\lfloor x\rfloor=x-\{x\}$，
$\mu_{\rm glob}(\gamma_1^k)-2k(1+a/b)=1-2\{ka/b\}$，无理条件使小数部分严格介于零和一；第二条同理。除以 $k$ 取极限得到平均指数。代入 $T_1=\pi a,T_2=\pi b$ 得 (44.8)。证毕。

在无理椭球中所有闭轨道都是两个轴圆的遍历，且全局标架下每个指数至少为 $3$，因为 $k\ge1$ 且两个比值都正。相比之下，若 $a<b$，第一轴的一次遍历在沿轴常标架中指数为 $1$。这不是几何矛盾，而是不同标架引起的完整旋转计数差。若要将这些指数用于进一步的轨道链复形或闭轨道比较，必须保持平凡化约定一致。

## 习题

<div data-mb-exercise="ch44-ex01">

**练习 44.1。** 令 $a=1,b=\sqrt2$。计算两轴圆的作用量以及各自在两份标架中的第一次遍历指数。

</div>

<div data-mb-exercise="ch44-ex02">

**练习 44.2。** 令 $a/b=2/5$。分别找出两个轴圆最早发生退化的遍历次数，计算此前最后一次非退化遍历的全局标架指数。

</div>

<div data-mb-exercise="ch44-ex03">

**练习 44.3。** 在单位球面直接验证 $E(w)=(-\bar w_2,\bar w_1)$ 属于 $\ker\alpha_0$，并证明 $d\alpha_0(E,JE)=1$；为什么该标架不会在任一轴圆上消失？

</div>

<div data-mb-exercise="ch44-ex04">

**练习 44.4。** 当 $a/b=\sqrt2$ 时，求第一轴第 $1,2,3,4$ 次遍历的全局标架指数，验证各值与 $k\widehat\mu_1$ 的差严格小于一。

</div>

<div data-mb-exercise="ch44-ex05">

**练习 44.5。** 同时将 $a,b$ 乘以正数 $c$，说明非退化条件、两类指数、平均指数、作用量和式 (44.8) 的比率各如何变化。

</div>
