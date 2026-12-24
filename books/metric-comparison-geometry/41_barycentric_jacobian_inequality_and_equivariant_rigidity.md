# 第四十一章　重心映射的体积为什么不能增加，达到等号时怎样恢复整个等距映射

边界重心延拓的微分可以用目标方向协方差和源目标交叉协方差表示。若只用 Hessian 的最小特征值来估计，靠近边界时可能出现很大的放大率；但体积依赖所有方向的乘积，协方差迹固定为一正好限制了这种同时放大。本章把关键行列式不等式逐项证明，明确三维以上才成立的原因，并进一步说明体积 Jacobian 在一点取等为什么已经迫使边界同胚来自双曲等距映射。

## 41.1 一个仅依赖维数的特征值极值问题

设 $n\ge3$，$\lambda_i>0$，$\sum_i\lambda_i=1$。考虑

$$
G(\lambda_1,\ldots,\lambda_n)
=\frac{\prod_i \sqrt{\lambda_i}}{\prod_i(1-\lambda_i)}.
$$

我们证明精确上界与唯一等号：

$$
\boxed{G(\lambda)\le \frac{n^{n/2}}{(n-1)^n},\qquad
\text{等号恰在所有 }\lambda_i=1/n.}
\tag{41.1}
$$

先检查开单纯形边界。若某个特征值趋零而所有特征值都远离一，则分母保持正下界，$G\to0$。若 $\lambda_1\to1$（重新编号无妨），写 $s=1-\lambda_1$，其余特征值之和为 $s$。由算术几何平均，

$$
G(\lambda)
\le \frac{\sqrt{1-s}}{\prod_{i=2}^n(1-\lambda_i)}
      \frac{s^{(n-3)/2}}{(n-1)^{(n-1)/2}} .
\tag{41.2}
$$

当 $n\ge4$，该上界趋零；当 $n=3$，极限上界至多 $1/2$。而均匀点的值在 $n=3$ 为 $3\sqrt3/8>1/2$，在其他维为严格正。因此全局最大值必在开单纯形内部取得：任取最大化序列，由闭单纯形紧性可取子列极限，刚刚的边界估计排除极限位于边界。

## 41.2 内部驻点为什么只能是均匀点

取对数 $g(t)=\frac12\log t-\log(1-t)$。内部最大点的 Lagrange 乘子条件使每个 $g'(\lambda_i)$ 相同，而

$$
g'(t)=\frac{1+t}{2t(1-t)},\qquad
g''(t)=-\frac1{2t^2}+\frac1{(1-t)^2}.
$$

固定 $g'(t)$ 的值，方程至多有两个根；如果有两个，设它们为 $a<b$。由于 $g'$ 在 $(0,\sqrt2-1)$ 严格下降，在 $(\sqrt2-1,1)$ 严格上升，两个根必分处转折点两侧，所以 $g''(b)>0$。

如果较大根 $b$ 在最大点中至少出现两次，对这两个坐标分别作 $+\epsilon,-\epsilon$ 变动，约束不变，一阶变分零而二阶变分为 $2g''(b)>0$，与最大点矛盾。故若非均匀，则只能有一个较大根 $b$，其余 $n-1$ 个均为小根 $a$。由两根的导数相等，

$$
\frac{1+a}{a(1-a)}=\frac{1+b}{b(1-b)}
\quad\Longrightarrow\quad
(b-a)(1-a-b-ab)=0.
$$

因为 $a\ne b$，必有 $a+b+ab=1$。再与 $b+(n-1)a=1$ 相减，得到 $(n-2)a=ab$，即 $b=n-2$（$a>0$）。在 $n\ge3$ 时这与 $b<1$ 矛盾。因此只有均匀坐标能成为内部最大点，直接代入得到 (41.1)。

这一证明同时表明维数限制不能随意删除：在 $n=2$，取 $(\lambda_1,\lambda_2)=(t,1-t)$，则 $G=1/\sqrt{t(1-t)}$，随着 $t\to0$ 发散。二维的延拓几何有别的工具，不能靠这里的统一行列式上界处理。

## 41.3 Jacobian 上界与等号的方向信息

沿用[第四十章](40_high_dimensional_visual_measures_and_barycentric_differential.md)，令 $F_h$ 为两座 $\mathbb H^n$ 的边界同胚的重心延拓。目标方向矩阵 $H$ 的特征值严格为正且和为一。将 (41.1) 代入 (40.9)，立即得到

$$
\boxed{|\operatorname{Jac}F_h(x)|\le1,\qquad n\ge3.}
\tag{41.3}
$$

这是体积 Jacobian 界，不是断言所有方向上的导数范数至多一；矩阵不同奇异值可以一部分大于一、其他小于一。

若在某个 $x$ 达到 (41.3) 等号，(41.1) 的唯一性给 $H=I/n$。同时 (40.8) 对行列式的估计必须取等，即 $CC^*=H/n=I/n^2$：因为 $0\le n^2CC^*\le I$，取行列式为一迫使所有特征值为一。于是存在正交等距线性映射 $O:T_xX\to T_yY$ 使 $C=O/n$，$y=F_h(x)$。由微分公式，$dF_h(x)=O$。

更重要的是它给出全部边界方向的对应。仍记 $U_x,V_y$ 为此前的单位梯度，计算

$$
\begin{aligned}
\int\|V_y-OU_x\|^2\,d\mu_x
&=2-2\int\langle V_y,OU_x\rangle\,d\mu_x\\
&=2-2\operatorname{tr}(O^*C)\\
&=2-2\operatorname{tr}(I/n)=0.
\end{aligned}
$$

因此 $V_y(\xi)=O U_x(\xi)$ 对 $\mu_x$ 几乎处处成立。方向映射连续（$h$ 是同胚）、$\mu_x$ 全支撑，故实际上在每个边界方向都成立。由于这两个梯度都等于相应指向边界的单位切向量取负，这意味着 $O$ 逐点将源的视觉方向送到目标的正确视觉方向。

曲率 $-1$ 双曲空间由测地极坐标的度量 $dr^2+\sinh^2r\,g_{S^{n-1}}$ 描述。给定 $x,y$ 和切空间正交映射 $O$，唯一等距映射 $a:X\to Y$ 即由 $\exp_y\circ O\circ\exp_x^{-1}$ 给出；其边界方向作用正是上述 $O$。所以 $h=\partial a$。再由重心自然性，$F_h=a$ 在全空间一致。反过来任意双曲等距映射的边界值产生自身延拓，Jacobian 恒为绝对值一。因此

$$
\boxed{|\operatorname{Jac}F_h(x)|=1\text{ 在某一点成立 }
\ \Longleftrightarrow\ h\text{ 来自双曲等距映射}.}
\tag{41.4}
$$

特别地，不来自等距映射的边界同胚，其重心延拓在每个内部点都严格收缩体积。这既不声称全局 Lipschitz 收缩，也不依赖先证明延拓单射。

## 41.4 从体积不等式到闭双曲流形的条件刚性

设 $M=X/\Gamma,N=Y/\Lambda$ 是同维 $n\ge3$ 的闭连通有向双曲流形，二者曲率均为 $-1$。假设已知群同构 $\theta:\Gamma\to\Lambda$ 和一个边界同胚 $h$，满足

$$
h(\gamma\xi)=\theta(\gamma)h(\xi)\qquad
(\gamma\in\Gamma,\xi\in\partial X).
\tag{41.5}
$$

这是一项额外的、明示的边界假设，我们此处不直接由任意抽象群同构推出它。

自然性给 $F_h(\gamma x)=\theta(\gamma)F_h(x)$，所以光滑重心延拓下降为 $\overline F:M\to N$，它在基本群上诱导给定同构（基点选取只影响内自同构）。由于两流形的万能覆盖为可缩双曲空间，在高于一次的同伦群全部零；故由 CW 型空间的 Whitehead 定理，$\overline F$ 是同伦等价，特别 $\deg\overline F=\pm1$。即使重心延拓尚未证明为微分同胚，映射度的积分公式仍适用。以体积形式定义有符号 Jacobian，得到

$$
\begin{aligned}
\operatorname{Vol}(N)
&=\left|\int_M\overline F^*(d\operatorname{vol}_N)\right|\\
&\le\int_M|\operatorname{Jac}\overline F|\ d\operatorname{vol}_M
\le\operatorname{Vol}(M).
\end{aligned}
\tag{41.6}
$$

对 $h^{-1}$ 和 $\theta^{-1}$ 重复同一过程，得反向体积不等式。因此两体积相等，(41.6) 两步均取等。连续函数 $1-|\operatorname{Jac}\overline F|\ge0$ 在紧空间的积分为零，只能处处为零（否则某个开集上严格正，产生正积分）。于是覆盖上的 $F_h$ 在某内部点 Jacobian 取等，由 (41.4) 它就是等距映射 $a$。且等变式给 $a\gamma a^{-1}=\theta(\gamma)$，所以 $a$ 下降为等距同构 $M\to N$。

这给出实双曲闭流形刚性论证中的重心与体积步骤：在给定边界共轭 (41.5) 后，已经证明全局等距刚性。若想从闭双曲流形的基本群同构单独推出完整 Mostow 刚性，还需另外建立相应共轭边界同胚（例如由拟等距延拓）。这不是本文行列式论证中自动包含的步骤。我们清楚区分由这里完整建立的 Jacobian 刚性和更大定理的其他输入。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 在 $n=3$ 时，计算 $\lambda=(1/2,1/4,1/4)$ 的 $G$，与均匀解比较，并给出相应的 Jacobian 上界。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 考虑 $\lambda_1=1-s$、$\lambda_i=s/(n-1)$（$i\ge2$）。求 $G$ 随 $s\downarrow0$ 的精确主项，并分别讨论 $n=2,3,4$。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 假设某点的 $H=I/n$ 且 $CC^*=I/n^2$。从积分的角度直接恢复逐方向等号，说明为何无需对边界同胚求导。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 若仅保留一个满足 (41.5) 的边界同胚和对应光滑下降映射，允许 $\theta$ 仅为群同态而非同构，但已知下降映射的度为非零整数 $d$，不用逆映射证明相应的体积下界。此不等式本身是否足以保证等距？

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 取两个双曲 $n$ 维空间的度量分别从曲率 $-1$ 缩放为曲率 $-\kappa_X^2$ 与 $-\kappa_Y^2$（正常数 $\kappa_X,\kappa_Y$）。若仍使用同一边界同胚的视觉重心延拓，说明映射作为点集函数不变，而绝对 Riemann Jacobian 的上界怎样缩放。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
