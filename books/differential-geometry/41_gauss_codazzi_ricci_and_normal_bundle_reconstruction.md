# 第四十一章　法方向多了以后，仅知道内在曲率为什么还不足以构造浸入

超曲面只有一根单位法向，因此法向自身没有独立的旋转连接。高余维情形中，几个法方向可以在法空间内互相转动，即使切向的第一基本形式和每个方向的第二基本形式都已指定，法向搬运是否相容仍是一个额外条件。我们会把这种条件精确写为 Ricci 方程，并证明 Gauss、Codazzi 和 Ricci 三组方程恰等价于统一环境联络平坦。最后用一个不能从 Gauss–Codazzi 实现的例子，以及最小曲面的一族真实等距形变，说明这些兼容条件既有必要性，也提供了构造自由度。

## 41.1 带联络的抽象法丛

设 $(M^n,g)$ 为连通单连通黎曼流形，$E^\perp\to M$ 是带正定度量的秩 $r$ 实向量丛，给定度量联络 $\nabla^\perp$ 及对称丛值双线性场

$$
B:TM\times TM\longrightarrow E^\perp.
$$

对任意法截面 $\xi$，定义自伴形算子 $A_\xi$：

$$
\langle A_\xi X,Y\rangle=\langle B(X,Y),\xi\rangle_\perp.
$$

若这些数据来自欧氏空间中的浸入，则 $E^\perp$ 是实际法丛，$\nabla^\perp$ 是法向导数的正交投影，$B$ 为第二基本形式，$A_\xi$ 是法向 $\xi$ 的形算子。这里这些只是独立给定的抽象数据，并未假定已经存在环境浸入。

在总丛 $E=TM\oplus E^\perp$ 上取直和度量，定义

$$
\boxed{D_X(Y,\xi)
=(\nabla_XY-A_\xi X,\ \nabla_X^\perp\xi+B(X,Y)).}
\tag{41.1}
$$

类似[第四十章](40_hypersurface_fundamental_theorem_and_flat_ambient_connection.md)的 (40.2)，它是度量联络：交叉项 $-\langle A_\xi X,Z\rangle$ 与 $\langle\xi,B(X,Z)\rangle_\perp$ 相消，另外一组也相消，剩下两个原联络的度量微分条件。

## 41.2 Gauss 与 Codazzi 来自切截面的曲率

定义 $B$ 的协变导数为

$$
(\nabla_XB)(Y,Z)=\nabla_X^\perp B(Y,Z)-B(\nabla_XY,Z)-B(Y,\nabla_XZ).
$$

先把曲率 $R^D(X,Y)$ 作用在纯切截面 $(Z,0)$ 上，由 (41.1) 计算得

$$
\begin{aligned}
[R^D(X,Y)(Z,0)]_{\mathrm{tan}}
&=R^M(X,Y)Z-A_{B(Y,Z)}X+A_{B(X,Z)}Y,\\
[R^D(X,Y)(Z,0)]_{\mathrm{nor}}
&=(\nabla_XB)(Y,Z)-(\nabla_YB)(X,Z).
\end{aligned}
\tag{41.2}
$$

第一行直接来自先取 $B(Y,Z)$ 再施加形算子 $-A_{B(Y,Z)}X$；第二行将双线性场的三项协变导数合并，使用 $\nabla_XY-\nabla_YX=[X,Y]$。令两者为零，给出欧氏环境中的 Gauss 和 Codazzi 方程：

$$
\begin{aligned}
\langle R^M(X,Y)Z,W\rangle
&=\langle B(Y,Z),B(X,W)\rangle_\perp
-\langle B(X,Z),B(Y,W)\rangle_\perp,\\
(\nabla_XB)(Y,Z)&=(\nabla_YB)(X,Z).
\end{aligned}
\tag{41.3}
$$

其中第一式可以写成眼熟的截面曲率形式：对标准正交对 $X,Y$，$K_M(X,Y)=\langle B(X,X),B(Y,Y)\rangle_\perp-\|B(X,Y)\|_\perp^2$。这不是单个形算子的行列式，而是对所有法方向的形算子共同求和。

## 41.3 Ricci 方程为什么是额外的条件

现在作用在纯法截面 $(0,\xi)$ 上。用 (41.1)，法向曲率分量为

$$
[R^D(X,Y)(0,\xi)]_{\mathrm{nor}}
=R^\perp(X,Y)\xi-B(X,A_\xi Y)+B(Y,A_\xi X).
$$

对任意 $\eta\in E^\perp$ 配对，由形算子定义和自伴性，

$$
\begin{aligned}
\langle B(X,A_\xi Y)-B(Y,A_\xi X),\eta\rangle_\perp
&=\langle A_\eta X,A_\xi Y\rangle-\langle A_\eta Y,A_\xi X\rangle\\
&=\langle[A_\xi,A_\eta]X,Y\rangle.
\end{aligned}
$$

因此法对法曲率消失恰是

$$
\boxed{\langle R^\perp(X,Y)\xi,\eta\rangle_\perp
=\langle[A_\xi,A_\eta]X,Y\rangle.}
\tag{41.4}
$$

这里 $[A_\xi,A_\eta]=A_\xi A_\eta-A_\eta A_\xi$，$R^\perp$ 用与切曲率相同的协变导数差约定。这就是 Ricci 方程。法向联络平坦时，它要求所有形算子两两交换；反过来在已知 Ricci 方程的前提下，形算子交换也迫使法向曲率零。高余维允许法丛本身有非零曲率，这不能靠仅看 $g$ 的 Gauss 方程判断。

法截面的切向曲率无需再引入其他条件：由于 $D$ 是度量联络，$R^D(X,Y)$ 对总丛度量为斜自伴。由 (41.2) 和 Gauss–Codazzi，纯切截面上的全部曲率已为零，因而对任意切向 $Z$ 有 $\langle R^D(X,Y)(0,\xi),(Z,0)\rangle_E=-\langle(0,\xi),R^D(X,Y)(Z,0)\rangle_E=0$。再由 Ricci 方程法向分量也为零。因此三组方程一起恰等价于 $D$ 平坦；反向亦由 (41.2) 和法向曲率公式直接得到。

## 41.4 高余维欧氏浸入的基本定理

假设 (41.3)–(41.4) 全部成立。由第四十章的平坦度量联络论证，在单连通 $M$ 上存在平行等距平凡化 $\Psi:E\to M\times\mathbb R^{n+r}$。定义环境向量值的一形式 $\vartheta(X)=\Psi(X,0)$。它闭，因为

$$
d\vartheta(X,Y)=\Psi\big(\nabla_XY-\nabla_YX-[X,Y],\ B(X,Y)-B(Y,X)\big)=0.
$$

所以存在全局原函数 $F$，$dF(X)=\vartheta(X)$。由 $\Psi$ 等距，$F:M\to\mathbb R^{n+r}$ 为等距浸入。$\Psi(0,E^\perp)$ 是其法丛的一个逐点等距识别，因为切向 $dF(TM)=\Psi(TM,0)$ 且总维数恰好 $n+r$。

再对 $\Psi(Y,0)=dF(Y)$ 求环境导数，平行性给

$$
d(dF(Y))(X)=dF(\nabla_XY)+\Psi(0,B(X,Y)).
$$

所以真实第二基本形式正是给定 $B$ 的识别；同时对法截面求导

$$
d\big(\Psi(0,\xi)\big)(X)=-dF(A_\xi X)+\Psi(0,\nabla_X^\perp\xi).
$$

其法向投影正是给定法联络。由此所有抽象数据全部实现。平行平凡化只差固定正交变换，积分常数只差平移，所以浸入连同给定的法丛识别在环境刚性运动下唯一。若只给 $g$ 和部分外在数据而没有同时指定法丛及连接，便不能从这个唯一性定理推断所有等距浸入都同形。

这就是欧氏高余维子流形基本定理。若环境是常曲率 $c$ 空间型，Gauss 方程增加 $c$ 的曲率项；可以像上一章一样加入位置方向构造平坦联络，从而获得对应定理。本文已完整证明欧氏情形，不假定一般非恒曲率环境也有同样条件。

## 41.5 只满足 Gauss–Codazzi 的非实现数据

令 $M=\mathbb R^2$ 带平直度量，$E^\perp=\underline{\mathbb R}^2$ 带平直法联络，$B$ 的两个法向分量取常形算子

$$
A_1=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
A_2=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
\tag{41.5}
$$

因为它们是常对称矩阵，Codazzi 条件成立；Gauss 方程在二维只需检查一个截面，且 $\det A_1+\det A_2=-1+1=0$，正好等于平直曲率。但是

$$
[A_1,A_2]=\begin{pmatrix}0&2\\-2&0\end{pmatrix}\ne0.
$$

给定的法联络平坦，故 Ricci 方程不成立（例如 $X=e_1,Y=e_2$ 就能取到非零右端）。因此存在满足全部 Gauss–Codazzi 要求却不可能实现的高余维数据。不加 Ricci 条件是一个实质性缺口，而不仅是某种符号记号的不足。

## 41.6 一个真实的形变：最小曲面的伴随族

作对照，考虑一个单连通有向黎曼曲面上的对称无迹形算子 $S$，假设它满足 $c=0$ 的 Gauss–Codazzi。记 $J$ 为切平面内按定向旋转 $\pi/2$ 的算子；因 Levi-Civita 联络保度量及定向，$\nabla J=0$。在定向正交基中，对称无迹矩阵形如 $\begin{pmatrix}a&b\\b&-a\end{pmatrix}$，直接计算 $JS$ 仍对称无迹。因此令

$$
S_\theta=\cos\theta\,S+\sin\theta\,JS
$$

对任意常角 $\theta$ 都是实自伴无迹算子。Codazzi 仍成立：$JS$ 的协变导数为 $J(\nabla_XS)Y$ 加上零项，因为 $\nabla J=0$，与 $X,Y$ 交换的关系保持。又 $S_\theta=(\cos\theta I+\sin\theta J)S$，前因子行列式为一，所以 $\det S_\theta=\det S$。在二维，Gauss 方程完全由 $K=\det S$ 决定，故也保持。

由上一章基本定理，每个 $S_\theta$ 在给定度量上实现一张欧氏三维等距浸入；因形算子无迹，每张都是最小曲面。这是最小曲面的伴随族（associate family）。若 $S$ 在某点非零，则 $S,JS$ 在线性空间中独立，所以 $\theta$ 非 $0,\pi$ 模 $2\pi$ 时，$S_\theta$ 不可能恒等于 $S$ 或 $-S$。因此在把底流形参数固定的情况下，$S_\theta$ 对应的浸入与原浸入不只是一个固定空间刚性运动（允许改变法向号也不行）。此论证没有排除重新参数化后某些成员可能由对称性互相重合；它阐明的是第一基本形式单独并不足以决定外在形状。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 在一张二维曲面上选局部正交切基 $e_1,e_2$ 与法基 $\xi_1,\ldots,\xi_r$，从 (41.3) 推导 $K_M=\sum_\alpha\det A_{\xi_\alpha}$。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 对 (41.5) 的常矩阵数据，计算 $K_M$ 与 Ricci 右端 $\langle[A_1,A_2]e_1,e_2\rangle$，判断是否存在所给数据的浸入到 $\mathbb R^4$。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 在平直 $\mathbb R^2$ 上取平凡秩二法丛与平直法联络，形算子 $A_1=\operatorname{diag}(-1/R,0)$、$A_2=\operatorname{diag}(0,-1/s)$（$R,s>0$）。验证三组方程，写出一个具体等距浸入到 $\mathbb R^4$，并核对主要法向。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 定向正交基下设 $S=\begin{pmatrix}a&b\\b&-a\end{pmatrix}$、$J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。写出 $S_\theta$ 的矩阵，直接验证对称、无迹及行列式不随 $\theta$ 变化。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 考察参数域 $(u,v)\in\mathbb R^2$ 中的两个浸入
$F(u,v)=(\cosh v\cos u,\cosh v\sin u,v)$ 与 $G(u,v)=(\sinh v\sin u,-\sinh v\cos u,u)$。证明它们具有同一第一基本形式与共同的定向单位法向；分别计算第二基本形式矩阵，指出二者如何通过 $S_\theta$ 相连。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)
