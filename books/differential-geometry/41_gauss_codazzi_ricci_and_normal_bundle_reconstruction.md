# 第四十一章　Gauss–Codazzi–Ricci 方程与高余维浸入基本定理

在高余维子流形几何中，法丛的度量联络须与内在度量及第二基本形式共同满足相容条件。本章将法联络的曲率约束表述为 Ricci 方程，证明 Gauss、Codazzi 和 Ricci 三组方程等价于扩张环境联络平坦，并由平行平凡化建立高余维欧氏浸入基本定理。最后分别构造不满足 Ricci 方程的抽象数据与等距极小曲面的伴随族。

## 41.1　抽象法丛与扩张度量联络

设 $(M^n,g)$ 为连通单连通光滑无边界黎曼流形，$E^\perp\to M$ 是带光滑正定度量的秩 $r\ge1$ 的光滑实向量丛，给定光滑度量联络 $\nabla^\perp$ 及光滑对称丛值双线性场

$$
B:TM\times TM\longrightarrow E^\perp.
$$

对任意法截面 $\xi$，由切空间正定内积的 Riesz 表示定义唯一形算子 $A_\xi$；由于 $B$ 对称，该算子自伴，且光滑地依赖基点并关于 $\xi$ 线性：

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

类似[第四十章](40_hypersurface_fundamental_theorem_and_flat_ambient_connection.md)的 (40.2)，由 $A_\xi,B$ 的逐点双线性性可知 (41.1) 确为联络，且是度量联络：交叉项 $-\langle A_\xi X,Z\rangle$ 与 $\langle\xi,B(X,Z)\rangle_\perp$ 相消，另外一组也相消，剩下两个原联络的度量微分条件。

## 41.2　切截面的曲率及 Gauss–Codazzi 方程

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

对标准正交向量对 $X,Y$，第一式可写为截面曲率公式 $K_M(X,Y)=\langle B(X,X),B(Y,Y)\rangle_\perp-\|B(X,Y)\|_\perp^2$。此处曲率由各个法方向上形算子的相应二阶式求和得到，而非仅由单个形算子的行列式决定。具体取局部正交单位法基 $\xi_\alpha$，所得为 $\sum_\alpha(\langle A_{\xi_\alpha}X,X\rangle\langle A_{\xi_\alpha}Y,Y\rangle-\langle A_{\xi_\alpha}X,Y\rangle^2)$，在二维情形各项为相应形算子的行列式。

## 41.3　法截面的曲率及 Ricci 方程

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

其中 $[A_\xi,A_\eta]=A_\xi A_\eta-A_\eta A_\xi$，$R^\perp$ 采用与切曲率相同的协变导数差约定。该式为 Ricci 方程。当法联络平坦时，相容条件要求所有形算子两两交换；反之，在 Ricci 方程成立时，形算子两两交换也蕴含法向曲率为零。在高余维情形，法丛曲率可以非零，不能仅由 $g$ 的 Gauss 方程判断。

法截面的切向曲率无需再引入其他条件：由于 $D$ 是度量联络，$R^D(X,Y)$ 对总丛度量为斜自伴：对 $\langle U,V\rangle_E$ 交换两次方向导数并减去括号方向导数，利用度量微分法则展开即得 $\langle R^D(X,Y)U,V\rangle_E+\langle U,R^D(X,Y)V\rangle_E=0$。由 (41.2) 和 Gauss–Codazzi，纯切截面上的全部曲率已为零，因而对任意切向 $Z$ 有 $\langle R^D(X,Y)(0,\xi),(Z,0)\rangle_E=-\langle(0,\xi),R^D(X,Y)(Z,0)\rangle_E=0$。再由 Ricci 方程法向分量也为零。因此三组方程一起恰等价于 $D$ 平坦；反向亦由 (41.2) 和法向曲率公式直接得到。

## 41.4　高余维欧氏浸入的基本定理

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

其法向投影即给定法联络，从而全部抽象数据得到实现。若有另一组实现（包括把抽象法丛等距识别为其实际法丛），则其切空间微分与法丛识别的直和亦由 Gauss–Weingarten 公式给出 (41.1) 的平行等距平凡化。两平行平凡化相差固定正交矩阵 $A$，故 $dF_2=A\,dF_1$，积分后仅差常平移；法丛识别亦由同一个 $A$ 变换，故所得浸入及给定法丛识别在环境刚性运动下唯一。若仅指定 $g$ 及部分外在数据，而未指定法丛与法联络，则不能由该唯一性定理推断所有等距浸入均在环境刚性运动下等价。

这就是欧氏高余维子流形基本定理。若环境为常曲率 $c$ 的空间形，Gauss 方程需要附加由 $c$ 决定的环境曲率项，并可沿用上一章增加位置方向的平坦联络构造。本章完整证明欧氏情形，不将上述条件不加修改地用于一般非恒曲率环境。

## 41.5　不满足 Ricci 方程的反例

令 $M=\mathbb R^2$ 带平直度量，$E^\perp=\underline{\mathbb R}^2$ 带平直法联络，$B$ 的两个法向分量取常形算子

$$
A_1=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
A_2=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
\tag{41.5}
$$

因为它们是常对称矩阵，Codazzi 条件成立；Gauss 方程在二维的每一点只需检查唯一切二平面的截面曲率（代数曲率张量由该标量确定），且 $\det A_1+\det A_2=-1+1=0$，正好等于平直曲率。但是

$$
[A_1,A_2]=\begin{pmatrix}0&2\\-2&0\end{pmatrix}\ne0.
$$

给定法联络为平坦联络，故 Ricci 方程不成立（取 $\xi=\xi_1,\eta=\xi_2$ 对应上述两矩阵，且 $X=e_1,Y=e_2$，则其右端为 $\langle[A_1,A_2]e_1,e_2\rangle=-2\ne0$）。因此仅满足 Gauss–Codazzi 方程的数据未必可由高余维浸入实现，Ricci 方程是独立的必要条件。

## 41.6　极小曲面的伴随族

作对照，考虑一个单连通有向黎曼曲面上的对称无迹形算子 $S$，假设它满足 $c=0$ 的 Gauss–Codazzi。记 $J$ 为切平面内按定向旋转 $\pi/2$ 的算子；因 Levi-Civita 联络保度量及定向面积形式，又 $J$ 由 $\langle JX,Y\rangle=dA(X,Y)$ 确定，故 $\nabla J=0$。在定向正交基中，对称无迹矩阵形如 $\begin{pmatrix}a&b\\b&-a\end{pmatrix}$，直接计算 $JS$ 仍对称无迹。因此令

$$
S_\theta=\cos\theta\,S+\sin\theta\,JS
$$

对于任意常角 $\theta$，所得算子为实自伴无迹算子。Codazzi 条件保持成立：$JS$ 的协变导数为 $J(\nabla_XS)Y$，因 $\nabla J=0$，交换 $X,Y$ 的条件不变。又 $S_\theta=(\cos\theta I+\sin\theta J)S$，前一因子的行列式为一，故 $\det S_\theta=\det S$。在二维，Gauss 方程由 $K=\det S$ 完全确定，因此也保持。

由上一章基本定理，各 $S_\theta$ 均可在给定度量上实现为欧氏三维等距浸入；由于形算子无迹，每个浸入均为极小曲面。这构成极小曲面的伴随族（associate family）。若 $S$ 在某点非零，则 $S,JS$ 在该点线性无关：若实数 $a,b$ 满足 $(aI+bJ)S=0$，而 $(aI+bJ)$ 在 $(a,b)\ne(0,0)$ 时行列式为 $a^2+b^2>0$，矛盾于 $S\ne0$，故当 $\theta$ 不等于 $0,\pi$ 模 $2\pi$ 时，$S_\theta$ 不可能恒等于 $S$ 或 $-S$。因此固定底流形的参数，即使允许改变法向的符号，由 $S_\theta$ 得到的浸入与原浸入之间也不存在固定的环境刚性运动。若允许重新参数化，某些成员仍可能由对称性相互对应；上述结论说明第一基本形式本身不足以确定外在形状。

![悬链面与螺旋面的同参数网格](figures/41_catenoid_helicoid_associate_family.svg)

以下习题给出极小曲面伴随族的具体例子：悬链面与螺旋面。图中两组等参数网格直接由习题41.5 的参数式计算，取相同参数矩形 $-\pi\le u\le\pi,\ -1\le v\le1$，使用相同尺度的正交投影。两浸入的第一基本形式相同，第二基本形式通过伴随族角度变换联系；空间形状的差异不代表内在度量的差异。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 在一张二维曲面上选局部正交单位切基 $e_1,e_2$ 与正交单位法基 $\xi_1,\ldots,\xi_r$，从 (41.3) 推导 $K_M=\sum_\alpha\det A_{\xi_\alpha}$。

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
