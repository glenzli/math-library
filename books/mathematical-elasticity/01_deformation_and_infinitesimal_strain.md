# 第一章　形变、位移梯度与小应变

在一张画有方格的纸上圈出一个小方格。把整张纸向右挪一格，四个顶点的位置都变了，边长却没有变。把纸在桌面上转过一个角度，边长也不变。现在想象另一种移动：每一横行只向右移，但越靠上的行移得越多。竖边便会倾斜，两条对角线还可能一条变长、一条变短。只记下某一个点移了多远，分不出这些情形。更有用的是比较一对相邻点移动前后的距离。这里有两件不同的事可以做：先让两点靠近，读出指定方向上的局部伸缩；再把位移幅度缩小，找出这种伸缩的一次项。转动是区分这两件事的好例子。一根线沿着垂直于自身的方向稍稍偏转，一次项可以为零，但它的长度未必真的不变。

## 1.1 从点的位置到邻点的间隔

下文用列向量表示位置和方向。$d$ 为正整数，$I$ 为 $d$ 阶单位矩阵，$|v|$ 表示欧氏长度。位移梯度 $Du(x)$ 的第 $i$ 行、第 $j$ 列是 $\partial_j u_i(x)$。

**定义 1.1（形式形变与形变梯度）。** 设 $\Omega\subset\mathbb R^d$ 为开集，$u\in C^1(\Omega;\mathbb R^d)$，$\varepsilon\in\mathbb R$。定义位置映射
$$
\chi_\varepsilon:\Omega\to\mathbb R^d,\qquad
\chi_\varepsilon(x)=x+\varepsilon u(x).
$$
称它为由 $u$ 和 $\varepsilon$ 给出的形式形变，称 $F_\varepsilon(x)=D\chi_\varepsilon(x)$ 为它在 $x$ 处的形变梯度。点 $x$ 的实际位移是 $\varepsilon u(x)$。“形式”表示这里只给出位置公式，不预设映射存在局部逆或全局逆。

要知道两个邻点怎样分开，不能只看其中一个点的位移：两点共有的那部分位移在取差时会消去。余下的差，要与两点原先的间隔一起计算。

**命题 1.2（形变梯度与方向差商）。** 设 $\Omega\subset\mathbb R^d$ 为开集，$u\in C^1(\Omega;\mathbb R^d)$，$\varepsilon\in\mathbb R$。对定义 1.1 中的映射，任取 $x\in\Omega$ 和 $v\in\mathbb R^d$，有
$$
\begin{aligned}
F_\varepsilon(x)&=I+\varepsilon Du(x),\\
\lim_{t\to0}\frac{\chi_\varepsilon(x+tv)-\chi_\varepsilon(x)}{t}
&=F_\varepsilon(x)v .
\end{aligned}
\tag{1.1}
$$

**证明。** 由 $u$ 在 $x$ 可微，
$$
u(x+h)-u(x)=Du(x)h+r_x(h),\qquad
\lim_{h\to0}\frac{|r_x(h)|}{|h|}=0.
$$
代入定义 1.1 的位置公式，得到
$$
\chi_\varepsilon(x+h)-\chi_\varepsilon(x)
=(I+\varepsilon Du(x))h+\varepsilon r_x(h).
$$
固定 $\varepsilon$，最后一项仍是 $o(|h|)$。由导数的定义，这就给出了 $F_\varepsilon(x)$。

开性保证对充分小的 $|t|$，有 $x+tv\in\Omega$。若 $v\ne0$，取 $h=tv$，余项除以 $t$ 后的长度为
$$
\left|\frac{\varepsilon r_x(tv)}{t}\right|
=|\varepsilon|\,|v|\frac{|r_x(tv)|}{|tv|}\longrightarrow 0.
$$
若 $v=0$，差商恒为零，也等于 $F_\varepsilon(x)v$。

因此，$Du(x)v$ 只描述沿 $v$ 的位移如何变化，而 $F_\varepsilon(x)v$ 还包含原来的方向向量 $v$。如果两点只是一起平移，它们的位移差是零，原有的间隔却并未消失。

## 1.2 局部能找回，不等于全域不重合

给定一个新位置，能否找回原来的点？先问这个问题的局部版本：只看指定点附近，能否用一个 $C^1$ 映射从新位置找回原位置？要求逆映射为 $C^1$，比只要求邻近的点不重合更强。

**命题 1.3（局部可逆判据）。** 设 $\Omega\subset\mathbb R^d$ 为开集，$u\in C^1(\Omega;\mathbb R^d)$，$\varepsilon\in\mathbb R$，$x\in\Omega$。定义 1.1 中的 $\chi_\varepsilon$ 在 $x$ 的某个开邻域上是到一个开集的双射且逆为 $C^1$，当且仅当 $\det F_\varepsilon(x)\ne0$。对每个固定的 $x\in\Omega$，存在 $\delta_x>0$，使这一条件对所有 $|\varepsilon|<\delta_x$ 成立。

**证明。** 这里调用外部输入，即 Jiří Lebl 的 [《Basic Analysis II》第 8.5 节定理 8.5.1](https://www.jirka.org/ra/html/sec_svinvfuncthm.html) 所述的逆函数定理：若 $f:U\to\mathbb R^d$ 为 $C^1$，其中 $U\subset\mathbb R^d$ 是开集，且 $Df(a)$ 在 $a\in U$ 处可逆，则 $f$ 限制到 $a$ 的某个开邻域后，是到 $f(a)$ 的某个开邻域的双射，且逆为 $C^1$。定义 1.1 中的 $\chi_\varepsilon$ 为 $C^1$，由命题 1.2，它在 $x$ 处的导数正是 $F_\varepsilon(x)$，故行列式非零时可用此定理。

反过来，若有这样的局部逆 $g$，对 $g\circ\chi_\varepsilon$ 在 $x$ 处用链式法则，得到 $Dg(\chi_\varepsilon(x))F_\varepsilon(x)=I$。因此 $F_\varepsilon(x)$ 的核为零；它是方阵，故可逆。最后，按式 (1.1)，固定 $x$ 后，$\det F_\varepsilon(x)=\det(I+\varepsilon Du(x))$ 随 $\varepsilon$ 连续，并在 $\varepsilon=0$ 时等于 $1$，所以存在所述的 $\delta_x$。

**例题 1.4（两种不同的可逆性边界）。** 在 $\mathbb R$ 上取 $u(s)=s^3-s$；在 $\mathbb R^2$ 上取 $u(s,t)=(e^s\cos t-s,e^s\sin t-t)$。两例均取 $\varepsilon=1$。判断各自的位置映射是否单射，以及在哪些点有 $C^1$ 局部逆。

**解。** 第一例中 $\chi_1(s)=s^3$。若 $s<t$，则 $t^3-s^3=(t-s)(t^2+ts+s^2)>0$，因为第二个因子等于 $\tfrac12(t^2+s^2+(t+s)^2)$。所以映射是单射。其导数 $3s^2$ 只在零点为零。由命题 1.3，恰在零点没有 $C^1$ 局部逆。

第二例中 $\chi_1(s,t)=(e^s\cos t,e^s\sin t)$，且
$$
F_1(s,t)=e^s
\begin{pmatrix}
\cos t&-\sin t\\
\sin t&\cos t
\end{pmatrix},
\qquad \det F_1(s,t)=e^{2s}>0.
$$
由命题 1.3，它处处有 $C^1$ 局部逆。但 $(s,t)$ 和 $(s,t+2\pi)$ 是不同的点，却有同一个像。因此，即便原来的开集是整个平面，处处局部可逆也不保证全域单射。

命题 1.3 中的 $\delta_x$ 是逐点给出的。练习 1.2 会给出一个固定的光滑位移：无论非零的 $\varepsilon$ 取得多小，总有某个点失去 $C^1$ 局部可逆性。

## 1.3 用平方长度读出应变

距离的比较不需要先构造逆映射。固定 $x$、$v$ 和 $\varepsilon$，让第二个点 $x+tv$ 向 $x$ 靠近。这里量的是两个端点之间的距离，不是连接它们的像曲线的弧长。选择平方长度，是因为极限中的变化量是关于 $v$ 的二次式，可以用一个对称矩阵记录所有方向。

**定义 1.5（Green 应变与小应变）。** 对开集 $\Omega\subset\mathbb R^d$ 上任意 $C^1$ 位置映射 $\psi:\Omega\to\mathbb R^d$，定义它的 Green 应变为
$$
E(\psi)(x)=\frac12\bigl((D\psi(x))^{\mathsf T}D\psi(x)-I\bigr).
$$
当 $\psi=\chi_\varepsilon$ 时，记 $E_\varepsilon=E(\chi_\varepsilon)$。对 $d$ 阶实矩阵 $A$，记 $\operatorname{sym}A=(A+A^{\mathsf T})/2$。位移场 $w\in C^1(\Omega;\mathbb R^d)$ 的小应变，也称线性应变，定义为 $e(w)(x)=\operatorname{sym}(Dw(x))$。因此，实际位移 $\varepsilon u$ 的小应变是 $\varepsilon e(u)$。

**命题 1.6（精确的平方长度变化）。** 设 $\Omega\subset\mathbb R^d$ 为开集，$u\in C^1(\Omega;\mathbb R^d)$，$\varepsilon\in\mathbb R$。对定义 1.1 中的形变，任取 $x\in\Omega$ 和 $v\in\mathbb R^d$，有
$$
\lim_{t\to0}
\frac{|\chi_\varepsilon(x+tv)-\chi_\varepsilon(x)|^2-|tv|^2}{2t^2}
=v^{\mathsf T}E_\varepsilon(x)v .
\tag{1.2}
$$
而且
$$
E_\varepsilon(x)
=\varepsilon e(u)(x)+\frac{\varepsilon^2}{2}Du(x)^{\mathsf T}Du(x).
\tag{1.3}
$$

**证明。** 对非零的 $t$，式 (1.2) 左侧的分式等于端点差商的平方长度减去 $|v|^2$，再除以 $2$。由命题 1.2 和平方范数的连续性，其极限为
$$
\frac{|F_\varepsilon(x)v|^2-|v|^2}{2}
=\frac12 v^{\mathsf T}\bigl(F_\varepsilon(x)^{\mathsf T}F_\varepsilon(x)-I\bigr)v.
$$
按定义 1.5，这就是 $v^{\mathsf T}E_\varepsilon(x)v$。再令 $A=Du(x)$，由命题 1.2，
$$
(I+\varepsilon A)^{\mathsf T}(I+\varepsilon A)-I
=\varepsilon(A+A^{\mathsf T})+\varepsilon^2 A^{\mathsf T}A.
$$
两边除以 $2$ 即得式 (1.3)。

式 (1.2) 缩小的是两点的间隔，$\varepsilon$ 固定。到了式 (1.3)，才问缩小 $\varepsilon$ 会留下怎样的一次项。对固定的 $x,v$，切向量的平方长度变化恰为
$$
|F_\varepsilon(x)v|^2-|v|^2
=2\varepsilon v^{\mathsf T}e(u)(x)v+\varepsilon^2|Du(x)v|^2.
\tag{1.4}
$$
若 $v\ne0$，这一变化除以 $|v|^2$，就是该方向上平方长度的相对变化；若 $v=0$，式 (1.4) 两边仍为零，但相对变化没有定义。一次近似舍去的是最后那个平方项。如果某个方向的一次项恰好为零，二次项仍可能给出非零的变化。

**例题 1.7（横向错动怎样改变对角线）。** 在 $\mathbb R^2$ 上取 $u(x_1,x_2)=(x_2,0)$。求小应变和 Green 应变，并比较两个单位坐标方向与两个单位对角方向的平方长度变化。

**解。** 由定义 1.5 和命题 1.6，
$$
Du=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
e(u)=\frac12\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
E_\varepsilon=\frac12\begin{pmatrix}
0&\varepsilon\\\varepsilon&\varepsilon^2
\end{pmatrix}.
$$
这里 $\chi_\varepsilon$ 是线性映射，所以原来端点差为 $v$ 的任意两点，变动后的端点差都恰好是 $F_\varepsilon v$，不必再取邻点极限。由式 (1.4)，平方长度变化为 $2\varepsilon v_1v_2+\varepsilon^2v_2^2$。单位水平方向的变化为零；单位竖直方向的变化为 $\varepsilon^2$，没有一次项。对 $v_\pm=(1,\pm1)^{\mathsf T}/\sqrt2$，变化分别为 $\pm\varepsilon+\varepsilon^2/2$。因此当 $0<\varepsilon<2$ 时，一条对角线变长，另一条变短。只检查水平边和竖直边的一次变化，会漏掉这一现象。

![单位正方形在水平剪切下的两条对角线](figures/01_sheared_square.svg)

绿色对角线对应 $v_+$，橙色对角线对应 $v_-$；图取 $\varepsilon=0.5$，用同一尺度绘出形变前后的方格。

## 1.4 无穷小旋转不是有限旋转

**定义 1.8（平移位移与无穷小旋转位移）。** 在开集 $\Omega\subset\mathbb R^d$ 上，形如 $x\mapsto b$ 的常向量场称为平移位移。给定 $x_0\in\mathbb R^d$ 和斜对称矩阵 $W\in\mathbb R^{d\times d}$，即 $W^{\mathsf T}=-W$，称 $x\mapsto W(x-x_0)$ 为以 $x_0$ 为基点的无穷小旋转位移。“无穷小”是把这个场用作关于 $\varepsilon$ 的一次位移，并不是说 $I+\varepsilon W$ 本身是旋转矩阵。

**命题 1.9（线性应变消去平移与无穷小旋转）。** 设 $\Omega\subset\mathbb R^d$ 为开集，$b,x_0\in\mathbb R^d$，$W\in\mathbb R^{d\times d}$ 且 $W^{\mathsf T}=-W$。令 $r(x)=b+W(x-x_0)$。则 $e(r)=0$，且对任意 $u\in C^1(\Omega;\mathbb R^d)$，有 $e(u+r)=e(u)$。对由 $r$ 单独生成的形变 $x\mapsto x+\varepsilon r(x)$，任意 $\varepsilon\in\mathbb R$ 下的 Green 应变均为 $\varepsilon^2W^{\mathsf T}W/2$。

**证明。** 因为 $r(x+h)-r(x)=Wh$，所以 $Dr=W$。按定义 1.5，$e(r)=(W+W^{\mathsf T})/2=0$；导数与取对称部分均为线性运算，故 $e(u+r)=e(u)$。将 $r$ 代入命题 1.6 的式 (1.3)，即得所述 Green 应变。若 $W=0$，这是纯平移，连精确应变也为零。若 $W\ne0$ 且 $\varepsilon\ne0$，可取一个使 $Wv\ne0$ 的向量 $v$，则 $v^{\mathsf T}W^{\mathsf T}Wv=|Wv|^2>0$，所以精确应变不为零。在一维，斜对称矩阵只能为零，没有非零的无穷小旋转项。

**例题 1.10（同一个一次项，两种长度变化）。** 在 $\mathbb R^2$ 上，令
$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
R_\varepsilon=\cos\varepsilon\,I+\sin\varepsilon\,J.
$$
比较 $\phi_\varepsilon(x)=(I+\varepsilon J)x$ 与真实旋转 $\psi_\varepsilon(x)=R_\varepsilon x$ 对距离的影响，并求真实旋转的实际位移 $w_\varepsilon(x)=\psi_\varepsilon(x)-x$ 的小应变。角度以弧度计。

**解。** 直接相乘得 $J^{\mathsf T}=-J$、$J^{\mathsf T}J=I$。由命题 1.9，$E(\phi_\varepsilon)=\varepsilon^2 I/2$，所以平方距离被乘以 $1+\varepsilon^2$；在 $\varepsilon\ne0$ 时，每一对不同点的距离都增大。对真实旋转，交叉项因 $J+J^{\mathsf T}=0$ 而消去，得到
$$
R_\varepsilon^{\mathsf T}R_\varepsilon
=(\cos^2\varepsilon+\sin^2\varepsilon)I=I.
$$
所以它保持所有两点间的距离，且 $E(\psi_\varepsilon)=0$。

由定义 1.5，$Dw_\varepsilon=R_\varepsilon-I$ 给出
$$
e(w_\varepsilon)=(\cos\varepsilon-1)I .
$$
这个线性算子的值只有在 $\varepsilon\in2\pi\mathbb Z$ 时才为零。把 $w_\varepsilon$ 作为完整位移代入式 (1.3)，不再另乘参数，二次项恰好抵消它，因为
$$
(R_\varepsilon-I)^{\mathsf T}(R_\varepsilon-I)
=2I-R_\varepsilon-R_\varepsilon^{\mathsf T}
=2(1-\cos\varepsilon)I .
$$

由正弦和余弦在零点的二阶泰勒公式，逐项有 $R_\varepsilon=I+\varepsilon J-\tfrac12\varepsilon^2 I+o(\varepsilon^2)$。看单位向量 $(1,0)^{\mathsf T}$ 就能辨出这项的作用：$\phi_\varepsilon$ 把它送到 $(1,\varepsilon)^{\mathsf T}$，沿单位圆的切线走；$\psi_\varepsilon$ 则把它送到 $(\cos\varepsilon,\sin\varepsilon)^{\mathsf T}$，始终留在圆上。两条轨迹在起点的速度相同，但只有后一条保持长度。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1（伸缩与退化）。** 在 $\mathbb R^2$ 上取 $u(x_1,x_2)=(x_1,-2x_2)$。求 $F_\varepsilon$、$e(u)$ 和 $E_\varepsilon$。找出所有使 $|F_\varepsilon v|=|v|$ 成立的 $\varepsilon$，其中 $v=(1,1)^{\mathsf T}$。再找出所有使 $\chi_\varepsilon$ 不单射的 $\varepsilon$，并指出此时哪些向量被 $F_\varepsilon$ 送到零。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2（在一点附近与在整条直线上）。** 在 $\mathbb R$ 上取 $u(x)=x^2$。证明对每个 $\varepsilon$，$\chi_\varepsilon$ 在原点都有 $C^1$ 局部逆。计算端点 $0,h$ 在变动前后的距离平方之差，以及这个差除以 $h^2$ 后在 $h\to0$ 时的极限。再证明对每个 $\varepsilon\ne0$，$\chi_\varepsilon$ 都在某一点没有 $C^1$ 局部逆，并且不单射。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3（从方向测量恢复矩阵）。** 设 $\Omega\subset\mathbb R^d$ 为开集，$u\in C^1(\Omega;\mathbb R^d)$，固定 $x\in\Omega$，记
$$
q_x(v)=\frac12\left.\frac{d}{d\varepsilon}|F_\varepsilon(x)v|^2\right|_{\varepsilon=0}.
$$
设 $a_1,\dots,a_d$ 为标准基。证明只知道各 $q_x(a_i)$ 和各 $q_x((a_i+a_j)/\sqrt2)$（$i<j$），就能求出 $e(u)(x)$ 的所有条目。进而证明，$q_x$ 在所有方向上为零，当且仅当 $Du(x)$ 是斜对称矩阵。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4（用统一界保证全域单射）。** 设 $\Omega\subset\mathbb R^d$ 是非空凸开集，$u\in C^1(\Omega;\mathbb R^d)$，且 $\|Du(x)\|_{\mathrm{op}}\le M$ 在 $\Omega$ 上成立，其中 $M\ge0$ 为有限常数，$\|A\|_{\mathrm{op}}=\sup_{|v|=1}|Av|$。若 $|\varepsilon|M<1$，证明
$$
|\chi_\varepsilon(y)-\chi_\varepsilon(x)|
\ge (1-|\varepsilon|M)|y-x|,
\qquad x,y\in\Omega .
$$
证明 $\chi_\varepsilon$ 的像是开集，且 $\chi_\varepsilon$ 到其像的逆为 $C^1$。给出反例说明条件不能一般地放宽为 $|\varepsilon|M\le1$。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5（在新位置上再作正交变换）。** 设 $\Omega\subset\mathbb R^d$ 为非空开集，$Q\in\mathbb R^{d\times d}$ 满足 $Q^{\mathsf T}Q=I$，$c\in\mathbb R^d$。对任意 $u\in C^1(\Omega;\mathbb R^d)$ 和 $\varepsilon\in\mathbb R$，令 $\widetilde\chi_\varepsilon=Q\chi_\varepsilon+c$。证明 $E(\widetilde\chi_\varepsilon)=E(\chi_\varepsilon)$。再证明，对固定的 $Q,c$，等式
$$
e(\widetilde\chi_\varepsilon-\operatorname{id})
=e(\chi_\varepsilon-\operatorname{id})
$$
对所有这样的 $u,\varepsilon$ 成立，当且仅当 $Q=I$。这里 $\operatorname{id}(x)=x$。

</div>
