# 第三十九章　给 Heisenberg 括号加一阶变形，为什么有的能继续、有的在二阶就被阻断

上一章的二次上同调留下两份关于零平面的多项式势，这说明有许多不能靠一阶坐标改动消去的变形候选。但满足一阶 Jacobi 方程不等于能够在所有阶保持 Jacobi 恒等式。我们将在三维括号的显式 Jacobiator 中计算一个真正的二阶障碍，并发现对于上一章的规范代表，障碍消失时甚至不需要更高阶补正；另一些无障碍的变形则确实改变了泊松张量的零点集合。

## 39.1 一般三维括号的 Jacobiator 如何读出残差

在 $\mathbb R^3$ 上任意光滑双向量可写成

$$
\pi=P\partial_x\wedge\partial_y
+Q\partial_x\wedge\partial_z
+R\partial_y\wedge\partial_z .
$$

它未必是 Poisson。Jacobiator 是三导子，故在三维只需核对它在 $(x,y,z)$ 上的值。直接用括号的 Leibniz 法则，

$$
\begin{aligned}
J(P,Q,R)
&=\{x,\{y,z\}\}+\{y,\{z,x\}\}+\{z,\{x,y\}\}\\
&=P(R_y+Q_x)+Q R_z-R Q_z-QP_x-RP_y .
\end{aligned}
\tag{39.1}
$$

因此 $J=0$ 当且仅当这张双向量满足 Jacobi。对基准 $P=z,Q=R=0$，将括号作形式参数 $\varepsilon$ 的扰动

$$
\pi_\varepsilon=\pi_0+\varepsilon\beta+\varepsilon^2\gamma+O(\varepsilon^3).
$$

若 $\beta$ 的三个系数为 $(p,q,r)$，将其代入 (39.1) 的 $\varepsilon$ 一次项，恰为 $z(q_x+r_y)=d_2\beta$。这与[第 38 章的二次余循环条件](38_heisenberg_polynomial_poisson_cohomology.md)一致。以下只考虑多项式系数的形式参数变形，所以 $\gamma$ 等更高阶的系数也必须是多项式；这里的 $\varepsilon$ 次数不要与坐标 $x,y,z$ 的齐次次数混淆。

## 39.2 对规范代表的二阶障碍恰是平面 Jacobian

根据 (38.3)，每一二次上同调类可选规范代表

$$
(p,q,r)=(0,F_y,-F_x),\qquad
F(x,y,z)=A(x,y)+zB(x,y),
$$

其中 $A,B$ 是平面多项式，各模常数。它自然满足一阶 Jacobi 条件。把这一代表代入

$$
P=z,\qquad Q=\varepsilon F_y,\qquad R=-\varepsilon F_x .
$$

式 (39.1) 的首项为 $z\varepsilon(-F_{xy}+F_{yx})=0$，末两项亦为零。只剩二阶项

$$
\begin{aligned}
J&=\varepsilon^2(F_xF_{yz}-F_yF_{xz})\\
&=\varepsilon^2(A_x B_y-A_y B_x).
\end{aligned}
\tag{39.2}
$$

其中两份含 $z$ 的项恰相消。写 $\gamma=(p_2,q_2,r_2)$，若允许添加 $\varepsilon^2\gamma$，则新的 Jacobiator 二阶项为

$$
z(q_{2,x}+r_{2,y})+(A_xB_y-A_yB_x).
\tag{39.3}
$$

前一项是 $d_2\gamma$，总含因子 $z$；后一项完全不含 $z$。由上一章 $H^3=P/zP$ 的计算，故该二阶项能被任何多项式 $\gamma$ 消去，当且仅当

$$
\boxed{A_xB_y-A_yB_x=0.}
\tag{39.4}
$$

这是一个明确的障碍，而不仅是“某个同调群可能非零”的笼统陈述。在规范代表下还有更强的结论：若 (39.4) 成立，则 (39.2) 对任意 $\varepsilon$ 已严格为零，所以 $\pi_0+\varepsilon\beta$ 本身就是一族精确的多项式 Poisson 结构，不需要任何高阶补正。

## 39.3 同一上同调类的其他代表不能躲开这个障碍

上一结论先对规范代表成立。若实际给定的是另一个余循环 $\beta'=\beta+d_1D$，其中 $D$ 是多项式一次余链，则可通过形式参数的坐标变换消去该余边界。具体地令新坐标 $x_i'=x_i+\varepsilon D_i(x)$，如[坐标喷流计算](20_formal_poisson_linearization_and_cohomological_obstruction.md)，新坐标中的一阶改动为 $d_1D$；因此选择相反符号即可从 $\beta'$ 回到 $\beta$。这种变换的线性参数项为恒等，故在 $\varepsilon$ 上可逐阶构造形式逆，各阶系数仍为多项式。

若 $\beta'$ 能延拓为完整形式 Poisson 结构，应用上述可逆形式换坐标也就得到以 $\beta$ 为首阶的新形式 Poisson 结构。但当 (39.4) 不成立，规范代表已不能解决二阶 Jacobi 方程，矛盾。故该障碍只依赖于选定的二次上同调类。反过来，若 (39.4) 成立，已经构造的精确族再施行形式改动，可实现同类的任意一阶代表作为一个形式变形；不由此断言形式坐标级数必对 $\varepsilon$ 收敛。

举一个任意齐次坐标次数都存在的障碍。令 $m\ge2$，

$$
A=\frac{x^{m+1}}{m+1},\qquad B=\frac{y^m}{m}.
$$

它们给 $m$ 次齐次系数的合法一阶余循环。可是

$$
A_xB_y-A_yB_x=x^m y^{m-1},
$$

是坐标次数 $2m-1$ 的非零平面多项式，在 $H^3_{2m-1}$ 中不能消去。所以这个指定的一阶变形在 $\varepsilon$ 二阶就被阻断，无论怎样选择更高系数均无法补救。即使只研究形式参数，此障碍也已足够。

若改取两个势都仅依赖同一个平面变量，例如 $A=x^3/3,B=x^2/2$，Jacobian 为零，则两层上同调数据均可非零而仍给精确 Poisson 族。不是两个非零类叠加一定有冲突，而是它们的平面导数之间的反对称乘积决定是否冲突。

## 39.4 无障碍的变形也可能改变秩零集合

取最简单的无障碍情况 $B=0$，得到精确括号

$$
\pi_\varepsilon=z\partial_x\wedge\partial_y
+\varepsilon A_y\partial_x\wedge\partial_z
-\varepsilon A_x\partial_y\wedge\partial_z.
\tag{39.5}
$$

可以直接读出一个实际的 Casimir：令 $C=z^2/2-\varepsilon A(x,y)$，它的梯度为 $(-\varepsilon A_x,-\varepsilon A_y,z)=(R,-Q,P)$。代入 $\{C,x\},\{C,y\},\{C,z\}$ 均为零，所以其水平面的正则部分承载二维辛叶（各连通分支为叶，因为此处张量秩二，Hamilton 分布恰为该水平面的切空间）。

例如对 $m\ge2$ 取

$$
A=\frac{x^{m+1}+y^{m+1}}{m+1}.
$$

若 $\varepsilon\ne0$，此时秩零要求 $z=0,x^m=0,y^m=0$，实空间中只剩原点。原线性 Heisenberg 泊松张量的秩零集合却是整个平面 $z=0$。一个保持泊松结构的局部微分同胚必须保持张量的秩和秩零集合，因此在原点的任何邻域中不可能将 (39.5) 微分同胚为原来的线性结构。由于 $m\ge2$，两者在原点的一阶线性部分仍相同。

这提供了一个区别很强的现象：一方面，有些候选一阶余循环受到非零三次上同调中的二阶 Jacobi 障碍，甚至不能形式延拓；另一方面，即便某个非零二次上同调类没有这种障碍、而且实现成真实光滑多项式 Poisson 张量，也未必能通过坐标改动消去。无障碍存在、坐标可消去与辛叶几何不变，是三个需要分别核验的问题。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 从三维坐标括号 $\{x,y\}=P,\{x,z\}=Q,\{y,z\}=R$ 独立展开 Jacobiator (39.1)，并解释为什么这一组坐标 Jacobi 恒等式足够。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 取 $A=x^3/3,B=y^2/2$。写出规范代表的两个非零双向量系数与二阶障碍，证明不存在以它为首阶的形式多项式变形。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 取 $A=x^3/3,B=x^2/2$，判断两个平面多项式在 (38.3) 中是否均提供非零读数，并写出无须高阶补正的精确泊松括号。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 令 $B=0,A=(x^4+y^4)/4$，写出 $\pi_\varepsilon$ 与一个 Casimir，计算实秩零集合，说明非零参数下是否可能在原点局部线性化为 Heisenberg 结构。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 若一个二次余循环代表 $\beta'$ 与规范代表 $\beta$ 相差 $d_1D$，形式换坐标如何使首阶恢复成 $\beta$？用这一事实解释障碍非零时，换其他首阶代表为何无效。

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
