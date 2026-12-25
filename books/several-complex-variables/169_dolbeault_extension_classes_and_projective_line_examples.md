# 第一百六十九章　Dolbeault 扩张类与射影直线的具体计算

上章把全纯向量丛扩张的分裂问题写成局部右逆的 Čech 差，然而我们也常希望在光滑向量丛和微分方程的表述中直接看到这个类。由于任一短正合列都有光滑分裂，在该光滑直和中，全纯结构的非对角项就记录了全纯分裂的唯一障碍。反过来，给出一个闭的 Hom 值一形式，可以重新构造一个扩张。本章将由此得到扩张的精确等价分类，并在射影直线上比较零类、非零类及具体的 Euler 扩张。

## 169.1　光滑分裂中的全纯结构

设 $0\to A\xrightarrow{i} E\xrightarrow{p} B\to0$ 是全纯向量丛短正合列。取一个光滑右逆 $s:B\to E$，按 (168.2) 将底层光滑复丛识别为 $A\oplus B$。全纯结构给定的 Dolbeault 算子记为 $\bar\partial_E$，它作用于光滑截面及形式值截面。因为 $i,p$ 全纯，在这个光滑分解下有

$$
       \bar\partial_E=
          \begin{pmatrix}\bar\partial_A & \eta\\
                          0             & \bar\partial_B
          \end{pmatrix},
       \qquad
       \eta\in A^{0,1}(X,\operatorname{Hom}(B,A)).
\tag{169.1}
$$

具体地，对光滑截面 $b$，定义 $\eta(b)$ 为下式在 $A$ 中对应的元素：

$$
              i(\eta(b))=\bar\partial_E(s(b))-s(\bar\partial_B b),
\tag{169.2}
$$

其中右侧被 $p$ 送到零；且对 $b$ 乘光滑标量函数时，$\bar\partial$ 的 Leibniz 交叉项相消，所以 $\eta$ 是真正的 Hom 值一形式，而不是新的微分算子。由 $\bar\partial_E^2=0$，在局部两端的全纯框架下非对角部分的平方给 $\bar\partial_{\operatorname{Hom}}\eta=0$；具体地，对光滑列 $b$，$\bar\partial(\eta b)$ 中出现 $-\eta\wedge\bar\partial b$，与矩阵平方的另一路 $\eta\wedge\bar\partial b$ 相消，留下 $(\bar\partial\eta)b$。故 $\eta$ 闭。

如果改用光滑分裂 $s'=s+i t$，其中 $t$ 为 Hom 丛的光滑截面，由 (169.2) 直接得

$$
                          \eta'=\eta+\bar\partial_{\operatorname{Hom}}t .
\tag{169.3}
$$

所以 Dolbeault 类 $[\eta]\in H^{0,1}_{\bar\partial}(X,\operatorname{Hom}(B,A))$ 与光滑分裂选择无关。该类为零时，若 $\eta=\bar\partial u$，取 $t=-u$ 得 $\eta'=0$；由 (169.2) 在全纯局部框架中检验，此时 $s'$ 就是全纯右逆。反过来全纯分裂给 $\eta'=0$，从而原来的类为零。这与第 168 章的 Čech 障碍完全相符。

## 169.2　用闭形式反向构造扩张

说两个固定 $A,B$ 的扩张等价，是指有保持两端恒等的全纯向量丛同构 $E\to E'$，它和两边的 $i,p$ 交换。于是对同一个底层光滑直和，这样的底层同构只能有形式 $(a,b)\mapsto(a+t b,b)$，其中 $t$ 是光滑 Hom 截面。这比仅要求中间丛 $E,E'$ 抽象同构的等价关系更细。

**定理 169.1。** 固定全纯向量丛 $A,B$，其全纯短正合列 $0\to A\to E\to B\to0$ 在上述固定两端意义下的等价类，与 $H^{0,1}_{\bar\partial}(X,\operatorname{Hom}(B,A))$ 一一对应。零类对应分裂列。

**证明。** 已由 (169.1)–(169.3) 从每个扩张得到良定义的类；等价扩张可用保持两端的同构搬运光滑分裂，所以类相同。

反向，给定任意闭的 Hom 值 $(0,1)$ 形式 $\eta$，在光滑丛 $A\oplus B$ 上定义算子 (169.1)。它满足 Leibniz 法则且平方为零，因为对角 Dolbeault 算子的平方为零，非对角平方正是 $\bar\partial_{\operatorname{Hom}}\eta=0$。这里还需说明它确实定义全纯丛结构，而不是只有一个形式算子。取两端同时全纯平凡的足够小多圆盘；在全纯框架中，$\eta$ 的各个分量是闭 $(0,1)$ 形式，局部 Cauchy–Green/Dolbeault 正合性给出矩阵函数 $t$ 使 $\bar\partial t=-\eta$。于是二端中的全纯框架向量 $b$ 可提升为 $(tb,b)$，因为
$$
 \bar\partial_E(tb,b)=((\bar\partial t)b+\eta b,0)=0.
$$
再加上第一端的全纯框架 $(a,0)$，得到处处线性无关的局部 $\bar\partial_E$ 闭框架。两份这样的闭框架之间的光滑过渡矩阵自动全纯：由 Leibniz 法则对框架换基取 $\bar\partial_E$，框架均闭且线性无关，必有 $\bar\partial$ 过渡矩阵为零。因此构造了全纯丛。自然嵌入 $A$ 与自然投影 $B$ 也在这些局部框架中全纯，给出所求扩张。

最后若 $\eta'=\eta+\bar\partial t$，定义从 $D_\eta$ 所确定的丛到 $D_{\eta'}$ 所确定的丛的光滑同构 $\Phi(a,b)=(a-tb,b)$。直接计算可知 $D_{\eta'}\Phi=\Phi D_\eta$，例如第一分量的额外项是 $-(\bar\partial t)b+\eta' b=\eta b$，所以 $\Phi$ 在构造的局部全纯框架中全纯，且保持两端恒等。它的光滑逆同样交换相应算子，故为全纯同构。这样同类可得到等价扩张，并与前面由任意扩张选光滑分裂的过程互逆。零类的结论来自 169.1 节，证毕。

这个分类保留了两端的具体识别。即使两个非零类构造出的中间丛碰巧同构，也不能在未核对嵌入与投影的情况下把它们视为同一个扩张。

## 169.3　射影线丛扩张的维数

在 $\mathbb P^1$ 上取 $A=\mathcal O(a),B=\mathcal O(b)$，其中 $a,b$ 为任意整数。Hom 丛为 $\mathcal O(a-b)$，第 58 章的 Čech–Dolbeault 比较以及第 55 章的 Laurent 计算给

$$
 \dim_{\mathbb C}H^{0,1}_{\bar\partial}(\mathbb P^1,\operatorname{Hom}(B,A))
       =\max(b-a-1,0).
\tag{169.4}
$$

因此 $b-a\le1$ 时，每个此型扩张都分裂；$b-a\ge2$ 时存在非分裂扩张。此处不能笼统地说射影直线上的每个向量丛短正合列都分裂，因为 (169.4) 显示固定两端的扩张可以非平凡。

为把维数与显式代表联系，设 $d=b-a\ge2$；用 $U_0=\{Z_0\ne0\}$、坐标 $z=Z_1/Z_0$，及 $U_1$ 的坐标 $w=1/z$。对 $\mathcal O(-d)$，局部框架 $\sigma_1=z^{-d}\sigma_0$。一阶 Čech 上链在交集用 $\sigma_0$ 乘全纯 Laurent 函数表示；由于两个标准图的系数分别可用 $z$ 和 $w$ 的整函数表示，余边界在 $\sigma_0$ 坐标中写成

$$
                        z^{-d}b(1/z)-a(z)
\tag{169.5}
$$

（$a,b$ 在复平面上整）。它们能够去掉所有非负指数和所有不超过 $-d$ 的指数项，因此唯一剩余的是

$$
                    z^{-1},z^{-2},\ldots,z^{-(d-1)} .
\tag{169.6}
$$

具体的正、负尾项可在相应整函数中吸收；Laurent 级数在 $0<|z|<\infty$ 上收敛，因此相应的整函数尾项真实存在。这再一次给出维数 $d-1$，并指出如何识别一个具体扩张的非零类。

## 169.4　Euler 扩张的一阶类

考虑 $\mathbb P^1$ 上的重言序列

$$
 0\longrightarrow\mathcal O(-1)\longrightarrow
       \mathcal O^{\oplus2}\xrightarrow{p}\mathcal O(1)
          \longrightarrow0.
\tag{169.7}
$$

它是 (168.8) 张量 $\mathcal O(-1)$。在 $U_0$ 与 $U_1$，子丛的标准标架分别为
$\sigma_0=(1,z)$、$\sigma_1=(w,1)=z^{-1}\sigma_0$。设 $\tau_0,\tau_1$ 为商丛 $\mathcal O(1)$ 的对偶标架，$\tau_1=z\tau_0$，固定 $p(v)=\det(\sigma_j,v)\tau_j$ 于 $U_j$。由于相邻标架的变换恰抵消，这在交集上给同一个 $p$；其核就是重言子丛并且逐点满射。

取局部右逆

$$
 s_0(\tau_0)=(0,1),\qquad s_1(\tau_1)=(-1,0).
$$

因为两次相应的行列式都为 $1$，它们确为右逆。在交集上用同一个输入 $\tau_0$ 比较，

$$
 (s_1-s_0)(\tau_0)
 =(-z^{-1},0)-(0,1)
 =-z^{-1}\sigma_0.
\tag{169.8}
$$

故 Hom 丛 $\operatorname{Hom}(\mathcal O(1),\mathcal O(-1))=\mathcal O(-2)$ 中的 Čech 代表在 $\sigma_0\otimes\tau_0^*$ 标架下为 $-z^{-1}$。由 (169.5)–(169.6)（取 $d=2$），此类非零，且是唯一基方向的负值。这不仅再一次证明 (169.7) 不全纯分裂，也实际计算了它到底是哪一个上同调类（在约定标架与差符号下）。由于第 58 章给 Čech–Dolbeault 的比较，(169.8) 与 (169.2) 的非零形式类在选择一致的比较符号后对应，零与非零的判别完全不依赖于符号选择。

## 习题

<div data-mb-exercise="ch169-ex01">

**练习 169.1。** 从 (169.2) 独立证明 $\eta$ 对 $b$ 是 $C^\infty$ 线性的，并计算更换光滑分裂 $s'=s+it$ 后 $\eta'$ 的变化。

</div>

<div data-mb-exercise="ch169-ex02">

**练习 169.2。** 给两个闭 Hom 值一形式 $\eta,\eta'=\eta+\bar\partial t$，逐项验证 $\Phi(a,b)=(a-tb,b)$ 交换对应的 Dolbeault 算子，并说明其为何保持扩张两端恒等。

</div>

<div data-mb-exercise="ch169-ex03">

**练习 169.3。** 在 $\mathbb P^1$ 上取 $A=\mathcal O(-2)$、$B=\mathcal O(2)$，求固定两端意义下扩张类空间的复维数，并在 $U_0\cap U_1$ 的 $\mathcal O(-4)$ 标架下给一组 Laurent 代表基。

</div>

<div data-mb-exercise="ch169-ex04">

**练习 169.4。** 对 (169.7) 取所给两个局部右逆，核对商映射和右逆关系，直接算出 $\mathcal O(-2)$ 中的差代表，并用 Laurent 指数解释它不是余边界。

</div>

<div data-mb-exercise="ch169-ex05">

**练习 169.5。** 在 $\mathbb P^1$ 上比较两组 $A=\mathcal O(2),B=\mathcal O(3)$ 与 $A=\mathcal O(0),B=\mathcal O(3)$ 的扩张类空间。分别说明是否存在非分裂扩张，以及若已分裂，所有分裂的仿射空间的维数。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十九章)
