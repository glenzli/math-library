# 第三十九章　把 Haar 能量沿路径开平方：二进 Hardy 空间与 BMO 的对偶

第三十七、三十八章将二进 BMO 的局部平方振荡刻画成 Haar 系数树上的 Carleson 总量条件。这个条件不仅控制副乘积，也是一个自然的平方函数空间的对偶条件。本章从有限 Haar 多项式出发，直接证明 Fefferman 型配对估计，随后建立均值零的二进 $H^1$ 空间的完备性，并严格刻画其全部连续线性泛函。在这一步需要区别普通乘积的 Lebesgue 积分与由 Haar 系数定义的连续配对。

## 39.1　从二进树走向平方函数

取 $[0,1)$ 上的固定二进区间集合 $\mathcal D$，区间 $I$ 的两个半区间记为 $I_l,I_r$。沿用第三十七章的归一化 Haar 函数

$$
 h_I=|I|^{-1/2}(\mathbf1_{I_l}-\mathbf1_{I_r}),\qquad
 a_I(f)=\int_0^1 f h_I .
$$

以下先取有限实 Haar 多项式 $f=\sum_I a_I h_I$，不含常数项，所以积分为零。定义平方函数与有限多项式范数

$$
 Sf(x)=\left(\sum_{I\in\mathcal D}\frac{|a_I(f)|^2}{|I|}
                                 \mathbf1_I(x)\right)^{1/2},
 \qquad \|f\|_{H^1_d}=\|Sf\|_1 .
 \tag{39.1}
$$

每条二进链上选取经过该点的 Haar 系数，并将其按区间长度归一化后作平方和。在有限多项式内，$S f=0$ 当且仅当全部系数为零。三角不等式由每一点处的欧氏范数三角不等式得到，所以 (39.1) 定义一个范数。还由积分交换和 Haar 正交性有

$$
 \|Sf\|_2^2=\sum_I |a_I(f)|^2=\|f\|_2^2.
 \tag{39.2}
$$

于是 $\|Sf\|_1\le\|f\|_2$。但 $L^1$ 的平方函数范数并没有直接等于 $\|f\|_1$；接下来将建立一个有方向性的比较。

对任意 $b\in L^2([0,1))$，定义平方 BMO 半范数

$$
 M_b=\sup_{J\in\mathcal D}
    \left(\frac1{|J|}\int_J|b-b_J|^2\right)^{1/2}
   =\sup_{J\in\mathcal D}
    \left(\frac1{|J|}\sum_{I\subseteq J}|a_I(b)|^2\right)^{1/2}.
 \tag{39.3}
$$

第二式由第三十七章的局部 Parseval 得到。常数不改变 $M_b$，在对均值零 $f$ 配对时也不产生贡献，因此自然将 BMO 函数视为模去常数的等价类。

## 39.2　沿树路径引入累计平方能量

对有限系数族 $a_I$，令

$$
 r_I=\left(\sum_{J\supseteq I}\frac{|a_J|^2}{|J|}\right)^{1/2},
 \qquad r_{I}^{-}=\left(\sum_{J\supsetneq I}
                              \frac{|a_J|^2}{|J|}\right)^{1/2}.
 \tag{39.4}
$$

若 $r_I=0$，则 $a_I=0$。以后将这样的除法项直接省去。因为
$r_I^2-(r_I^{-})^2=|a_I|^2/|I|$，所以

$$
 \frac{|a_I|^2}{|I|r_I}
 =\frac{(r_I-r_I^{-})(r_I+r_I^{-})}{r_I}
 \le2(r_I-r_I^{-})
 \quad(r_I>0).
$$

把该式乘 $\mathbf1_I$ 并沿任一二进链求和，右侧发生望远镜消去：孩子的 $r_I^{-}$ 恰等于父节点的 $r$，根之前为零。有限 Haar 系数消失之后，累计量不再变化，其末值为 $Sf(x)$。再积分，有

$$
 \sum_{I:r_I>0}\frac{|a_I|^2}{r_I}\le2\|Sf\|_1 .
 \tag{39.5}
$$

这是配对估计的一半。另一半利用 BMO 的树总量而并非单个系数的大小。

**引理 39.1（累计平方量的 Carleson 加权）。** 若 $M_b<\infty$，则

$$
 \sum_{I\in\mathcal D}|a_I(b)|^2 r_I\le M_b^2\|Sf\|_1 .
 \tag{39.6}
$$

**证明。** 对任意 $t>0$，令 $\mathcal J_t$ 为所有满足 $r_I>t$ 的极大区间集合。沿包含关系向下的 $r_I$ 非降；从根到任一区间只有有限个祖先，因此任一满足条件的区间包含在唯一极大区间中，极大区间两两不交。并且其并集恰为 $\{x:Sf(x)>t\}$：任一满足 $r_I>t$ 的区间内完整平方函数都大于 $t$；反之若 $Sf(x)>t$，由于 $f$ 只含有限个系数，过该点的某二进区间已有累计量超过 $t$。利用 (39.3)，

$$
 \sum_{I:r_I>t}|a_I(b)|^2
 \le \sum_{J\in\mathcal J_t}
              \sum_{I\subseteq J}|a_I(b)|^2
 \le M_b^2|\{Sf>t\}|.
$$

最后以 $r_I=\int_0^\infty\mathbf1_{\{r_I>t\}}dt$ 表示权，Tonelli 交换非负求和和积分，再用 $\int_0^\infty|\{Sf>t\}|dt=\|Sf\|_1$，得到 (39.6)。证毕。

注意 (39.6) 中即使某些 $a_I$ 为零，$r_I$ 仍可能非零；相应权可以一直延伸到该区间所有后代。Carleson 总量条件恰好控制这种整棵后代树的权，而不是只控制有限前缀。

## 39.3　Fefferman 型配对不等式

**定理 39.2（Haar 绝对配对）。** 对有限 Haar 多项式 $f$ 与满足 (39.3) 的 $b$，

$$
 \sum_{I\in\mathcal D}|a_I(f)a_I(b)|
     \le\sqrt2\,M_b\,\|Sf\|_1 .
 \tag{39.7}
$$

**证明。** 对 $r_I>0$ 的项应用带权 Cauchy–Schwarz，

$$
 \sum_I |a_I(f)a_I(b)|
 \le\left(\sum_{r_I>0}\frac{|a_I(f)|^2}{r_I}\right)^{1/2}
         \left(\sum_{r_I>0}|a_I(b)|^2r_I\right)^{1/2}.
$$

依次代入 (39.5)、(39.6)，即得结论。证毕。

对有限 Haar 多项式 $f$，有 $\int fb=\sum_I a_I(f)a_I(b)$。若 $b$ 有界，则

$$
 \frac1{|J|}\int_J|b-b_J|^2
 =\frac1{|J|}\int_J b^2-b_J^2\le\|b\|_\infty^2.
$$

取 $b(x)=\operatorname{sgn}(f(x))$，由 (39.7) 得

$$
 \|f\|_1\le\sqrt2\|Sf\|_1 .
 \tag{39.8}
$$

这是从平方函数范数到普通 $L^1$ 范数的嵌入。反方向并不由此得到：下面定义的 Hardy 空间是以平方函数可积为条件，而不是仅要求函数可积。

## 39.4　定义完整的 Hardy 空间

对任意均值零实函数 $f\in L^1([0,1))$，所有 Haar 系数均有意义，因为每个 $h_I$ 有界。定义 $S f$ 仍为 (39.1) 的可测非负级数平方根，允许为无穷。令

$$
 H^1_d=\{f\in L^1:\ \int_0^1 f=0,\ Sf\in L^1\},
 \quad\|f\|_{H^1_d}=\|Sf\|_1 .
 \tag{39.9}
$$

**命题 39.3（完备性及有限 Haar 多项式稠密性）。** (39.9) 为 Banach 空间，且有限 Haar 多项式在此范数下稠密；(39.8) 对全部 $H^1_d$ 成立。

**证明。** 令 $f_N$ 是深度 $N$ 的二进条件平均，即每个长度 $2^{-N}$ 的二进区间上取 $f$ 的平均值。它是均值零的有限 Haar 多项式，保留深度 $<N$ 的 Haar 系数。$f_N\to f$ 于 $L^1$：可先取连续函数近似 $f$，其二进平均由一致连续性一致逼近；而平均算子是 $L^1$ 压缩，故推广到 $L^1$ 函数。另一方面若 $Sf\in L^1$，则 $S(f-f_N)$ 为只剩深度 $\ge N$ 的平方和平方根。它几乎处处趋零且被 $Sf$ 支配，故 $\|S(f-f_N)\|_1\to0$。这证明稠密性；对 $f_N$ 使用 (39.8) 后取极限，得到对全空间的 $L^1$ 比较。

范数非退化：若 $Sf=0$，全部 Haar 系数为零，由条件平均的有限 Haar 表示，$f_N=0$，取 $L^1$ 极限得 $f=0$。三角不等式由点态的 $\ell^2$ 范数三角不等式得到。为证完备性，取 $H^1_d$ 中的 Cauchy 序列 $f_j$；(39.8) 给它在 $L^1$ 中为 Cauchy，故有均值零 $L^1$ 极限 $f$。每个 Haar 系数随 $L^1$ 极限连续，因此对固定 $j$，利用任意有限部分平方和的逐点收敛，

$$
 S(f_j-f)(x)\le\liminf_{m\to\infty}S(f_j-f_m)(x).
$$

Fatou 给 $\|S(f_j-f)\|_1\le\liminf_m\|S(f_j-f_m)\|_1$，右端在 $j$ 足够大时任意小。再用平方函数三角不等式得 $Sf\in L^1$，并得 $f_j\to f$ 于 Hardy 范数。证毕。

第三十九章只研究固定二进网格、根区间 $[0,1)$ 与均值零空间；全实直线或所有区间定义的实 Hardy 空间需要更多处理，不由本命题自动得到。

## 39.5　连续线性泛函的全部表示

由有限 Haar 截断，将 (39.7) 扩展到任意 $f\in H^1_d$：绝对配对和的有限截断上界为 $\sqrt2 M_b\|Sf_N\|_1\le\sqrt2 M_b\|Sf\|_1$，令 $N\to\infty$ 即得全级数绝对收敛，定义

$$
 \Lambda_b(f)=\sum_{I\in\mathcal D} a_I(f)a_I(b).
 \tag{39.10}
$$

因此 BMO 模去常数定义一个连续线性泛函，算子范数至多 $\sqrt2 M_b$。当 $f\in L^2$ 且均值零，(39.10) 与 $\int fb$ 相等，由 Parseval 得到。不过对于一般 $H^1_d$ 函数和可能无界的 BMO 函数，并不要求 $fb$ 绝对可积；(39.10) 是正确的延拓定义。

**定理 39.4（均值零二进 Hardy–BMO 对偶）。** 每个实连续线性泛函 $\Lambda:H^1_d\to\mathbb R$ 都唯一对应某个均值零 $b\in L^2$ 且 $M_b<\infty$，使 $\Lambda=\Lambda_b$。其范数满足

$$
 M_b\le\|\Lambda_b\|\le\sqrt2 M_b.
 \tag{39.11}
$$

**证明。** 上界已证。反向构造：令 $c_I=\Lambda(h_I)$，对任意二进区间 $J$ 和有限集合 $\mathcal F\subset\{I:I\subseteq J\}$，取 $f_{\mathcal F}=\sum_{I\in\mathcal F}c_Ih_I$。它的平方函数支持于 $J$，由 Cauchy–Schwarz 和 (39.2)，

$$
 \|f_{\mathcal F}\|_{H^1_d}
 \le |J|^{1/2}\left(\sum_{I\in\mathcal F}c_I^2\right)^{1/2}.
$$

又 $\Lambda(f_{\mathcal F})=\sum_{\mathcal F}c_I^2$，所以若该和非零，将泛函有界性的不等式除以其平方根，得

$$
 \sum_{I\in\mathcal F}c_I^2\le\|\Lambda\|^2 |J|.
$$

若和为零，结论直接成立。让有限集合穷尽 $J$ 的全部子树，得到同样的界。特别取根区间，全部 $c_I$ 平方可和，故可定义 $b=\sum_I c_I h_I$ 于 $L^2$ 中收敛，均值零。由 (39.3) 得 $M_b\le\|\Lambda\|$。对有限 Haar 多项式，$\Lambda$ 与 $\Lambda_b$ 同值；二者连续，命题39.3 的稠密性给出全空间相等。唯一性由所有 Haar 系数相等，以及均值零的 $L^2$ Haar 完备性得到。证毕。

这条反向证明揭示了模去常数的原因：局部测试函数始终均值零，只能确定对偶函数的 Haar 系数。选定均值零的代表后，整个 $b$ 才被唯一恢复。

## 习题

<div data-mb-exercise="ch39-ex01">

**39.1　单个 Haar 模式。** 对 $f=a h_I$，计算 $\|f\|_{H^1_d}$ 与 $\|f\|_1$，并求 $\|f\|_2$。

</div>

<div data-mb-exercise="ch39-ex02">

**39.2　两层累计能量。** 取根区间 $I=[0,1)$ 与它的左半区间 $J$，令 $a_I=1,a_J=1/\sqrt2$，其余系数零。计算 $r_I,r_J$ 及 $\|Sf\|_1$，核对 (39.5)。

</div>

<div data-mb-exercise="ch39-ex03">

**39.3　局部测试给 BMO 下界。** 令 $b=\sum_I c_Ih_I$ 为有限多项式，固定 $J$，取 $f=\sum_{I\subseteq J}c_I h_I$。证明若该子树系数和非零，则 $\Lambda_b(f)/\|f\|_{H^1_d}\ge(\sum_{I\subseteq J}c_I^2/|J|)^{1/2}$。

</div>

<div data-mb-exercise="ch39-ex04">

**39.4　常数无法被恢复。** 若 $b'=b+c$、$c$ 为实常数，证明 $M_{b'}=M_b$ 且 $\Lambda_{b'}=\Lambda_b$；反之两个 $L^2$ BMO 函数若诱导同一个泛函，说明它们的差只能为常数。

</div>

<div data-mb-exercise="ch39-ex05">

**39.5　普通可积并不保证平方函数可积。** 设 $I_m=[0,2^{-m})$，$m\ge2$，令 $f=\sum_{m=2}^\infty m^{-2}|I_m|^{-1}\mathbf1_{I_m}-\sum_{m=2}^\infty m^{-2}$。证明 $f\in L^1$ 且均值零，但 $Sf$ 不可积。（可考虑每个先祖 $I_j$ 的 Haar 系数，并利用互不相交的右半区间。）

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
