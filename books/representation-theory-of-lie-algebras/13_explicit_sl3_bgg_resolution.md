# 第十三章　把六个 Verma 模接成一条正合列

从最高权零的 Verma 模出发，杀掉两个单根下降向量，就得到平凡模。但那两个生成出来的子模会重合，不能把它们当作互不相干的两项直接减掉。上一章的混合奇异向量给出重合中的关系；再检查这些关系的关系，就能亲手搭出这条秩二 BGG 消解。只写出一串特征标相减，还不能保证每一步的核都是上一箭头的像。本章先把各个嵌入写成可以实际相乘的矩阵，再用有序基把最后一个无法直接看出的核补齐。

## 13.1　为何这几个权恰好接得起来

沿用[第十二章](12_rank_two_verma_modules_and_pbw.md)的 $x,y,z,U_-$。定义
$$
\begin{aligned}
E_0&=M(0),\\
E_1&=M(-\alpha_1)\oplus M(-\alpha_2),\\
E_2&=M(-2\alpha_1-\alpha_2)\oplus M(-\alpha_1-2\alpha_2),\\
E_3&=M(-2\alpha_1-2\alpha_2).
\end{aligned}
$$
令 $\varepsilon:E_0\to\mathbf 1$ 为送 $M(0)$ 的最高向量到平凡模生成元的态射。借助每个 Verma 模作为自由左 $U_-$ 模的识别，下面给出三个箭头：
$$
\begin{aligned}
d_1(A,B)&=Ax+By,\\
d_2(A,B)&=\bigl(A(yx-2xy)+By^2,\;Ax^2+B(xy-2yx)\bigr),\\
d_3(C)&=(Cy,Cx).
\end{aligned}
\tag{13.1}
$$
这里大写系数属于 $U_-$。它们总写在像的右乘矩阵项前面，这是因为各箭头要和左 $U_-$ 作用交换。

先核对这些是 $\mathfrak g$-模态射，不只是 $U_-$-线性矩阵。对 $d_1$，$xv_0$、$yv_0$ 是两条单根链的奇异向量。对 $d_2$ 的第一列，第一目标最高权 $-\alpha_1$ 的标签是 $(-2,1)$，上一章的 (12.1) 给出 $yx-2xy$；第二目标最高权 $-\alpha_2$ 的标签是 $(1,-2)$，第一根链给 $x^2$。两项的权恰都为 $-2\alpha_1-\alpha_2$。第二列同理：第一目标的第二根链给 $y^2$，第二目标的混合层给 $xy-2yx$，权都为 $-\alpha_1-2\alpha_2$。最后，$E_2$ 两个最高权的标签分别为 $(-3,0)$、$(0,-3)$，所以 $d_3$ 由它们各自标签为零的单根链给出，落在共同的所需权上。这样，所有箭头都由最高向量的普适性质延伸。

## 13.2　真正检查正合，而不是只对特征标

**定理 13.1（$\mathfrak{sl}_3$ 平凡模的显式 BGG 消解）。** 公式 (13.1) 组成正合列
$$
0\longrightarrow E_3\xrightarrow{d_3}E_2\xrightarrow{d_2}E_1
\xrightarrow{d_1}E_0\xrightarrow{\varepsilon}\mathbf 1\longrightarrow0 .
\tag{13.2}
$$

**证明。** 先看复合。$z=yx-xy$ 与 $x,y$ 交换，给出两条关系
$$
yx^2-2xyx+x^2y=0,\qquad y^2x-2yxy+xy^2=0.
\tag{13.3}
$$
将 (13.1) 相乘，$d_1d_2$ 在每个生成元上的值就是这两式，$d_2d_3$ 的两个分量也正好是它们。因此相邻箭头的复合为零；$\varepsilon d_1=0$ 则因为平凡模上 $x,y$ 都作用为零。

$E_0=U_-v_0$ 中，$\varepsilon$ 的核是所有非常数 PBW 单项式的张成空间。它由 $U_-x+U_-y$ 生成：对 $x^a z^b y^c$，$c>0$ 时直接从右提出 $y$；$c=0,b>0$ 时将最后一个 $z$ 改写为 $yx-xy$；只剩纯 $x$ 幂时从右提出 $x$。故 $\ker\varepsilon=\operatorname{im}d_1$。$d_3$ 注入，因为 $U_-$ 无零因子。

接着证 $\ker d_2=\operatorname{im}d_3$。若 $d_2(A,B)=0$，看第二分量得到
$$
Ax^2=B(2yx-xy)=B(yx+z).
$$
用 PBW 次序 $y,z,x$ 写 $B=B_0+Cx$，其中 $B_0\in\mathbb C[y,z]$。模左理想 $U_-x$ 后，等式给 $B_0 z=0$：$Byx$ 已在该理想内，$Cxz=Czx$ 也在其中，而纯 $y,z$ 的 PBW 项独立于所有以 $x$ 收尾的项。故 $B_0=0$。再代入 $B=Cx$，利用 $x(yx+z)=yx^2$（由 (13.3)，也可直接换序），得到 $Ax^2=Cyx^2$。约去非零因子 $x^2$，便有 $A=Cy$。所以 $(A,B)=d_3(C)$。这个推理甚至只用了 $d_2$ 的第二分量；反向包含已由复合为零得到。

还剩 $E_1$ 的正合性。将各模按全局权 $-p\alpha_1-q\alpha_2$ 作双分次，用 $S,T$ 记两个计数变量。四项的 Hilbert 级数分别是
$$
H,\quad (S+T)H,\quad (S^2T+ST^2)H,\quad S^2T^2H,
\qquad
H=\frac1{(1-S)(1-T)(1-ST)}.
$$
这是因为负根 $x,y,z$ 的双次数分别为 $(1,0),(0,1),(1,1)$，而各最高权给出相应的次数平移。每个双次数都是有限维复形。除 $E_1$ 外各处都已证正合，因此其维数交错和只可能等于 $-\dim(\ker d_1/\operatorname{im}d_2)$ 的该双次数系数。包括平凡模后，总交错和是
$$
H(1-S-T+S^2T+ST^2-S^2T^2)-1=0,
$$
因为括号恰为 $(1-S)(1-T)(1-ST)$。每个系数都为零，故剩余的上同调也为零。这里特征标是在证明了其余各处正合后才用来清掉唯一的缺口；仅有交错和为零，并不足以证明一般复形正合。

## 13.3　六项的 Weyl 群标签

在 $A_2$ 中，$\rho=\alpha_1+\alpha_2$ 是正根半和，简反射为 $s_i(\mu)=\mu-\mu(h_i)\alpha_i$。令 $w\cdot0=w\rho-\rho$。依次计算：
$$
\begin{array}{c|l}
w\text{ 的长度}& w\cdot0\\ \hline
0&0\\
1&-\alpha_1,\ -\alpha_2\\
2&-2\alpha_1-\alpha_2,\ -\alpha_1-2\alpha_2\\
3&-2\alpha_1-2\alpha_2 .
\end{array}
$$
例如 $s_2\rho=\alpha_1$，$s_1s_2\rho=-\alpha_1$，减去 $\rho$ 得第二层第一项。最长元交换三个对角位置的第一、第三位置，将 $\rho$ 送到 $-\rho$。这正好解释 (13.2) 中各项从哪里来。取交错特征标就得到平凡模的 Weyl 分子和 Verma 分母在这个例子里怎样精确约去。这里实际证明的是这一条 $\mathfrak{sl}_3$ 消解，不假设也没有推出任意半单李代数的一般 BGG 定理。

一般 BGG 消解的来源可见 [Bernstein、Gelfand、Gelfand 的原文](https://ncatlab.org/nlab/files/BGG.pdf)。本章的箭头和正合性是用两条交换关系直接算出的。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 把 (13.2) 各个最高权依次换成 $(\mu(h_1),\mu(h_2))$ 标签，说明从 $E_3$ 到 $E_2$ 使用了哪两条单根奇异向量。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 显式把 $x^2 z^2$ 写成 $Ax+By$，并核对 $A,B$ 的双次数。说明它为何一定落在增广核中。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 只假定 $Ax^2+B(xy-2yx)=0$。若 $B=yzx$，求 $A$，并核对 $d_2(A,B)$ 的第一分量也确实为零。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 限制到总权 $-2\alpha_1-2\alpha_2$，计算 $E_0,E_1,E_2,E_3$ 各自维数及三个箭头的秩。在该层写出 $d_2$ 的一条非零核关系。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 利用 (13.2) 证明两个左理想 $U_-x\cap U_-y$ 由 $x^2y$ 与 $y^2x$ 生成。再证明两者在双次数 $(2,2)$ 的对应左倍数相同，且该层恰为一维。

</div>
