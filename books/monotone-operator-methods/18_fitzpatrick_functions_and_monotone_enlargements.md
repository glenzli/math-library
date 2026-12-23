# 第十八章　算子图未必是凸集，为什么能用一个凸函数识别

判断一对位置与响应是否在单调算子的图上，通常不能直接查一张表。但可以用已知图上的每一对读数和它比较：只要有一项违背单调性，这一对就不能进图。如何把所有这些比较收进一个数，并让这个数在结果近似正确时也能使用？本章构造一个凸函数，从它超过普通配对的量，读出最小的单调性违约额度。

## 18.1 把所有图点的检验取上确界

设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调，即图 $\operatorname{gra}A=\{(y,v):v\in A(y)\}$ 满足任意两点配对差非负，而且没有严格包含它且仍单调的图。定义 Fitzpatrick 函数
$$
F_A(x,u)=\sup_{(y,v)\in\operatorname{gra}A}\left\{\langle x,v\rangle+\langle y,u\rangle-\langle y,v\rangle\right\}.
\tag{18.1}
$$
它可以取 $+\infty$；图不可为空，否则可以添任一点而不破坏单调性。

**定理 18.1（凸函数与取等图）。** $F_A$ 是联合凸、下半连续的正常广义实值函数，并满足
$$
F_A(x,u)\ge\langle x,u\rangle,\qquad
F_A(x,u)=\langle x,u\rangle\ \Longleftrightarrow\ (x,u)\in\operatorname{gra}A .
\tag{18.2}
$$
若联合凸函数 $G:H\times H\to(-\infty,+\infty]$ 也处处不小于配对且在图上等于配对，则 $F_A\le G$。

**证明。** 取上确界的每一项是 $(x,u)$ 的连续仿射函数，故 $F_A$ 联合凸、下半连续，也不取 $-\infty$。将式（18.1）的每项减去 $\langle x,u\rangle$，剩下 $-\langle x-y,u-v\rangle$。若 $(x,u)$ 在图上，单调性使这些项非正，取自身比较又得到零。若不在图上，极大性说明不能把该点添进去：必存在一个图点使 $\langle x-y,u-v\rangle<0$，因此差严格为正。图上有有限值，故函数正常。

为证明最小性，可假设 $G(x,u)<+\infty$。任取图点 $(y,v)$ 与 $0<t<1$，用凸性和配对下界夹住中间点：
$$
\langle y+t(x-y),\,v+t(u-v)\rangle
\le G\bigl(y+t(x-y),\,v+t(u-v)\bigr)
\le (1-t)\langle y,v\rangle+tG(x,u).
$$
展开、消去常数再除以 $t$，令 $t\downarrow0$，得到 $G(x,u)\ge\langle x,v\rangle+\langle y,u\rangle-\langle y,v\rangle$。最后对图点取上确界。

例如闭、正常、凸函数 $f$ 的次梯度图还可用 $f(x)+f^*(u)$ 表示。按[第九章的 Fenchel 配对](09_moreau_duality_and_polar_projections.md)，它联合凸、处处至少为配对，次梯度图上取等；因此它给出 Fitzpatrick 函数的一个上界，但未必是最小的那一个。

## 18.2 允许一份误差后，留下怎样的近似图

对 $\varepsilon\ge0$，定义扩大算子
$$
A^\varepsilon(x)=\left\{u:\langle x-y,u-v\rangle\ge-\varepsilon\ \text{对每个 }(y,v)\in\operatorname{gra}A\right\}.
\tag{18.3}
$$
当 $\varepsilon=0$ 恢复 $A$；因为式（18.1）的各项之差正是检验的反号，得到
$$
u\in A^\varepsilon(x)\quad\Longleftrightarrow\quad F_A(x,u)-\langle x,u\rangle\le\varepsilon .
\tag{18.4}
$$
勿把近似图误当作另一个单调图：它提供的是同真正图比较时的误差证书，而非两份近似点之间的无误差比较。

**命题 18.2（有限维线性算子的精确误差椭球）。** 设 $A=S+K$ 作用于 $\mathbb R^d$，$S=S^\mathsf T$ 半正定，$K=-K^\mathsf T$。记残差 $e=u-Ax$，令 $S^\dagger$ 在正特征空间上取逆，在核上取零，则
$$
F_A(x,u)-\langle x,u\rangle=
\begin{cases}
\frac14\langle e,S^\dagger e\rangle,&e\in\operatorname{im} S,\\
+\infty,&e\notin\operatorname{im} S.
\end{cases}
\tag{18.5}
$$

**证明。** 图是单调的，因为 $\langle h,Ah\rangle=\langle h,Sh\rangle\ge0$。若 $(x,u)$ 可与图上每一点保持单调，选 $y=x+th$ 作检验，得 $-t\langle h,u-Ax\rangle+t^2\langle h,Sh\rangle\ge0$。从正负两侧令 $t\to0$，知 $\langle h,u-Ax\rangle=0$ 对每个 $h$，故 $u=Ax$，确是极大单调。用 $y=x+h$、$v=A(x+h)$，式（18.1）的配对差化为 $\sup_h(\langle h,e\rangle-\langle h,Sh\rangle)$。若 $e$ 有非零核分量，在核方向放大符号与之相同的 $h$ 使上确界无穷。否则将正特征坐标逐项配方，最大值在该子空间由 $h=S^\dagger e/2$ 取得，核坐标任意，给式（18.5）。

特别地，$A=I$ 时允许 $\|u-x\|\le2\sqrt\varepsilon$；在一维取 $\varepsilon=1/4$，$(0,1)$ 和 $(1,0)$ 都满足这一界，但相互配对差为 $-1$，所以扩大图本身不是单调图。纯反对称 $S=0$ 则反过来：任意有限 $\varepsilon$ 都不允许偏离原图。

## 习题

[本章习题解答](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 对 $A=aI$、$a>0$，直接对式（18.1）配方，求 $F_A(x,u)$ 与 $A^\varepsilon(x)$，并核对与式（18.5）一致。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 对平面旋转 $A(x_1,x_2)=(-x_2,x_1)$，直接计算扩大检验的关于 $y$ 的表达式。证明即使 $A$ 不强单调，任何有限 $\varepsilon$ 的扩大也恰好等于 $A$。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 取 $A=\begin{pmatrix}2&-1\\1&0\end{pmatrix}$、$x=(1,2)$。分别求 $u=(2,1)$ 和 $u=(0,2)$ 所需的最小扩大额度，并在无限情形给出一列实际见证点。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 令 $f(x)=x^2/2$。计算 $f(x)+f^*(u)$ 与 $F_{\partial f}(x,u)$ 的差，在图外举一点严格不等。这两份凸函数给出的扩大误差上界是否一样紧？

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 在实数轴取仅有单点 $(0,0)$ 的单调图。直接计算式（18.1），用一个点同时说明式（18.2）的下界以及零额度检验的反向结论都可能在没有极大性时失败。

</div>
