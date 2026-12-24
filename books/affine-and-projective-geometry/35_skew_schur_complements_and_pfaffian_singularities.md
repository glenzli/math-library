# 第三十五章　剥去不退化的交替块，Pfaffian 的奇点还剩什么

知道对偶簇由秩不足的交替形式组成，只说明了哪些点在里面，还没有说明沿哪个方向能跨进更低的秩层。选一块已经不退化的坐标，先用它把混合的两块系数消去，就能将全部困难压到原来的核上。对六维的 Pfaffian 三次超曲面，这一步甚至把秩二点附近的横截形状化成一条显式二次方程。相比直接把大行列式展开，这个坐标法还保留了切空间的几何意思。

## 35.1　交替矩阵的 Schur 补

沿用[第三十四章](34_grassmann_two_plane_dual_and_pfaffian_contact_loci.md)的复向量空间 $V$。固定一个秩 $r_0$ 的交替形式 $\omega_0$，令 $K=\ker\omega_0$，取补空间 $E$ 使 $V=E\oplus K$，$\dim E=r_0$。在这个分解下，附近的交替形式矩阵写为
$$
 M=\begin{pmatrix}A&B\\-B^\mathsf T&C\end{pmatrix},
 \qquad A^\mathsf T=-A,\quad C^\mathsf T=-C.
$$
在 $\omega_0$ 处，$A$ 不退化，$B=C=0$。限制到 $A$ 可逆的开图，定义
$$
 D=C+B^\mathsf T A^{-1}B,\qquad
 P=\begin{pmatrix}I&-A^{-1}B\\0&I\end{pmatrix}.
\tag{35.1}
$$
$D$ 仍交替，因为 $(A^{-1})^\mathsf T=-A^{-1}$。先右乘 $P$ 消去右上角，再左乘 $P^\mathsf T$ 消去左下角，得到
$$
 P^\mathsf T M P=\begin{pmatrix}A&0\\0&D\end{pmatrix},
 \qquad \operatorname{rank}M=r_0+\operatorname{rank}D .
\tag{35.2}
$$
这里的符号是加号：矩阵左下块本来就是 $-B^\mathsf T$。若 $r_0=0$，可把 $A$、$B$ 看作空块，直接令 $D=C=M$。在开图中 $(A,B,C)\mapsto(A,B,D)$ 是可逆的正则换坐标，逆向只需从 $D$ 中减去 $B^\mathsf T A^{-1}B$。

## 35.2　秩上界给出的点何时是奇点

记 $X_r=\{\omega\in\Lambda^2V^*:\operatorname{rank}\omega\le r\}$，取其约化代数簇，设 $r$ 为偶数且 $2\le r<2\lfloor n/2\rfloor$。公式 (35.2) 将秩不超过 $r$ 的条件在 $\omega_0$ 附近写成
$$
 (A,B)\text{ 自由（}A\text{ 可逆）},\qquad
 D\in\Lambda^2K^*,\quad \operatorname{rank}D\le r-r_0 .
\tag{35.3}
$$
此处 $D=0$ 对应原点 $\omega_0$。也就是说，局部空间是一个光滑因子与较小维交替形式秩闭集在零点处的乘积。

**定理 35.1（秩层的正则与奇异）。** $X_r$ 的光滑点恰为秩 $r$ 的形式，奇异点恰为 $X_{r-2}$。在一个秩恰为 $r$ 的点，其切空间是
$$
 T_{\omega_0}X_r=\{\dot\omega:\dot\omega|_{K\times K}=0\}.
\tag{35.4}
$$

**证明。** 若 $r_0=r$，(35.3) 仅余线性条件 $D=0$，故光滑。因为在原点 $B=0$，$B^\mathsf T A^{-1}B$ 的一阶变化为零，所以 $D=0$ 的线性化恰为 $\dot C=0$，得到 (35.4)。

若 $r_0<r$，则 $r-r_0\ge2$。$D$ 的秩闭集包含所有秩二交替形式，尤其包含每条由 $e_i^*\wedge e_j^*$ 张成的整条直线，其中 $e_i$ 是 $K$ 的基。故在零点的切空间已经包含整个 $\Lambda^2K^*$：任一局部消失函数的一阶项都必须在这些方向上为零。另一方面，这是个真秩闭集：$r-r_0$ 小于 $K$ 上可以实现的最大秩，因为 $r$ 小于 $V$ 上的最大秩，减去偶数 $r_0$ 后不等式保持。这个真闭集的维数小于整个交替形式空间。因此零点的切空间维数超过簇的维数，是奇点；乘上 (35.3) 的光滑因子也不会消掉这个维数差。$\square$

对非零交替形式作射影化，不改变对应点是否光滑：在任一非零坐标的开图内，可以把该坐标归一为一，剩下一个非零尺度因子。偶数维的 Grassmannian 对偶在低两秩处奇异，奇数维也是如此，只是两种对偶各自的最高秩不同。

## 35.3　六维三次式中的横向二次锥

在 $n=2m$ 时，给定基与体积元，将交替二形式 $\omega$ 的最高外幂定义为
$$
 \frac{\omega^m}{m!}=\operatorname{Pf}(M)\,
                    e_1^*\wedge\cdots\wedge e_{2m}^* .
\tag{35.5}
$$
这就是 Pfaffian。由二阶块拆分，最高外幂非零等价于每个方向都在非退化块内，所以 $\operatorname{Pf}(M)=0$ 正是秩小于 $2m$。换基时 Pfaffian 乘以变化矩阵的行列式；在偶数维的两个块直和上，则是两块 Pfaffian 的积：在最高次外幂里只有填满两块的那一项会留下，其二项系数与阶乘正好相消。由于 (35.1) 的 $P$ 的行列式是一，有
$$
 \operatorname{Pf}(M)=\operatorname{Pf}(A)\operatorname{Pf}(D).
\tag{35.6}
$$

例如 $n=6$，对偶是 $\operatorname{Pf}(M)=0$ 的三次超曲面。靠近一个秩四点，$D$ 是二阶斜对称矩阵，它的 Pfaffian 就是那一个自由位置，所以方程在此光滑。靠近一个秩二点，$D$ 是四阶交替矩阵，取其上三角坐标依次为 $a,b,c,d,e,f$。根据 (35.5)，其 Pfaffian 是
$$
                          af-be+cd .
\tag{35.7}
$$
因为 $\operatorname{Pf}(A)$ 为单位，横向局部就是六维空间中的二次锥 $af-be+cd=0$；六个系数方向的一阶导数在锥顶全为零。在这之前看到的均为同一个三次超曲面；选对不退化块后，才显出这一处实际的横向奇点。Pfaffian 秩层的进一步几何可参阅 [Kuznetsov 的原文](https://arxiv.org/abs/math/0610957)；本章不使用其同调射影对偶的构造。

## 习题

<div data-mb-exercise="ch35-ex01">

对 $4\times4$ 交替矩阵，把上三角位置依次记为 $a,b,c,d,e,f$，假设 $a\ne0$。用前两维作非退化块，明确求出 $D$ 唯一的上三角项，并核对 $\operatorname{Pf}(M)=af-be+cd$。

</div>

<div data-mb-exercise="ch35-ex02">

在五维上，证明秩至多二的交替形式仿射簇除了零以外都光滑。求它的维数、零点切空间维数以及射影化后是否还有奇点。

</div>

<div data-mb-exercise="ch35-ex03">

在七维上，取 Grassmannian 对偶中的秩二点。写出其局部光滑因子的维数（在仿射锥上计）和 $D$ 的秩约束，核对对偶的仿射余维。再比较该点与一般点的切点集维数。

</div>

<div data-mb-exercise="ch35-ex04">

令 $\omega_0=e_1^*\wedge e_2^*+e_3^*\wedge e_4^*$ 于六维。用 (35.4) 写出 $\mathrm{Pf}=0$ 在这一点的仿射切方程；再在 $e_5^*\wedge e_6^*$ 方向上直接求 Pfaffian 的一阶变化。

</div>

<div data-mb-exercise="ch35-ex05">

在六维取 $\omega_0=e_1^*\wedge e_2^*$。证明沿任意直线 $\omega_0+t\eta$，Pfaffian 的常数项和一次项都为零。给出一个方向使其恰在二阶出现非零项，并解释这对于横向奇点意味着什么。

</div>

[本章习题解答](SOLUTIONS.md#第三十五章)
