# 第十八章　一束光的截面怎样变小，什么时候必然聚焦

一条零测地线只告诉我们一条光线往哪里去。若想知道旁边一圈光线会不会拢到一起，还要追踪它们之间的横向分离。光线的切向本身也是零方向，不能把正交空间不加区别地当成通常的三维空间。除去沿光线的那一维后，余下的两维截面可以量面积，曲率就能通过一个二阶矩阵方程改变这份面积。

## 18.1 横向位移落在二维屏幕上

取四维 Lorentz 度量，符号为 $(-,+,+,+)$。曲率约定用
$$
\mathsf R(X,Y)Z=\nabla_X\nabla_Y Z-\nabla_Y\nabla_X Z-\nabla_{[X,Y]}Z .
$$
沿一条以仿射参数 $\lambda$ 描述的零测地线，记 $k=d\gamma/d\lambda$，即 $\nabla_k k=0$、$\langle k,k\rangle=0$。将任一额外零向量 $\ell$ 取为 $\langle k,\ell\rangle=-1$，在二者的共同正交补内取正交单位基 $E_1,E_2$，然后沿测地线平行移动这三条向量。所得 $E_a$ 代表屏幕空间 $k^\perp/\langle k\rangle$ 的正交基。把一个位移添上 $k$ 的倍数，不改变它在屏幕里的读数。

**命题 18.1（屏幕 Jacobi 方程）。** 从一族 以仿射参数描述的零测地线取得变分场 $J$，并假设起始时 $\langle J,k\rangle=0$。设 $x_a=\langle J,E_a\rangle$，则
$$
x''+\mathcal R x=0,\qquad
\mathcal R_{ab}=\langle \mathsf R(E_b,k)k,E_a\rangle .
\tag{18.1}
$$
这里 $\mathcal R$ 对称，且 $\operatorname{tr}\mathcal R=\operatorname{Ric}(k,k)$，其中 Ricci 张量是 $X\mapsto\mathsf R(X,k)k$ 的迹。

**证明。** 在变分面上 $k,J$ 是坐标向量，故 $\nabla_k J=\nabla_J k$；由于每条曲线都零且仿射，从 $\langle\nabla_J k,k\rangle=\tfrac12J\langle k,k\rangle=0$ 得 $\langle J,k\rangle$ 沿主光线不变。由曲率交换公式和 $\nabla_k k=0$，有 $\nabla_k^2J=-\mathsf R(J,k)k$。在 $k^\perp$ 中写 $J=\sum_b x_b E_b$ 加一个沿 $k$ 的项，后者给零曲率项，也不会投进屏幕。平行基使投影可直接与求导交换，于是得（18.1）。曲率的交换对称性给出矩阵对称。用零标架 $(k,\ell,E_1,E_2)$ 取迹时，两项零方向的贡献为 $\langle\mathsf R(k,k)k,\ell\rangle$ 与 $\langle\mathsf R(\ell,k)k,k\rangle$ 的负值，均为零，只剩屏幕对角项。

给两个独立的屏幕初方向，将两份 Jacobi 位移作为列向量并成矩阵 $A(\lambda)$。由一个共同顶点发出的光束，可用初值 $A(0)=0,\ A'(0)=I$；在满足 $\det A\ne0$ 的区间内，$|\det A|$ 是初方向小面积元被送到当前屏幕后的比例。在这个区间定义
$$
B=A'A^{-1},\qquad \theta=\operatorname{tr}B,\qquad D=\sqrt{|\det A|}.
$$
于是 $\theta=(\log|\det A|)'=2D'/D$。这里 $\theta$ 衡量整份横截面积的对数变化，$D$ 则是一份同面积圆的半径尺度。若离开初顶点以后 $\det A$ 再次取零，就有一个非零初方向变分的屏幕位移消失，这正是该束光的焦点判据。

## 18.2 面积方程把 Ricci 曲率和剪切分开

**命题 18.2（无旋光束的面积方程）。** 在上述正则区间内，
$$
B'+B^2+\mathcal R=0,\qquad
A^{\mathsf T}A'-(A')^{\mathsf T}A=\text{常矩阵}.
$$
若这个常矩阵为零，则 $B$ 对称。记 $S=B-\tfrac12\theta I$，有
$$
\theta'=-\tfrac12\theta^2-\|S\|_{\mathrm F}^2-\operatorname{Ric}(k,k),
\qquad
D''=-\tfrac12\big(\|S\|_{\mathrm F}^2+\operatorname{Ric}(k,k)\big)D .
\tag{18.2}
$$

**证明。** 对 $B=A'A^{-1}$ 求导，用 $A''=-\mathcal R A$ 即得 Riccati 式。对所写常矩阵求导，得到 $A^{\mathsf T}A''-(A'')^{\mathsf T}A=0$，因为 $\mathcal R$ 对称。这个阵等于 $A^{\mathsf T}(B-B^{\mathsf T})A$，所以只要它为零且 $A$ 可逆，$B$ 就对称；例如共同顶点初值必给零常阵。对 Riccati 式取迹，$\operatorname{tr}(B^2)=\theta^2/2+\operatorname{tr}(S^2)$，而在对称情形后者为 Frobenius 范数平方。最后将 $\theta=2D'/D$ 带入，$\theta^2$ 项在改写为 $D''$ 时相抵，得到面积方程。

这里的无旋条件是光束本身的条件，不是声称一个 Lorentz 度量的所有零测地线族都无旋。同样，$\mathcal R$ 有时包含不改变迹的曲率部分，这些项会先使截面形状改变，再通过剪切进入面积式；不能由 $\operatorname{Ric}(k,k)=0$ 推断任意光束都不会收拢。

## 18.3 已经在收缩的无旋束，剩多少仿射时间

**定理 18.3（局部聚焦界）。** 在正则点 $\lambda_0$ 有 $D(\lambda_0)>0$、$\theta(\lambda_0)<0$，假设光束无旋且所考虑的光线上 $\operatorname{Ric}(k,k)\ge0$。若测地线和 Jacobi 方程延伸到
$$
\lambda_0+\frac{2}{|\theta(\lambda_0)|},
$$
则光束至迟在该点已经出现 $\det A=0$。

**证明。** 在遇到第一次奇点前，$D>0$ 且（18.2）给 $D''\le0$，所以图形留在初切线之下：
$$
D(\lambda)\le D(\lambda_0)+D'(\lambda_0)(\lambda-\lambda_0).
$$
初导数是 $D'(\lambda_0)=\tfrac12\theta(\lambda_0)D(\lambda_0)<0$，初切线恰在所述仿射时刻达到零。若之前未有焦点且当时仍正则，这就迫使 $D\le0$，矛盾。这个结论是关于光束截面的退化，不是说原测地线在焦点处必须停止，也不是把仿射时间自动解释为任意坐标钟所测的时间。

在平直时空取 $A(\lambda)=(1-a\lambda)I$、$a>0$，初始无旋且 $\theta(0)=-2a$，第一焦点恰在 $1/a$，说明上述界可以取等。此例的收拢来自光线最初的方向，并不需要空间本身先让光弯曲。

## 习题

<div data-mb-exercise="ch18-ex01">

**1.** 在平直时空从一共同顶点出发，取 $A(0)=0,A'(0)=I$。算出 $A,D,\theta$，并说明为什么虽有 $\lambda=0$ 处的顶点退化，之后没有正仿射时间的焦点。

</div>

<div data-mb-exercise="ch18-ex02">

**2.** 在平直时空取 $A(\lambda)=\operatorname{diag}(1-a\lambda,1-b\lambda)$，其中 $a>b>0$。求精确首焦点与定理 18.3 给出的界，比较二者并用剪切解释。

</div>

<div data-mb-exercise="ch18-ex03">

**3.** 令平直时空中的 $A(\lambda)=(1-a\lambda)I+b\lambda J$，其中 $a,b>0$、$J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。计算 $\theta(0)$、$\det A$ 和 Wronskian。为何这个有负初膨胀但不聚焦的例子不反驳定理 18.3？

</div>

<div data-mb-exercise="ch18-ex04">

**4.** 令屏幕曲率为常阵 $\mathcal R=K I$，用共同顶点初值求 $D$。分别讨论 $K>0,K=0,K<0$ 时是否存在顶点之后的首焦点。

</div>

<div data-mb-exercise="ch18-ex05">

**5.** 将仿射参数改为 $\widetilde\lambda=c\lambda+b$，$c>0$，保持同一份物理 Jacobi 位移。求 $\theta$ 与 $\mathcal R$ 的变换规律，并说明定理 18.3 所描述的那个光线上位置没有因参数重标而改变。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
