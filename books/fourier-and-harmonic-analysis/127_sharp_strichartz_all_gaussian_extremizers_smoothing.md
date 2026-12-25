# 第一百二十七章 临界 Strichartz 全体复 Gaussian 极值的平滑反推证明

上一章的正交投影公式已经证明尖锐常数，并将等号条件改写为张量旋转不变。本章完整解决这两个临界整数情形的极值分类。困难在于输入仅属于 $L^2$，未必连续、非零或有可微的相位。我们先用各向同性 Gaussian 卷积保持张量不变性，再在一个局部非零区域对平滑函数求导，用解析延拓和 Fourier 反卷积回到原输入。

## 127.1 从取等到碰撞不变性

仍取 $(n,k)=(1,3)$ 或 $(2,2)$，令 $g\in L^2(\mathbb R^n)$ 非零。上一章已建立

$$
A_{n,k}\|g\|_2^{2k}-\|Eg\|_{2k}^{2k}
=A_{n,k}\|(I-P)g^{\otimes k}\|_2^2 .
$$

因此取等恰当且仅当 $F=g^{\otimes k}$ 在正交碰撞旋转 $Q_\theta$ 下不变，即 $U_\theta F=F$ 对每个 $\theta$ 以 $L^2$ 意义成立。这里 $Q_\theta$ 保持总动量 $\zeta=\sum_i\xi_i$，在二维相对空间旋转，亦保持总能量 $\sum_i|\xi_i|^2$。

务必注意，此时不能直接在等式 $g(\xi_1)\cdots g(\xi_k)=g(\xi'_1)\cdots g(\xi'_k)$ 中除以所有因子，或对它作点态微分，因为一般 $L^2$ 等价类并不具有这些性质。下面的平滑同时解决这些问题，并不需要先证明 $|g|$ 或 $g$ 几乎处处非零。

## 127.2 保持张量不变性的 Gaussian 平滑

取任意 $\epsilon>0$，使用归一化 Gaussian 核

$$
\gamma_\epsilon(x)=(4\pi\epsilon)^{-n/2}e^{-|x|^2/(4\epsilon)},\qquad
h=g*\gamma_\epsilon.
$$

由 Young 不等式 $h\in L^2$，且 $\widehat h(\xi)=e^{-\epsilon|\xi|^2}\widehat g(\xi)$（使用上一章的 Fourier 规范）。乘子处处正，故 $g\ne0$ 推出 $h\ne0$。对每个实 $x$，卷积积分绝对收敛，由 $g$ 与平移 Gaussian 均平方可积的 Cauchy–Schwarz 保证。

在 $\mathbb R^{nk}$ 上令 $\Gamma_\epsilon=\gamma_\epsilon^{\otimes k}$。它是全空间各向同性的 Gaussian，故对任何正交 $Q$ 都满足 $\Gamma_\epsilon\circ Q=\Gamma_\epsilon$。Fubini 及张量结构给

$$
h^{\otimes k}=F*\Gamma_\epsilon .
$$

在每个固定频率组处，各因子的绝对积分有限，所以此等式可直接逐变量积分。正交换元给 $(F*\Gamma_\epsilon)\circ Q=(F\circ Q)*\Gamma_\epsilon$。因 $F\circ Q_\theta=F$ 以 $L^2$ 意义成立，取卷积以后 $h^{\otimes k}$ 仍在所有 $Q_\theta$ 下不变。

此外 $h$ 是实变量上的解析函数。更具体地，将 Gaussian 延拓为复变量的整函数，用双线性平方 $(z_j-u_j)^2$，而非带共轭的模平方：

$$
h(z)=(4\pi\epsilon)^{-n/2}\int_{\mathbb R^n}
g(u)\exp\left(-\frac{\sum_{j=1}^n(z_j-u_j)^2}{4\epsilon}\right)du,\quad z\in\mathbb C^n.
$$

当 $z$ 在任意复紧集内，指数绝对值至多 $C e^{-|u|^2/(8\epsilon)}$，这是因为实部、虚部均有界；任意有限阶参数导数只产生多项式因子，仍具有统一的平方可积支配。与 $g\in L^2$ 结合，可逐次在积分号下求复导数，证明 $h$ 在 $\mathbb C^n$ 上整。特别其在实域连续光滑；于是对任一固定 $\theta$，原先 $L^2$ 意义下的张量旋转等式变成处处等式（连续函数若不为零则在某开集上非零，不能几乎处处为零）。这样就可以对旋转参数求导了。

由 $h$ 非零且连续，存在一个实开球或区间 $U$，使 $h(x)\ne0$ 对所有 $x\in U$ 成立。接下来仅在这一小区域内使用对数导数 $L=\nabla h/h$，不假定能够在整个空间选择统一复对数。

## 127.3 二维四次情形的碰撞方向

现在 $n=2,k=2$，两变量写 $x,y\in\mathbb R^2$。保持中心 $(x+y)/2$，旋转相对向量 $(x-y)/2$ 的运动是上一章的 $Q_\theta$。记 $J(v_1,v_2)=(-v_2,v_1)$ 为九十度旋转；在 $\theta=0$ 两变量速度分别为 $J(x-y)/2$ 和 $-J(x-y)/2$。对不变式 $h(x)h(y)$ 求参数导数，得到

$$
J(x-y)\cdot(\nabla h(x)h(y)-h(x)\nabla h(y))=0.
$$

对 $x,y\in U$ 除以 $h(x)h(y)$，得

$$
J(x-y)\cdot(L(x)-L(y))=0,\qquad L=\nabla h/h.
$$

这个点积使用实碰撞向量与复系数的双线性乘积。令 $x=y+t v$，固定实向量 $v$，对充分小的非零实 $t$，除以 $t^2$ 后取 $t\to0$，给

$$
Jv\cdot DL(y)v=0\qquad(v\in\mathbb R^2).
$$

取 $v=(1,0)$、$(0,1)$ 依次得到 $DL$ 的两个非对角项为零，取 $v=(1,1)$ 得到两对角项相等。因此 $DL(y)=\lambda(y)I$，允许 $\lambda$ 为复值。因为 $L$ 光滑，混合导数相等。例如

$$
\partial_2\lambda=\partial_2\partial_1L_1
=\partial_1\partial_2L_1=0,\qquad
\partial_1\lambda=\partial_1\partial_2L_2
=\partial_2\partial_1L_2=0.
$$

在连通小球 $U$ 内，$\lambda$ 是常数。于是 $L(x)=\lambda x+b$，其中 $b\in\mathbb C^2$。不必寻找复对数分支，直接对

$$
h(x)\exp(-\lambda|x|^2/2-b\cdot x)
$$

求梯度即得零，故在 $U$ 内是非零常数 $C$。所以 $h$ 在此局部区域为 Gaussian 型函数。

## 127.4 一维六次情形的三元碰撞

现在 $n=1,k=3$。写三个变量 $x,y,z\in\mathbb R$。保持 $(1,1,1)$ 方向，旋转其二维正交补的无穷小生成元可以选为矩阵

$$
B=\begin{pmatrix}0&1&-1\\-1&0&1\\1&-1&0\end{pmatrix}.
$$

它反对称且 $B(1,1,1)^\mathsf T=0$，因此 $e^{tB}$ 保持中心、在其二维正交补为旋转（旋转速度的常数因子无关紧要）。张量不变性给对 $t=0$ 的导数为零：

$$
(y-z)h'(x)h(y)h(z)+(z-x)h(x)h'(y)h(z)
+(x-y)h(x)h(y)h'(z)=0.
$$

当三个实变量均在先前选取的非零小区间 $U$ 内，除以乘积，记 $L=h'/h$，可得

$$
(y-z)L(x)+(z-x)L(y)+(x-y)L(z)=0.
$$

任取两个不同的 $y,z\in U$，解此式得到对所有 $x\in U$，

$$
L(x)=L(y)+\frac{L(z)-L(y)}{z-y}(x-y).
$$

所以 $L$ 为仿射函数 $\lambda x+b$。直接微分 $h(x)e^{-\lambda x^2/2-bx}$，导数为零，因此亦得局部表达 $h(x)=Ce^{\lambda x^2/2+bx}$，$C\ne0$。

两个维数的证明虽然几何不同，但都从保持总动量和能量的旋转不变性得到对数导数只能为仿射，并未假定原函数有任何微分。

## 127.5 解析延拓、可积性与反卷积

两个情形已经证明，平滑函数 $h(x)$ 在某个非空实开集上等于

$$
C e^{-a|x|^2+b\cdot x},\qquad a=-\lambda/2,\quad C\ne0 .
$$

右侧把 $|x|^2$ 换成 $\sum_j z_j^2$ 后在 $\mathbb C^n$ 上整。$h$ 也整，故局部相等推出全实域相等：可在原开集内选一个实矩形，对每个实固定的其他坐标应用一元整函数恒等定理，先延拓第一个变量，再逐次延拓其他变量。这一论证避免错误地将实开集直接说成复开集。由于 $h\in L^2$，其二次系数必须满足 $\operatorname{Re}a>0$。若实部为负，平方模沿大半径二次增长；若实部为零，平方模只剩实线性指数和正常数，不可能在整个 $\mathbb R^n$ 上可积。

最后由 Gaussian Fourier 公式，

$$
\widehat h(\xi)=C_1
\exp\left(-\frac{|\xi|^2}{4a}-\frac{i b\cdot\xi}{2a}\right),\qquad C_1\ne0.
$$

该公式适用于复参数 $\operatorname{Re}a>0$：一维积分先对正实 $a$、实线性项完成平方，再利用线性项及 $a$ 的全纯延拓得到一般情形（半平面存在一致平方根分支），多维按坐标分解即可；积分中的与 $\xi$ 无关常数吸收入 $C_1$。因平滑乘子为 $e^{-\epsilon|\xi|^2}$，得到几乎处处的

$$
\widehat g(\xi)=C_1
\exp\left(-A|\xi|^2+B\cdot\xi\right),
\qquad A=\frac1{4a}-\epsilon,\quad B=-\frac{ib}{2a}.
$$

注意现在不能先假定 $\operatorname{Re}A>0$，但 Plancherel 已知 $\widehat g\in L^2$，所以同一个可积性论证迫使 $\operatorname{Re}A>0$。对这个复 Gaussian 作逆 Fourier，得到 $g$ 本身几乎处处为复 Gaussian，其中二次项系数为 $1/(4A)$，实部严格正；常数与线性系数经 Gaussian 逆变换重新确定。因此所有非零极值都具有形式

$$
\boxed{g(\xi)=C_0 e^{-a_0|\xi|^2+b_0\cdot\xi},
\quad C_0\ne0,\quad\operatorname{Re}a_0>0,\quad b_0\in\mathbb C^n .}
$$

上一章已经证明这一整族函数均取等，故这是两个临界整数情形的完整非零复极值分类。结论不需要原输入光滑、不需要预先排除零点，也不要求原输入为实非负。它不直接推广到其他维数的临界时空指数，因为精确投影公式的圆纤维条件 $n(k-1)=2$ 是本证明的关键。

## 习题

<div data-mb-exercise="ch127-ex01">

证明张量旋转不变性在各向同性 Gaussian 平滑下保持，并证明平滑后的因子为非零整函数（在实域限制上），从而可在其某个实非零开集内使用对数导数。

</div>

<div data-mb-exercise="ch127-ex02">

对二维四次情形推导碰撞方向的微分等式；证明在非零开球内 $DL$ 必为常数标量矩阵，并得到局部 Gaussian 形式。

</div>

<div data-mb-exercise="ch127-ex03">

对一维六次情形构造保持中心和总能量的反对称生成元，推导三变量微分等式并求对数导数的局部形式。

</div>

<div data-mb-exercise="ch127-ex04">

从局部 Gaussian 形式推出平滑输入全域 Gaussian，然后用 Fourier 反卷积和 $L^2$ 可积性证明原输入同样为 Gaussian。

</div>

<div data-mb-exercise="ch127-ex05">

综合投影等号条件与两种分类证明，写出全体非零复极值；直接验证包含平移、调制与二次相位的参数族全部取等，并说明不能将证明外推到其他临界维数。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十七章)
