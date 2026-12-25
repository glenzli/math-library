# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 位移梯度为 $\operatorname{diag}(1,-2)$。由命题 1.2、定义 1.5 和命题 1.6，得到
$$
\begin{aligned}
F_\varepsilon&=\operatorname{diag}(1+\varepsilon,1-2\varepsilon),\\
e(u)&=\operatorname{diag}(1,-2),\\
E_\varepsilon&=\operatorname{diag}\left(
\varepsilon+\frac{\varepsilon^2}{2},\,-2\varepsilon+2\varepsilon^2
\right).
\end{aligned}
$$
对 $v=(1,1)^{\mathsf T}$，有
$$
|F_\varepsilon v|^2-|v|^2
=(1+\varepsilon)^2+(1-2\varepsilon)^2-2
=\varepsilon(5\varepsilon-2).
$$
由于长度非负，平方长度相等就等价于长度相等，故答案为 $\varepsilon=0$ 或 $\varepsilon=2/5$。

这里 $\chi_\varepsilon(x)=F_\varepsilon x$。若两个对角条目都非零，分别用它们去除新坐标，就能唯一找回两个原坐标。若 $\varepsilon=-1$，第一条目为零，第二条目为 $3$，送到零的向量恰是 $(a,0)^{\mathsf T}$，其中 $a\in\mathbb R$。若 $\varepsilon=1/2$，第二条目为零，第一条目为 $3/2$，送到零的向量恰是 $(0,a)^{\mathsf T}$。因此不单射恰发生在 $\varepsilon=-1$ 和 $\varepsilon=1/2$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 由命题 1.2，
$$
\chi_\varepsilon(x)=x+\varepsilon x^2,\qquad
F_\varepsilon(x)=1+2\varepsilon x.
$$
在原点，$F_\varepsilon(0)=1$，所以命题 1.3 保证任意 $\varepsilon$ 下都有 $C^1$ 局部逆。端点 $0,h$ 的距离平方之差是
$$
(h+\varepsilon h^2)^2-h^2=2\varepsilon h^3+\varepsilon^2 h^4.
$$
除以 $h^2$ 得 $2\varepsilon h+\varepsilon^2 h^2$，极限是零。这与式 (1.2) 一致：原点的 Green 应变为零。若 $\varepsilon\ne0$，原来的差可以写成 $\varepsilon h^3(2+\varepsilon h)$，在充分小的非零 $h$ 下并不为零。局部极限为零不等于有限间隔的距离不变。

对任意 $\varepsilon\ne0$，取 $x_*=-1/(2\varepsilon)$。此处 $F_\varepsilon(x_*)=0$，由命题 1.3 知没有 $C^1$ 局部逆。又对任意 $s>0$，
$$
\chi_\varepsilon(x_*+s)=\chi_\varepsilon(x_*-s)
=\chi_\varepsilon(x_*)+\varepsilon s^2,
$$
因为展开式中关于 $s$ 的一次项系数 $1+2\varepsilon x_*$ 为零。两点不同，故映射不单射。若 $\varepsilon=0$，映射是恒等映射。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 固定 $x$，令 $S=e(u)(x)$。对式 (1.4) 关于 $\varepsilon$ 在零点求导，二次项的导数为零，故 $q_x(v)=v^{\mathsf T}Sv$。代入 $v=a_i$ 得
$$
S_{ii}=q_x(a_i).
$$
对 $i<j$，由于 $S_{ij}=S_{ji}$，有
$$
q_x\left(\frac{a_i+a_j}{\sqrt2}\right)
=\frac{S_{ii}+S_{jj}}{2}+S_{ij}.
$$
所以 $S_{ij}$ 等于左边的测量值减去 $\bigl(q_x(a_i)+q_x(a_j)\bigr)/2$。这确定了所有非对角条目；在 $d=1$ 时只需对角条目的公式。

若 $q_x$ 在所有方向上为零，上述各测量值都为零，故 $S=0$；反过来，$S=0$ 时 $q_x(v)=v^{\mathsf T}Sv=0$ 对每个 $v$ 成立。按定义 1.5，$S=0$ 恰好是 $Du(x)+Du(x)^{\mathsf T}=0$，即 $Du(x)$ 斜对称。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 取 $x,y\in\Omega$。由凸性，连接它们的线段全在 $\Omega$ 中。对 $t\mapsto u(x+t(y-x))$ 逐分量应用链式法则和微积分基本定理，
$$
u(y)-u(x)=\int_0^1 Du(x+t(y-x))(y-x)\,dt .
$$
由算子范数界，积分的长度不超过 $M|y-x|$。故
$$
\begin{aligned}
|\chi_\varepsilon(y)-\chi_\varepsilon(x)|
&=|(y-x)+\varepsilon(u(y)-u(x))|\\
&\ge |y-x|-|\varepsilon|\,|u(y)-u(x)|\\
&\ge (1-|\varepsilon|M)|y-x|.
\end{aligned}
$$
若 $x\ne y$，右侧为正，故 $\chi_\varepsilon$ 单射。

由命题 1.2，对每个 $x\in\Omega$ 和 $v\in\mathbb R^d$，还得到
$$
|F_\varepsilon(x)v|\ge |v|-|\varepsilon|\,|Du(x)v|
\ge (1-|\varepsilon|M)|v|.
$$
故 $F_\varepsilon(x)$ 核为零，是可逆方阵。命题 1.3 给出每个 $x$ 的开邻域，使其像为开集且在其上有 $C^1$ 局部逆。这些开像覆盖 $\chi_\varepsilon(\Omega)$，所以全像是开集。由单射性，全像上的逆在每个这样的开像上与局部逆一致，因而是 $C^1$ 的。

取 $\Omega=\mathbb R^d$、$u(x)=-x$、$M=1$ 和 $\varepsilon=1$，则 $|\varepsilon|M=1$，但 $\chi_\varepsilon$ 把所有点都送到零，故严格不等式不能一般地放宽为非严格不等式。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 由链式法则，$D\widetilde\chi_\varepsilon=QF_\varepsilon$。因此
$$
(D\widetilde\chi_\varepsilon)^{\mathsf T}D\widetilde\chi_\varepsilon
=F_\varepsilon^{\mathsf T}Q^{\mathsf T}QF_\varepsilon
=F_\varepsilon^{\mathsf T}F_\varepsilon .
$$
用定义 1.5，两边减去 $I$ 再除以 $2$，就得到两个 Green 应变相等。

若 $Q=I$，两种实际位移只差常向量 $c$，由命题 1.9，它们的小应变相等。反过来，若小应变对所有 $u,\varepsilon$ 都相等，特别地取 $u=0$。此时 $\chi_\varepsilon=\operatorname{id}$，而经过正交变换后的实际位移是 $(Q-I)x+c$。由定义 1.5，其小应变为 $\operatorname{sym}(Q-I)$，所以 $Q+Q^{\mathsf T}=2I$。结合 $Q^{\mathsf T}Q=I$，有
$$
(Q-I)^{\mathsf T}(Q-I)=2I-Q-Q^{\mathsf T}=0.
$$
于是每个向量 $v$ 都满足 $|(Q-I)v|^2=0$，故 $Q=I$。平移量 $c$ 在这个条件中不受限制。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 迹为 $4$。由命题 2.6，
$$
E_{\mathrm{tr}}=2I_2,\qquad E_0=\begin{pmatrix}1&-2\\-2&-1\end{pmatrix}.
$$
由定义 2.1，$\|E_{\mathrm{tr}}\|_F^2=4+4=8$，$\|E_0\|_F^2=1+4+4+1=10$。两者之和为 $18$，与直接计算的 $\|E\|_F^2=9+4+4+1=18$ 相同。

按定义 2.2，$Q(E)=18\mu+\frac{\lambda}{2}4^2=18\mu+8\lambda$。按式 $(2.1)$ 第一行，$Q(E)=10\mu+8(\mu+\lambda)=18\mu+8\lambda$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** $A,B$ 的迹和范数平方都为 $1$；$S$ 的迹为零，范数平方为 $2$。由定义 2.2，
$$
Q(A)=Q(B)=1+\frac{\lambda}{2},\qquad Q(S)=2.
$$
因为 $Q(rE)=r^2Q(E)$，三类非零倍数上的能量都为正，当且仅当 $\lambda>-2$。

在式 $(2.1)$ 中代入 $d=2$、$\mu=1$，得到
$$
Q(E)=\|E_0\|_F^2+(1+\lambda)\|E_{\mathrm{tr}}\|_F^2.
$$
若 $\lambda\ge-1$，两项都非负，因而没有负值。若 $\lambda<-1$，取 $E=I_2$，便有 $Q(I_2)=2(1+\lambda)<0$。故所求范围为 $-2<\lambda<-1$。

当 $\lambda=-1$ 时，三个基矩阵的能量仍都为正，但 $Q(E)=\|E_0\|_F^2$。它处处非负，却在 $I_2=A+B$ 上取零，所以不正定。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 令 $\beta=\mu+d\lambda/2$。定理 2.8 的证明给出 $Q(H)=2\mu$ 和 $Q(I_d)=d\beta$，其中 $H=\operatorname{diag}(1,-1,0,\ldots,0)$。在 $d\ge2$ 时两个试验矩阵都存在。若 $Q$ 处处非负，就有 $\mu\ge0$ 和 $\beta\ge0$。反过来，若这两个不等式成立，则式 $(2.1)$ 第一行的两项都非负，故 $Q$ 处处非负。因此所求条件是 $\mu\ge0$ 且 $2\mu+d\lambda\ge0$。

在这个条件下，和为零当且仅当两个非负项各自为零。结合命题 2.6，有以下四种情形：

- 若 $\mu>0$ 且 $\beta>0$，两个分量都必须为零，所以只有 $E=0$。
- 若 $\mu=0$ 且 $\beta>0$，只要求 $E_{\mathrm{tr}}=0$，所以零能量矩阵恰为所有迹零矩阵。
- 若 $\mu>0$ 且 $\beta=0$，只要求 $E_0=0$，所以零能量矩阵恰为所有 $aI_d$，$a\in\mathbb R$。
- 若 $\mu=\beta=0$，则 $\lambda=0$，整个 $\mathrm{Sym}_d$ 上的能量都为零。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 由命题 2.6，迹固定为 $t$ 时，纯迹部分必为 $(t/d)I_d$。式 $(2.1)$ 第二行变为
$$
Q(E)=\mu\|E_0\|_F^2+\frac{2\mu+d\lambda}{2d}t^2.
$$
后一项固定，且 $E=(t/d)I_d$ 满足迹约束，故 $E_0=0$ 可以取到。

若 $\mu>0$，则只有 $E_0=0$ 才使第一项取到最小值 $0$。唯一的最小化矩阵为 $(t/d)I_d$，最小值为 $\frac{2\mu+d\lambda}{2d}t^2$。若 $\mu=0$，第一项恒为零，每个迹为 $t$ 的矩阵都取到这个最小值。

若 $\mu<0$，取迹零矩阵 $H=\operatorname{diag}(1,-1,0,\ldots,0)$，并令 $E=(t/d)I_d+rH$，其中 $r\in\mathbb R$。这些矩阵的迹都是 $t$，迹零部分为 $rH$，其范数平方为 $2r^2$。此时
$$
Q(E)=2\mu r^2+\frac{2\mu+d\lambda}{2d}t^2
$$
随 $|r|\to\infty$ 趋于 $-\infty$，所以没有下界，也没有最小值。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 记 $\beta=\mu+d\lambda/2$。由命题 2.6 的正交性和式 $(2.1)$，$\|E\|_F^2$ 是两个分量范数平方之和，而 $Q(E)$ 是以 $\mu,\beta$ 为系数的加权和。因此取
$$
c=\min\{\mu,\beta\},\qquad C=\max\{\mu,\beta\}
$$
就能使两个不等式对所有 $E$ 成立。要证明最优性，分别取 $H=\operatorname{diag}(1,-1,0,\ldots,0)$ 和 $I_d$。由式 $(2.1)$，比值 $Q(E)/\|E\|_F^2$ 在这两个非零矩阵上分别等于 $\mu$ 和 $\beta$。任何有效下界系数都不能大于其中较小者，任何有效上界系数都不能小于其中较大者。

若 $\mu$ 与 $\beta$ 不同，下界取等号要求系数较大的那个分量为零，因为它对 $Q(E)-c\|E\|_F^2$ 的贡献是一个严格正的系数乘以范数平方。同理，上界取等号要求系数较小的那个分量为零。因此：

- 若 $\lambda>0$，则 $\beta>\mu$。非零迹零矩阵恰在下界取等号，非零纯迹矩阵恰在上界取等号。
- 若 $\lambda<0$，则 $\beta<\mu$。非零纯迹矩阵恰在下界取等号，非零迹零矩阵恰在上界取等号。
- 若 $\lambda=0$，则两个系数相等，每个非零矩阵都在两边取等号。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 此时 $\mu=2>0$，$3\lambda+2\mu=1>0$，满足 3.1 节的严格正定条件。位移梯度只有 $(1,2)$ 项非零，其值为 $\gamma$，所以
$$
e(u)=\frac{\gamma}{2}
\begin{pmatrix}0&1&0\\1&0&0\\0&0&0\end{pmatrix},
\qquad
\sigma[u]=2\gamma
\begin{pmatrix}0&1&0\\1&0&0\\0&0&0\end{pmatrix}.
$$
这里 $\operatorname{tr}e(u)=0$，因而 $\lambda$ 项不参与这个位移的应力和能量。由 $|e(u)|^2=\gamma^2/2$，得 $W(e(u))=\gamma^2$。

将应力矩阵分别乘以三个法向，得到
$$
\sigma[u]\mathbf e_2=2\gamma\mathbf e_1,\qquad
\sigma[u]\mathbf e_3=0,\qquad
\sigma[u]\frac{\mathbf e_1+\mathbf e_2}{\sqrt2}
=2\gamma\frac{\mathbf e_1+\mathbf e_2}{\sqrt2}.
$$
同一应力在第一个截面上给出纯切向牵引，在第二个截面上给出零牵引，在第三个截面上给出纯法向牵引。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 开上、下半球面互不相交，遗漏的赤道圆周表面积为零。给定的 $u$ 是光滑的，且满足上半球面的位移条件。其应变和应力为
$$
e(u)=\operatorname{diag}(2x_1,0,0),\qquad
\sigma[u]=\operatorname{diag}
\bigl(2(\lambda+2\mu)x_1,\,2\lambda x_1,\,2\lambda x_1\bigr).
$$
按行取散度时，第二、三行的对角项分别对 $x_2,x_3$ 求导，结果都为零。由命题 3.3，所需载荷为
$$
\begin{aligned}
f&=-2(\lambda+2\mu)\mathbf e_1 &&\text{在球内},\\
t(x)&=\bigl(2(\lambda+2\mu)x_1^2,\;2\lambda x_1x_2,\;2\lambda x_1x_3\bigr)
&&\text{在开下半球面}.
\end{aligned}
$$
牵引式用到了球面外法向 $n=x$。另外，$\Delta u=2\mathbf e_1$，$\nabla\operatorname{div}u=2\mathbf e_1$，所以式 (3.5) 中的两个位移项之和为 $2(\lambda+2\mu)\mathbf e_1$，与上式的 $f$ 相消。

这些载荷连续地延及各自的闭包，并使平衡方程和自然牵引条件同时成立，故 $u$ 是驻值位移。既有严格正定性，又有非空的指定位移部分 $\Gamma_D$，由命题 3.7，$u$ 是唯一的全局极小位移。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 变换 $x\mapsto -x$ 保持球面面积不变，却使 $t(x)$ 变号，故 $\int_{\partial\Omega}t\,dS=0$。体力为零，所以合力为零。对合力矩 $M$，用标量三重积计算
$$
b\cdot M
=\int_{\partial\Omega}(b\times x)\cdot t(x)\,dS
=\int_{\partial\Omega}|b\times x|^2\,dS>0.
$$
最后一个积分严格为正，因为在与 $b$ 不平行的球面点附近，被积函数为正，且这片球面有正面积。因此 $M\ne0$，不满足命题 3.8 的必要条件。

也可以直接取 $v(x)=b\times x$。纯牵引边界允许这个扰动，由命题 3.6 有 $e(v)=0$。于是式 (3.3) 给出 $\delta\Pi[u](v)=-\int_{\partial\Omega}|b\times x|^2\,dS<0$，对任何 $u$ 都如此。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 允许的扰动满足 $v\cdot n=0$。沿用命题 3.3 证明中的乘积法则和散度定理，但保留整个球面的积分，得到
$$
\delta\Pi[u](v)
=-\int_\Omega\operatorname{div}\sigma[u]\cdot v\,dx
+\int_{\partial\Omega}(\sigma[u]n)\cdot v\,dS.
$$
支集在球内的扰动仍然可用。取非负光滑函数乘以体内残差在某点的值，与命题 3.3 的局部检验相同，得到 $\operatorname{div}\sigma[u]=0$。边界上只有牵引的切向部分
$$
r=\sigma[u]n-\bigl((\sigma[u]n)\cdot n\bigr)n
$$
能与允许的 $v$ 做功。若某点 $p$ 有 $r(p)\ne0$，取 $c=r(p)$，并令
$$
v(x)=\varphi(x)\bigl(c-(c\cdot x)x\bigr),
$$
其中 $\varphi$ 光滑非负，支集在 $p$ 的小邻域中，且在 $p$ 附近为正。由于球面上 $x=n$ 且 $|x|=1$，这个 $v$ 满足球面约束。球面上 $r\cdot v=\varphi\,r\cdot c$，将邻域取足够小便使边界积分严格为正。故自然边界条件是 $r=0$。反过来，体内散度为零且 $r=0$ 时，上式对所有允许的 $v$ 都为零。

零位移满足约束并使能量为零，因此最小值为零。由严格正定性和应变的连续性，任何极小位移都满足 $e(u)=0$；否则能量密度在某个内含小球内为正。由命题 3.6，$u=a+Ax$，其中 $A^T=-A$。在球面上 $(Ax)\cdot x=0$，所以约束只要求 $a\cdot x=0$ 对所有单位向量 $x$ 成立。这迫使 $a=0$。反过来，每个 $u(x)=Ax$、$A^T=-A$ 都满足约束且能量为零。故全部极小位移正是这些无穷小转动。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 对 $u_1$ 有 $\nabla u_1=I$，所以 $e(u_1)=I$。对 $u_2$ 逐分量求导，
$$
\partial_j(u_2)_i
=2b_j x_i+2(b\cdot x)\delta_{ij}-2x_j b_i,
$$
其中 $\delta_{ij}$ 是 Kronecker 符号。取对称部分时，第一项与第三项的对称部分相消，得到 $e(u_2)=2(b\cdot x)I$。两者的应变都形如 $qI$。由定义 3.1 后的应力公式，
$$
\sigma(qI)=(2\mu+3\lambda)qI=0.
$$

按式 (2.1) 的三维情形和例题 2.9，在这个临界值上 $W(E)=\mu|E_0|^2\ge 0$，但任意球形应变 $qI$ 的能量密度都为零。没有外力功，也没有指定位移限制，所以两个位移都达到全局最小值零。另一方面，$e(u_1)$ 处处非零，$e(u_2)$ 因 $b\ne0$ 而不恒为零。由命题 3.6，它们都不是无穷小刚体位移。特别是，与零位移相比，极小位移的差不一定是刚体位移；命题 3.7 的严格正定条件不能在这里改成半正定。

</div>

## 第四章

[返回第四章正文](04_korn_identity_with_zero_displacement.md)

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 两个位移都逐边为零，例 4.4 的截断论证将它们放进 $H_0^1$。对 $u+v$ 应用第一个 Korn 等式，减去分别关于 $u$ 和 $v$ 的等式，得到
$$
2\int_\Omega e(u):e(v)\,dx
=\int_\Omega \nabla u:\nabla v\,dx+\int_\Omega(\operatorname{div}u)(\operatorname{div}v)\,dx.
$$
梯度的非零行可能在 $u$ 的第一行或 $v$ 的第二行，但没有同一行的非零乘积，所以第一项为零。由于 $\operatorname{div}u=A'(x_1)B(x_2)$、$\operatorname{div}v=B(x_1)A'(x_2)$，第二项等于 $(\int_0^1 A'B)^2$。直接积分得
$$
\int_0^1 A'B\,dt=\int_0^1(t^2-3t^3+2t^4)\,dt=-1/60.
$$
因此 $\int e(u):e(v)=1/7200$。直接求应变时，两者的对角元素没有同位置乘积，两个非对角元素的乘积加起来为 $A(x_1)B'(x_1)A(x_2)B'(x_2)/2$。分部积分给出 $\int_0^1 AB'=1/60$，结果仍是 $1/7200$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 令
$$
\psi(x)=
\begin{cases}
\exp\bigl(-1/(1-|x-x_0|^2/\rho^2)\bigr),& |x-x_0|<\rho,\\
0,& |x-x_0|\ge\rho .
\end{cases}
$$
指数在球面内侧趋于零，比任意正幂都快；求任意有限阶导数只会额外乘上有限次的逆幂和有界多项式，因此零延拓光滑。取 $v=(\partial_2\psi,-\partial_1\psi,0,\ldots,0)$，非零且有紧支集。两阶混合导数相消，故 $\operatorname{div}v=0$。梯度若恒为零，零延拓后的 $v$ 在整个空间是常向量，与它非零且有紧支集矛盾。因此 $\|\nabla v\|_2>0$，定理 4.2 给出比值恰为 $\sqrt2$。任何较小系数都在该测试场上失败。$d=1$ 则应变就是一阶导数，比值对任一非零紧支集光滑场等于 $1$，故最优常数为 $1$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 对 $v=\nabla\psi$，$\nabla v=\nabla^2\psi$ 对称，而 $\operatorname{div}v=\Delta\psi$。把它们代入 (4.1) 第二个等式，右侧为零，就得到所求等式。对一般的 $v\in H_0^1$，同一等式表明 $\|\operatorname{div}v\|_2=\|\nabla v\|_2$ 当且仅当 $\nabla v-\nabla v^{\mathsf T}$ 在 $L^2$ 中为零，即 $\nabla v$ 几乎处处对称。这只是对其一阶弱导数的判定，未要求在原区域上构造势。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 用仿射换元把例 4.4 的截断位移从单位方片拉到矩形，对固定 $a,b>0$，两坐标导数只各乘一个有限的确定比例，所以该位移属于 $H_0^1$。利用 $\int_0^1 A^2=1/30$、$\int_0^1(A')^2=1/3$ 计算
$$
\|v\|_2^2=\frac{ab}{900},\qquad
\|\partial_1v\|_2^2=\frac{b}{90a},\qquad
\|\partial_2v\|_2^2=\frac{a}{90b}.
$$
于是
$$
\frac{\|v\|_2}{\|\nabla v\|_2}
=\frac{ab}{\sqrt{10(a^2+b^2)}}.
$$
当 $a\le b$ 时，该比值介于 $a/\sqrt{20}$ 与 $a/\sqrt{10}$ 之间，在 $a/b\to0$ 时与 $a/\sqrt{10}$ 的比值趋于 $1$。因此用带宽 $L=a$ 得到的 $a/2$ 并非最佳常数，但对这族区域不能把它统一改成比 $a$ 更低阶的量。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 取 $v(x)=(-x_2,x_1,0)$。在球面上 $n=x$，故 $v\cdot n=-x_1x_2+x_1x_2=0$。其梯度是非零的常反对称矩阵，所以 $e(v)=0$，而 $\|\nabla v\|_2^2=2|\Omega|>0$。对这种边界约束，不能沿用定理 4.2 的无刚体位移估计。完全没有边界条件时，再取任意非零常向量作位移，其梯度为零而 $L^2$ 范数非零，说明没有 Poincaré 型控制。

</div>

## 第五章

[返回第五章正文](05_weak_dirichlet_solutions_and_coercivity.md)

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 令 $u(x)=(1-|x|^2)\mathbf e_1$。径向截断和例 5.3 相同，在二维圆盘中边界窄壳的面积也趋于零，因此 $u\in V$。有 $\Delta u=-4\mathbf e_1$、$\nabla\operatorname{div}u=-2\mathbf e_1$，故 $-\operatorname{div}\sigma[u]=6\mathbf e_1$，正是给定的体力。从紧支集测试扩展到 $V$ 后，得到弱平衡。由于 $\mu>0$、$\lambda+2\mu>0$，由定理 5.2、5.4 解唯一。取 $v=u$ 得
$$
a(u,u)=6\int_\Omega (1-|x|^2)\,dx=3|\Omega|=3\pi .
$$
其中 $1-|x|^2$ 的层集面积是 $(1-s)|\Omega|$，对高度 $s\in[0,1]$ 积分给出 $|\Omega|/2$。又 $J_0(u)=\frac12 a(u,u)-\ell(u)=-3\pi/2$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 对紧支集光滑 $v$，因 $S_0$ 对称，$S_0:e(v)=S_0:\nabla v$。各一阶导数在全空间积分为零，因此常矩阵载荷的积分为零。再由估计 $|\int S_0:e(v)|\le\|S_0\|_2\|v\|_V$ 和密度，将等式延至 $V$。对 $S(x)=\operatorname{diag}(x_1,0,0)$，在紧支集测试上有
$$
\int_\Omega S:e(v)\,dx=\int_\Omega x_1\partial_1 v_1\,dx=-\int_\Omega v_1\,dx;
$$
同样由连续性延至 $V$，故等效体力为 $-\mathbf e_1$。例 5.3 中的体力和位移相差常数比例 $14$，取常向量 $b=-\mathbf e_1/14$，就得到唯一弱解 $u(x)=-(1-|x|^2)\mathbf e_1/14$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** $e(g)=(B+B^{\mathsf T})/2$ 是常矩阵，故 $\sigma[g]=\mathbb C e(g)$ 是常对称矩阵。对任何 $v\in V$，与上一题同样通过紧支集分部积分和密度得 $a(g,v)=0$。所以 $u=g$ 已经满足零载荷弱平衡；由强制性它是唯一弱解。现在 $g^\sharp+V=g+V$，而以 $g^\sharp$ 表示时，修正为 $w^\sharp=u-g^\sharp=-w_0\in V$。改变的是把总位移拆成了哪两部分，而不是弱平衡问题或总位移。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 同一个可容许类保证 $z=\widetilde u-u\in V$。对任意 $v\in V$，两份弱式减去彼此，得到
$$
\int_\Omega \widetilde{\mathbb C}e(z):e(v)\,dx
=\int_\Omega(\mathbb C-\widetilde{\mathbb C})e(u):e(v)\,dx.
$$
测试 $v=z$，有 $m\|e(z)\|_2^2\le\varepsilon\|e(u)\|_2\|e(z)\|_2$。若 $\|e(z)\|_2=0$，所求不等式成立；否则约去一因子，得到 $\|e(z)\|_2\le(\varepsilon/m)\|e(u)\|_2$。再用 (4.1) 得 $\|\nabla z\|_2\le(\sqrt2\,\varepsilon/m)\|e(u)\|_2$。过程只比较两个双线性型，没有对材料系数求导。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 在 $\lambda=-2\mu$ 时，(5.7) 和 (4.1) 给出
$$
a(w,w)=\frac{\mu}{2}\|\nabla w-\nabla w^{\mathsf T}\|_2^2\qquad(w\in V).
$$
极化后，$a(w,v)$ 就是两者反对称差的 $L^2$ 内积乘 $\mu/2$。取 $w=\nabla\psi$，其梯度 $\nabla^2\psi$ 对称，故 $a(\nabla\psi,v)=0$。零载荷时，任意 $u=c\nabla\psi$（$c\in\mathbb R$）都是弱解，存在而不唯一。若 $f=\nabla\psi$，即使有一个候选弱解 $u$，令 $v=\nabla\psi$ 也会使弱式左端因对称性为零而右端为 $\|\nabla\psi\|_2^2>0$，故无解。若 $\lambda<-2\mu$，则 (5.7) 给出 $a(\nabla\psi,\nabla\psi)=(\lambda+2\mu)\|\nabla^2\psi\|_2^2<0$。因此无载荷的能量 $J_0(c\nabla\psi)$ 随 $|c|\to\infty$ 趋于负无穷。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 圆周上 $t=\tau Jx$ 是奇函数，积分为零；但它的平面力矩为
$$
\int_{\partial B_1}(x_1t_2-x_2t_1)\,dS
=\tau\int_{\partial B_1}|x|^2\,dS=2\pi\tau\ne0 .
$$
故零体力时不相容。体力 $-kJx$ 也是奇函数，不改合力；其力矩为 $-k\int_{B_1}|x|^2dx=-k\pi/2$。因此必须且只需 $k=4\tau$。

为求位移，记 $s=|x|^2$。对 $u=\gamma(s-b)Jx$，
$$
e(u)=\gamma\big((Jx)x^{\mathsf T}+x(Jx)^{\mathsf T}\big),\qquad
\operatorname{tr}e(u)=0,\qquad \Delta u=8\gamma Jx.
$$
第一式由乘积求导得到，其中梯度里的 $(s-b)J$ 是反对称部分；最后一式用 $\Delta s=4$、$Jx$ 线性和 $2\,D(Jx)\nabla s=4Jx$。于是 $-\operatorname{div}\sigma[u]=-\mu\Delta u=-8\mu\gamma Jx$。边界上 $n=x$ 且 $(Jx)\cdot x=0$，故 $\sigma[u]n=2\mu\gamma Jx$。取 $\gamma=\tau/(2\mu)$ 同时满足体力和牵引。

$u$ 为奇函数，与平移正交；与唯一转动方向 $Jx$ 正交要求 $\int_{B_1}(s-b)s\,dx=0$。极坐标给出 $\int_{B_1}s\,dx=\pi/2$ 和 $\int_{B_1}s^2\,dx=\pi/3$，故 $b=2/3$。因此所求归一化位移为 $\frac{\tau}{2\mu}(|x|^2-2/3)Jx$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 二维本构 $\Sigma=2\mu E+\lambda\operatorname{tr}E\, I_2$ 给出 $\operatorname{tr}E=\operatorname{tr}\Sigma/[2(\lambda+\mu)]$，所以
$$
E=\frac1{2\mu}\left(\Sigma-\frac{\lambda}{2(\lambda+\mu)}\operatorname{tr}\Sigma\,I_2\right).
$$
任意 $\gamma$ 下 $u=(E+\gamma J)x$ 都具有这个应变，都给出所需的牵引和平衡。矩形中心在原点，仿射位移在这里是奇函数，故与所有平移正交。再和 $Jx$ 做 $L^2$ 内积，利用
$$
(Ex)\cdot Jx=E_{12}(x_1^2-x_2^2)+(E_{22}-E_{11})x_1x_2,
$$
知混合项在矩形上积分为零。两平方项的积分分别为 $4a^3b/3,4ab^3/3$。于是 $\int_\Omega u\cdot Jx\,dx=0$ 等价于
$$
\gamma=-E_{12}\frac{a^2-b^2}{a^2+b^2}.
$$
所以 $Ex$ 本身已归一化当且仅当 $a=b$ 或 $E_{12}=0$。选的规范是位移的 $L^2$ 正交，不是简单要求位移梯度对称。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 新原点为空间点 $z$ 时，在（6.8）中用 $x-z$ 代替 $x$，直接展开得 $M_{ij}^{\text{新}}=M_{ij}-z_i F_j+z_j F_i$。所以零合力使力矩不依赖原点。

两个圆盘面积同为 $\pi$，故题给合力为 $\pi e_1-\pi e_1=0$。每个圆盘内部的 $x_2$ 关于自身中心的水平线都奇对称；由于力只有 $x_1$ 分量，各圆盘的力矩积分各自为零。虽然整体条件全满足，但可取 $v$ 在左盘恒为 $e_1$、在右盘恒为 $0$。它在这个不连通开集上属于 $H^1$，且 $e(v)=0$，而 $\ell(v)=\pi$，与弱平衡矛盾。不能仅配对同一个全局刚体位移：各分量的刚体位移可以独立选择，所以载荷也要逐分量相容。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 惩罚后二次型满足
$$
a(v,v)+\varepsilon\|v\|_2^2
\ge \min(c,\varepsilon)\bigl(\|e(v)\|_2^2+\|v\|_2^2\bigr)
\ge \frac{\min(c,\varepsilon)}{2C_K^2}\|v\|_{H^1}^2
$$
（最后一步用（6.3））。该形式连续且强制，故 Lax–Milgram 给唯一解，不需要先有载荷相容。对任意 $r\in\mathcal R$ 作测试，有 $\varepsilon\int_\Omega u_\varepsilon\cdot r=\ell(r)$。以 $z_\ell\in\mathcal R$ 表示 $\ell|_{\mathcal R}$ 在 $L^2$ 内积下的有限维 Riesz 表示，则
$$
P_{\mathcal R}u_\varepsilon=\varepsilon^{-1}z_\ell .
$$
不相容时 $z_\ell\ne0$，刚体分量的 $L^2$ 范数按 $1/\varepsilon$ 发散；相容时它恒为零。

在相容的情形令 $w=u_\varepsilon-u_\perp\in V_\perp$。两条方程相减再用 $w$ 作测试，得
$$
a(w,w)+\varepsilon\|w\|_2^2=-\varepsilon\int_\Omega u_\perp\cdot w\,dx.
$$
左侧不小于 $c C_\perp^{-2}\|w\|_{H^1}^2$，右侧绝对值不超过 $\varepsilon\|u_\perp\|_2\|w\|_{H^1}$。约去一份范数（零情形显然）可得 $\|w\|_{H^1}\le \varepsilon C_\perp^2 c^{-1}\|u_\perp\|_2$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 真应力 $\sigma$ 由弱平衡满足所有约束，故 $\mathcal S_\ell$ 非空。对任意 $S\in\mathcal S_\ell$ 令 $T=S-\sigma$，则 $\int_\Omega T:e(v)\,dx=0$ 对所有 $v\in V$ 成立。$\mathbb C$ 的一致正定与有界性说明逆映射可测且在对称矩阵上仍一致正定。展开互补能，对称性使线性交叉项等于 $\int_\Omega T:\mathbb C^{-1}\sigma\,dx=\int_\Omega T:e(u_\perp)\,dx=0$。因此
$$
\frac12\int_\Omega S:\mathbb C^{-1}S\,dx
-\frac12\int_\Omega\sigma:\mathbb C^{-1}\sigma\,dx
=\frac12\int_\Omega T:\mathbb C^{-1}T\,dx\ge0.
$$
只有 $T=0$ 几乎处处才能取等，故极小应力唯一，不受位移规范的选择影响。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 相容算子给 $\operatorname{inc}E=2+4-2k$，故须取 $k=3$。此时（7.3）给出
$$
\kappa_E=(k-2)x_2\,dx_1+(4-k)x_1\,dx_2=d(x_1x_2).
$$
选旋转常数为零，$\theta=x_1x_2$。于是（7.4）两行分别为 $x_2^2\,dx_1+2x_1x_2\,dx_2$ 与 $4x_1x_2\,dx_1+2x_1^2\,dx_2$，正是 $d(x_1x_2^2)$ 与 $d(2x_1^2x_2)$。所以一个位移是 $(x_1x_2^2,2x_1^2x_2)$。直接按定义计算，它的旋转量也为 $(4x_1x_2-2x_1x_2)/2=x_1x_2$。其余位移恰由加入任意常向量和 $\gamma Jx$ 得到。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 在选好局部极角的区域内，$\nabla\varphi=Jx/|x|^2$。因此
$$
D(\varphi Jx)=(Jx)(\nabla\varphi)^{\mathsf T}+\varphi J
=\frac{(Jx)(Jx)^{\mathsf T}}{|x|^2}+\varphi J .
$$
第一项对称，第二项反对称，故应变为 $\widetilde E$，旋转量正是 $\varphi$。根据（7.3），全局定义的 $\kappa_{\widetilde E}$ 在每个局部区域都是 $d\varphi$；故它在环域上是 $(-x_2\,dx_1+x_1\,dx_2)/|x|^2$。逆时针绕孔一圈参数化为 $x=(R\cos s,R\sin s)$ 时，拉回为 $ds$，积分 $2\pi$。所以即使 $\operatorname{inc}\widetilde E=0$，也不能把 $\kappa_{\widetilde E}$ 积成全局的单值旋转 $\theta$；这次在定理 7.1 的第一道闭路检验便失败。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 写 $x=x_1,y=x_2$。由（7.5），$\Sigma_{11}=0,\ \Sigma_{12}=-3x^2,\ \Sigma_{22}=6xy$。故 $\Delta\Phi=6xy$ 不恒为零，而 $\Delta(6xy)=0$。令 $\gamma=\lambda/[2(\lambda+\mu)]$。由本构的逆，
$$
E_{11}=-3\gamma xy/\mu,\qquad
E_{22}=3(1-\gamma)xy/\mu,\qquad
E_{12}=-3x^2/(2\mu).
$$
可取
$$
u_1=-\frac{3\gamma}{2\mu}x^2y-\frac{1-\gamma}{2\mu}y^3,\qquad
u_2=\frac{3(1-\gamma)}{2\mu}xy^2+\frac{\gamma-2}{2\mu}x^3.
$$
第一、二分量沿自身坐标的导数分别为 $E_{11},E_{22}$；另外 $\partial_y u_1+\partial_x u_2=-3x^2/\mu$，因为两项中的 $y^2$ 正好抵消。故 $e(u)=E$，它与本构给出的应力一致。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 由 $\nabla\Phi=|x|^2x$ 得 $D^2\Phi=|x|^2 I_2+2xx^{\mathsf T}$，故
$$
\Sigma=|x|^2I_2+2(J^{\mathsf T}x)(J^{\mathsf T}x)^{\mathsf T}.
$$
它是 Airy 表示，所以应力对称且散度为零。在单位圆上 $n=x$，$J^{\mathsf T}x$ 垂直于 $n$，因此 $\Sigma n=n$。但 $\Delta\Phi=4|x|^2$，$\Delta^2\Phi=16$，由（7.6）知它对所给均匀各向同性材料不相容。

常应力 $I_2$ 也散度为零、牵引为 $n$，而且由位移 $u=x/[2(\lambda+\mu)]$ 产生，因其恒应变代入本构恰得 $I_2$。于是两应力都是该载荷下的平衡应力，但只有后一应力是真应力。第六章练习 6.5 的互补能差等于两应力差的正定二次积分；二者在圆盘内部不相同，故 $I_2$ 的互补能严格更低。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 沿每个边界分量，式（7.7）给出 $\Sigma n=0$ 当且仅当 $d(\nabla\Phi)/ds=0$，即 $\nabla\Phi$ 在该分量恒等于某个常向量 $a$。因此 $\Phi-a\cdot x$ 的切向导数为零，在该分量上恒等于某个常数 $b$。如果边界只有一个连通分量，减去全局仿射函数 $a\cdot x+b$，边界上的函数及梯度都变成零，特别有 $\partial_n\Phi=0$。反过来，若这两条归一化条件成立，函数迹为零给出切向导数为零，与法向导数共同说明边界梯度为零，故牵引为零。

在 $1<|x|<2$ 的环域，令 $s=|x|-1$、$\Phi(x)=3s^2-2s^3$。它光滑到两个边界，且在 $s=0,1$ 处导数 $6s-6s^2=0$，故两边界的梯度均为零，两边都零牵引。然而内边界的势值是 $0$、外边界是 $1$。若减去一个仿射函数后两边都能有零函数值与零法向导数，则减后的全梯度在两边都应为零，该仿射函数的线性部分因而只能为零。一个常数无法同时消掉两个不同的势值，故不存在这种统一归一化。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** Frobenius 内积为 $E_{11}F_{11}+E_{22}F_{22}+2E_{12}F_{12}$。等距坐标把最后一项写成 $(\sqrt2 E_{12})(\sqrt2 F_{12})$，所以直接用普通内积。在两边都用工程应变坐标时，若 $\gamma_E=2E_{12},\gamma_F=2F_{12}$，最后一项为 $\gamma_E\gamma_F/2$，不再是普通内积的最后一项。计算应力功时剪切部分为 $2\sigma_{12}\delta E_{12}=\sigma_{12}\delta\gamma$，应配 $\sigma_{12}$ 而非 $2\sigma_{12}$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 取 $b=1,a=-3/4,\gamma=0$。完成平方后第一项为零，余项给 $W=(2-9/4)/2=-1/8$。固定 $c_{11}=4,c_{12}=3,G=2$ 时，只有 $4c_{22}-9>0$ 这条条件尚待满足，故要求 $c_{22}>9/4$。在端点等号处，本题给出的这个非零应变能量为零，仍不满足严格正定。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 改换方向后，由 $E=snn^{\mathsf T}$ 得 $a=b=s/2,\ E_{12}=-s/2$，即 $\gamma=-s$。式 (8.2) 只含 $\gamma^2$，故能量仍是 $23s^2/8$，正符合材料轴反射对称。若另取两对角为零而 $E_{12}=s$，那时 $\gamma=2s$。代入同一个 $G=2$ 后，能量为 $\tfrac12G(2s)^2=4s^2$，不是把应变矩阵的非对角元直接当作工程剪切的结果。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 由定理 8.4，沿 $n$ 的特征值为 $\lambda+2\mu=2/3$，垂直于 $n$ 的两方向均为 $\mu=1$，统一下界为 $2/3$。但是 $I_3:I_3=3$，$\operatorname{tr}I_3=3$，所以
$$
W(I_3)=1\cdot 3+\tfrac12(-4/3)\cdot9=-3<0.
$$
这再次表明，传播方向与极化所检查的对称秩一梯度并不覆盖任意对称应变。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 由应力张量对称性，$\sigma(E^{(1)}):E^{(2)}=\sigma(E^{(1)})_{12}$。另一方面，$\sigma(E^{(2)}):E^{(1)}=\sigma(E^{(2)})_{11}$。两者由 $\mathbb C$ 自伴相等。对命题 8.2 的材料轴，第一个应变只有正常分量，且 $\sigma_{12}=G\gamma=0$；第二个应变只有剪切，两个面内正应力也为零。因此两次读数都为零，但在旋转坐标中这种交叉耦合不一定消失。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** 平面应变取 $z=0$，于是面内、面外应力分别为 $4e,e$，能量为 $2e^2$。平面应力要求 $e+2z=0$，所以 $z_*=-e/2$。这时面内应力为 $4e-e/2=7e/2$，面外应力为零，能量是 $(7/4)e^2$。两种能量差为 $(1/4)e^2$，也正是 $(1/2)(Be)^2/D$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** 面内迹为 $s=0.03$。平面应变时 $E_{33}=0$、$\sigma_{33}=2s=0.06$，面内两应力为 $2E_{11}+2s=0.10,\ 2E_{22}+2s=0.08$。平面应力时 $\lambda_*=1$，所以 $\sigma_{11}=0.07,\ \sigma_{22}=0.05,\ \sigma_{33}=0$，而 $E_{33}=-2s/(2+2)=-0.015$。约束的是不同的一项，不能同时把 $\sigma_{33}$ 和 $E_{33}$ 都置零。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** 厚度方向自由时，用 $\sigma_{22}=\sigma_{33}=0$ 相减，得 $E_{22}=E_{33}$。代入 $\sigma_{22}=2E_{22}+2(e+E_{22}+E_{33})=0$，解得二者均为 $-e/3$。故 $\sigma_{11}=2e+2(e/3)=8e/3$。约束厚向应变时 $E_{33}=0$，零宽向应力式变为 $2E_{22}+2(e+E_{22})=0$，得 $E_{22}=-e/2$。因此 $\sigma_{11}=2e+e=3e$，厚向反力对应的应力为 $\sigma_{33}=e$。同样的轴向位移约束，横向允许的运动越少，轴向有效刚度在这例中越高。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 本例 $\mu=1>0,\ 3\lambda+2\mu=1/2>0$，所以三维严格正定。式 (9.3) 的 $\lambda_*=-1/(3/2)=-2/3$。一般地，三维正定保证 $2\mu+\lambda>0$，且
$$
\mu+\lambda_*=\frac{\mu(2\mu+3\lambda)}{2\mu+\lambda}>0.
$$
这与 $\mu>0$ 结合，正是第二章迹分解在二维的正定条件；$\lambda_*$ 本身不必为正。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 固定任意面内应力 $s$，面外应力取零。三维柔度给 $x=(C^{-1})_{xx}s$。同一方程的下块给 $z=-D^{-1}B^{\mathsf T}x$，代入上块得到 $A_{\mathrm{ps}}x=s$，故也有 $x=A_{\mathrm{ps}}^{-1}s$。对每个 $s$ 比较，两矩阵相同。该块等于 $A^{-1}$ 恰当且仅当 $A_{\mathrm{ps}}=A$，即 $BD^{-1}B^{\mathsf T}=0$。因 $D^{-1}$ 正定，用任意向量作二次型得 $B^{\mathsf T}x=0$ 对所有 $x$ 成立，所以 $B=0$；反向代入即得。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 两列分别为 $(0,3)^{\mathsf T}$ 与 $(-2,0)^{\mathsf T}$，正交，平方范数为 $9,4$。因此 $C=\operatorname{diag}(9,4)$，$U=C^{1/2}=\operatorname{diag}(3,2)$。将 $F$ 第一列除以 $3$、第二列除以 $2$ 得 $R=FU^{-1}=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。它的两列构成正定向正交基，而且把列重新乘回 $3,2$ 就得 $RU=F$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 对任意左转 $R$，$RFe_1$ 的长度等于 $Fe_1$ 的长度，故有客观性。以 $F=\operatorname{diag}(2,1)$ 和 $Qe_1=e_2$ 的四分之一圈右转为例，$W(F)=|2e_1|^2/2=2$，$W(FQ)=|e_2|^2/2=1/2$。一个右转反例已排除各向同性。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** $F$ 为对角全为 $1$ 的上三角矩阵，故 $J=1$。直接乘得
$$
C=\begin{pmatrix}1&\gamma\\\gamma&1+\gamma^2\end{pmatrix},
\qquad
E=\tfrac12\begin{pmatrix}0&\gamma\\\gamma&\gamma^2\end{pmatrix}.
$$
迹给 $|F|^2=2+\gamma^2$，而 $\log J$ 和 $J-1$ 都为零，所以 $W=\mu\gamma^2/2$。小应变只保留 $\gamma$ 的一次项，故 $E_{22}=\gamma^2/2$ 在近似中消失，$E_{12}=\gamma/2$ 仍保留。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** $\exp(hK)$ 的正交性由 $K^{\mathsf T}=-K$ 得到，且其行列式随 $h$ 连续、在 $h=0$ 为 $1$，所以是转动，$W=0$。对 $F=I+hK$，$J=1+h^2$、$|F|^2=2+2h^2$。由 (10.4)
$$
W(F)=\mu[h^2-\log(1+h^2)]+\tfrac{\lambda}{2}h^4
=\tfrac{\mu+\lambda}{2}h^4+O(h^6).
$$
因为 $\mu>0,\lambda\ge0$，四次项系数严格为正。两条矩阵路径一阶相同，但直线路径并不精确保长。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** Jacobi 公式给 $DJ(F)[H]=JF^{-\mathsf T}:H$，从而 $D\log J(F)[H]=F^{-\mathsf T}:H$。分别微分三个依赖 $F$ 的项，可得
$$
P=\mu F+[\lambda(J-1)J-\mu]F^{-\mathsf T}.
$$
右乘 $F^{\mathsf T}$ 后有 $PF^{\mathsf T}=\mu FF^{\mathsf T}+[\lambda(J-1)J-\mu]I$，两项都对称。代入 $F=I,J=1$，两项应力 $\mu I$ 和 $-\mu I$ 抵消。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** $F\mapsto|F|^4$ 为凸函数，因为范数凸，且 $t\mapsto t^4$ 在 $[0,\infty)$ 上凸且单调。$\psi''(s)=s^{-2}>0$；它扩张为 $+\infty$ 的部分保持凸性，而 $s\downarrow0$ 时趋于无穷，故仍下半连续。因此 $g(F,s)=|F|^4+\psi(s)$ 是正常凸下半连续函数，代入 $s=\det F$ 正好得到所求。平面 $I,-I$ 的行列式都为 $1$，$\psi(1)=0$，故两端的能量都是 $|\pm I|^4=4$。中点能量却因 $\psi(0)=+\infty$ 为无穷，不满足凸性不等式。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** $\partial_y\varphi_2=1$，所以第一项是 $\partial_x(x+xy)=1+y$。$\partial_x\varphi_2=2x$，第二项为 $\partial_y(2x(x+xy))=2x^2$。两项相减得 $1+y-2x^2$。另外，梯度两行是 $(1+y,x)$、$(2x,1)$，直接按交叉乘法也得到同一多项式。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** $F_0$ 上三角，行列式为 $1$，故仿射形变可行。命题 11.5 的梯度平均和 Jensen 不等式给 $\int_\Omega|\nabla\varphi|^4\ge |\Omega||F_0|^4=|\Omega|(2+s^2)^2$。对 Frobenius 范数，四次方严格凸：不同矩阵的严格凸平均使平方范数严格小于相应平方范数的平均，再用平方函数在非负轴的严格递增及凸性即可。故 Jensen 取等要求梯度几乎处处相同，等于其平均 $F_0$。零迹差 $\varphi-F_0x$ 的梯度为零，由 Poincaré 不等式可知它为零，因此极小解唯一。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 取 $\varphi(x,y)=(e^x\cos y,e^x\sin y)$，其两列偏导分别为 $(e^x\cos y,e^x\sin y)^{\mathsf T}$ 与 $(-e^x\sin y,e^x\cos y)^{\mathsf T}$。于是 $\det\nabla\varphi=e^{2x}(\cos^2y+\sin^2y)=e^{2x}>0$。然而若 $0<y<2\pi$，两个不同点 $(x,y)$ 与 $(x,y+2\pi)$ 均在域内且像相同。正行列式保证这个例子里的局部可逆，不排除绕一圈后的重叠。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 对 $F_0$，命题 11.5 强制行列式平均为 $\det F_0=2$；若它几乎处处为 $1$，平均应是 $1$，故无解。$F_1$ 的行列式为 $2\cdot(1/2)=1$，因此仿射形变 $(x,y)\mapsto(2x,y/2)$ 本身满足给定边界与保面积约束。取平均得到的是必要条件，在第二个仿射例中又由显式形变证明了可行。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**1.** 矩阵差为 $(2,-1)^{\mathsf T}\otimes e_2$，所以对界面 $x_2=c$ 可拼接；平移差应为 $b^+-b^-=-c(2,-1)^{\mathsf T}$。对 $x_1=c$，切方向是 $e_2$，但矩阵差把它送到非零向量 $(2,-1)^{\mathsf T}$，故任何平移差都不能使整个界面连续。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**2.** $F=\operatorname{diag}(4/3,1)$、$A-B=e_1\otimes e_1$。取一周期内的
$$
\psi(t)=
\begin{cases}
2t/3,&0\le t\le1/3,\\
(1-t)/3,&1/3\le t\le1,
\end{cases}
$$
然后周期延拓。加入 $k^{-1}e_1\psi(kx_1)$ 的梯度时，前一段将 $F_{11}$ 增加 $2/3$，故为 $A$；后一段减少 $1/3$，故为 $B$。一整周期的平均新增量是 $(1/3)(2/3)-(2/3)(1/3)=0$；方向为坐标轴且 $k$ 为正整数时，整块方形包含整数个周期。要严格固定四周边界，另乘正文的截断，不改变极限。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**3.** 令 $G_\pm=\pm e_1\otimes e_1$，则 $W(G_\pm)=0$，矩阵差有秩一，且中点为零，$W(0)=1$。违背线段凸性不等式，所以不是秩一凸函数；由推论 12.3，它也不拟凸。直接验证时，取沿此方向的等比例条带和边界截断，平均能量趋于零，最终便小于仿射梯度零的能量一。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**4.** 对零边界扰动，$\int_Q\nabla\phi=0$、$\int_Q\det(F+\nabla\phi)=\det F$。因此
$$
\int_Q W(F+\nabla\phi)-W(F)=\int_Q|\nabla\phi|^2\ge0.
$$
故拟凸。普通凸性在 $I$ 和 $-I$ 的中点就失效：两端都给 $2-3=-1$，而中点 $W(0)=0>-1$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**5.** 沿 $n$ 的每条线将交区间参数化为 $x=z+t n$（$z\perp n$），其 $A$ 指示减比例 $\theta$ 的积分为 $\bigl(\psi(kt_{\rm end})-\psi(kt_{\rm start})\bigr)/k$，绝对值至多 $2\|\psi\|_\infty/k$。沿垂直方向的正方形投影长度是 $4/5+3/5=7/5$，故误差至多 $14\|\psi\|_\infty/(5k)$。这不要求条带与正方形的任何边平行。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**1.** $\theta(1-\theta)=1/4$，最小奇异值为一，下界是 $\frac12(\sqrt2-1)^2$。仿射形变 $u(x)=x/2$ 给常梯度 $I/2$，到任一井的距离平方为 $|I|^2/4=1/2$，所以 $\mathcal E_{0,I}(I/2)\le1/2$。第一数是障碍下界，不是已经求出的精确最小能量。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**2.** 由秩一相连，命题 13.1 给下确界零。假设某 $u$ 真取零能量，则 $\nabla u$ 几乎处处为零或 $e_1\otimes e_2$，特别地 $\partial_{x_1}u_1=0$。沿水平线的 Sobolev 切片表明 $u_1$ 对几乎每个固定的 $x_2$ 都在 $x_1$ 上为常数；左边界的迹为 $\theta x_2$，所以 $u_1(x)=\theta x_2$ 几乎处处。这样 $\partial_{x_2}u_1=\theta$，既非零也非一，矛盾。截断条带给的是趋近下确界的序列，未给出达到下确界的形变。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**3.** 差矩阵的奇异值是 $2,3$，故 $s_{\min}=2$。定理给中点能量至少 $2(\sqrt2-1)^2$。中点仿射梯度到任一井的距离平方是 $|B-A|^2/4=(4+9)/4=13/4$，给出上界。$A$ 的共同平移在梯度空间相减后恰消去，并不参与奇异值计算。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**4.** 取平均得 $\int_Q R=(\theta-\int_Q\chi)I$。由 Cauchy–Schwarz 和单位面积，$|\int_Q R|\le(\int_Q|R|^2)^{1/2}=\sqrt E$，除以 $|I|=\sqrt2$ 就得到比例界。仅给平均矩阵时，可以设想把 $I$ 放进比例正好为 $\theta$ 的区域、把零放进其余区域，这会使两边平均吻合且点态离井距离为零。必须进一步使用「这个矩阵场真是给定边界的梯度」，才能借行列式排除这种零成本拼法。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**5.** 由于 $\Pi(B-A)=0$，$\Pi(G-A)=\Pi(G-B)$。正交投影不增范数，所以 $W_{A,B}(G)\ge|\Pi(G-A)|^2$。积分后由 Jensen 不等式与 $\int_Q\nabla u=F$，得 $\int W_{A,B}(\nabla u)\ge|\Pi(F-A)|^2$，对所有允许形变取下确界即可。这个界只用平均矩阵，在线上时为零；定理 13.2 处理的恰是在线上、均值无碍但行列式仍不相容的情形。

</div>


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 新位置向量是 $x-a$，所以 $M_\gamma^{(a)}=M_\gamma-a_1(F_\gamma)_2+a_2(F_\gamma)_1$。特别地，合力消失时合矩不依赖参考原点。闭路反向使所有一形式积分变号，因此合力与合矩同时变号。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 改变极角分支只加常数 $2\pi k$，所以 $\Phi$ 只加整数，Hessian 和旋转所得应力不变。逆时针继续一圈时 $\Phi$ 增加 $1$，梯度不变，因此 $b=0,c=1$。推论给 $F_\gamma=0,M_\gamma=1$，这正是合力为零仍不能得到单值势的例子。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 逆时针一圈的差是 $b\cdot x+c$，改分支也只加仿射函数，所以应力单值。按推论，$F_\gamma=(b_2,-b_1)$，$M_\gamma=c$。这两个量都消失恰要求 $b=0,c=0$；非零时，任何产生同一应力的全局单值势都会使它们消失，故不存在。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** $\log r$ 的 Hessian 在径向与切向上的特征值分别是 $-1/r^2,1/r^2$。经 $J$ 交换这两个方向，$\Sigma e_r=e_r/r^2$。逆时针圆周的右法向为 $e_r$，故 $df=e_r\,d\vartheta/r$。$e_r=(\cos\vartheta,\sin\vartheta)$ 一周期积分为零，给合力零；而 $x=r e_r$ 与 $df$ 同向，其力矩元逐点为零。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 先用径向变形把任意闭路压到固定半径，再提升角度为实函数。其首尾差为 $2\pi$ 的整数倍，所对应的圆周路径可同伦为匀速绕行该整数圈。三个积分都是闭一形式的周期，所以分别为测试圈读数乘绕行次数。外边界取逆时针、内边界取顺时针，绕数相反，力和矩读数分别互为相反数；合计为零并不能证明每项单独为零。

</div>


## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 分别代入 $\Sigma_{rr}=\Phi'/r,\Sigma_{\vartheta\vartheta}=\Phi''$，得 $(0,0)$、$(r^{-2},-r^{-2})$、$(2,2)$、$(2\log r+1,2\log r+3)$。常数项不给应力；最后一项虽非零且全局有单值 Airy 势，却由定理 15.2 不能来自单值位移。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 两边径向分量之差是 $-2\mu B(a^{-2}-b^{-2})$，在两半径不等时为零只能有 $B=0$。于是 $v(r)=Tr/[2(\lambda+\mu)]$，并且两应力分量均为 $T$，即 $\Sigma=T I$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 取 $T_a=-1,T_b=0$，推论给 $A=1/12,B=2/3$，所以
$$
v(r)=r/12+2/(3r),\qquad
\Sigma_{rr}=1/3-4/(3r^2),\qquad \Sigma_{\vartheta\vartheta}=1/3+4/(3r^2).
$$
在内边界法向是 $-e_r$，故牵引为 $(-1)(-e_r)=e_r$，正好是 $-p_a n$；外边界径向应力为零，牵引为零。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 代入材料系数，$k=(1+2)/(1\cdot(1+1))=3/2$；一圈增量为 $3\pi Jx$。全局单值的无穷小刚体位移在一圈之前和之后相同，所以加上任何一个这样的位移，绕路差都不会改变，不能消掉它。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 径向分量为 $2\log r+1+2c+d/r^2$。在 $1$ 和 $2$ 分别令其为零，相减得 $d=\frac83\log2$，再得 $c=-(1+d)/2$。切向牵引本来为零，故两边都满足无牵引；应力不恒为零，因为 $\log r$ 不能和常数及 $r^{-2}$ 在整个区间相消。可是 $r^2\log r$ 的系数仍为一，定理 15.2 排除了全局位移。纯牵引弹性问题的唯一性是对与全局位移相容的应力成立的，这个平衡应力不属于那一类。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** $A=Ebh$，而 $z$ 的对称区间 $[-h/2,h/2]$ 使 $B=0$。$D_*=D=Eb\int_{-h/2}^{h/2}z^2\,dz=Ebh^3/12$。宽度固定而厚度翻倍，轴向刚度倍增，弯曲刚度增至八倍。差别来自距中性轴的距离在弯曲能中需要再平方加权。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** $A=4,B=1,D_*=13/12$，纯弯时 $e_0=(1/4)\cdot2=1/2$。应力在 $-1<z<0$ 为 $1/2-2z$，在 $0<z<1$ 为 $3(1/2-2z)$。直接积分，上下两层的轴力贡献分别为 $3/2$ 与 $-3/2$，合力为零。弯矩 $M=D_*\kappa=13/6$；用本文规定的 $-\int z\sigma\,dz$ 也给相同值。两层中应变随高度是同一条直线，应力则随各自模量改变。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** 写 $e_0-z\kappa=(e_0-c\kappa)-\widetilde z\kappa$，得 $\widetilde e_0=e_0-c\kappa$。截面积分给 $\widetilde B=B-cA$、$\widetilde D=D-2cB+c^2A$，故 $\widetilde z_*=z_*-c$。代入 $\widetilde D-\widetilde B^2/A$，平移项全部消去；也可以直接看 $\widetilde z-\widetilde z_* = z-z_*$。同一应力分布的轴力不变，新的弯矩定义为 $-\int(z-c)\sigma\,dS=M+cN$。在纯弯 $N=0$ 时弯矩数值也与截面零点无关。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 此时 $\int z_*\kappa=Lz_*\kappa_0$、$\int A^{-1}=L/A$，由（16.3）得 $N=-Az_*\kappa_0$，且 $e_0=z_*\kappa_0+N/A=0$。比轴向自由多出的能量为 $(Lz_*\kappa_0)^2/(2L/A)=ALz_*^2\kappa_0^2/2$。若截面仍恒定而 $\int\kappa=0$，则 $\int z_*\kappa=0$，匹配给定总伸长零，不需额外轴力，也没有这项能量。在后一情形，局部 $e_0=z_*\kappa$ 仍可非零，只是总伸长恰好为零。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** $\int z_*\kappa=0+(1/2)\cdot2=1$，$\int A^{-1}=1/2+1/4=3/4$，所以 $N=-4/3$。两段应变分别为 $0+N/2=-2/3$、$1+N/4=2/3$，长度各一使它们的积分为零。弯曲项是 $\frac12(2\cdot1^2+1\cdot2^2)=3$，轴向修正为 $1/(2\cdot3/4)=2/3$，故总能量 $11/3$。也可逐段用 $\frac12 A(e_0-z_*\kappa)^2$ 相加核对这个修正项。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 由（17.3），$M(x)=q(L-x)^2/2$。代入（17.4）在 $x=L$ 得 $w(L)=q\int_0^L(L-s)^3\,ds/(2K)=qL^4/(8K)$。左端作为约束反力，使用和（17.2）同一功的号数：$F_0=M'(0)=-qL$，$m_0=-M(0)=-qL^2/2$。它们恰抵消总横载与关于左端的力矩。这里不是在左端同时指定了四项数据，而是已由夹紧解反推出两项反力。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** （17.3）给 $M(x)=m_L$ 恒定，故 $w''=m_L/K$。以夹紧值积分得 $w(x)=m_L x^2/(2K)$，右端斜率 $m_LL/K$。右端弯矩 $M(L)=m_L$ 正确，且 $-M'(L)=0=F_L$，两条自然条件都满足。这也说明只施加端力矩并不等价于把右端斜率指定为零。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** 用（17.5）及对称性，
$$
w(x)=\begin{cases}
Px^2(3t-x)/(6K),&x\le t,\\
Pt^2(3x-t)/(6K),&x\ge t.
\end{cases}
$$
两侧在 $x=t$ 有相同的位移与斜率。弯矩为左侧 $P(t-x)$ 和右侧零，所以在 $t$ 连续。$M'$ 左值 $-P$、右值零，右减左为 $P$，恰使 $M''=P\delta_t$。集中横载改变的是横向内力 $M'$，不是弯矩的函数值本身。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 合力为 $qL-qL/2-qL/2=0$；关于左端的力矩为 $qL^2/2+L(-qL/2)=0$。由右端积分，
$$
M(x)=-qL(L-x)/2+q(L-x)^2/2=-qx(L-x)/2 .
$$
左端条件也满足：$M(0)=0$、$M'(0)=-qL/2=F_0$。在所选规范下，$w(L)=\int_0^L(L-s)M(s)\,ds/K=-qL^4/(24K)$，其中 $\int_0^L s(L-s)^2\,ds=L^4/12$。这两个初值只是选定一个仿射代表；它们不参与施加载荷或端点自由变分，也不会引入额外反力。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** 从（17.3）得 $M(s)=P(2-s)$，故
$$
w(2)=P\int_0^2\frac{(2-s)^2}{K(s)}\,ds
=\frac P3\left(\frac7{K_1}+\frac1{K_2}\right).
$$
第一段的积分权重七、第二段一。若 $K_1>K_2$，本排列与交换后的位移之差为 $2P(1/K_1-1/K_2)<0$，所以把较硬的一段放在靠夹紧端的位置，会使右端挠度较小。比较只用同一根线性梁的两个理想刚度分布。

</div>


## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解 18.1。** 记 $\lambda_j=j\pi/L$。由于整半周期的 $\sin^2$ 和 $\cos^2$ 在 $[0,L]$ 上积分均为 $L/2$，
$$
\int(v'')^2=\frac{A^2L\lambda_j^4}{2},\qquad
\int(v')^2=\frac{A^2L\lambda_j^2}{2}.
$$
故 $\mathcal Q_P(v)=\frac{A^2L\lambda_j^2}{2}(K\lambda_j^2-P)$，在 $P=K\lambda_j^2$ 由正转负。因 $j$ 为正整数，$j=1$ 给最早的变号；定理 18.2 的最小化证明说明没有更早的其他形状。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解 18.2。** 简支–简支的临界值 $K\pi^2/L^2$ 是夹紧–自由的 $K\pi^2/(4L^2)$ 的四倍。分别以单位挠度系数取 $\sin(\pi x/L)$ 与 $1-\cos(\pi x/(2L))$，其右端斜率是 $-\pi/L$ 与 $\pi/(2L)$，都非零。自由端的两项自然条件限制弯矩及包含轴向功的剪力，并不预设一个几何斜率；令 $w'(L)=0$ 作为边界条件是另一种约束问题。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解 18.3。** 在周期、均值零的 $H^1$ 类中极小化，沿引理 18.1 的同一紧性证明可得归一化极小者；端点相同的条件由一致收敛保留。对任一周期测试函数减去均值，所得弱式（18.3）与原来相同，因为 $\int u=0$。内部仍是 $u''+\lambda^2u=0$，而端点分部积分给 $u'(L)=u'(0)$（测试值在两端相同且任意）。故 $u,u'$ 均周期。以 $(u,u'/\lambda)$ 表示初始数据，一个周期的推进矩阵是转角 $\lambda L$ 的正交旋转；非零初值返回要求 $\lambda L=2j\pi$，$j$ 为正整数。最低可行 $\lambda=2\pi/L$，取 $u=\sin(2\pi x/L)$ 核对。它的两端值都为零且均值为零，所以较小的两端夹紧类也达到同一最小值 $4K\pi^2/L^2$。挠度取 $v(x)=(1-\cos(2\pi x/L))/(2\pi/L)$，则两端挠度与斜率都为零。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解 18.4。** 写 $\lambda=\pi/(2L)$，则 $w'=\lambda\sin(\lambda x)$、$M=K\lambda^2\cos(\lambda x)$。在 $P=K\lambda^2$ 时，
$$
M''+Pw''=(-K\lambda^4+P\lambda^2)\cos(\lambda x)=0.
$$
在自由端 $\cos(\lambda L)=0$，所以 $M(L)=0$；又 $M'(L)=-K\lambda^3$、$P w'(L)=K\lambda^3$，第二条件也满足。只写 $M'(L)=0$ 会错误排除这个首临界形状，因为丢掉了轴力通过自由端转角引起的剪力项。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解 18.5。** $v=x^2$ 满足左端的必要约束，且 $v'=2x,v''=2$。代入商式得到 $4KL/(4L^3/3)=3K/L^2$，比实际的 $\pi^2K/(4L^2)$ 高。$M(L)=2K$ 非零，说明它不是驻值解。变分类只预设位移和斜率中的必要约束；自然条件要在极小点由一阶式导出，所以任一满足左端条件的非零试探函数都可给最小值的上界。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** 硬段在左时，$t=\arctan(1/\sqrt2)$，左、右相位分别为 $t,2t$。硬段在右时，$t=\arctan(1/\sqrt5)$，左、右相位分别为 $2t,t$。两种 $t$ 都在 $(0,\pi/4)$，所以都符合本章首根的相位范围。在硬段在左的配置，从 $\cot t=\sqrt2$ 得（19.2）左侧 $2\sqrt2$；由倍角公式 $\tan(2t)=2(1/\sqrt2)/(1-1/2)=2\sqrt2$，恰和右侧相同。对应压力约为 $1.515$；反序为约 $0.707$，两者均以题中刚度和长度选定的同一单位计。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** 刚度相同，记 $\lambda=\sqrt{P/K}$，消去（19.2）两边的 $\sqrt K$ 后为 $\cot(a\lambda)=\tan(b\lambda)$。在首根范围，$\cot(a\lambda)=\tan(\pi/2-a\lambda)$，且两角均在 $(0,\pi/2)$，正切一一对应。所以 $b\lambda=\pi/2-a\lambda$，即 $\lambda L=\pi/2$，得到 $P_1=K\pi^2/(4L^2)$，与接口选在何处无关。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** 界面处的弯矩相同且严格正，因此
$$
\frac{u'(a^-)}{u'(a^+)}
=\frac{M(a)/K_1}{M(a)/K_2}=\frac{K_2}{K_1}\ne1 .
$$
若同时强行令左右曲率相同，等弯矩要求 $(K_1-K_2)u'(a)=0$，从而曲率和弯矩都为零。这与首模态内点的正弯矩矛盾。界面要接的是 $u$ 与 $Ku'$，不能用曲率连续替代后一条件。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** 设 $\widehat u$ 是 $\widehat K$ 下归一化首斜率，$\int\widehat u^2=1$。按命题 19.1，其导数在 $(0,L)$ 几乎处处严格正（$\widehat M>0$、$\widehat K>0$）。因此
$$
P_1\le\int K(\widehat u')^2
<\int\widehat K(\widehat u')^2=\widehat P_1.
$$
中间严格由正测度集合上的正差和导数不为零给出。若 $\widehat K=cK$，对每个 $u$ 商整体乘常数 $c$，故 $\widehat P_1=cP_1$，所有归一化极小斜率与原来相同。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** 对所有斜率 $\int K(u')^2\ge K_{\min}\int(u')^2$，并用常刚度一的临界值 $\pi^2/(4L^2)$，得到
$$
\frac{\pi^2 K_{\min}}{4L^2}\le P_1\le\frac{\pi^2 K_{\max}}{4L^2}.
$$
上界是把常刚度首斜率 $\sin(\pi x/(2L))$ 放进真实变分商，其分子至多乘 $K_{\max}$。下界要证明严格时，改在真实刚度的极小者取商：正测度集合上 $K>K_{\min}$，且该极小者导数几乎处处正，故分子严格大于 $K_{\min}\int(u')^2$。上界严格则仍用上述正弦试探，其导数在内部正，而在正测度集合上 $K<K_{\max}$，所以试探值已经严格小于右界。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 在同一个物理点，新坐标为 $(x-p_x,y-p_y)$，所以新刚性场为 $b_p=b+(p_y,-p_x)$。把翘曲同时改为 $w_p=w-p_y x+p_x y$（若要零均值，再减一个常数），便有 $b_p+\nabla w_p=b+\nabla w$。加同一仿射函数也会把所有旧试探翘曲一一送到新试探翘曲，故平衡场和最小能量均不变。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** 设 $C=a^2b_0^2/(a^2+b_0^2)$。由翘曲公式，
$$
 (q_x,q_y)=\left(-\frac{2Cy}{b_0^2},\frac{2Cx}{a^2}\right).
$$
椭圆的外法向与 $(x/a^2,y/b_0^2)$ 同向，点乘的两项分别是 $-2Cxy/(a^2b_0^2)$ 与 $2Cxy/(a^2b_0^2)$，恰好抵消。若 $P=ab_0$ 固定，记 $r=a/b_0$，则 $a^2+b_0^2=P(r+r^{-1})$，所以
$$
 J=\frac{\pi P^2}{r+r^{-1}}\longrightarrow0\qquad(r\to\infty).
$$
不变的是截面积 $\pi P$；因此仅知道截面积，不能给 $J$ 一个正下界。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 写 $b+\nabla z=q+\nabla(z-w)$；平衡式 (20.3) 使交叉项为零，左侧第一个积分等于 $J+\|\nabla(z-w)\|_2^2$。另一方面，由 $\int\nabla\phi\cdot\nabla v=2\int v$，完成平方得第二个括号等于 $J-\|\nabla(v-\phi)\|_2^2$。相减得到所求。宽度为零当且仅当两误差梯度都为零；连通、零边迹蕴含 $v=\phi$，而 $z=w+\text{常数}$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 具有常梯度的 $\lambda_i$ 两两法向夹角 $120^\circ$，且梯度长为 $1/h$，所以不同指标的梯度点乘为 $-1/(2h^2)$。乘积的 Laplace 算子为
$$
 \Delta(\lambda_1\lambda_2\lambda_3)
 =2\left(\lambda_1\nabla\lambda_2\cdot\nabla\lambda_3+
          \lambda_2\nabla\lambda_1\cdot\nabla\lambda_3+
          \lambda_3\nabla\lambda_1\cdot\nabla\lambda_2\right)
 =-\frac1{h^2}.
$$
每条边都有一个重心坐标为零，给定的三次势满足零边迹；由弱唯一性，这就是截面势。标准单纯形上取 $(u,v,1-u-v)$，有 $\int_0^1\int_0^{1-u}uv(1-u-v)\,\mathrm dv\,\mathrm du=1/120$，仿射换元的 Jacobian 是 $2|\Omega|$。于是 $J=4h^2|\Omega|/60=|\Omega|h^2/15=\sqrt3\,s^4/80$。这一步只用弱边值问题，三角形的角不影响该多项式的验证。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** 令 $\phi_s(x)=s^2\phi(x/s)$；两个空间导数消去 $s^2$，故源仍是二，零边界也恰好放大。用 $J=2\int\phi$ 得 $J(s\Omega)=s^4J(\Omega)$。对嵌套截面，较小截面的 $H_0^1$ 试探函数可零延拓到较大截面，保持积分与能量，所以 (20.6) 说明较大截面的 $J$ 不小。应用圆盘公式便得 $\pi r^4/2\le J(\Omega)\le\pi R^4/2$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解 21.1。** 若 $v$ 内部紧支，$v_i=0$，故 (21.5) 给出分布方程 $-\Delta\phi=2$。借助光滑边界及分边界常迹正则性，对 $v=h_i$ 使用 Green 公式：
$$
 \int_\Omega\nabla\phi\cdot\nabla h_i-2\int_\Omega h_i
  =\int_{\Gamma_i}\partial_n\phi\,\mathrm ds .
$$
(21.5) 的左减右恰好给 $2|H_i|$。如果只让 $v\in H_0^1(\Omega)$，孔壁试探值永远全为零，边界通量不被测试；在 $\phi$ 上加任意 $\sum c_i h_i$ 都不改变这些受限方程。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解 21.2。** 代入 $\phi(a)=0$ 得
$$
 A=\frac{R_0^2-a^2}{2\log(R_0/a)}>0 .
$$
极坐标下 $q=-R\nabla\phi=(r-A/r)\mathbf e_\vartheta$，而 $b=r\mathbf e_\vartheta$。逆时针半径 $r$ 的周期是 $\int_0^{2\pi}(-A/r)r\,\mathrm d\vartheta=-2\pi A$，不依赖走哪一条同伦圆，且不为零。这里使用逆时针；若按材料内壁正向走则反号。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解 21.3。** 强最小值原理表明 $\phi$ 在内部严格大于所有边界值中的最小值。若某个 $c_j$ 为负，取具有最小值的内壁；若所有 $c_j$ 非负但其中某个为零，这个零内壁也达到了全局最小。在任一种情况下，边界点引理给该壁上 $\partial_n\phi<0$（外法向指向孔），其积分不可能等于正数 $2|H_j|$。所以所有内壁常数严格正。仅凭 Poisson 方程而不包含 (21.2)，不能排除错误的零内壁。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解 21.4。** 调和测度是 $h_1(r)=\log(r/R_0)/\log(a/R_0)$。记 $L=\log(R_0/a)$，积分其梯度平方得到 $C_{11}=2\pi/L$。由 $c_1=(R_0^2-a^2)/2$ 和 (21.4)，
$$
 J_0=J-C_{11}c_1^2
     =\frac{\pi}{2}(R_0^4-a^4)-
       \frac{\pi(R_0^2-a^2)^2}{2L}.
$$
取 $x=\epsilon/R_0$。第一个项按 $\pi R_0^4$ 归一是 $2x-3x^2+2x^3+O(x^4)$。第二项按同样因子归一是
$$
 \frac{(2x-x^2)^2}{2[-\log(1-x)]}
 =2x-3x^2+\frac43 x^3+O(x^4).
$$
于是 $J=2\pi R_0^3\epsilon+O(\epsilon^2)$，而 $J_0=(2\pi R_0/3)\epsilon^3+O(\epsilon^4)$。忽略绕孔条件主要是把一阶的刚度算成了三阶，而不只是给一阶系数添误差。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解 21.5。** 取实心截面的极小翘曲 $w_D$，限制到 $\Omega$ 后仍是允许试探，于是
$$
 J\le \int_\Omega|b+\nabla w_D|^2
   =J_D-\sum_i\int_{H_i}|b+\nabla w_D|^2.
$$
每个非空开孔上，$q_D=b+\nabla w_D$ 都不可能几乎处处为零；否则其在该孔上的分布旋度为零，却应为常数二。故至少一个被减积分严格正。另一方面 (21.4) 的修正 $d^{\mathsf T}C^{-1}d>0$ 是相对于失去单值翘曲的错误边界问题，而不是相对于实心截面；两个比较不冲突。

</div>

## 第二十二章

[返回第二十二章](22_circular_hole_airy_modes_and_uniaxial_stress.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 极坐标 Laplace 算子对 $r^m\cos(n\theta)$ 作用一次给 $(m^2-n^2)r^{m-2}\cos(n\theta)$，第二次再乘 $((m-2)^2-n^2)$。因此条件是 $m=-n,n,2-n,2+n$ 中取一个。$n\ge2$ 时四根互异，$n=1$ 时 $n$ 和 $2-n$ 都等于 $1$；其他两根分别为 $-1$ 和 $3$。遇到重复根时，另一径向基解为 $r\log r$，而不是把相同的 $r$ 写两遍。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** $\cos(2\theta)=-1$ 给最大值 $3T$，位置为 $\pi/2,3\pi/2$。$\cos(2\theta)=1$ 给最小值 $-T$，位置为 $0,\pi$。零读数要求 $\cos(2\theta)=1/2$，在一圈内得到 $\pi/6,5\pi/6,7\pi/6,11\pi/6$。最大和最小的符号不同，说明在同一拉伸下孔边有拉伸部分也有压缩部分。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 这里 $z=1/4$、$\cos(2\theta)=0$、$\sin(2\theta)=1$。三分量依次为 $3T/8,5T/8,-21T/32$。在局部正交基里，应力矩阵的迹是 $T$，两对角元的半差是 $-T/8$；将这个半差与剪切项一起代入二阶对称矩阵的特征值式，得到
$$
\sigma_\pm=\frac{T}{2}\pm\frac{\sqrt{457}}{32}T.
$$
因为剪切项不为零，原来的径向、切向并不是该矩阵的特征方向。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 远处的轴对称势取 $P r^2/2$，可再加 $B\log(r/a)$。径向应力因此为 $P+B/r^2$，孔边为零给 $B=-Pa^2$，故
$$
\Sigma_{rr}=P(1-a^2/r^2),\qquad
\Sigma_{\theta\theta}=P(1+a^2/r^2),\qquad \Sigma_{r\theta}=0.
$$
孔边切向应力恒为 $2P$。单向拉伸时另有一个二次角谐波，所以切向应力随角度变化，而不是同一个常数乘远场应力。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 无孔场就是 (22.3) 取 $z=0$ 的部分。减去后，一次项在径向、切向、剪切读数里分别为
$$
-\frac{T}{2}z(1+4\cos(2\theta)),\qquad
\frac{T}{2}z,\qquad -Tz\sin(2\theta).
$$
余下各项均与 $z^2$ 成正比，其角函数有界，故为 $O(Ta^4/r^4)$。除了一次系数恰为零的角度外，最先读到的孔扰动按 $r^{-2}$ 衰减。

</div>

## 第二十三章

[返回第二十三章](23_circular_hole_displacement_and_biaxial_response.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 首先 $U/r=1+\nu+4z-(1+\nu)z^2$。对 $V$ 求导再减去 $V/r$，线性于 $r$ 的项抵消，得到 $V'-V/r=-4(1-\nu)z-4(1+\nu)z^2$。所以
$$
U/r+(V'-V/r)/2=(1+\nu)(1+2z-3z^2).
$$
将它乘 $Q'/2$ 后，就是 $Y E_{r\theta}$；与 (23.1) 比较，恰等于 $(1+\nu)\Sigma_{r\theta}$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 此时 $Q=S\sin(2\theta)$，孔边的切向应力为 $-4S\sin(2\theta)$。最大 $4S$ 在 $\theta=3\pi/4,7\pi/4$，最小 $-4S$ 在 $\theta=\pi/4,5\pi/4$。远处纯剪切矩阵的特征值为 $S,-S$，大主方向是 $\pi/4$；它与最大值位置相差 $\pi/2$，与 (23.4) 的方向判断一致。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** $Q=Q'=0$，所以
$$
\Sigma_{rr}=P-(P+p)z,\quad
\Sigma_{\theta\theta}=P+(P+p)z,\quad \Sigma_{r\theta}=0,\qquad
u_r=\frac{(1-\nu)Pr+(1+\nu)(P+p)a^2/r}{Y},\quad u_\theta=0.
$$
当 $P=-p$，所有含 $P+p$ 的扰动项为零，整场应力为 $-p I$，位移只剩背景仿射压缩。这个均匀应力在孔壁上已经产生所需的压力牵引，所以不存在另一个校正场必须补偿的牵引缺口。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 取式 (23.3) 中正比于 $r$ 的两项，得到
$$
Y u_r^\infty=r[(1-\nu)P+(1+\nu)Q],\qquad
Y u_\theta^\infty=\tfrac12 r(1+\nu)Q'.
$$
它们是 $E_\infty x$ 在两局部基方向的读数，其中 $E_\infty$ 来自对 $\Sigma_\infty$ 用 (23.2) 的逆本构。在余下的位移中，所有径向因子是 $r^{-1}$ 或 $r^{-3}$ 的常数倍，角因子及其导数有界，所以位移差为 $O(r^{-1})$，空间梯度再少一阶，为 $O(r^{-2})$；切向求空间导数还会除以 $r$。$Q,Q'$ 和两个单位基均随角度 $2\pi$ 周期，因此实际位移在同一点已经接合，不存在绕孔产生的附加转动。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 孔内无压力，代入 (23.4) 得最大值 $3T-T/3=8T/3$，最小值 $3(T/3)-T=0$。最小值位于大主方向对应的 $\pi/6,7\pi/6$；最大值在垂直方向 $2\pi/3,5\pi/3$。这个旋转只挪动极值在圆周上的位置，不改由两个主应力算出的数值。

</div>

## 第二十四章

[返回第二十四章](24_bonded_circular_inclusion_under_bulk_loading.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** (24.2) 给 $A_i=5E/10=0.005$，$B/a^2=-5E/10=-0.005$，所以 $B=-0.02$。夹杂内的径向应力是 $2\cdot8\cdot0.005=0.08$。基体侧径向应力在 $a$ 处为 $2\cdot3\cdot0.01-2\cdot2(-0.005)=0.08$，确实连续；外侧的环向应力是 $0.06+4(-0.005)=0.04$，与内部环向应力 $0.08$ 不同。界面条件比较的是径向牵引，不包括环向正应力的这一分量。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 在 $E>0$ 下，$\kappa_i<\kappa_m$ 时，$A_i/E>1$ 且 $B>0$，核心膨胀幅度大于基体远场，基体外任一有限半径有 $\sigma_{\varphi\varphi}-\sigma_{rr}=4\mu_mB/r^2>0$。当 $\kappa_i>\kappa_m$，有 $0<A_i<E$、$B<0$，所以核心少胀，环应力相对径应力的差反号。这里说的软、硬仅比较用于这一加载的二维体积模量 $\kappa_i$，并不比较夹杂和基体的剪切模量。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 按 (24.2)，
$$
A_i\to0,\qquad B/a^2\to-E,\qquad
\sigma_{rr}(a)=\frac{2\kappa_i(\kappa_m+\mu_m)}{\kappa_i+\mu_m}E
  \longrightarrow 2(\kappa_m+\mu_m)E .
$$
核心应变趋零、界面位移趋零，但非零 $E$ 时对应的径向应力并不趋零。倍增后的刚度与相应缩小后的应变乘积仍有有限极限；这是刚性夹杂，不是取消牵引的空孔。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 两个主应变在基体外分别为 $E-B/r^2,E+B/r^2$，其迹与统一背景一样，仍为 $2E$。去迹部分的平方范数为 $2B^2/r^4$，所以能量密度多了 $2\mu_m B^2/r^4$。对 $a<r<\infty$ 积分得
$$
\Delta W_{\rm ext}
=2\pi\int_a^\infty \frac{2\mu_m B^2}{r^4}r\,dr
=\frac{2\pi\mu_m B^2}{a^2}.
$$
这只统计外部区域相对基体均匀膨胀的额外储能。夹杂里的储能变化、远场加载边界的实际作功都没包含在这个数里，不能以它代替全系统能量返算。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 可选 $(a,0)$，该点取同向单位法向 $n=(1,0)$。若外部仍为统一剪切应变 $sS$（$s\ne0$），位移连续使核心的边界值为 $sSx$，唯一的内域解就是同一仿射位移。迹为零所以两侧法向牵引的横分量分别为 $2\mu_i s$ 和 $2\mu_m s$。两者不等，已违反界面牵引连续，无须计算其余方位的应力分布。

</div>

## 第二十五章

[返回第二十五章](25_coated_circular_inclusion_and_bulk_neutrality.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $\eta=(5-1)/(1+2)=4/3$。由 (25.3) 得 $f=(5-3)(1+2)/[(3+2)(5-1)]=3/10$，所以 $a=2\sqrt{3/10}$。中性时 $U(b)/b=E$，故
$$
A_s/E=\frac{1}{1+f\eta}=\frac57,\qquad
A_c/E=\frac{1+\eta}{1+f\eta}=\frac53 .
$$
核心是幅度为 $(5/3)E$ 的纯膨胀，环壳的膨胀幅度为 $(5/7)E$ 且还伴随去迹项。两者一般都与远场不同，只有外部完全保留原来的均匀场。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 写 $\Delta=\kappa_c-\kappa_s$，从 (25.2) 减去 $\kappa_s+f\Delta$，得
$$
\kappa_{\rm eff}-[(1-f)\kappa_s+f\kappa_c]
=-\frac{f(1-f)\Delta^2}{\kappa_s+\mu_s+(1-f)\Delta}.
$$
分母为 $(1-f)\kappa_c+f\kappa_s+\mu_s>0$。因此差不正；对于有限正模量，等号恰在 $f=0,1$ 或 $\kappa_c=\kappa_s$ 时成立。一般情况下简单的算术平均高估外缘径向模量，因为环壳还可以通过一部分去迹应变调整界面。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 由第一式移项得到
$$
\frac{\kappa_s-\kappa_{\rm eff}}{\kappa_{\rm eff}+\mu_s}
=f\,\frac{\kappa_s-\kappa_c}{\kappa_c+\mu_s}.
$$
因此在两层材料参数都相同时，每套一层就是把同一个变换坐标乘其面积比，两次合计乘 $f_1f_2$。若三个半径分别为 $a,b,d$，该乘积就是 $(a^2/b^2)(b^2/d^2)=a^2/d^2$。变换坐标在正模量域内可逆，因此最终有效模量相同。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 若 $\kappa_c=\kappa_s=\kappa_m$，有 $\eta=0$，所以任意 $f$ 都给 $\kappa_{\rm eff}=\kappa_m$，无须调整半径比例。一般剪切不随这个匹配自动成立。例如取核心与环壳的剪切模量彼此相同、但与基体不同，这个核壳实际上是一块均匀圆夹杂；上一章的去迹加载已经给出不可能中性的牵引矛盾。等双轴中性和一般载荷中性不是同一个命题。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 先计算
$$
\eta=\frac{\kappa_s-\kappa_{\rm eff}}{f(\kappa_{\rm eff}+\mu_s)},\qquad
\kappa_c=\frac{\kappa_s-\mu_s\eta}{1+\eta}.
$$
数据若确来自正的球盘参数，必有 $\eta>-1$ 且分子为正，反解唯一。若 $f$ 未知，例如固定 $\kappa_s=5,\mu_s=2,\kappa_{\rm eff}=3$，则需要 $f\eta=2/5$。取 $f=3/10$ 得 $\eta=4/3,\kappa_c=1$；改取 $f=1/2$ 得 $\eta=4/5,\kappa_c=17/9$。两组均符合范围且产生同一径向模量，说明单项测量并未辨识核的模量及尺寸。

</div>

## 第二十六章

[返回第二十六章](26_circular_inclusion_in_plane_shear_and_m2_modes.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 当 $\kappa=\mu$，有 $h=\mu/2$，表中位移向量为 $(0,-3/2)$，而 $R=0,T=-3\mu$（在 $\rho=1$，其余半径带 $\rho^2$）。径向位移确实为零，但切向位移 $\rho^3$ 模式非零，剪应力也非零，所以它仍是一个独立正则解。若先强令 $A=1$ 才求 $B$，反而会在这里误删原有的模式。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** $\chi=2/5$、$h=6/5$，共同分母为 $5(1+2/5)+6/5=41/5$，所以
$$
C/E=20/41,\qquad F/E=-30/41,\qquad G/E=9/41.
$$
在外侧 $\rho=1$，径向位移幅度除以 $aE$ 是 $1+F/E+G/E=1-30/41+9/41=20/41$，确与核心幅度 $C/E$ 匹配。两个负幂项在这个快照中不是彼此抵消为零，夹杂确实改变了外场。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 分母趋于 $h>0$，故 $C/E\to2M/h$、$F/E\to2M/h$，且 $G/E\to-1$。匹配后的外侧径向牵引系数是 $2ME-hF$，切向系数是它的负数，两者都趋零。$F$、$G$ 的极限一般不是零，外层仍要保留修正才能让两种牵引在圆周上同时消失。这个不承剪切的材料只在极限意义下达到，不能将 $\mu_i=0$ 当作正定性定理的普通输入。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 非零均匀膨胀下，第二十四章给的外部修正为零当且仅当 $\kappa_i=\kappa_m$。非零纯剪切下，从 (26.4) 有 $F=G=0$ 当且仅当 $\mu_i=\mu_m$；若 $F\ne0$，两个不同径向幂不可能在整个外区互相抵消。故两种加载都中性恰需要两个独立模量都与基体相同。这些判据都与半径无关，$a$ 只为外部修正的距离依赖设置尺度。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 两式的径向振幅都含相同的前因子 $a$，比值是
$$
\frac{G\rho^{-3}}{F\rho^{-1}}=-\frac{1-\chi}{2\rho^2}.
$$
因为 $0<\chi<1$，在 $\rho=2$ 时比值的绝对值是 $(1-\chi)/8<1/8$。这说明距离较远时高阶修正确实较小，但在界面匹配时它的牵引作用仍须保留。

</div>

## 第二十七章

[返回第二十七章](27_coated_antiplane_modes_neutrality_and_radial_screening.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** $\eta=(4-1)/(4+1)=3/5$。一阶中性给 $f=[(4-2)/(4+2)]/(3/5)=5/9$。二阶的 $\eta f^2=5/27$，故 $\mu_2=4(1-5/27)/(1+5/27)=11/4$；外场系数由 (27.2) 成为 $(2-11/4)/(2+11/4)=-3/19$。二阶修正非零，不能用一阶的结果替代。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 由 (27.3)，有效模量差为 $O(f^n)$；若 $\eta=0$，它恒为零而非仅仅渐近变小。对于外缘幅度 $W$，牵引幅度差等于 $(n/b)(\mu_n-\mu_s)W$，所以绝对差为 $O(nf^n)|W|/b$，多一个随阶数线性增长的因子。因 $f<1$ 固定，二者都趋零；这是对**差值**的结论，并不意味着均匀壳材料本身的 $n\mu_s W/b$ 也趋零。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 由 (27.2) 等价得到
$$
\frac{\mu_s-\mu_n}{\mu_s+\mu_n}
=f^n\frac{\mu_s-\mu_c}{\mu_s+\mu_c}.
$$
用同一壳材料包两次，就是在同一个变换坐标中先乘 $f_1^n$、再乘 $f_2^n$，合计乘 $(f_1f_2)^n$。只要取正模量，该变换坐标可逆；两次和一次的外缘响应标量必相同。这个推导固定了阶数 $n$，没有把其它阶的有效模量混作核心输入。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** $x_1=r\cos\varphi$、$x_2=r\sin\varphi$ 同属 $n=1$；由于圆对称，正弦和余弦解有完全相同的 $Q/(E b^2)$。只要这个系数为零，它对二者的任意线性组合也为零。反观 $x_1^2-x_2^2=r^2\cos2\varphi$ 属 $n=2$，需使用 $\eta f^2$ 而不是 $\eta f$；对于非平凡壳，定理 27.2 甚至明确排除了同时中性。共同朝向的线性叠加与不同空间次数的平衡，是两回事。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 记 (27.4) 右边为 $z\in(0,1)$。则 $f_n=z^{1/n}$，故 $f_1=z<f_2=\sqrt z$，并且 $a_n=b\sqrt{f_n}=b e^{\log z/(2n)}$。展开指数即得
$$
b-a_n=-\frac{b\log z}{2n}+O(n^{-2}).
$$
虽然待调的模量差在各阶相同，高阶角模对距离更敏感；要维持同一 $f_n^n=z$，壳就得随阶数升高而变薄。

</div>

## 第二十八章

[返回第二十八章习题](28_rayleigh_surface_wave_secular_equation_and_unique_speed.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1 解。** 取 $u=a e^{i(\xi\cdot X-\omega t)}$，其中 $X$ 现在表示平面的坐标向量。式 (28.1) 化为
$$
  \rho\omega^2 a=\mu|\xi|^2 a+(\lambda+\mu)\xi(\xi\cdot a).
$$
若 $a$ 平行 $\xi$，第二项和第一项合成 $(\lambda+2\mu)|\xi|^2a$；若 $a$ 垂直，则第二项为零。所以两种 $\omega/|\xi|$ 分别为 $c_P,c_S$。用这两个方向可分解任意位移振幅。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2 解。** 纵势的散度为 $\Delta\phi=k^2(p^2-1)\phi=-k^2\eta x\phi$；横势对散度无贡献。另有
$$
 u_{y,y}=k^2[p^2 A e^{-kpy}+i q B e^{-kqy}]e^{i(kX-\omega t)}.
$$
在 $y=0$ 代入法向应力，再除共同因子 $\mu k^2 e^{i(kX-\omega t)}$，得到 $(2p^2-(\lambda/\mu)\eta x)A+2iq B$。因 $p^2=1-\eta x$、$\eta(\lambda/\mu+2)=1$，第一系数化为 $2-x$，与第二行一致。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3 解。** $x=0$ 时 $p=q=1$，第一行给 $B=iA$。回代两分量，$u_X$ 的系数是 $ikA-kB=0$，$u_y$ 的系数是 $-kA-ikB=0$；二者还有同一个深度指数。因此这并不是一支振幅非零的波。正根的论证本就取 $0<x<1$，不能把两指数合并后的零位移算入。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4 解。** 当 $\eta=1/3$，
$$
 P_\eta(x)=x^3-8x^2+\frac{56}{3}x-\frac{32}{3}.
$$
代入求得 $P_\eta(4/5)=-128/375$、$P_\eta(9/10)=1147/3000$。由唯一根和连续性，$4/5<x<9/10$，故 $\sqrt{4/5}<c/c_S<\sqrt{9/10}$。这里只给可手算的界，不把夹逼点当实际波速。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5 解。** 固定 $c_S$ 时，提高 $c_P$ 会减小 $\eta=c_S^2/c_P^2$。定理 28.1 给 $x$ 随 $\eta$ 严格下降，所以此时 $x$ 提高，$c=c_S\sqrt x$ 也提高。若两种体波速度同时变，比例变化只是一个因素，还要计入 $c_S$ 本身，不能沿用这个单参数结论。

</div>

## 第二十九章

[返回第二十九章习题](29_rayleigh_wave_polarization_and_depth_reversal.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1 解。** 表面的切向半轴 $kA x/2$，法向半轴 $kA p x/(2-x)$。其比值为 $2p/(2-x)$；平方是 $4p^2/(2-x)^2=p/q$，取正根。由于 $0<x<1$、$0<\eta<1$，有 $p^2=1-\eta x>1-x=q^2$，故比大于一，没有正频圆形表面轨迹。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2 解。** 波长 $2\pi/k$ 翻倍使 $k$ 减半，而固定材料时无量纲速度根 $x$ 及 $p,q$ 不变。由 (29.4)，$y_*$ 翻倍。表面半轴的共同尺度可能随幅度约定改变，但两者的比值只由 $p/q$ 决定，故不变。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3 解。** 提出 $e^{-kqy}$ 后，$H$ 趋于系数 $-(2-x)/2$，$V$ 趋于 $2p/(2-x)$；这里说的是提出指数后的系数。故正半轴比趋
$$
      \frac{2p/(2-x)}{(2-x)/2}
       =\frac{4p}{(2-x)^2}=\frac1q.
$$
两个慢项都来自横势 $\chi$；纵势的指数 $kp$ 更大，在这个比值的极限中消失。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4 解。** $x=3/4$ 给 $q=1/2$。由 $4pq=(2-x)^2$ 得 $p=25/32$，故
$$
      \eta=\frac{1-p^2}{x}=\frac{133}{256}.
$$
表面半轴比 $\sqrt{p/q}=5/4$。且 $p-q=9/32$、$2/(2-x)=8/5$，所以 $k y_*=(32/9)\log(8/5)$。这些都是给定半平面模型内的无量纲关系。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5 解。** 由 (29.2)，两个乘积之差是
$$
 U_X\dot U_y-U_y\dot U_X
    =-(kA)^2 H(y)V(y)\,\omega(\sin^2\omega t+\cos^2\omega t).
$$
乘一半、积一周期 $2\pi/\omega$，有向面积为 $-\pi(kA)^2 H(y)V(y)$。由于 $V>0$，符号由 $-H$ 决定：浅侧为负，深侧为正，中间为零。这份符号依赖所规定的 $X,y$ 轴方向；换坐标朝向会同时给两个符号取反，但翻转本身不变。

</div>

## 第三十章

[回到本章习题](30_thermoelastic_isothermal_adiabatic_stiffness_and_reciprocity.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

$\Delta E=T_0b^2/c_e=1$，故 $E_S=11$。固定应力下 $c_\sigma=4+4/10=22/5$，热膨胀系数为 $b/E_T=1/5$。两项比例分别为 $11/10$ 和 $(22/5)/4=11/10$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

等熵要求 $0=ds=b\,de+(c_e/T_0)d\theta$，所以 $d\theta=-(T_0b/c_e)de>0$。等熵应力与等温应力的增量之差为 $-b\,d\theta=(T_0b^2/c_e)de<0$，即同样压缩下等熵应力增量更负。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

$\mathsf C_S=\begin{pmatrix}9/4&-1/2\\-1/2&7\end{pmatrix}$；$b^{\mathsf T}\mathsf C_T^{-1}b=1/2+4/6=7/6$，故 $c_\sigma=31/6$。$\det\mathsf C_S=31/2$、$\det\mathsf C_T=12$，所以两个倍率恰为 $31/24$。方向 $v=(2,1)^{\mathsf T}$ 与 $b$ 正交，沿它的刚度二次型保持不变。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

任意 $v$ 的增加量为 $(T_0/c_\varepsilon)(b^{\mathsf T}v)^2$。因前因子严格正，方向刚度不变当且仅当 $b^{\mathsf T}v=0$。两矩阵完全相等当且仅当这个平方对所有 $v$ 为零，等价于 $b=0$；若 $b\ne0$，至少沿 $b$ 会严格增加。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

由 $\sigma=\partial_e\psi$、$s=-\partial_\theta\psi$，光滑自由能的混合偏导可交换，故 $(\partial_\theta\sigma)_e=-(\partial_e s)_\theta$。若前者测为 $-3$，后者应为 $+3$；给出的两个同号的非零系数不能同时来自这套自由能约定。

</div>

## 第三十一章

[回到本章习题](31_thermoelastic_diffusive_modulus_and_acoustic_modes.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

峰频是 $Dk^2=2\cdot3^2=18$。在 $\omega=Dk^2$ 时，(31.2) 的实部增量和虚部都是 $\Delta E/2=1/2$，所以 $E^*=10.5+0.5i$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

固定 $\omega>0$ 令 $k\to0$，则 $Dk^2/\omega\to0$，模量趋于 $E_S$；再令 $\omega\downarrow0$ 保持这一值。固定 $k\ne0$ 先令 $\omega\downarrow0$，模量趋于 $E_T$；随后 $k\to0$ 保持 $E_T$。前者是扩散时间 $1/(Dk^2)$ 先变得远长于振动时间，热难以及时重新分布；后者是振动时间先变得远长于扩散时间，热先均匀化。式 (31.2) 在两个参数都严格为零处不能用比值直接定义。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

取温度幅值的模平方：
$$
        |\widehat\theta|^2=\frac{T_0^2b^2}{c_e^2}
          \frac{\omega^2}{(Dk^2)^2+\omega^2}|\widehat e|^2.
$$
乘 $\kappa k^2/(2T_0)$ 后，利用 $\kappa=c_eD$、$\Delta E=T_0b^2/c_e$，结果是
$$
    \frac{\omega}{2}
           \frac{\Delta E\,Dk^2\omega}{(Dk^2)^2+\omega^2}|\widehat e|^2,
$$
即 (31.3)。只出现 $b^2$ 而不是 $b$；耦合符号会改变温度起伏的符号，不改变耗散的非负性。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

$b=0$ 时 (31.4) 分解成 $(\lambda+Dk^2)(\rho_m\lambda^2+E_Tk^2)=0$，故热指数为 $-Dk^2$，弹性指数为 $\pm i|k|\sqrt{E_T/\rho_m}$。热模式可让温度衰减而位移为零；弹性模式的位移振荡而温度为零，因为两个方程已经分离。在给定的观测量中看不见某个模式，并不等于它已从整体系统中消失。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

除以 $\rho_m$ 并写 $\lambda=kz$ 后得到
$$
               z^3+c_S^2 z+kD(z^2+c_T^2)=0 .
$$
零阶简单根为 $z_0=0,\pm i c_S$。隐函数微分给
$$
            z'(0)=-\frac{D(z_0^2+c_T^2)}{3z_0^2+c_S^2}.
$$
因此热指数为 $-D(c_T^2/c_S^2)k^2+O(k^3)$，两条声学指数为
$$
   \lambda_\pm(k)=\pm ic_S k-
               \frac{D(c_S^2-c_T^2)}{2c_S^2}k^2+O(k^3).
$$
在这个长波极限，主传播速度是等熵速度，热传导在下一阶给出衰减；若 $b=0$，$c_S=c_T$，这对声学根的耗散项相应消失。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1　解。** Hessian 为 $\operatorname{diag}(\kappa,0)$，迹为 $\kappa$。能量密度为 $D[(1-\nu)\kappa^2+\nu\kappa^2]/2=D\kappa^2/2$。因此 $\mathsf M_{xx}=D\kappa$、$\mathsf M_{yy}=D\nu\kappa$、$\mathsf M_{xy}=0$。在 $\nu\ne0$ 且 $\kappa\ne0$ 时，维持 $y$ 曲率为零所对应的 $y$ 向弯矩仍非零，是本构中的迹项造成的。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2　解。** 有
$$
 \nabla^2w=\begin{pmatrix}0&\gamma\\\gamma&0\end{pmatrix},\qquad
 \mathsf M=D(1-\nu)\nabla^2w .
$$
迹为零而 Frobenius 模平方为 $2\gamma^2$，故能量密度为 $D(1-\nu)\gamma^2$。两个主方向为 $(1,1)/\sqrt2,(1,-1)/\sqrt2$，曲率分别为 $\gamma,-\gamma$，所以坐标轴上都没有曲率不代表板面不弯。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3　解。** 径向函数的 Hessian 在径向和切向的分量分别为 $w''(r)$ 与 $w'(r)/r$。边上 $n$ 为径向，故简支要求 $w(R)=0$ 与
$$
 \mathsf M_{nn}(R)=D\big[w''(R)+\nu w'(R)/R\big]=0 .
$$
Laplace 则包含 $w''(R)+w'(R)/R$，条件不同。若已满足弯矩条件，则 $\Delta w(R)=(1-\nu)w'(R)/R$；物理参数下仅当 $w'(R)=0$ 才额外为零。即使沿圆周的函数迹恒零，切向的 Hessian 分量也未必为零。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4　解。** 对每个仿射试验函数，Hessian 为零。因此自由板的弱式要求 $\int_\Omega q=0$、$\int_\Omega x q=0$、$\int_\Omega y q=0$。若有仿射函数 $v$ 使 $\int qv\ne0$，沿 $w+s v$ 改变位移时弯曲能不变，总势能的载荷项变化为 $-s\int qv$。选取合适符号并令 $|s|\to\infty$，总势能无下界。没有外加支撑或边缘载荷时，不能通过给位移随便指定一个常数来弥补整体失衡。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5　解。** 令矩形为 $(0,L)\times(0,W)$。由 32.2，矩阵只有非零的两个混合分量，记其值为 $M_0=D(1-\nu)\gamma$。所以每条直边内部的 $\mathsf M_{nn}=0$，$\operatorname{div}\mathsf M=0$，且 $\mathsf M_{nt}$ 在单条边上为常数，从而 $Q_n=0$。但对光滑试验函数有
$$
 \int_\Omega\mathsf M:\nabla^2v
 =2M_0\int_0^L\int_0^W v_{xy}\,dy\,dx
 =2M_0[v(L,W)-v(L,0)-v(0,W)+v(0,0)] .
$$
差出的正是切向分部积分在各直边的端点项，四个角上的载荷不能只靠边内部的零条件消掉。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1　解。** 唯一非零的载荷系数是 $q_{23}=Q$，故 $w=Qe_{23}/(D\lambda_{23}^2)$，其中 $\lambda_{23}=(2\pi/L)^2+(3\pi/W)^2$。弯曲能等于
$$
 \tfrac12 a(w,w)=\frac{Q^2}{2D\lambda_{23}^2}.
$$
正弦在四边为零，而 $\Delta w=-\lambda_{23}w$，因此四边的 $w$ 和 $\Delta w$ 都为零，满足矩形直边简支条件。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2　解。** $e_{mn}(p)=2\sin(m\pi/2)\sin(n\pi/2)/\sqrt{LW}$，任一索引为偶数时系数为零，两个索引都为奇数时其平方恰为 $4/(LW)$。把场点也取在中心，由 (33.1) 得
$$
 w(p)=\frac{4F}{D LW}
 \sum_{\substack{m,n\ge1\\m,n\text{ 均为奇数}}}
 \frac1{[(m\pi/L)^2+(n\pi/W)^2]^2}.
$$
所以 $w(p)/F$（$F\ne0$）由正项组成；挠度符号跟随载荷符号，而不是随不同奇数模态交替。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3　解。** 令 $f=\log(r/\ell)$，取测试函数 $\varphi$。在去除 $\epsilon$ 小圆的区域里 $\Delta f=0$，Green 公式给内边界项 $\int_{r=\epsilon}(f\partial_n\varphi-\varphi\partial_n f)ds$，这里区域的外法向指向圆心，因此 $\partial_n f=-1/\epsilon$。第一项绝对值为 $O(\epsilon|\log\epsilon|)$，第二项为 $\int_0^{2\pi}\varphi(p+\epsilon(\cos\theta,\sin\theta))d\theta\to2\pi\varphi(p)$，即 $\Delta f=2\pi\delta_p$。换成 $r^2\log(r/\ell)$ 后，两项因为函数值为 $O(\epsilon^2|\log\epsilon|)$、法向导数为 $O(\epsilon|\log\epsilon|)$ 而都消失，第一次 Laplace 只留下局部可积的经典公式。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4　解。** 新位置为 $sp$，长度为 $sL,sW$。归一化使新模态 $\tilde e_{mn}(sx)=s^{-1}e_{mn}(x)$，新本征值 $\tilde\lambda_{mn}=s^{-2}\lambda_{mn}$。在 Green 级数中分子乘 $s^{-2}$，分母乘 $s^{-4}$，所以 $\tilde w(sp)=s^2 w(p)$，其实对所有相应场点都有 $\tilde w(sx)=s^2 w(x)$。这里固定的是总点载荷，不是每单位面积的载荷密度。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5　解。** 记 $G_p,G_q$ 分别为单位点荷载的弱解。由定义 $a(G_p,G_q)=G_q(p)$、$a(G_q,G_p)=G_p(q)$，而左侧由双线性型对称性相等，故 $G_p(q)=G_q(p)$。再取同一点，$G_p(p)=a(G_p,G_p)>0$：点荷载泛函非零，故其解非零；刚度对该空间的非零位移为正。对于总荷载 $F$，位移为 $F G_p$，所以 $F w(p)=F^2 G_p(p)>0$。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解。** 各向同性刚度为 $C_{ij\ell m}=\lambda\delta_{ij}\delta_{\ell m}+\mu(\delta_{i\ell}\delta_{jm}+\delta_{im}\delta_{j\ell})$。与 $n_jn_m$ 缩并得 $A(n)=\mu I+(\lambda+\mu)nn^{\mathsf T}$。沿 $n$ 的本征值为 $\lambda+2\mu$，垂直于 $n$ 的本征值为 $\mu$，因而 $v_L=\sqrt{(\lambda+2\mu)/\rho}$、$v_T=\sqrt{\mu/\rho}$。两支相速分别不随方向变，频率梯度为 $v_L n$、$v_T n$。即使横波特征值为重根，也可把任意横向极化直接代入 (34.3) 的能流比，得到相同的 $v_T n$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解。** 令 $\varphi=k\cdot x-\omega t$。由于 $u_t=\omega p\sin\varphi$，动能密度为 $\rho\omega^2|p|^2\sin^2\varphi/2$。应变为 $-\operatorname{sym}(p\otimes k)\sin\varphi$。小对称性使应变能为 $(p^{\mathsf T}B(k)p)\sin^2\varphi/2$，而本征方程令 $p^{\mathsf T}B(k)p=\rho\omega^2|p|^2$，故同一个表达式也等于势能密度。取周期平均才把 $\sin^2$ 换成 $1/2$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解。** $\omega=\sqrt5$，$|k|=\sqrt2$，故 $v=\sqrt{5/2}$。群速为 $(4,0,1)/\sqrt5$，其方向不是 $(1,0,1)$，但与 $n=(1,0,1)/\sqrt2$ 内积为 $5/\sqrt{10}=\sqrt{5/2}$。若 $c_{66}=c_{44}$，频率是 $x_1x_3$ 平面内的固定速度乘 $|k|$；群速在该平面里沿 $k$，偏折消失。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解。** 记 $n'=n'(0)$，于是 $n\cdot n'=0$、$v'=\nabla_{S^2}v\cdot n'$，且
$$
\gamma'(0)=\frac{n'}v-\frac{v'}{v^2}n.
$$
与 $v_g=vn+\nabla_{S^2}v$ 取内积, 得 $\nabla_{S^2}v\cdot n'/v-v'/v=0$。群速径向分量为非零的 $v$，所以它给出法向；恰在 $\nabla_{S^2}v=0$ 时法向沿径向。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解。** 三个本征值都是 $\rho\omega_a^2$，故 $\rho\sum_a\omega_a^2=\operatorname{tr}B(k)$。对 $k$ 微分后除以 $2\rho$ 即得所求。第 $j$ 个分量为
$$
  \frac1{2\rho}\partial_{k_j}\left(\sum_{i,\ell,m}C_{i\ell im}k_\ell k_m\right)
     =\frac1{\rho}\sum_{i,m}C_{ijim}k_m ;
$$
大对称性给 $C_{i\ell ij}=C_{ij i\ell}$，使两项相等。这是全部模式共同满足的关系，而不是说每个模式的能流都沿这个缩并后的方向。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解。** 对 $n=(1,1,0)/\sqrt2$，对角部分在 $x_1x_2$ 平面上为 $(c+\eta/2)I$，秩一项沿 $n$ 增加 $\xi$。于是 $(1,1,0)/\sqrt2$ 的本征值为 $c+\eta/2+\xi$，$(1,-1,0)/\sqrt2$ 为 $c+\eta/2$，$(0,0,1)$ 为 $c$。最后一条是面外横向极化，独立于平面内的刚度改变量。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解。** $\eta=3,\ \xi=5$，故 $\lambda_T=2+3/3=3$，公共相速为 $\sqrt3$。两条特征值分支分别是 $3\pm\sqrt2|t|+O(t^2)$。对平方根在 $3$ 处展开，得到 $v_\pm=\sqrt3\pm\sqrt2|t|/(2\sqrt3)+O(t^2)$，所以相速裂隙是 $\sqrt{2/3}|t|+O(t^2)$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解。** 面内块减 $cI$ 后，其对角元为 $(a-c)n_1^2,(a-c)n_2^2$，非对角元为 $\xi n_1n_2$。行列式为 $n_1^2n_2^2\eta(\eta+2\xi)\ne0$，所以面外模态 $c$ 不在面内谱上。面内块的非对角元非零，所以自身没有重根。若 $\eta=0$，矩阵是 $cI+\xi nn^{\mathsf T}$，面内极化 $(-n_2,n_1,0)$ 与 $n$ 垂直，其刚度等于 $c$，与面外极化重合。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解。** $\eta=3,\xi=5,a-c=8$。由二维块减去 $cI$ 的两个特征值之积，在近 $a$ 的一项保持非零时可写
$$
  \lambda_{\rm in}-c=\frac{3(3+10)}8 t^2+O(t^4)
                    =\frac{39}{8}t^2+O(t^4).
$$
因此小非零 $t$ 时面内横波的特征值和相速都较大。面外值始终恰是 $c=2$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解。** 令 $Av=dv$。前两个分量中 $D-dI$ 都为零，因 $\xi n_1\ne0$，得到 $n^{\mathsf T}v=0$。第三个对角元不同于 $d$，所以 $v_3=0$。仅剩 $n_1v_1+n_2v_2=0$，所有特征向量是 $(n_2,-n_1,0)$ 的倍数。对应空间一维，矩阵实对称，故重数为一。对角部分出现两次的值没有在原矩阵留下重根。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

柱面弯曲将 Hessian 与 Laplace 的二次项都约成 $w_{xx}^2$。对作用量的被积式 $\tfrac12m w_t^2-\tfrac12D w_{xx}^2-\tfrac12N w_x^2+p w$ 变分，分别分部积分一次（时间）、两次（弯曲）、一次（张力），给 $-m w_{tt}-D w_{xxxx}+N w_{xx}+p=0$。所以弯曲与张力分别产生四次、二次的波数因子。由 (36.3)，$(N+2Dk^2)/(N+Dk^2)=3/2$ 等价于 $Dk^2=N$，故 $k=\sqrt{N/D}$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

记 $\varphi=kx-\omega t$。有 $w_t=A\omega\sin\varphi,\ w_{xxx}=A k^3\sin\varphi,\ w_{tx}=A\omega k\cos\varphi,\ w_{xx}=-A k^2\cos\varphi$。两项功率 $D w_tw_{xxx}$、$-D w_{tx}w_{xx}$ 都平均为 $DA^2\omega k^3/2$，总功率是其和。只保留一项时，除以 $\overline e=m\omega^2 A^2/2$ 得 $Dk^3/(m\omega)=\sqrt{D/m}\,k=c_p$，只是真实群速度的一半。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

用 $p_0=\pi^2/a^2$，三个 $s$ 值依次为 $2p_0,5p_0,5p_0$，所以第一个 $\omega^2$ 是 $(4Dp_0^2+2Np_0)/m$，其余两个是 $(25Dp_0^2+5Np_0)/m$。正整数平方和在 $2$ 后的最小值是 $5$，只由 $(1,2),(2,1)$ 取得，故这组频率重数恰为二。更高时不同的数对（不只互换）也可能同平方和，例如 $1^2+7^2=5^2+5^2$，而 $n=j$ 的转置并不增加重数。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

$D>0$ 时 $s(W)=(\sqrt{N^2+4DmW^2}-N)/(2D)$。若 $N>0$，定义 $\zeta=4DmW^2/N^2$。当 $\zeta\ll1$，展开 $\sqrt{1+\zeta}-1=\zeta/2+O(\zeta^2)$，得 $s\sim mW^2/N$；当 $\zeta\gg1$，主根号为 $2\sqrt{Dm}\,W$，得 $s\sim\sqrt{m/D}\,W$。$N=0$ 时第二个式子精确。格距 $\delta$ 所给的误差还要求 $\sqrt s\gg\delta$ 才能由此估计模态数的近似幂律。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

载荷与一个正弦乘积同向，其他模态的零初值保持零。记 $w=u(t)\sin(n\pi x/a)\sin(j\pi y/b)$，时间系数满足 $u''+\omega_{nj}^2 u=(P/m)\cos(\Omega t)$，且初值及初速度为零。当 $\Omega\ne\omega_{nj}$，
$$
 u(t)=\frac{P}{m}\frac{\cos(\Omega t)-\cos(\omega_{nj}t)}{\omega_{nj}^2-\Omega^2}.
$$
在正共振频率处取极限得 $P t\sin(\omega_{nj}t)/(2m\omega_{nj})$。若 $\Omega=0$，突然施加的恒载则使位移绕静态系数 $P/(m\omega_{nj}^2)$ 作有界振荡；没有阻尼时不会自己停在静态解上。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

作用量是 $\int\frac12[mw_t^2+J\vartheta_t^2-D\vartheta_x^2-S(w_x-\vartheta)^2]\,dx\,dt$。对 $w$ 变分，用 $-S(w_x-\vartheta)\delta w_x$ 分部积分，得 $-mw_{tt}+S(w_x-\vartheta)_x=0$；对 $\vartheta$ 则从同一剪切项得到 $+S(w_x-\vartheta)\delta\vartheta$，加弯曲与惯量项即为 (37.2)。令空间均匀，$w''=0$ 所以 $w=w_0+v_0 t$，而 $\vartheta''+(S/J)\vartheta=0$，故 $\vartheta=\vartheta_0\cos(\Omega_0 t)+r_0\sin(\Omega_0t)/\Omega_0$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

取任意 $W\ne0$ 及 $\Theta=ikW$。剪切能为零，刚度二次型为 $Dk^4|W|^2$；质量二次型是 $(m+Jk^2)|W|^2$。小本征值是所有非零向量此比值的最小值，所以
$$
 \lambda_-\le\frac{D k^4}{m+Jk^2}<\frac{Dk^4}{m}
$$
对 $k\ne0$ 成立。末项是无张力经典薄板频率平方；小波数两者领先项相同，但保留转动惯量与剪切后频率严格更低。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

在 $a_s=a_b=a$ 时，
$$
 \lambda_\pm=a k^2+\tfrac12\Omega_0^2
              \ \pm\tfrac12\sqrt{\Omega_0^4+4a\Omega_0^2k^2}.
$$
正负两支总不同；其展开是 $a k^2\pm\Omega_0\sqrt a\,|k|+\Omega_0^2/2+O(1/|k|)$。所以除以 $k^2$ 得同一极限，相速度也趋同，但平方频率的分裂仍为 $|k|$ 级。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

对 $a(t)=R+c_*t$ 右段导数为 $j(a,t)-a'e(a,t)$，对 $b(t)=-R-c_*t$ 左段导数为 $-j(b,t)+b'e(b,t)$。它们分别因 $j\le c_*e$、$-j\le c_*e$ 而非正。初始各段能量为零，能量密度因正参数非负，故演化后仍在各自外域恒零；移动边界的 $-c_*e$ 是关键，单靠全线总能量守恒不能约束支撑。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

记 $u=(W,\Theta)^\top$、$M=\operatorname{diag}(m,J)$。对简单分支 $Hu=\omega^2 M u$ 求导，再用同一个本征方程消掉 $u'$，得 $2\omega\omega'=(u^*H'u)/(u^*Mu)$。正弦平均的能量为
$$
 \overline e=\tfrac14(\omega^2 u^* M u+u^* H u)=\tfrac12\omega^2 u^* M u .
$$
把振幅 $v=-i\omega W,\ r=-i\omega\Theta,\ \gamma=ikW-\Theta,\ \chi=ik\Theta$ 代 (37.5)，用两个实场乘积的平均是复幅相乘取实部的一半，得 $\overline j=\omega\,u^*H'u/4$。两式相除恰为 $\omega'$。因为逐时刻 $|j|\le c_* e$，周期平均仍给 $|\omega'|\le c_*$。这不要求选定振型的任意整体相位。

</div>

## 第三十八章

[返回第三十八章](38_free_plate_edge_wave_and_poisson_loss_of_localization.md#习题)

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

$M_{nn}=M_{yy}=D(w_{yy}+\nu w_{xx})$，$M_{nt}=-D(1-\nu)w_{xy}$。又 $(\operatorname{div}\mathsf M)\cdot n=-D\partial_y\Delta w$，故
$$
 Q_n=-D\partial_y\Delta w-D(1-\nu)\partial_x w_{xy}
     =-D[w_{yyy}+(2-\nu)w_{xxy}].
$$
两个自由边条件分别消去 $D\kappa^2$ 与 $-D\kappa^3$ 的非零倍数，并以 $w_{xx}=-k^2w$，得到 $F''-\nu F=0$ 与 $F'''-(2-\nu)F'=0$。体方程除以 $D\kappa^4$ 后为 $[(\partial_\xi^2-1)^2-s^2]F=0$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

此时 $a=2/3$，$6a^2-4a=0$、$a^4-4a^3=-80/81$。唯一正根是 $z_0=\sqrt{80}/9$，故 $s_0=(80/81)^{1/4}$，略小于 $1$。在 $0<s<1$ 两个被平方的项非负，所以相等与平方后相等完全等价；不需要给其中一个添负号。负根 $z=-\sqrt{80}/9$ 不可能是 $s^2$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

$s=1$ 的特征方程给 $\pm\sqrt2$ 和重复根 $0$。衰减解只能是 $c e^{-\sqrt2\xi}$，其 $\nu=0$ 时的弯矩正比于 $2c$，故 $c=0$。若允许不衰减的项，零根给常数和线性项：弯矩仍消去指数，剪力令线性项的斜率为零，但常数横向振幅可以保留。这是阈值波而非局域波。$s>1$ 时零根代替为一对纯虚根，惟一衰减项仍是快指数，弯矩系数 $a+s>0$ 排除它；纯虚根的振荡不算衰减。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

由 $Au+Bv=0,\ u+v=1$，且 $A-B=2s_0>0$，得
$$
  u=-\frac{B}{2s_0},\qquad v=\frac{A}{2s_0}.
$$
若 $B<0$，二者均为正；若 $B>0$，快项系数反而为负。无论两项相加还是部分抵消，都有 $\alpha>\beta$ 且 $v\ne0$，所以深处总由 $\beta$ 的慢项控制，$F(\xi)e^{\beta\xi}\to v$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

记 $\gamma=\sqrt{D/\mu}$。无限板沿同方向的体弯曲波满足 $\omega=\gamma \kappa_{\rm bulk}^2$，边缘波则满足 $\omega=\gamma s_0\kappa_{\rm edge}^2$，比值为 $s_0^{-1/2}>1$。用 $(1-\epsilon)^{-1/2}=1+\epsilon/2+O(\epsilon^2)$ 与 (38.5)，
$$
 \frac{\kappa_{\rm edge}}{\kappa_{\rm bulk}}
       =1+\frac{\nu^4}{16}+o(\nu^4).
$$
比较的是同一材料同一频率的波数，不是固定波数下的频率大小。

</div>

## 第三十九章

[返回第三十九章](39_plate_strip_even_odd_edge_splitting_and_beam_limit.md#习题)

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

在奇基函数 $\sinh(\alpha\xi),\sinh(\beta\xi)$ 下，右边两行是
$$
 \begin{pmatrix}
 A\sinh(\alpha L)& B\sinh(\beta L)\\
 -\alpha B\cosh(\alpha L)&-\beta A\cosh(\beta L)
 \end{pmatrix}.
$$
分别除以两个非零的 $\sinh$ 值，就在第二行得到 $\coth$ 比值；取行列式并去整体负号，得 $F_{\mathrm o}$。对奇振幅，弯矩型组合是奇函数、剪力型是偶函数，故右端两者为零时左端也为零。对偶振幅则两个奇偶性互换。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

两支移位方向相反，故差的系数为 $4J_0/|F_\infty'(s_0)|$。以 (39.2) 消去导数，得到
$$
 s_{\mathrm o}-s_{\mathrm e}\sim
     \frac{2J_0^2}{s_0^2P'(s_0^2)}e^{-2\beta_0L}.
$$
同一 $k$ 下，$\omega_{\mathrm o}-\omega_{\mathrm e}$ 等于这项频率比间距乘 $\sqrt{D/\mu}|k|^2$。两衰减尺度都来自同一 $k$，不能在相减时改成固定 $\omega$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

奇支的 $F(0)=0$。偶支在右边归一后，令 $u_{\mathrm e}=-B/(2s_{\mathrm e}),v_{\mathrm e}=A/(2s_{\mathrm e})$，其中 $A,B$ 在偶根处取值。中线处的振幅是
$$
 F_{\mathrm e,\mathrm{profile}}(0)=
    \frac{u_{\mathrm e}}{\cosh(\alpha_{\mathrm e}L)}
   +\frac{v_{\mathrm e}}{\cosh(\beta_{\mathrm e}L)}
 \sim\frac{a+s_0}{s_0}e^{-\beta_0L}.
$$
因为 $\alpha_0>\beta_0$ 而 $v_{\mathrm e}\to(a+s_0)/(2s_0)>0$，只需保留慢项，且 $(\beta_{\mathrm e}-\beta_0)L=O(L e^{-2\beta_0L})\to0$，可将指数中的速率换为 $\beta_0$。从右边到中线只经过半宽；两条边相互影响要跨过全宽，因而指数差一倍。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

用 $\tanh x=x-x^3/3+O(x^5)$，得到
$$
 \frac{F_{\mathrm e}(s,L)}{L}
   =2s(1-\nu^2-s^2)-\frac{L^2}{3}\big[(1-s)^2 A^2-(1+s)^2 B^2\big]+O(L^4).
$$
在 $s=s_{\mathrm b}$，方括号等于 $(1-s_{\mathrm b})T_0-(1+s_{\mathrm b})T_0=-2s_{\mathrm b}T_0$。设 $s=s_{\mathrm b}+dL^2+O(L^4)$，消去 $L^2$ 系数得 $-4s_{\mathrm b}^2 d+2s_{\mathrm b}T_0/3=0$，故 $d=T_0/(6s_{\mathrm b})>0$。对固定 $k$、小正 $L$，本模型的偶支频率比梁极限略高。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

$\beta_0=\sqrt{1-s_0}\sim\nu^2/(2\sqrt2)$。第一条路径 $\beta_0 L\sim|\nu|/(2\sqrt2)\to0$，第二条 $\beta_0 L\sim1/(2\sqrt2|\nu|)\to\infty$。第二条路径使 $\tanh(\beta_0L)$、$\coth(\beta_0L)$ 在半平面根**处**分别逼近 $1$，第一条做不到。宽板定理还用到根附近的统一导数控制和隔离。但现在 $s_0$ 也在逼近 $1$，可供固定邻域的宽度消失，导数和系数也随材料变化；因此仅检查 $\beta_0L$ 不足以证明联合极限的公式。

</div>

## 第四十章

[返回第四十章](40_lamb_waves_traction_determinants_and_thickness_cutoffs.md#习题)

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

在 $s=0$，$C(0,z)=1,\ S(0,z)=z$。若 $s=-\kappa^2$、$\kappa>0$，级数里的 $(-s)^j$ 都变成 $\kappa^{2j}$，因此
$$
 C(-\kappa^2,z)=\cosh(\kappa z),\qquad S(-\kappa^2,z)=\sinh(\kappa z)/\kappa.
$$
两者始终满足 $u''+su=0$，Wronskian $CS'-C'S$ 的导数为 $CS''-C''S=0$。在 $z=0$，$C=1,S'=1,S=0,C'=0$，所以行列式恒为 $1$，包括正、负和零三种 $s$ 的交接点。直接使用未经除以 $\sqrt{s}$ 的正弦在 $s=0$ 却会变成零函数。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

对称时 $U$ 偶、$W$ 奇，故 $B=ikU+W'$ 偶，$\sigma_{xz}=\mu(U'+ikW)$ 奇，$\sigma_{zz}=\lambda B+2\mu W'$ 偶。反对称时 $U$ 奇、$W$ 偶，故 $B$ 奇、$\sigma_{xz}$ 偶、$\sigma_{zz}$ 奇。对每一类，任一应力在 $-a$ 的值至多与 $+a$ 相差符号，顶面都为零就足够。底面外法向反转导致牵引整体多一个负号，但仍然为零。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

将 (40.4) 第一式乘 $q/(C_p C_q)$、第二式乘 $p/(C_p C_q)$，得
$$
 \begin{aligned}
 4k^2pq\tan(pa)+\delta^2\tan(qa)&=0,\\
 4k^2pq\tan(qa)+\delta^2\tan(pa)&=0.
 \end{aligned}
$$
若还把两式分别改成 $\tan(qa)/\tan(pa)=-4k^2pq/\delta^2$ 和 $\tan(qa)/\tan(pa)=-\delta^2/(4k^2pq)$，都需要 $\tan(pa)\neq0$；第二式还需 $k\neq0$。这些条件不能在原始行列式中默认，特别是求截止频率时 $k=0$ 正是要考察的情形。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

由 $c_L=2c_T$，纵支的对称截止频率为 $(2j+1)\pi c_T/a$；它们对应横支 $n=2j+1$，而横支的偶指标不相等。在 $j=0,n=1$ 时，$p=\pi/(2a),q=\pi/a$。纵势的导数产生 $U=0,\ W=\sin(\pi z/(2a))$（非零常数可吸收），横势的导数产生 $U=\cos(\pi z/a),W=0$。二者的相应法向导数在 $z=\pm a$ 都为零，确为自由驻波。此时 $C_p=0,S_q=0$ 且 $k=0$，$M_S$ 是零矩阵，有二维核；正切式要除以 $C_p$，并不能记录这个事实。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

记沿 $y$ 的振幅为 $V(z)$。因 $\partial_y V=0$，散度是零，Navier 方程简化成 $V''+q^2V=0$。表面上唯一可能非零的牵引是 $\sigma_{yz}=\mu V'$；故 $V'(-a)=V'(a)=0$。区间 Neumann 谱给 $q^2=(n\pi/(2a))^2,\ n=0,1,2,\ldots$，可取 $V(z)=\cos[n\pi(z+a)/(2a)]$。所以
$$
 \omega_n=c_T\sqrt{k^2+(n\pi/(2a))^2}.
$$
其中 $k=n=0$ 给刚体平移；其余是沿板水平剪切支。前章的行列式只含 $U,W$ 以及由 $\sigma_{xz},\sigma_{zz}$ 约束的平面应变振动，这个第三分量本来就不在其中。

</div>

## 第四十一章

[返回第四十一章](41_lamb_long_wave_extensional_and_flexural_corrections.md#习题)

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

$s=0$ 时 $P=Q=-t$。两式第一项均为 $-4t^2 C(-t)S(-t)$，第二项均为 $4t^2 C(-t)S(-t)$，恒为零。对于实际位移，对静力平衡 $\nabla\cdot\sigma=0$ 乘共轭位移积分。两自由面的牵引为零，$2\pi/|k|$ 的周期两边的边界项互消，故 $\int \sigma:\overline{\epsilon}=0$。由 $\mu>0,\ 3\lambda+2\mu>0$，三维弹性二次式严格正定，限制在平面应变仍正定，所以 $\epsilon=0$。$\epsilon_{xx}=ikU=0$ 先给 $U=0$，$\epsilon_{xz}=(U'+ikW)/2=0$ 再给 $W=0$。$k=0$ 则 $U',W'$ 都为零，允许任意常 $U$ 和常 $W$，是两个刚体平移。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$\gamma=1/2$ 对应 $\lambda=0$。代 $s=2t$ 得 $P=0$ 和 $s-2t=0$，故 $\mathcal D_S(t,2t)=0$。物理频率为 $\omega=\sqrt2 c_T|k|$。取 $U$ 为非零常振幅、$W=0$，则只有 $\epsilon_{xx}=ikU$ 可非零，$\sigma_{xz}=\sigma_{zz}=0$（第二式使用 $\lambda=0$），$\sigma_{xx}=2\mu ikU$。第一动量式给 $-\rho\omega^2 U=ik\sigma_{xx}=-2\mu k^2U$，而第二式两边都为零。它不只在小 $k$ 处是近似。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

用 $C=1-z/2+z^2/24+O(z^3)$、$S=1-z/6+z^2/120+O(z^3)$ 得
$$
 CS'=-\tfrac16+\tfrac1{10}z+O(z^2),\qquad
 SC'=-\tfrac12+\tfrac16 z+O(z^2).
$$
差为 $1/3-z/15+O(z^2)$。在 $\mathcal D_A$ 的第一项，三次中的 $ts^2$ 系数来自 $4tQ(-P/2-Q/6)$，为 $-2\gamma-2/3$。第二项来自 $(s-2t)^2(-P/6-Q/2)$，为 $8/3+2\gamma/3$；相加得 $2-4\gamma/3$。因此 $F_A(t,0)=-b t^2(1+t/5+O(t^2))$，其中 $b=4(1-\gamma)/3$。以 (41.4) 令 $F_A=0$，
$$
 s_A=b t^2\big[1+(\tfrac15-2+\tfrac{4\gamma}3)t+O(t^2)\big],
$$
即 $t^3$ 系数为 $-b(9/5-4\gamma/3)$。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

记 $B=9/5-4\gamma/3>0$、$A=\sqrt{D/(\rho d)}$。对 $k>0$，反对称支平方根为 $\omega_A=A k^2[1-(B/2)(ka)^2+O((ka)^4)]$，故
$$
 v_{\mathrm p}=Ak[1-\tfrac12 B(ka)^2+O((ka)^4)],\qquad
 v_{\mathrm g}=2Ak[1-B(ka)^2+O((ka)^4)].
$$
取比得到 $2-B(ka)^2+O((ka)^4)$，在 $k>0$ 而 $ka$ 足够小时低于 $2$。命题 41.1 给 $s_A(t)/t^2$ 的解析性和正的常数项，所以正平方根也解析；以上逐项微分并非对任意 $O$ 余项直接求导。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

由 (41.5)，$L_A=L_Sd^2/12$，所以 $d=\sqrt{12L_A/L_S}$、$a=d/2$。若测得次项为 $Jk^2$，则 $J=-(9/5-4\gamma/3)a^2$，所以
$$
 \gamma=\frac34\left(\frac95+\frac{J}{a^2}\right),\qquad
 \frac{\mu}{\rho}=\frac{L_S}{4(1-\gamma)},\qquad
 \frac{\lambda}{\rho}=\left(\frac1\gamma-2\right)\frac{\mu}{\rho}.
$$
这些可同时检验测量是否与材料范围 $0<\gamma<3/4$ 相容。若同时把 $\lambda,\mu,\rho$ 乘以同一个正常数，全部上述数值都不动，所以不能用这组运动数据把三个常数分别测出来；还要独立的密度或模量测量。

</div>

## 第42章　周期弹性位移的横向与纵向分量，为什么可以分别求逆

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

对 $u=(0,\sin x)$，唯一非零梯度元为 $\partial_xu_2=\cos x$，所以梯度平方范数积分 $1/2$。应变有两个相等非对角元 $\cos x/2$，故应变平方范数积分 $1/4$，散度零；(42.2) 的下端等号。对 $u=(\sin x,0)$，梯度唯一非零元 $\cos x$ 位于对角，应变与梯度相同，散度 $\cos x$，三个平方范数积分均为 $1/2$，(42.2) 上端等号。这里用了归一化周期积分 $\int\cos^2x=1/2$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

$P_\parallel=kk^{\mathsf T}/|k|^2$ 对称，乘方因 $k^{\mathsf T}k=|k|^2$ 仍是自身，像为 $k$ 方向；$P_\perp=I-P_\parallel$ 亦对称幂等，像为其正交补，且二者乘积零。梯度力 $f_k=ik\phi_k$ 纯纵向，横向分量零，故 $u_k=ik\phi_k/[(\lambda+2\mu)|k|^2]$（$k\ne0$），零模由零均值条件为零。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

横向常数 $\mu=1$，纵向常数 $\lambda+2\mu=1$，皆正。对点态应变 $\varepsilon=I_3$，$|\varepsilon|^2=3,\operatorname{tr}\varepsilon=3$，故点态能量密度为 $3-9/2=-3/2<0$。但周期零平均位移的梯度必须满足积分 Korn 恒等式，且恒定纯体积应变不能由周期位移产生；周期二次总能由 (42.8) 计算仍正定。这说明在这一数学例中点态应变正定和周期上的整体强制性不同。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

$f=(\cos x,\sin x)$ 与 $u=(\cos x/(\lambda+2\mu),\sin x/\mu)$，归一化积分给 $\langle f,u\rangle=1/[2(\lambda+2\mu)]+1/(2\mu)$，因此 $J_\lambda(u_*)=-1/[4(\lambda+2\mu)]-1/(4\mu)$。在 (42.9) 中纵横力各自的 $\dot H^{-1}$ 范数平方均为 $1/2$（只含 $|k|=1$ 的波数），代入完全相同。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

对方程 (42.3) 在周期域积分，所有导数项积分为零，所以必有 $f_0=0$（对分布用常测试函数同样）。若 $f_0=0$，本章解的每个非零 Fourier 模由 (42.5) 唯一，零模不进入方程；故全部解是唯一零平均解加上任意常向量，反之每个此形式都满足方程。

</div>

## 第43章　体积变形越来越昂贵，周期弹性极限中的压力从哪里出来

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

$f_k=ik\phi_k$ 纯纵向，且 $f_0=0$。代 (43.2)，$(u_\infty)_k=0$，$(p_\infty)_k=-i\, k\cdot (ik\phi_k)/|k|^2=\phi_k$，零模也相等，故所求。又 $\|f\|_{\dot H^{-1}}^2=\sum_{k\ne0}|f_k|^2/|k|^2=\sum_{k\ne0}|\phi_k|^2=\|\phi\|_2^2$，零均值使最后等号成立。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

$u_\infty=(0,\sin x/\mu)$，$u_\lambda=(\cos x/(\lambda+2\mu),\sin x/\mu)$。$f_L=(\cos x,0)=\nabla\sin x$，故 $p_\infty=\sin x$，$p_\lambda=\lambda\sin x/(\lambda+2\mu)$。位移差的梯度范数和有限位移散度范数皆为 $1/(\sqrt2(\lambda+2\mu))$，而 $\|f_L\|_{\dot H^{-1}}=1/\sqrt2$；压力差的范数为 $2\mu/(\sqrt2(\lambda+2\mu))$，与 (43.5) 完全一致。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

两解相减，$(\lambda+2\mu)(u_\lambda-u_\infty)_k=P_\parallel(k)f_k/|k|^2$（所有 $k\ne0$），零模又恒零，故整个场与 $\lambda$ 无关，属于 $\dot H^1_0$。其 $\dot H^1$ 范数是 $\|f_L\|_{\dot H^{-1}}>0$，所以有限惩罚误差恰等于这一正常数除以 $\lambda+2\mu$，一阶大小无法在相同范数下普遍改进为 $o(1/\lambda)$。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

纯梯度例题中 $\|f_L\|_{\dot H^{-1}}^2=\|\cos x\|_2^2=1/2$，且横向力零，$m_\infty=0$。由 (43.6) 得 $m_\infty-m_\lambda=1/[4(\lambda+2\mu)]$。求导得 $m_\lambda'=1/[4(\lambda+2\mu)^2]$。散度为 $-\cos x/(\lambda+2\mu)$，其平方范数的一半正是 $1/[4(\lambda+2\mu)^2]$，核对 (43.7)。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

由 (43.5)，$\|\operatorname{div}u_\lambda\|_2^2=\|f_L\|_{\dot H^{-1}}^2/(\lambda+2\mu)^2$。乘 $\lambda$ 后趋零；这相当于体积惩罚能量（差常因子 $1/2$）趋零。乘 $\lambda^2$ 后趋 $\|f_L\|_{\dot H^{-1}}^2=\|p_\infty\|_2^2$，这是惩罚压力的平方范数极限；当 $f_L\ne0$ 时，有限压力效应可保持非零，虽对应的惩罚能量趋零，两者量纲和定义不同。

</div>


## 第44章　从体积惩罚走向精确约束时，怎样在一般 Hilbert 空间内理解压力与能量误差

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

$B^*p=(p,0)$，故 $S=BA^{-1}B^*=1/2$，$g=BA^{-1}f=1/2$。由 (44.6)，
$$
 p_\infty=-1,\quad u_\infty=(0,2/3),\qquad
 p_\lambda=-\frac{\lambda}{\lambda+2},\quad
 u_\lambda=\left(\frac1{\lambda+2},\frac23\right).
$$
核对 $p_\lambda=-\lambda Bu_\lambda$，与上述值一致。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

记 $w=A^{-1}B^*q$，则 $\langle q,Bv\rangle_Q=a(w,v)$。在 $a$ 内积中使用 Cauchy，$|a(w,v)|^2/a(v,v)\le a(w,w)=\langle Sq,q\rangle_Q$，取 $v=w$ 达等号（若 $w=0$ 两边都是零）。若 $\|R\|\le1$，取 $v=Rq$ 给商的下界至少 $\|q\|_Q^4/(\mu_+\|q\|_Q^2)=\|q\|_Q^2/\mu_+$，可取 $s_-=1/\mu_+$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

由 (44.8)，
$$
 \|p_{10}-p_\infty\|_Q\le\frac2{1+10/4}=\frac47,
 \qquad \|Bu_{10}\|_Q\le\frac2{10}=\frac15.
$$
若 $p_\infty\ne0$，由 (44.9) 可知 $\lambda(p_\lambda-p_\infty)\to-S^{-1}p_\infty\ne0$ 且 $\lambda Bu_\lambda\to-p_\infty\ne0$，故两误差在强范数中确为一阶，不能普遍改善为 $o(\lambda^{-1})$。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

$S(S+\lambda^{-1}I)^{-1}=(2/(2+\lambda^{-1}))I$。所以 (44.10) 给
$$
 m_\infty-m_\lambda=\frac{\|p_\infty\|_Q^2}{2(\lambda+1/2)}
   =\frac{\|p_\infty\|_Q^2}{2\lambda}
     -\frac{\|p_\infty\|_Q^2}{4\lambda^2}+O(\lambda^{-3}).
$$
由于 $S^{-1}=\tfrac12I$，(44.11) 的第二项正是 $-\|p_\infty\|^2/(4\lambda^2)$，一致。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

若 $g=0$，由 (44.6) 有 $p_\infty=p_\lambda=0$，因此 $u_\lambda=u_\infty=A^{-1}f$，且该向量满足 $B A^{-1}f=g=0$。它本来就是无约束二次能量的唯一最小点，并且可行，所以无论惩罚参数如何都不会改变它。由 (44.7) 和 (44.10) 误差、能量差都恒为零；所谓一阶误差精确是在非零乘子的条件下，不能对该退化载荷硬说存在非零一阶误差。

</div>

## 第45章　剪切模量随位置变化后，不可压缩弹性的压力误差仍能控制到一阶

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

$(Rq)_{-k}=-i(-k)q_{-k}/|k|^2=\overline{-ikq_k/|k|^2}$（因为 $q$ 实），故 $Rq$ 为实向量场。每个 $k\ne0$ 上 $ik\cdot(Rq)_k=q_k$，零模也为零，得 $\operatorname{div}Rq=q$。梯度范数平方由 Parseval 为
$\sum_{k\ne0}|k|^2|k|^2|q_k|^2/|k|^4=\sum_{k\ne0}|q_k|^2=\|q\|_2^2$，故 $Rq$ 属于零均值 $H^1$ 并且等距。于是 $B R=I$ 且连续算子范数为一，恰满足 (44.2)。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

代 $\mu_{\min}=1/2,\mu_{\max}=3$，(45.6) 给 $(1/6)\|q\|_2^2\le\langle Sq,q\rangle\le\|q\|_2^2$。在 $\lambda=12$ 时，
$$
 \|p_\lambda-p_\infty\|_2\le\frac6{12+6}\|p_\infty\|_2
                           =\frac13\|p_\infty\|_2 .
$$
该界只使用给出的系数范围，无需知道特定位置的剪切系数分布。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

常系数时 (45.6) 两端相同，即 $\langle Sq,q\rangle=(2\mu_0)^{-1}\langle q,q\rangle$ 对任意 $q$ 成立。在实 Hilbert 空间对二次型极化，得 $S=(2\mu_0)^{-1}I$。此时 (45.9) 两端也相同，故精确能量差为 $\|p_\infty\|_2^2/[2(\lambda+2\mu_0)]$，与常系数投影求逆的 (43.6) 一致，因为 $\|p_\infty\|_2=\|f_L\|_{\dot H^{-1}}$。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

按定义 $\overline q_w=\int wq/\int w$，所以 $\int Sq=\int wq-\overline q_w\int w=0$，压力响应仍属于零均值空间。另有
$$
 \int q\,Sq=\int wq(q-\overline q_w)
    =\int w(q-\overline q_w)^2
       +\overline q_w\int w(q-\overline q_w)
    =\int w(q-\overline q_w)^2 .
$$
因 $w>0$ 几乎处处，这一积分非负；若为零则 $q$ 几乎处处为常数，而 $q$ 零均值，故 $q=0$。因此这个层状方向上的响应严格正定。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

两半区间 $w=1/2,1/6$，故 $\overline q_w=(1/2-1/6)/(1/2+1/6)=1/2$。两个区间的 $Sq$ 值分别是 $(1/2)(1-1/2)=1/4$ 与 $(1/6)(-1-1/2)=-1/4$，即 $Sq=q/4$。对纯梯度力，精确约束解 $u_\infty=0,p_\infty=q$。由 $p_\lambda=(S+\lambda^{-1}I)^{-1}Sp_\infty$，在该方向 $p_\lambda=(\lambda/(\lambda+4))q$，故 $\operatorname{div}u_\lambda=-p_\lambda/\lambda=-q/(\lambda+4)$。其压力乘子与散度满足 (45.8) 的一般一阶界。

</div>


## 第四十六章习题解答

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

由定义仅有 $\partial_{11}E_{22}=-\cos x_1$，故 $\operatorname{inc}E=-\cos x_1\ne0$，不相容。该场均值零，只含 $k=\pm(1,0)$ 两个频率，且每个 $|k|=1$，所以
$$
 \|\operatorname{inc}E\|_{\dot H^{-2}}^2
 =\|\cos x_1\|_2^2=\frac12 .
$$
由 (46.12)，到兼容空间的距离平方为 $1/2$、距离为 $1/\sqrt2$。其非零波数分量完全在 $tt$（横向-横向）方向，因而最优拟合位移是零。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

该场均值零，$\partial_{22}E_{11}=0$，$\partial_{12}E_{12}=0$，$\partial_{11}E_{22}=0$，故相容。取
$$
 u(x)=(\sin x_1,-2\cos x_1).
$$
则 $\partial_1 u_1=\cos x_1,\partial_2u_2=0$、$\frac12(\partial_1u_2+\partial_2u_1)=\sin x_1$，恰为给定应变，且均值零。由定理46.1，这个均值零的周期位移唯一。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

由非零频率的符号 $(\mathcal A\Phi)_k=-|k|^2\Phi_k\,t\otimes t$，且 $|t\otimes t|_{\rm F}^2=1$，得
$\|\mathcal A\Phi\|_2^2=\sum_{k\ne0}|k|^4|\Phi_k|^2=\|\Phi\|_{\dot H^2}^2$。将该符号代入 (46.2)，有 $(\operatorname{inc}\mathcal A\Phi)_k=|k|^4\Phi_k=(\Delta^2\Phi)_k$。对称梯度系数只有 $nn,nt$ 分量，和 $tt$ 分量的 $\mathcal A\Phi$ 逐频率 Frobenius 正交；用 Parseval 得全局正交。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

常矩阵所有空间偏导为零，故 $\operatorname{inc}E_0=0$。但周期位移的对称梯度均值恒为零，常矩阵场 $E_0$ 的均值是它本身且非零，所以没有这种周期位移。在覆盖空间 $\mathbb R^2$ 可取 $u(x)=E_0 x$，因为 $E_0$ 对称，$\varepsilon(u)=E_0$。只要 $E_0\ne0$，至少一个沿周期轴的增量 $2\pi E_0e_i$ 不为零，故不能下降为环面上的周期位移。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

零模为 $E_0=\operatorname{diag}(1,2)$。非零兼容分量与第46.2题相同，取 $u=(\sin x_1,-2\cos x_1)$；剩余为 $\cos x_1\,e_2\otimes e_2$，可取 $\Phi=-\cos x_1$，因 $\partial_{11}\Phi=\cos x_1$、其他二阶偏导为零。于是
$$
 E=\begin{pmatrix}1&0\\0&2\end{pmatrix}
   +\varepsilon(\sin x_1,-2\cos x_1)
   +\mathcal A(-\cos x_1).
$$
距离平方由 (46.12) 为 $1^2+2^2+\|\cos x_1\|_2^2=11/2$。

</div>

## 第四十七章习题解答

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

写 $E=E_{\rm dev}+\frac12(\operatorname{tr}E)I_2$，两项正交，$|E|^2=|E_{\rm dev}|^2+(\operatorname{tr}E)^2/2$。于是
$$
 E:CE=2\mu|E|^2+\lambda(\operatorname{tr}E)^2
      =2\mu|E_{\rm dev}|^2+(\mu+\lambda)(\operatorname{tr}E)^2,
$$
严格正定当 $\mu>0,\mu+\lambda>0$。由 $\Sigma=2\mu E+\lambda\operatorname{tr}E I_2$ 取迹得 $\operatorname{tr}E=\operatorname{tr}\Sigma/[2(\mu+\lambda)]$，代回 $E=(\Sigma-\lambda\operatorname{tr}E I_2)/(2\mu)$ 即得 (47.5)。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

正文给 $\Sigma=-\alpha^{-1}\cos x_1\, e_2\otimes e_2$。由逆本构，取 $\Sigma_{11}=0,\Sigma_{22}=-\alpha^{-1}\cos x_1$，得到
$$
 \begin{split}
 (C^{-1}\Sigma)_{11}
   &=\frac{\lambda}{4\mu(\lambda+\mu)\alpha}\cos x_1
     =\frac{\lambda}{\lambda+2\mu}\cos x_1,\\
 (C^{-1}\Sigma)_{22}
   &=-\alpha^{-1}\frac{\lambda+2\mu}{4\mu(\lambda+\mu)}
                    \cos x_1=-\cos x_1 .
 \end{split}
$$
故 $\varepsilon(u)=E^*+C^{-1}\Sigma$ 仅 $11$ 分量为
$\frac{\lambda}{\lambda+2\mu}\cos x_1$，$22$ 与剪切分量为零。取 $u(x)=(\frac{\lambda}{\lambda+2\mu}\sin x_1,0)$ 即为所求唯一均值零周期位移。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

材料常系数，且 $\int\varepsilon(u)=0$，所以交叉项 $\int\varepsilon(u):CE^*$ 为零。展开能量得
$$
 \mathcal E(u)=\tfrac12E^*:CE^*+\tfrac12\int\varepsilon(u):C\varepsilon(u).
$$
第二项非负，只在零均值位移 $u=0$ 时为零（正定性及 Korn 恒等式），故结论成立。变系数时 $C(x)E^*$ 一般不再是常张量，因此交叉项不一定为零；即使 $E^*$ 是常矩阵，也可能通过周期位移改变其材料加权误差。这时须解变分方程 (47.4)。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

记最大点为 $\Sigma$，对任意 $\Xi\in\mathcal S$ 作变化 $\Sigma+t\Xi$，一阶导数为零给
$$
 \int \Xi:(E^*+C^{-1}\Sigma)\,dx_\mu=0\qquad(\Xi\in\mathcal S).
$$
由第46章的正交分解，$\mathcal S^\perp$ 恰为周期对称梯度闭子空间，所以该条件意味着存在唯一零平均周期位移 $u$ 使 $\varepsilon(u)=E^*+C^{-1}\Sigma$，等价于 (47.3)。又 $\Sigma\in\mathcal S$，平衡条件成立，故 $u$ 满足最小能量方程。反方向也由同一正交性立即验证。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

当 $C=cI$，能量即 $(c/2)\|\varepsilon(u)-E^*\|_2^2$，所以最优位移是第46章 (46.10) 中把兼容部分写为 $\varepsilon(u)$ 的唯一零均值位移。最小值由 (46.12) 得
$$
 \frac c2\left(|E_0^*|^2+
      \|\operatorname{inc}E^*\|_{\dot H^{-2}}^2\right).
$$
可取 (47.2) 的 $c_-=c_+=c$，于是 (47.10) 的两个界相同，恰为该最小值。

</div>
