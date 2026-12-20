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
