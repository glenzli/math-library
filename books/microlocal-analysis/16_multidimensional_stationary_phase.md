# 第十六章　一个鞍点同时向上和向下弯，振荡留下什么

同样是平面里的一处驻点，「碗底」和「马鞍」的高频积分并不一样。前者沿两个方向的凹凸相同，后者一个方向正、另一个方向负；它们的绝对衰减阶相同，但复相位不同。要从[第十二章的一维结果](12_one_dimensional_stationary_phase_and_fresnel_factor.md)看懂这个差别，不能只把曲率换成 Hessian 的行列式：还需要数清正负方向，并证明曲面上的非二次项确实可以换到振幅里。

## 16.1　把各个二次方向拆开，再把它们乘回去

记 $J=\operatorname{diag}(\varepsilon_1,\dots,\varepsilon_n)$，其中 $\varepsilon_j=\pm1$。记 $q_J(y)=y^\top Jy$，$s(J)=\sum_j\varepsilon_j$，$D_J=\sum_j\varepsilon_j\partial_{y_j}^2$；$s(J)$ 是正方向数减负方向数。采用 $\widehat b(\xi)=\int e^{-iy\cdot\xi}b(y)\,dy$，反演因子为 $(2\pi)^{-n}$。

**引理 16.1（二次驻相的精确式与任意有限阶展开）。** 若 $b$ 是 Schwartz 函数且 $t>0$，则
$$
\int_{\mathbb R^n}e^{itq_J(y)/2}b(y)\,dy
=\left(\frac{2\pi}{t}\right)^{n/2}e^{i\pi s(J)/4}
\frac1{(2\pi)^n}\int_{\mathbb R^n}e^{-iq_J(\xi)/(2t)}\widehat b(\xi)\,d\xi.
\tag{16.1}
$$
对任意整数 $N\ge1$，归一化后的右端积分等于
$$
\sum_{m=0}^{N-1}\frac{1}{m!}\left(\frac{i}{2t}\right)^m(D_J^m b)(0)+R_N,\qquad
|R_N|\le\frac{\int|\xi|^{2N}|\widehat b(\xi)|\,d\xi}{(2\pi)^n\,2^N N!\,t^N}.
\tag{16.2}
$$

**证明。** 在左端先乘 $e^{-\rho |y|^2/2}$，$\rho>0$，用 Fourier 反演后可绝对换序。内层 Gaussian 被分成 $n$ 个一维因子：
$$
(2\pi)^{1/2}(\rho-it\varepsilon_j)^{-1/2}
   \exp\!\left(-\frac{\xi_j^2}{2(\rho-it\varepsilon_j)}\right).
$$
这是第十二章的一维复 Gaussian 公式；平方根取在正实轴为正的分支。每个因子的模不超过 $(2\pi/t)^{1/2}$，因为 $\operatorname{Re}(\rho-it\varepsilon_j)^{-1}>0$。因此左右两侧分别用 $|b|$ 与常数乘 $|\widehat b|$ 作支配，令 $\rho\downarrow0$ 得 (16.1)。对实数 $u$，指数的积分余项满足 $\left|e^{iu}-\sum_{m<N}(iu)^m/m!\right|\le |u|^N/N!$。取 $u=-q_J(\xi)/(2t)$，用 $|q_J(\xi)|\le|\xi|^2$，再根据 $D_J$ 的 Fourier 乘子为 $-q_J(\xi)$，逐项反演即得 (16.2)。这也同时说明为什么最高阶估计需要更多振幅导数，而不能只看 $b(0)$。

## 16.2　Hessian 决定的二次型可以做成真正的局部坐标

**引理 16.2（局部 Morse 二次坐标）。** 设实值光滑 $\phi$ 在 $x_*$ 驻定，$H=D^2\phi(x_*)$ 可逆。则存在 $x_*$ 附近的光滑坐标 $y$，使 $y(x_*)=0$ 且
$$
\phi(x)=\phi(x_*)+\tfrac12 y^\top Jy,\qquad
\left|\det\frac{\partial x}{\partial y}(0)\right|=|\det H|^{-1/2}.
\tag{16.3}
$$
其中 $J$ 的正负方向数分别等于 $H$ 的正负特征值数。

**证明。** 平移并用正交坐标先把 $H$ 对角化，记驻点为 $0$。积分 Taylor 公式给
$$
\phi(x)-\phi(0)=\tfrac12 x^\top A(x)x,\qquad
A(x)=2\int_0^1(1-u)D^2\phi(ux)\,du .
$$
$A$ 是光滑对称矩阵，且 $A(0)=H$。在小邻域里，对角元第一项不为零；若把对称矩阵写成 $\begin{pmatrix}d&r^\top\\r&B\end{pmatrix}$，完成一次方得到
$$
d\big(x_1+d^{-1}r^\top x'\big)^2
+(x')^\top(B-d^{-1}rr^\top)x'.
$$
继续对右下块完成平方，在原点每一步的主元都是原对角矩阵的下一条非零对角元，故缩小邻域后各步均可做且系数光滑。由此得到 $A(x)=L(x)E(x)L(x)^\top$，其中 $L$ 为单位下三角阵，$E$ 为光滑非零对角阵。对角元在该邻域符号固定。令 $|E|$ 为对角逐项取绝对值，置 $y(x)=|E(x)|^{1/2}L(x)^\top x$，并令 $J$ 为这些对角元的符号。于是二次表达式完全相等，而非只到二阶。在原点 $Dy=|E(0)|^{1/2}L(0)^\top$ 可逆，故由逆函数定理得到局部坐标；原先的正交换轴不改变绝对 Jacobian。由 $H=(Dy)^\top J(Dy)$ 取绝对行列式，得到 (16.3)。

## 16.3　每个点都要保留自己的相位

**定理 16.3（多维非退化驻相）。** 设 $a\in C_c^\infty(U)$，$U\subset\mathbb R^n$ 开，$\phi\in C^\infty(U;\mathbb R)$。若 $\nabla\phi$ 在 $\operatorname{supp}a$ 上的全部零点均非退化，记它们为 $x_j$，$H_j=D^2\phi(x_j)$。则 $t\to+\infty$ 时
$$
\int e^{it\phi(x)}a(x)\,dx
=\left(\frac{2\pi}{t}\right)^{n/2}
\sum_j e^{it\phi(x_j)+i\pi s(H_j)/4}\frac{a(x_j)}{\sqrt{|\det H_j|}}
+O(t^{-n/2-1}).
\tag{16.4}
$$
若要更多阶，把每个 $x_j$ 的局部振幅在其二次坐标下对 (16.2) 展开即可。

**证明。** 支撑紧，连续梯度的零点集合闭；若零点无穷，聚点也在其中，但各非退化零点由逆函数定理是孤立的，矛盾。用彼此不相交的局部光滑窗分出每个驻点，余下的新振幅 $a_0$ 的支撑不含梯度零点。令 $X=\nabla\phi/|\nabla\phi|^2$；在余下支撑的邻域有 $X\cdot\nabla e^{it\phi}=it e^{it\phi}$。分部积分把振幅换成 $-\operatorname{div}(Xa_0)/(it)$；此操作保留支撑，足够多次后任意阶衰减。每个局部块用 (16.3)，光滑窗可取支撑严格在坐标域内。变换后的 $b_j$ 延零成紧支撑光滑函数，且 $b_j(0)=a(x_j)/\sqrt{|\det H_j|}$。用 (16.1)–(16.2) 的首项，带上各处常数相位并加和，得 (16.4)。

**例 16.4（旋转一个鞍点）。** $\phi(x,y)=xy$ 的 Hessian 为 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$，绝对行列式为 $1$，正负特征值各一，故首项是 $(2\pi/t)a(0,0)$，没有额外的复角度。若改成 $(x^2+y^2)/2$，绝对行列式仍是 $1$，复相位却为 $i$。进一步，把 $xy$ 旋成 $(u^2-v^2)/2$，可得 $D_J=\partial_u^2-\partial_v^2=2\partial_x\partial_y$，所以其下一项是 $(2\pi/t)(i/t)\partial_x\partial_y a(0,0)$。同一份二阶矩阵的「绝对体积比例」与「正负曲率」不可混为一项。下一章会允许一整片点都是驻点，只在法向上保留这套计算。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 对相位 $xy$，取 Schwartz 振幅 $b(x,y)=\exp[-(a x^2+b_0y^2)/2]$，$a,b_0>0$。先按两次 Gaussian 积分求精确式，再核对式 (16.2) 的第一、第二、第三个系数。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 对 $\phi(x,y)=\tfrac12(x^2+4xy+3y^2)$，不用求特征值，完整平方写出二次坐标。给定振幅 $a(0,0)=7$，求式 (16.4) 的首项。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 设 $a$ 光滑紧支撑，相位为 $x_1+x_1x_2$，且支撑在 $|x_2|\le1/3$。直接选一条坐标方向反复分部积分，给出只用 $\partial_{x_1}^N a$ 的明确界，并解释对光滑截断与硬截断的差别。

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 对 $\phi(x,y)=x^3/3-x-y^2/2$，设 $a$ 光滑紧支撑且在两个驻点邻域均等于 $1$。写出各点的相位、Hessian 符号数和前导项。两点何时在首项抵消？

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 取 $\phi(x,y)=(x+x^2)^2/2-y^2/2$，振幅为只支撑在原点小邻域且在原点附近为一的窗。用二次坐标计算第一修正项，说明为什么原振幅的二阶导数全为零仍未使这一项消失。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
