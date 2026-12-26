# 第一章　复平面怎样在四元数球内拼起来

把复幂级数中的变量换成四元数时，乘在变量右边的系数与乘在左边的系数会给出不同函数。沿每张复平面取导数时，可以用该平面的虚单位写 Cauchy–Riemann 方程。这些平面穿过同一条实轴，于是实轴上的导数能连接各张切片。沿这条线计算系数之后，只需在一张平面上取两个函数值，就能恢复同一个二球面上的全部函数值。

## 1.1 四元数的两份复坐标

以 $\mathbb C$ 中的 $i$ 构造实向量空间 $\mathbb C^2$，将一对 $(a,b)$ 写成 $q=a+b\mathbf j$，并定义乘法

$$
(a+b\mathbf j)(c+e\mathbf j)=(ac-b\overline e)+(ae+b\overline c)\mathbf j.
$$

它与复矩阵的乘法相容，因为直接相乘给出

$$
M(q)=\begin{pmatrix}a&b\\-\overline b&\overline a\end{pmatrix},
\qquad M(qp)=M(q)M(p).
$$

这个实线性映射单射，故上面的乘法结合，有单位 $1=(1,0)$。所得实代数记为 $\mathbb H$。令 $\mathbf i=(i,0)$、$\mathbf j=(0,1)$、$\mathbf k=(0,i)$，于是 $\mathbf i\mathbf j=\mathbf k$、$\mathbf j\mathbf i=-\mathbf k$。三者平方都是 $-1$。以后把 $q$ 唯一写成 $q=x+u$，其中实部 $x\in\mathbb R$，虚部 $u\in\mathbb R\mathbf i+\mathbb R\mathbf j+\mathbb R\mathbf k$。

定义共轭 $\overline q=\overline a-b\mathbf j$ 和范数 $|q|=(|a|^2+|b|^2)^{1/2}$。从 $M(\overline q)=M(q)^*$（右边为矩阵的共轭转置）以及矩阵乘法可得 $\overline{pq}=\overline q\,\overline p$ 和 $q\overline q=\overline q q=|q|^2$。于是对 $q\ne0$，两侧逆元是 $q^{-1}=\overline q/|q|^2$。由 $\det M(q)=|q|^2$ 得 $|qp|=|q|\,|p|$，这使四元数幂级数的绝对收敛可以沿用实数估计。

## 1.2 每个纯虚单位给出一张复平面

对纯虚四元数 $u$，因为 $\overline u=-u$，所以 $u^2=-|u|^2$。若 $(x+u)^2=-1$，虚部等式给出 $2xu=0$。在 $u=0$ 时没有实解，故 $x=0$ 且 $|u|=1$。因此虚单位集合

$$
\mathbb S=\{I\in\mathbb H:I^2=-1\}
$$

是三维虚部空间中的单位二球面。对每个 $I\in\mathbb S$，记 $\mathbb C_I=\{x+Iy:x,y\in\mathbb R\}$。因 $I^2=-1$，映射 $x+iy\mapsto x+Iy$ 保持实代数的加法与乘法。一个非实四元数 $q=x+u$ 唯一写成 $q=x+Iy$ 且 $y>0$，其中 $I=u/|u|$、$y=|u|$。在 $y=0$ 时它属于每个切片。

固定 $0<R\le\infty$，令 $B_R=\{q\in\mathbb H:|q|<R\}$，$B_\infty=\mathbb H$。对 $f:B_R\to\mathbb H$，写 $f_I(x+Iy)=f(x+Iy)$。如果每个 $f_I$ 在切片圆盘 $B_R\cap\mathbb C_I$ 上为实 $C^1$，且

$$
\partial_x f_I+I\partial_y f_I=0,
$$

就称 $f$ 为**左切片正则**。乘在偏导数左边的 $I$ 是固定的约定。对常四元数 $b$，$q\mapsto qb$ 满足定义，因为 $\partial_x f_I=b$、$\partial_y f_I=Ib$，相加为零。

乘法交换顺序会改变结论。取 $g(q)=\mathbf j q$，在 $\mathbf i$ 切片上有 $\partial_xg_{\mathbf i}=\mathbf j$ 和 $\partial_y g_{\mathbf i}=\mathbf j\mathbf i$，从而 $\partial_x g_{\mathbf i}+\mathbf i\partial_y g_{\mathbf i}=2\mathbf j$。尽管 $q\mapsto q\mathbf j$ 与 $g$ 在实轴上取值相同，后一函数在该切片上没有满足方程。

## 1.3 一条实轴决定所有展开系数

在固定切片 $\mathbb C_I$ 上选另一个虚单位 $J$，使它在纯虚三维空间中与 $I$ 正交。由 $(u+v)^2=-|u+v|^2$ 展开，对纯虚 $u,v$ 有 $uv+vu=-2\langle u,v\rangle$，故 $IJ=-JI$。共轭表明 $IJ$ 是纯虚，范数等于一。由 $I(IJ)+(IJ)I=0$ 和 $J(IJ)+(IJ)J=0$，知它垂直于 $I,J$。因此 $1,I,J,IJ$ 给出实基，每个切片函数可唯一写成 $f_I=F_I+G_I J$，其中 $F_I,G_I$ 取值于 $\mathbb C_I$。左乘 $I$ 分别作用于 $(F_I,G_I)$，所以切片方程等价于这两个复值函数各自满足 Cauchy–Riemann 方程。

**定理 1.1（圆球上的右系数幂级数）。** 函数 $f:B_R\to\mathbb H$ 左切片正则，当且仅当存在四元数序列 $(a_n)_{n\ge0}$，使每个 $0<r<R$ 都有 $\sum_{n\ge0} r^n|a_n|<\infty$，且

$$
f(q)=\sum_{n=0}^\infty q^n a_n\qquad (q\in B_R).
$$

此时系数唯一，为 $a_n=\left.\frac{d^n}{dx^n}f(x)\right|_{x=0}/n!$，其中 $x$ 是实轴参数。

**证明。** 若 $f$ 左切片正则，则上面的两个分量在各自复圆盘中都是 $C^1$，并满足 Cauchy–Riemann 方程，故全纯。分别用普通 Taylor 展开，将两个展开合成 $f_I(z)=\sum_{n\ge0}z^n a_{n,I}$，这里系数 $a_{n,I}$ 是两份复系数组成的四元数，因而在每个较小闭盘上绝对收敛。沿实轴取 $n$ 阶导数，得到 $n!a_{n,I}$。这个实轴函数独立于切片，所以 $a_{n,I}$ 对每个 $I$ 都等于同一个 $a_n$。每个 $q\in B_R$ 都在某张切片上，从而得到整个 $B_R$ 中的表达式和系数唯一性。

反过来，设所给序列满足收敛条件。乘法的范数等式给出级数在每个 $|q|\le r<R$ 上的一致绝对收敛。在固定切片上，$z=x+Iy$ 与 $I$ 可交换，故 $\partial_x z^n=nz^{n-1}$、$\partial_y z^n=nIz^{n-1}$（$n\ge1$）。取 $r<r'<R$，因 $n r^{n-1}/(r')^n$ 随 $n$ 有界，两组偏导级数在 $|z|\le r$ 一致收敛，可以逐项求导。每项 $z^n a_n$ 的两份偏导满足切片方程，所得和也满足，即为左切片正则。$\square$

例如，$x\mapsto e^x$ 在实轴上给出的四元数延拓为 $E(q)=\sum_{n\ge0}q^n/n!$。在任何切片，由普通复指数公式得到 $E(x+Iy)=e^x(\cos y+I\sin y)$。这一公式在 $y=0$ 时自动与每张切片的实轴函数吻合。

## 1.4 从一张切片上的两个数恢复一张球面

对 $x^2+y^2<R^2$，$x,y\in\mathbb R$，各个 $x+Iy$ 由同一对实坐标和不同的虚单位组成。定理 1.1 将其函数值限制为关于 $I$ 的仿射表达式。

**推论 1.2（两点表示公式）。** 设 $f$ 左切片正则，$J\in\mathbb S$ 固定。对任意 $I\in\mathbb S$ 和 $x^2+y^2<R^2$，

$$
f(x+Iy)=\frac{1-IJ}{2}f(x+Jy)+\frac{1+IJ}{2}f(x-Jy).
$$

**证明。** 将普通复幂分解为 $(x+iy)^n=\alpha_n+i\beta_n$，其中 $\alpha_n,\beta_n\in\mathbb R$。在每个切片中就有 $(x+Iy)^n=\alpha_n+I\beta_n$。由绝对收敛可写 $f(x+Iy)=A+IB$，其中 $A=\sum_n\alpha_n a_n,\ B=\sum_n\beta_n a_n$。代入 $I=J$ 和 $I=-J$ 给出 $f(x\pm Jy)=A\pm JB$。相加求 $A$，相减后左乘 $-J/2$ 求 $B$，再代回即得公式。若 $y=0$，每个 $\beta_n=0$，公式退化为实轴值。$\square$

因此，在固定实部和固定虚部长度所给的球面上，函数的全部变化由两份四元数 $A,B$ 决定。到了下一章，解 $A+IB=0$ 就是辨认零点的第一步。

## 习题

<div data-mb-exercise="slice-01-matrix-inverse">

**1.1　从整数坐标算逆元。** 设 $q=1+\mathbf i+2\mathbf j$。求 $M(q)$ 的行列式与 $q^{-1}$，在四元数乘法中核对这个逆元。

</div>

<div data-mb-exercise="slice-01-left-and-right">

**1.2　常系数放在哪一侧。** 固定 $a\in\mathbb H$。证明 $q\mapsto qa$ 总左切片正则，并确定 $q\mapsto aq$ 左切片正则的所有 $a$。

</div>

<div data-mb-exercise="slice-01-splitting-and-reconstruction">

**1.3　从 $\pm\mathbf i$ 读出 $\mathbf j$。** 给定 $f(q)=q^3+q\mathbf j+\mathbf k$，写出其在 $\mathbb C_{\mathbf i}$ 切片的分解 $F(z)+G(z)\mathbf j$。用 $f(\mathbf i),f(-\mathbf i)$ 和推论 1.2 求 $f(\mathbf j)$，再直接代入核对。

</div>

<div data-mb-exercise="slice-01-geometric-series">

**1.4　右带系数的几何级数。** 求 $\sum_{n\ge0}q^n\mathbf j$ 的全部收敛点及其和，并在收敛域中求沿切片实坐标的导数 $\partial_x$。

</div>

<div data-mb-exercise="slice-01-extension-from-real">

**1.5　把实轴上的三角函数延出去。** 求定义在整个 $\mathbb H$ 上的左切片正则函数，满足 $f(x)=\cos x+\sin x\,\mathbf j$ 对实 $x$ 成立，并说明唯一性。计算 $f(\mathbf i)$ 与 $f(\mathbf j)$。

</div>
