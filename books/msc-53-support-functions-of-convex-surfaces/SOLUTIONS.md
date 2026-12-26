# 练习解答

## 第一章　从法向读出接触点和曲率

<div data-mb-solution="csf01-off-center-sphere-solution" data-mb-for="csf01-off-center-sphere">

**1.1　原点落在球外。** 由例 1.3，支撑值 $2+a\cdot n=2-3=-1$，支撑点 $a+2n=(1,0,0)$。$R_h=2I$，故两个主曲率均为 $1/2$，面积 Jacobian 为 $\det(2I)=4$。支撑半空间为 $-x_1\le-1$，即 $x_1\ge1$。这说明原点在这一支撑半空间外，支撑值本身可以为负。

</div>

<div data-mb-solution="csf01-dilation-and-translation-solution" data-mb-for="csf01-dilation-and-translation">

**1.2　把凸体放大再平移。** 取极大值得
$$
h_{\lambda K+a}(n)=\lambda h(n)+a\cdot n .
$$
由于 $\lambda>0$，原来达到最大值的点仍是所需的原参数点，所以 $p_{\lambda K+a}(n)=\lambda p(n)+a$。线性函数 $a\cdot n$ 对半径算子贡献为零，故 $R_{\lambda h+a\cdot n}=\lambda R_h$。于是 $\det R_{\lambda h+a\cdot n}=\lambda^2\det R_h$。同一个法向处的新 Gauss 曲率为 $\lambda^{-2}K_G(p(n))$，新面积元拉回到球面后是旧面积元的 $\lambda^2$ 倍。

</div>

<div data-mb-solution="csf01-area-and-total-curvature-solution" data-mb-for="csf01-area-and-total-curvature">

**1.3　法向图上的切向长度。** 边界第一基本形式是环境欧氏内积在切平面上的限制。用 $p$ 拉回，就是给 $v,w$ 取 $dp(v)\cdot dp(w)=(R_hv)\cdot(R_hw)$。由定理 1.2 和 $p$ 的全局微分同胚性，
$$
\int_M K_G\,dA
=\int_{S^2}(K_G\circ p)\det R_h\,d\sigma
=\int_{S^2}1\,d\sigma=4\pi.
$$

</div>

<div data-mb-solution="csf01-ellipsoid-pole-solution" data-mb-for="csf01-ellipsoid-pole">

**1.4　椭球顶端的曲率。** 令 $Q=\operatorname{diag}(a^2,b^2,c^2)$。写 $x=Q^{1/2}y$，其中 $|y|\le1$，则 $x\cdot n=y\cdot Q^{1/2}n\le|Q^{1/2}n|$。等号惟一在 $y=Q^{1/2}n/|Q^{1/2}n|$ 处取得，因此
$$
h(n)=\sqrt{n\cdot Qn},\qquad p(n)=\frac{Qn}{h(n)}.
$$
在 $n=e_3$，$h=c$，且对 $v\in e_3^\perp$ 有 $dh(v)=v\cdot Qe_3/c=0$。故 $dp(v)=Qv/c$，两个特征值为 $a^2/c,b^2/c$。由于椭球的外法向与 $Q^{-1}x$ 同向，有 $\nu(p(n))=n$，所以在顶端主曲率为两个特征值的倒数，Gauss 曲率为 $c^2/(a^2b^2)$。面积 Jacobian 为 $a^2b^2/c^2$。

</div>

<div data-mb-solution="csf01-axial-radius-operator-solution" data-mb-for="csf01-axial-radius-operator">

**1.5　两个不同的主方向。** 由 $z=e_3\cdot n$，得 $\nabla z=e_3-zn$ 与 $H_z=-zI$。对 $h=F(z)$ 求协变导数得
$$
R_h(v)=(F-zF')v+F''\,dz(v)\nabla z .
$$
在非极点，纬线方向与 $\nabla z$ 垂直，故其特征值为 $F-zF'$。子午线方向平行于 $\nabla z$，且 $|\nabla z|^2=1-z^2$，故对应特征值为 $F-zF'+(1-z^2)F''$。两极有 $\nabla z=0$，此时整个 $R_h$ 就是标量算子 $(F-zF')I$，无需选出两个不同方向。

</div>

## 第二章　用支撑半空间恢复整个凸体

<div data-mb-solution="csf02-degenerate-constant-shifts-solution" data-mb-for="csf02-degenerate-constant-shifts">

**2.1　把半径减到零以下。** 因为 $H_{a\cdot n}+(a\cdot n)I=0$，所以 $R_h=\rho I$。对每个 $n$，半空间条件等价于 $(x-a)\cdot n\le\rho$。若 $\rho>0$，所有方向的这些不等式等价于 $|x-a|\le\rho$，所以 $K_h$ 是相应闭球。若 $\rho=0$，当 $x\ne a$ 时取 $n=(x-a)/|x-a|$ 会违反条件，所以 $K_h=\{a\}$。若 $\rho<0$，把任一对反向方向的不等式相加会要求 $0\le2\rho$，故 $K_h$ 为空。

</div>

<div data-mb-solution="csf02-axial-positivity-solution" data-mb-for="csf02-axial-positivity">

**2.2　沿极轴改变支撑函数。** 令 $z=n\cdot e_3$。在非极点，将 $F(z)=r+sz^2$ 代入解答 1.5，两个特征值为
$$
r-sz^2,\qquad r+2s-3sz^2 .
$$
两极处这两个表达式都给 $r-s$，与该处的标量算子一致。因 $s>0$、$z^2\le1$，两个特征值的最小值均为 $r-s$，因此处处正定当且仅当 $r>s$。在 $r=s$ 时，只有两极退化，且两特征值都为零，所以 $dp$ 在两极的秩为零，在其他点的秩为二。

</div>

<div data-mb-solution="csf02-interior-tangent-ball-solution" data-mb-for="csf02-interior-tangent-ball">

**2.3　一个内切球。** 沿引理 2.1 的大圆，速度单位化，所以 $r(t)\ge\varepsilon$。在 $0\le \vartheta\le\pi$ 内，积分核 $\sin(\vartheta-t)$ 非负。因此
$$
h(m)-p(n)\cdot m
\ge\varepsilon\int_0^\vartheta\sin(\vartheta-t)\,dt
=\varepsilon(1-\cos\vartheta)
=\varepsilon(1-n\cdot m).
$$
当 $m=n$ 时两侧均为零。记 $b=p(n)-\varepsilon n$。该球在方向 $m$ 上的极大读数为
$b\cdot m+\varepsilon=p(n)\cdot m+\varepsilon(1-n\cdot m)\le h(m)$。因此球满足每一条半空间约束，包含于 $K_h$。在 $m=n$ 时达到等号，球的接触点 $b+\varepsilon n$ 恰为 $p(n)$。

</div>

<div data-mb-solution="csf02-l4-nonsmooth-support-solution" data-mb-for="csf02-l4-nonsmooth-support">

**2.4　四次方凸体的支撑正则性。** 对 $n=(n_1,n_2,n_3)$，记 $S=\sum_i|n_i|^{4/3}$。用共轭指数 $4,4/3$ 的 Hölder 不等式，在 $K_4$ 中有 $x\cdot n\le S^{3/4}$。取
$$
x_i=\frac{\operatorname{sgn}(n_i)|n_i|^{1/3}}{S^{1/4}}
$$
便知 $\sum_i|x_i|^4=1$ 且 $x\cdot n=S^{3/4}$，所以 $h_{K_4}(n)=S^{3/4}$。沿所给曲线，它等于 $\big((1-t^2)^{2/3}+|t|^{4/3}\big)^{3/4}$。由一元 Taylor 展开，这是 $1+\tfrac34|t|^{4/3}+O(t^2)$。该表达式关于 $t$ 为偶函数，中心二阶差商为 $\tfrac32|t|^{-2/3}+O(1)$，趋于正无穷，所以在 $t=0$ 无有限的二阶导数。

</div>

<div data-mb-solution="csf02-minkowski-sum-contact-solution" data-mb-for="csf02-minkowski-sum-contact">

**2.5　同法向的接触点相加。** 对 $x_i\in K_i$ 可以分别最大化 $x_i\cdot n$，因此 $(x_1+x_2)\cdot n$ 的最大值为 $h_1(n)+h_2(n)$，惟一达到该值的点为 $p_1(n)+p_2(n)$。这里若某个分量未达到自己的最大值，另一个分量无法补足差额。

任一紧凸集等于其全部支撑半空间的交。确实，若 $x$ 在集合外，取最近点 $y$，对从 $y$ 指向任一集合内点 $z$ 的线段沿初始方向求距离平方的导数，得 $(x-y)\cdot(z-y)\le0$。故在方向 $n=(x-y)/|x-y|$ 上，集合的最大读数为 $y\cdot n<x\cdot n$，这一半空间排除 $x$。应用于紧凸集 $K_1+K_2$，它正是由支撑函数 $h_1+h_2$ 求交得到的凸体。又有 $R_{h_1+h_2}=R_{h_1}+R_{h_2}>0$，故定理 2.2 给出其正曲率边界。

</div>
