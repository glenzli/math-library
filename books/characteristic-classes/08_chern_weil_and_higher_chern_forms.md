# 第八章　Chern–Weil 形式与高阶陈类的曲率计算

秩一时，曲率是一张普通二形式，把它除以第六章选定的常数便读出第一陈类。到了高秩，曲率变成矩阵，一次换标架会把不同的分量混在一起。单看某一个位置的曲率，既不能在重叠区拼起来，也很难对应第七章的某个陈类。本章先找出在换标架时不变的系数组合，再检查它们为何闭合、改变联络时改了什么。最后把这些形式与整数陈类的实系数像对上，而不是只得到一组形式上形似陈类的公式。

## 8.1 矩阵形式的曲率

令 $E\to B$ 为第七章的复向量丛，固定 Hermitian 内积。在酉标架中，截面的坐标写成列 $s$，外协变导数写成 $D=d+\Gamma\wedge$，其中 $\Gamma$ 是反 Hermitian 的矩阵一形式。酉联络仍可用第六章的单位分解法构造：对局部求导规则加权，而不是对不同标架下的系数矩阵直接相加。更换为原标架右乘矩阵 $G$ 时，坐标变成 $G^{-1}s$，所以
$$
\Gamma'=G^{-1}\Gamma G+G^{-1}dG,\qquad
F=d\Gamma+\Gamma\wedge\Gamma,\qquad F'=G^{-1}FG.
\tag{8.1}
$$
这里矩阵相乘同时对形式作楔积；展开 $D^2s$ 时，$ds$ 的两项相抵，剩下 $Fs$。这也证明曲率的变换律。对实切向量 $X,Y$，$F(X,Y)$ 可写成 $d\Gamma(X,Y)+[\Gamma(X),\Gamma(Y)]$，是反 Hermitian 矩阵。令
$$
\Theta=\frac{i}{2\pi}F,\qquad
\det(I+z\Theta)=\sum_{j=0}^r z^j C_j(\nabla),\qquad
p_m(\nabla)=\operatorname{tr}(\Theta^m).
\tag{8.2}
$$
$z$ 是形式变量；$C_j$ 是 $2j$ 形式，$p_m$ 是 $2m$ 形式。因为偶数次标量形式的楔积交换，行列式在这里可用通常的多项式定义；不能把一般矩阵一形式也当作交换系数处理。由 (8.1)，这些迹和系数对换标架不变。又 $\Theta^*=\Theta$，其中 $*$ 取矩阵的共轭转置；偶数次形式使 $\overline{\det(I+z\Theta)}=\det(I+z\Theta^{\mathsf T})=\det(I+z\Theta)$（$z$ 取实形式变量），故 $C_j$ 都是实形式，$p_m$ 同理。秩一时 $C_1=\Theta$，和第六章的符号相同。

## 8.2 闭性与换联络的恰当差

**定理 8.1（迹形式的变分）。** 每个 $p_m$ 都闭。若 $\nabla_\tau=\nabla_0+\tau A$（$0\le\tau\le1$）连接两条酉联络，$A$ 是它们的差，属于 $\Omega^1(B;\operatorname{End}E)$，则
$$
p_m(\nabla_1)-p_m(\nabla_0)
=d\left(m\int_0^1\operatorname{tr}\bigl(\tfrac{i}{2\pi}A\wedge\Theta_\tau^{m-1}\bigr)\,d\tau\right).
\tag{8.3}
$$
因此 $C_j(\nabla)$ 也闭，且其 de Rham 上同调类不依赖酉联络。

**证明。** 先在任一局部标架中，对矩阵 $k$ 形式 $T$ 定义
$$
D_\Gamma T=dT+\Gamma\wedge T-(-1)^k T\wedge\Gamma .
$$
直接展开说明它服从带次数符号的乘积法则。对次数分别为 $a,b$ 的矩阵形式，逐个指标交换楔积得
$$
\operatorname{tr}(U\wedge V)=(-1)^{ab}\operatorname{tr}(V\wedge U).
$$
所以 $d\operatorname{tr}T=\operatorname{tr}(D_\Gamma T)$。再将 (8.1) 的 $F$ 代入：
$$
D_\Gamma F=dF+\Gamma\wedge F-F\wedge\Gamma=0;
$$
因为 $d(\Gamma\wedge\Gamma)=d\Gamma\wedge\Gamma-\Gamma\wedge d\Gamma$，接下来两次交叉项和两个三次项都相消。这是 Bianchi 恒等式。因此 $D_\Gamma\Theta^m=0$ 且 $d p_m=0$。

换标架时两条连接形式的非齐次项相同，所以 $A$ 是全局的自同态值一形式。求曲率导数，得到 $\dot F_\tau=dA+\Gamma_\tau\wedge A+A\wedge\Gamma_\tau=D_{\Gamma_\tau}A$。迹内次数为偶的 $\Theta_\tau$ 循环换位不带符号，故
$$
\frac{d}{d\tau}\operatorname{tr}(\Theta_\tau^m)
=m\operatorname{tr}\bigl(\tfrac{i}{2\pi}D_{\Gamma_\tau}A\wedge\Theta_\tau^{m-1}\bigr)
=m\,d\,\operatorname{tr}\bigl(\tfrac{i}{2\pi}A\wedge\Theta_\tau^{m-1}\bigr).
$$
末式用了 $D_{\Gamma_\tau}\Theta_\tau^{m-1}=0$。迹中的一形式与曲率形式都按共轭变换，其乘积取迹拼成全局形式；在酉标架中 $\tfrac{i}{2\pi}A$ 与 $\Theta_\tau$ 都是 Hermitian，取共轭后把一形式循环通过偶数次形式不改符号，所以迹也实。积分得 (8.3)。

最后，交换环上的 Newton 恒等式给
$$
j C_j(\nabla)=\sum_{m=1}^j(-1)^{m-1}C_{j-m}(\nabla)\wedge p_m(\nabla).
\tag{8.4}
$$
例如，对行列式形式取导并乘其形式逆，可以把对数导数写成 $\operatorname{tr}((I+z\Theta)^{-1}\Theta)$，展开逆再比较幂次，就得到此递推；并不需要对曲率逐点作某种对角化。故各 $C_j$ 是 $p_m$ 的有理系数多项式，闭性随之成立；换联络时 $[p_m]$ 不变，而 de Rham 上同调的乘法由闭形式楔积给出，所以 $[C_j]$ 也不变。可参阅 [Auroux, Connections and Chern Classes，§5](https://people.math.harvard.edu/~auroux/215Bs12/13%20Connections%20and%20Chern%20classes.pdf#page=5) 的更一般不变多项式方法。

例如前两项是
$$
C_1=\operatorname{tr}\Theta,\qquad
C_2=\tfrac12\bigl((\operatorname{tr}\Theta)\wedge(\operatorname{tr}\Theta)
                       -\operatorname{tr}(\Theta^2)\bigr).
\tag{8.5}
$$
只有矩阵迹的外积不一定能读出第二陈形式：迹为零并不强迫 $\operatorname{tr}(\Theta^2)$ 为零。

## 8.3 怎样认出它确是第七章定义的类

**定理 8.2（Chern–Weil 表示）。** 在 de Rham 与实奇异上同调的自然识别下，
$$
[C_j(\nabla)]=c_j(E)_{\mathbb R}.
\tag{8.6}
$$
右边是整数陈类到实系数的像；微分形式不反映可能存在的整数挠元。

**证明。** 先看任意底空间上的线丛 $L$。按引理 7.1 中的嵌入，将它等距嵌入平凡 Hermitian 丛：用单位局部标架取各坐标，乘从属的光滑分割函数 $\chi_i$，再除以全局正函数 $(\sum_i\chi_i^2)^{1/2}$。所得纤维嵌入的范数保持不变。因此 $L$ 是某个到 $\mathbb{CP}^N$ 的光滑映射 $f$ 拉回的重言线 $S$，并可先在 $L$ 上取 $S$ 的投影联络的拉回。若 $N=0$，该丛与联络平凡；若 $N\ge1$，限制到标准 $\mathbb{CP}^1$ 给 $H^2(\mathbb{CP}^N;\mathbb R)$ 的同构。投影联络在这条射影直线上的限制仍为它的投影联络；第六章的计算给曲率积分 $-1$，正是 $c_1(S)$ 在该直线上的值。故两个二次类在 $\mathbb{CP}^N$ 上相同。拉回的曲率是原曲率的拉回，第一陈类也自然，故在线丛 $L$ 上相同。定理 8.1 再允许换回任意所给的酉联络。

对一般 $E$，用第七章的旗丛 $p:F(E)\to B$。构造旗丛时可用原来的 Hermitian 内积在每一步取正交补，使 $p^*E$ 分为彼此正交的线丛，给每条线取酉联络。它们的直和联络是块对角的，(8.2) 对这个联络化为各条线的
$$
\prod_i(1+z\Theta_i).
$$
所以它的系数类在旗丛上，按已证的线丛情形，是这些线的第一陈类的基本对称多项式。由第七章 (7.5)，这正是 $c_j(p^*E)_{\mathbb R}$。另一方面，直和联络和 $p^*\nabla$ 同为 $p^*E$ 的酉联络，由定理 8.1 其系数类相等，而 $p^*\nabla$ 的系数形式是 $p^*C_j(\nabla)$。于是 (8.6) 的两边拉到旗丛后相等，再用第七章实系数拉回的单射性即可读回 $B$。

## 8.4 一个不必先算曲率的陈数

**例题 8.3（复射影平面的两个陈数）。** 令 $H=S^*$ 是 $\mathbb{CP}^2$ 上的超平面线，记 $h=c_1(H)$。对复直线 $\ell\subset\mathbb C^3$，邻近的直线可在选定补空间后写成从 $\ell$ 到补空间的线性图像。因此射影平面在 $[\ell]$ 的复切空间自然是 $\operatorname{Hom}(\ell,\mathbb C^3/\ell)$。在复丛层次，有短正合列
$$
0\longrightarrow\operatorname{Hom}(S,S)
\longrightarrow\operatorname{Hom}(S,\underline{\mathbb C}^{3})
\longrightarrow T\mathbb{CP}^2\longrightarrow0 .
$$
第一项由恒等映射标准平凡化；中项是三个 $H$ 的直和。用 Hermitian 内积把正合列光滑分裂，第七章的乘积公式给
$$
c(T\mathbb{CP}^2)=(1+h)^3=1+3h+3h^2.
$$
按复定向，$\langle h^2,[\mathbb{CP}^2]\rangle=1$，所以不论给切丛取哪条酉联络，(8.6) 都给
$$
\int_{\mathbb{CP}^2} C_1\wedge C_1=9,\qquad
\int_{\mathbb{CP}^2} C_2=3.
$$
这里固定的是积分，而不是每一点的曲率矩阵或陈形式系数。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 若秩二时 $\Theta=\begin{pmatrix}\alpha&\beta\\\bar\beta&\delta\end{pmatrix}$，其中 $\alpha,\delta$ 为实二形式，从行列式和迹两条路分别计算 $C_2$，并核对结果。给出一个具体实四维坐标片上的 Hermitian 二形式矩阵，使 $C_1=0$ 而 $C_2\ne0$。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 令 $A=\nabla_1-\nabla_0$，$B=\tfrac{i}{2\pi}A$。由 (8.3)、(8.5) 推出 $C_2(\nabla_1)-C_2(\nabla_0)$ 的一个显式全局三形式原函数，以 $B,\Theta_\tau$ 的迹及 $\tau$ 积分写出。解释为什么这一差不要求逐点为零。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 在 $\mathbb T^4=\mathbb R^4/\mathbb Z^4$ 的平凡复秩二丛上取对角联络形式 $\Gamma=i\,\operatorname{diag}(a_1,a_2)$，其中 $a_1=\sin(2\pi x_1)\,dx_2,\ a_2=\sin(2\pi x_3)\,dx_4$。直接算 $C_2$，证明它不恒为零，但恰当；写出一个周期性三形式原函数并核对积分。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 将例题 8.3 的切丛短正合列用于 $\mathbb{CP}^3$，计算其复切丛的 $c_1,c_2,c_3$。再求任意酉联络的三个数 $\int C_1^3,\ \int C_1\wedge C_2,\ \int C_3$。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 若 $E^*$ 使用对偶联络，证明其曲率矩阵为 $-F^{\mathsf T}$（注意一形式矩阵转置时的楔积符号），并推导对偶陈形式的奇偶变号。对 $E\oplus E^*$ 的直和联络，写出第一、第二陈形式，并判断其余奇数序号的陈形式是否恒为零。

</div>
