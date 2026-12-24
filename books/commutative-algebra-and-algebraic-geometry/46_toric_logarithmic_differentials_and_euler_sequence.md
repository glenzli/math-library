# 第四十六章　光滑环面概形的对数微分与 Euler 序列：射线除子如何控制切丛

前两章把扇面转化为除子类群与分次坐标，并且发现每张光滑仿射图的坐标来自一组对偶格基。沿着同一结构可以进一步研究微分形式和切丛。普通坐标微分依赖所在图，但环面上的字符对数微分只依赖格向量；它们在边界处虽有一阶极点，却能构成一个全局平凡的对数微分层。通过要求这些形式在每个边界除子上的留数消失，可以恢复普通余切丛。再把格的精确序列与射线变量联系起来，便得到 Euler 序列、典范除子和切丛的总 Chern 类。这样一个光滑环面概形的基本特征类就能由射线除子直接表达。

## 46.1 对数微分的全局格基

设 $\Sigma$ 为光滑有限扇面，极大锥均满维，$X=X_\Sigma$ 为对应光滑环面概形，$T=\operatorname{Spec}k[M]$ 为其稠密环面。沿用[类群精确序列](44_toric_divisor_class_groups_and_q_factoriality.md)中的射线除子 $D_\rho$，置约化边界
$$
 D=\sum_{\rho\in\Sigma(1)}D_\rho .
$$
在任一光滑极大锥 $\sigma$ 上，其原始射线 $v_{\rho_i}$ 组成 $N$ 的整数基，令 $m_i$ 为对偶基。对应仿射图 $U_\sigma$ 的坐标是 $z_i=\chi^{m_i}$。在该图中边界为坐标超平面的并 $z_1\cdots z_n=0$，其中 $D_{\rho_i}$ 由 $z_i=0$ 定义；锥外射线的除子不与此图相交。

定义沿约化边界的对数微分层 $\Omega^1_X(\log D)$：在这样一张坐标图上，它是由有理微分 $dz_i/z_i$ 为局部基的自由层。图的公共开集上角色坐标通过整指数单项式互相转换，部分坐标可能已倒转；在开重叠图上，这些微分之间的转换仍为整线性组合，所以可以粘合。这里写 $d\log z_i$ 只是记号 $dz_i/z_i$，不是在 $k$ 中选取对数函数。

**命题。** 有自然同构
$$
 \boxed{M\otimes_{\mathbb Z}\mathcal O_X
 \xrightarrow{\ \sim\ }\Omega^1_X(\log D),\qquad
 m\otimes f\longmapsto f\,d\log\chi^m.}
$$
**证明。** 在稠密环面上，$d\log(\chi^m\chi^{m'})=d\log\chi^m+d\log\chi^{m'}$，故由格的加法产生上述层映射。在任一光滑极大锥图，其对偶基 $m_i$ 映为 $dz_i/z_i$，恰是所定义对数微分的局部基，因此是该图上的同构。各图的映射都由同样的有理微分定义，在重叠图相容，故给全局同构。这个论证在任意底域特征有效：局部的基变换来自整数格基之间的可逆整矩阵，其行列式为 $\pm1$，约化到任何特征仍然可逆。

在 $D_{\rho_i}$ 上定义对数微分的留数为 $dz_i/z_i$ 的系数限制到 $z_i=0$；对其他基微分留数为零。由 $m=\sum_i\langle m,v_{\rho_i}\rangle m_i$，得到不变的公式
$$
 \operatorname{res}_\rho(d\log\chi^m)=\langle m,v_\rho\rangle\big|_{D_\rho}.
$$
在这里整数视为底域中的标量。这一公式也证明不同图上的留数定义相容。

## 46.2 留数序列与环面 Euler 序列

局部看，一个对数微分 $\sum_i f_i dz_i/z_i$ 为普通正则微分，当且仅当每个 $f_i$ 都被 $z_i$ 整除。这等价于全部留数在对应 $D_{\rho_i}$ 上为零。另一方面，各个留数可独立指定：在每张图上任意给出 $f_i\bmod z_i$，都可以选取提升 $f_i$。因此有正合序列
$$
 0\longrightarrow\Omega^1_X\longrightarrow
 M\otimes_\mathbb Z\mathcal O_X
 \xrightarrow{\ \mathrm{res}\ }
 \bigoplus_{\rho\in\Sigma(1)}\mathcal O_{D_\rho}
 \longrightarrow0 .
$$
射线赋值矩阵决定了这个留数映射的各分量。它给下一步的普通向量丛正合序列。

上一章对于光滑扇的整数类群精确序列为
$$
 0\to M\xrightarrow{\nu}\mathbb Z^{\Sigma(1)}
    \to\operatorname{Cl}(X)\to0.
$$
末端群在光滑扇情形自由，因此与 $\mathcal O_X$ 张量后仍正合。把 $M\otimes\mathcal O_X$ 视为 $\mathcal O_X^r$ 的子层（$r=|\Sigma(1)|$）。又每个 $D_\rho$ 为 Cartier 除子，故
$\mathcal O_X(-D_\rho)\subset\mathcal O_X$ 是其理想层；在锥图上相应包含为乘以 $z_i$，或者锥外除子缺席时为恒等。

由此得到从 $\bigoplus_\rho\mathcal O_X(-D_\rho)$ 经包含至 $\mathcal O_X^r$，再经类群次数投影到 $\operatorname{Cl}(X)\otimes\mathcal O_X$ 的态射。

**定理（光滑环面 Euler 序列）。** 以上态射组成正合序列
$$
 \boxed{0\to\Omega^1_X\to
  \bigoplus_{\rho}\mathcal O_X(-D_\rho)
  \longrightarrow\operatorname{Cl}(X)\otimes_{\mathbb Z}\mathcal O_X
  \to0.}
$$

**证明。** 因完整次数投影的核是 $M\otimes\mathcal O_X$，限制投影的核便是
$(M\otimes\mathcal O_X)\cap\bigoplus_\rho\mathcal O_X(-D_\rho)$。
这个交集恰表示那些对数微分在每个射线除子上的留数为零的形式：其第 $\rho$ 坐标是由格配对 $\langle m,v_\rho\rangle$ 给出的函数，要求它在 $D_\rho$ 的限制为零正是属于 $\mathcal O_X(-D_\rho)$。由留数序列，交集为 $\Omega_X^1$。最后在任一光滑极大锥图上，[上一章](45_cox_graded_coordinates_and_degree_zero_charts.md)证明锥外射线的除子类构成类群的自由基，而这些除子不与该图相交，它们的 $\mathcal O_X(-D_\rho)$ 在该图上就是整份结构层。因此通过锥外项即可任意实现目标上的各个基分量，证明局部满射。诸图覆盖全空间，所以全局正合。

两端和中间项均为局部自由层，故取对偶得切丛 Euler 序列
$$
 0\to\operatorname{Hom}(\operatorname{Cl}(X),\mathbb Z)\otimes\mathcal O_X
   \to\bigoplus_{\rho}\mathcal O_X(D_\rho)
   \to T_X\to0.
$$
非光滑情况下类群可能有挠，且普通余切层未必局部自由，以上证明的正合向量丛形式不能原样套用。

## 46.3 典范除子与总 Chern 类

固定一组格基 $m_1,\ldots,m_n$，令
$$
 \omega=d\log\chi^{m_1}\wedge\cdots\wedge d\log\chi^{m_n}.
$$
这是环面上处处非零正则顶次微分，可视为 $X$ 上的非零有理顶次形式。在光滑极大锥图，换成该锥对偶基后，$\omega$ 只差一个行列式 $\pm1$ 的标量，写成
$$
 \pm\frac{dz_1\wedge\cdots\wedge dz_n}{z_1\cdots z_n}.
$$
在每个边界素除子的泛点恰有一阶极点，无零点；而在稠密环面内没有零极点。因此典范除子可以选为
$$
 \boxed{K_X=-\sum_{\rho}D_\rho.}
$$
这也可由余切 Euler 序列取行列式验证：末端平凡丛的行列式平凡，故 $\det\Omega_X^1\simeq\bigotimes_\rho\mathcal O_X(-D_\rho)$，正好对应同一类。

在光滑概形的 Chow 环中记 $d_\rho=c_1(\mathcal O_X(D_\rho))$，使用向量丛正合序列的 Whitney 乘法公式。平凡丛总 Chern 类为一，而线丛 $\mathcal O_X(D_\rho)$ 的总类为 $1+d_\rho$。由切丛序列立即得到
$$
 \boxed{c(T_X)=\prod_\rho(1+d_\rho),\qquad
 c_1(T_X)=\sum_\rho d_\rho,\qquad
 c_2(T_X)=\sum_{\rho<\eta}d_\rho d_\eta.}
$$
这里最后一项按任意固定射线顺序取所有不同射线的无序对。取 Chow 环中的相应分次即可，超过维数的高阶项为零。这一公式把切丛特征类化成除子乘积，而下一章将用曲面扇直接计算这些乘积。

**例。** 在 $\mathbb P^n$ 的光滑标准扇中有 $n+1$ 条射线，且全部射线除子类为同一超平面类 $H$，类群为 $\mathbb Z$。于是 Euler 序列化为
$$
 0\to\mathcal O_X\to\mathcal O_X(H)^{\oplus(n+1)}
       \to T_X\to0.
$$
这是熟悉的射影空间切丛 Euler 序列。由总 Chern 类公式得 $c(T_X)=(1+H)^{n+1}$（在 Chow 环中截断到次数 $n$），$K_X=-(n+1)H$。

## 习题

<div data-mb-exercise="ch46-ex01">

在光滑二维锥 $\langle(1,0),(1,1)\rangle$ 上取局部坐标 $z_1,z_2$（按对偶基）。计算 $d\log\chi^{(2,3)}$ 的 $d\log z_i$ 系数与两个边界留数；特征二时如何理解这些整数系数？

</div>

<div data-mb-exercise="ch46-ex02">

在局部坐标图 $\mathbb A^2=\operatorname{Spec}k[z_1,z_2]$ 上取边界 $z_1z_2=0$。判定对数微分形式 $z_1z_2\, dz_1/z_1+(1+z_2)\,dz_2/z_2$ 是否为普通正则微分，并指出哪一项留数不为零。

</div>

<div data-mb-exercise="ch46-ex03">

对 $\mathbb P^1\times\mathbb P^1$，记两组边界除子类为 $H_1,H_2$，每组有两个。写出切丛 Euler 序列、典范除子类与前两阶 Chern 类（可以先不化简 $H_i^2$）。

</div>

<div data-mb-exercise="ch46-ex04">

对于上一章吹起 $\mathbb P^2$ 的光滑环面扇，四个边界除子类为 $H-E,E,H-E,H$。用典范除子公式求 $K_X$，并写出切丛 Euler 序列的中间线丛之和。

</div>

<div data-mb-exercise="ch46-ex05">

在任意光滑极大锥图上，说明为何环面 Euler 序列的类群投影为满射，并解释若锥只是单纯形而非整基光滑锥，该论证在哪一步失去保证。

</div>
