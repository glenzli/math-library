# 第三十八章　如果只有两种常主曲率，超曲面为什么只能局部是乘积

本章研究恰有两个不同常主曲率的超曲面。通过 Codazzi 方程证明两个主方向分布的平行性，再由 Gauss 方程得到两个主曲率乘积的约束。在欧氏空间及单位球面中，利用环境平直导数可进一步确定相应的局部广义圆柱和球面乘积分类。

## 38.1 两个常特征值如何锁定方向分布

设 $M^n$ 是常截面曲率 $c$ 的 $(n+1)$ 维环境中的连通双侧光滑浸入超曲面，形算子采用[第 36 章](36_space_form_parallel_jacobi_and_surface_tubes.md)约定 $S=-\overline\nabla\nu$。假设在所讨论区域上恰具有两个不同的常主曲率 $\lambda,\mu$，重数分别为正整数 $p,q$，$p+q=n$。记相应的正交主方向丛为 $E_\lambda,E_\mu$。光滑正交投影 $(S-\mu I)/(\lambda-\mu)$ 的像为 $E_\lambda$、核为 $E_\mu$；其秩由连续的整数值迹确定，故在连通区域上恒定，给出光滑子丛。

常曲率环境的 Codazzi 方程是

$$
(\nabla_X S)Y=(\nabla_Y S)X ,
\tag{38.1}
$$

因为常截面曲率张量满足 $\overline R(X,Y)\nu=c(\langle Y,\nu\rangle X-\langle X,\nu\rangle Y)=0$。具体从 $\overline R(X,Y)\nu=0$ 的切向部分展开 $-\overline\nabla_X(SY)+\overline\nabla_Y(SX)+S[X,Y]$，即得 (38.1)。

若 $X\in E_\lambda,Y\in E_\mu$，利用特征值常数，

$$
(\nabla_X S)Y=(\mu I-S)\nabla_XY,\qquad
(\nabla_Y S)X=(\lambda I-S)\nabla_YX.
$$

左边属于 $E_\lambda$、右边属于 $E_\mu$。二者相等且两个子丛交为零，因此皆为零，给

$$
\nabla_XY\in E_\mu,\qquad \nabla_YX\in E_\lambda .
$$

进一步对 $X,X'\in E_\lambda$，由度量相容性及上式得 $\langle\nabla_XX',Y\rangle=-\langle X',\nabla_XY\rangle=0$，故 $\nabla_XX'\in E_\lambda$。同理，$\nabla_YY'\in E_\mu$。因此两个主方向丛均在任意切方向的协变导数下保持不变，即均为平行分布。

由于 $R^M(X,Y)$ 由协变导数组成，也保持这些分布。取不同分布中的单位向量 $X,Y$，即有 $\langle R^M(X,Y)Y,X\rangle=0$。另一方面 Gauss 方程给主方向混合平面的曲率 $K_M(X,Y)=c+\lambda\mu$，所以

$$
\boxed{\lambda\mu=-c.}
\tag{38.2}
$$

上述平行性不仅要求两个特征值互异，还使用了常数条件以消去特征值的方向导数。若两特征值随位置变化，则不能直接由上述计算推出分布平行。

## 38.2 带两个常主曲率的欧氏超曲面是广义圆柱

在 $\mathbb R^{n+1}$ 中，$c=0$，由 (38.2) 且 $\lambda\ne\mu$，不妨记 $\lambda\ne0,\mu=0$。用 $x$ 表示位置向量，$D$ 为环境平直导数。Gauss 公式写成

$$
D_ZY=\nabla_ZY+\langle SZ,Y\rangle\nu .
$$

若 $Y\in E_0$，则 $\langle SZ,Y\rangle=\langle Z,SY\rangle=0$，而 $\nabla_ZY\in E_0$，故环境导数也始终留在 $E_0$ 内。这意味着在连通区域中，这个 $q$ 维环境向量子空间是固定的，记为 $W$：在任一分段光滑路径上，将 $E_0$ 的诱导联络作平行移动。由于 $D$ 对该子丛封闭，沿路径在子丛内平行的向量亦满足环境方程 $D_tV=0$，故为固定环境向量。由任意起点的 $q$ 维基沿路径保持，及连通性给出的路径连通性，知该子空间在整个连通区域固定。

考虑中心映射

$$
C=x+\nu/\lambda .
$$

因为 $D_Z\nu=-SZ$，有 $dC(Z)=Z-SZ/\lambda$；它在 $E_\lambda$ 为零，在 $E_0=W$ 上等于恒等。特别是 $dC$ 的像在 $W$ 内，因此 $C$ 在固定子空间 $W^\perp$ 上的投影导数恒为零；由连通性，该投影为常向量 $C_0$。由于 $\nu$ 与 $W$ 正交，在 $W^\perp$ 上的 $x$ 投影满足

$$
\|x_{W^\perp}-C_0\|=\|\nu/\lambda\|=1/|\lambda|.
$$

另一方面，$x_W$ 可在 $W$ 内局部独立变化。精确而言，$x$ 的切空间是 $E_\lambda\oplus W$，其维数等于球面 $S^p(1/|\lambda|)$ 与 $W$ 的乘积维数，且导数为线性同构。由逆函数定理，浸入的局部像为

$$
S^p(1/|\lambda|)\times\mathbb R^q
$$

经环境刚性运动后的开子集。这是局部分类，不要求完备性或嵌入性，因而不能仅由此断言原超曲面覆盖整个广义圆柱。

## 38.3 单位球面中两个固定环境子空间如何出现

现在在单位球面 $S^{n+1}\subset\mathbb R^{n+2}$ 中，$c=1$，于是 $\lambda\mu=-1$。将浸入位置记为 $x$，法向 $\nu$ 既与 $x$ 又与超曲面的切空间正交。设

$$
F=\frac{\mu x+\nu}{\mu-\lambda},\qquad
G=\frac{-\lambda x-\nu}{\mu-\lambda}.
\tag{38.3}
$$

它们满足 $F+G=x$，且由 $\lambda\mu=-1$、$\langle x,\nu\rangle=0$ 以及 $|x|=|\nu|=1$ 得到（此处为 $x,\nu$ 的单位性，并非 $F,G$ 本身为单位向量）

$$
\langle F,G\rangle=0,\qquad
\|F\|^2=\frac{1}{1+\lambda^2}=r^2,\quad
\|G\|^2=\frac{1}{1+\mu^2}=s^2,\quad r^2+s^2=1.
$$

对切向量求导，球中法向的环境导数仍为 $D_Z\nu=-SZ$，因为球内 Weingarten 公式为 $\overline\nabla_Z\nu=-SZ$，而单位球面的径向项 $-\langle Z,\nu\rangle x$ 为零，故 $dF$ 在 $E_\lambda$ 上等于恒等、在 $E_\mu$ 上为零，$dG$ 相反。

令环境子丛 $V_\lambda=\operatorname{span}(F,E_\lambda)$，$V_\mu=\operatorname{span}(G,E_\mu)$。二者正交，维数分别为 $p+1,q+1$，和为 $n+2$。球内超曲面的环境 Gauss 公式给

$$
D_ZY=\nabla_ZY+\langle SZ,Y\rangle\nu-\langle Z,Y\rangle x.
$$

当 $Y\in E_\lambda$ 时，第一项仍在 $E_\lambda$；后两项合为 $\langle Z,Y\rangle(\lambda\nu-x)$。由 (38.3)，

$$
\lambda\nu-x=\lambda(\mu-\lambda)F,
$$

因为 $\lambda\mu+1=0$。所以 $D_ZY$ 留在 $V_\lambda$ 中，$D_ZF=dF(Z)$ 也在其中。同理 $\mu\nu-x=\mu(\lambda-\mu)G$，故 $V_\mu$ 同样在环境导数下不变。如 38.2 节，对任一分段光滑路径，子丛内的平行移动亦为环境平直平行移动，故两环境子空间均独立于底点。在连通区域上遂为固定正交子空间。

## 38.4 球面乘积分类的结论

因此 $F$、$G$ 分别取值于两个固定正交环境子空间中的球面 $S^p(r)$、$S^q(s)$，且 $(F,G)$ 的导数在各对应切方向上为恒等映射。其目标维数为 $n$，由逆函数定理知为局部微分同胚，诱导度量为两球面的乘积度量。由 $x=F+G$，在适当的正交坐标下原浸入局部表示为

$$
\boxed{S^p(r)\times S^q(s)\subset S^{n+1}(1),
\qquad r^2+s^2=1.}
\tag{38.4}
$$

由 $r^2=1/(1+\lambda^2)$、$s^2=1-r^2$ 得 $|\lambda|=s/r$，同理 $|\mu|=r/s$；两主曲率符号相反。反之，对任意 $r,s>0,r^2+s^2=1$，在乘积 $x=(ru,sv)$（$\|u\|=\|v\|=1$）上取法向 $\nu=(su,-rv)$，直接求导得到主曲率 $-s/r$（重数 $p$）与 $r/s$（重数 $q$）。因此上述局部分类的各成员均可实现。环境曲率为负时，由 (38.2) 知两个常主曲率同号且仍可互异；本章仅分类欧氏空间及单位球面的情形，双曲空间的分类不直接由上述球面乘积公式推出。

下一章将研究完整的闭球面乘积，计算其法向平行族的焦集、极小成员的半径，以及极小成员的面积二阶变分。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 从 Codazzi 方程独立验证 $\nabla_YX\in E_\lambda$，再证明 $\nabla_XX'\in E_\lambda$（$X,X'\in E_\lambda,Y\in E_\mu$）。这里常特征值条件在哪一步使用？

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 在欧氏空间中，设一个超曲面具有两个不同常主曲率 $0,3$，零主曲率的重数二、非零重数一。给出其局部模型，并构造半径对应的中心映射。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 在单位球面中，$\lambda=2$ 且重数二，另一个常主曲率重数三。求另一个主曲率以及两个固定球因子的半径。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 在单位球面内取 $p=1,q=2,r=3/5,s=4/5$ 的乘积超曲面，以 $\nu=(su,-rv)$ 为法向，计算两主曲率、任一混合主平面的截面曲率及第二因子内的截面曲率。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 常曲率环境 $c=-4$ 中，若存在具有两个不同常主曲率、其中一个为 $1$ 的超曲面，则另一曲率为何？说明为什么本章中的球面乘积分类不能由这个数值关系直接推出。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
