# 第三十八章　如果只有两种常主曲率，超曲面为什么只能局部是乘积

在球面上可以将两个低维球面按正交方向组合成一张超曲面，每个方向族各有一个固定主曲率。反过来，若一张一般超曲面恰有两个不同的常主曲率，它是否可能有完全不同的局部形状？我们将用 Codazzi 方程证明两个主方向分布必须平行，再利用 Gauss 方程限制曲率的乘积。在欧氏空间和单位球面中，这些条件已足够直接构造出相应的局部柱面或球面乘积。

## 38.1 两个常特征值如何锁定方向分布

设 $M^n$ 是常截面曲率 $c$ 的 $(n+1)$ 维环境中的连通双侧光滑浸入超曲面，形算子采用[第 36 章](36_space_form_parallel_jacobi_and_surface_tubes.md)约定 $S=-\overline\nabla\nu$。假设在所讨论区域上恰具有两个不同的常主曲率 $\lambda,\mu$，重数分别为正整数 $p,q$，$p+q=n$。记相应的正交主方向丛为 $E_\lambda,E_\mu$；它们光滑，例如 $E_\lambda$ 的投影是 $(S-\mu I)/(\lambda-\mu)$。

常曲率环境的 Codazzi 方程是

$$
(\nabla_X S)Y=(\nabla_Y S)X ,
\tag{38.1}
$$

因为环境曲率作用在切向量 $X,Y$ 和法向 $\nu$ 上的法向联络项为零；具体从 $\overline R(X,Y)\nu=0$ 的切向部分展开 $-\overline\nabla_X(SY)+\overline\nabla_Y(SX)+S[X,Y]$，即得 (38.1)。

若 $X\in E_\lambda,Y\in E_\mu$，利用特征值常数，

$$
(\nabla_X S)Y=(\mu I-S)\nabla_XY,\qquad
(\nabla_Y S)X=(\lambda I-S)\nabla_YX.
$$

左边属于 $E_\lambda$、右边属于 $E_\mu$。二者相等且两个子丛交为零，因此皆为零，给

$$
\nabla_XY\in E_\mu,\qquad \nabla_YX\in E_\lambda .
$$

再对 $X,X'\in E_\lambda$，由度量相容性及上式，$\langle\nabla_XX',Y\rangle=-\langle X',\nabla_XY\rangle=0$，故 $\nabla_XX'\in E_\lambda$。同理 $\nabla_YY'\in E_\mu$。于是两个主方向丛实际上对任意切方向的协变导数都封闭：它们都是平行分布。

由于 $R^M(X,Y)$ 由协变导数组成，也保持这些分布。取不同分布中的单位向量 $X,Y$，即有 $\langle R^M(X,Y)Y,X\rangle=0$。另一方面 Gauss 方程给主方向混合平面的曲率 $K_M(X,Y)=c+\lambda\mu$，所以

$$
\boxed{\lambda\mu=-c.}
\tag{38.2}
$$

这并非仅依赖两个特征值互异；常数条件用于消除空间导数，若两个特征值随位置而变化，方向分布不能由上述计算断言平行。

## 38.2 带两个常主曲率的欧氏超曲面是广义圆柱

在 $\mathbb R^{n+1}$ 中，$c=0$，由 (38.2) 且 $\lambda\ne\mu$，不妨记 $\lambda\ne0,\mu=0$。用 $x$ 表示位置向量，$D$ 为环境平直导数。Gauss 公式写成

$$
D_ZY=\nabla_ZY+\langle SZ,Y\rangle\nu .
$$

若 $Y\in E_0$，则 $\langle SZ,Y\rangle=\langle Z,SY\rangle=0$，而 $\nabla_ZY\in E_0$，故环境导数也始终留在 $E_0$ 内。这意味着在连通区域中，这个 $q$ 维环境向量子空间是固定的，记为 $W$：可沿任意光滑路径用子空间内的平行标架求导，平直搬运保持该子空间，所以不会随着基点改变。

考虑中心映射

$$
C=x+\nu/\lambda .
$$

因为 $D_Z\nu=-SZ$，有 $dC(Z)=Z-SZ/\lambda$；它在 $E_\lambda$ 为零，在 $E_0=W$ 上等于恒等。特别 $C$ 在 $W^\perp$ 上的投影是常向量 $C_0$。由于 $\nu$ 与 $W$ 正交，在 $W^\perp$ 上的 $x$ 投影满足

$$
\|x_{W^\perp}-C_0\|=\|\nu/\lambda\|=1/|\lambda|.
$$

而 $x_W$ 可以在 $W$ 中局部独立变化。精确地，$x$ 的切空间是 $E_\lambda\oplus W$，维数正好为球面 $S^p(1/|\lambda|)$ 与 $W$ 的乘积的维数，导数给局部同构，所以由逆函数定理，浸入像局部是

$$
S^p(1/|\lambda|)\times\mathbb R^q
$$

经环境刚性运动后的开片。这个分类是局部的，不需要假定完备或嵌入，也不单凭它断言原超曲面覆盖整个圆柱。

## 38.3 单位球面中两个固定环境子空间如何出现

现在在单位球面 $S^{n+1}\subset\mathbb R^{n+2}$ 中，$c=1$，于是 $\lambda\mu=-1$。将浸入位置记为 $x$，法向 $\nu$ 既与 $x$ 又与超曲面的切空间正交。设

$$
F=\frac{\mu x+\nu}{\mu-\lambda},\qquad
G=\frac{-\lambda x-\nu}{\mu-\lambda}.
\tag{38.3}
$$

它们满足 $F+G=x$，且由 $\lambda\mu=-1$、$\langle x,\nu\rangle=0$、两者均为单位向量得到

$$
\langle F,G\rangle=0,\qquad
\|F\|^2=\frac{1}{1+\lambda^2}=r^2,\quad
\|G\|^2=\frac{1}{1+\mu^2}=s^2,\quad r^2+s^2=1.
$$

对切向量求导，球中法向的环境导数仍为 $D_Z\nu=-SZ$，故 $dF$ 在 $E_\lambda$ 上等于恒等、在 $E_\mu$ 上为零，$dG$ 相反。

令环境子丛 $V_\lambda=\operatorname{span}(F,E_\lambda)$，$V_\mu=\operatorname{span}(G,E_\mu)$。二者正交，维数分别为 $p+1,q+1$，和为 $n+2$。球内超曲面的环境 Gauss 公式给

$$
D_ZY=\nabla_ZY+\langle SZ,Y\rangle\nu-\langle Z,Y\rangle x.
$$

当 $Y\in E_\lambda$ 时，第一项仍在 $E_\lambda$；后两项合为 $\langle Z,Y\rangle(\lambda\nu-x)$。由 (38.3)，

$$
\lambda\nu-x=\lambda(\mu-\lambda)F,
$$

因为 $\lambda\mu+1=0$。所以 $D_ZY$ 留在 $V_\lambda$ 中，$D_ZF=dF(Z)$ 也在其中。同理 $\mu\nu-x=\mu(\lambda-\mu)G$，故 $V_\mu$ 同样在环境导数下不变。沿路径平行搬运可知这两个环境子空间都是固定的。

## 38.4 球面乘积分类的结论

因此 $F$、$G$ 分别映到固定正交子空间中的球 $S^p(r)$、$S^q(s)$，而 $(F,G)$ 的导数在两个对应切方向上是恒等。其维数恰为 $n$，故为局部微分同胚，而且诱导度量恰是两个球的乘积度量。由 $x=F+G$，在适当正交坐标中原浸入局部即

$$
\boxed{S^p(r)\times S^q(s)\subset S^{n+1}(1),
\qquad r^2+s^2=1.}
\tag{38.4}
$$

两个主曲率分别具有绝对值 $s/r$ 与 $r/s$，符号相反。反过来，对任意 $r,s>0,r^2+s^2=1$，在乘积 $x=(ru,sv)$（$\|u\|=\|v\|=1$）上取 $\nu=(su,-rv)$，直接求导得到主曲率 $-s/r$（重数 $p$）及 $r/s$（重数 $q$）。所以猜测的球面乘积全部真实出现，也没有其他局部可能。环境曲率为负的情况由 (38.2) 知两常主曲率同号但仍可不同；本章只分类欧氏及单位球面的情形，不将球面乘积公式强行用于双曲空间。

下一章将研究整张闭合球面乘积，计算沿法向移动的焦集、最小平均曲率的位置，以及其精确的面积二阶指标。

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
