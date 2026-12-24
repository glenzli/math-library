# 第四十章　知道度量和形算子，何时真的能画出一张超曲面

超曲面的第一基本形式描述沿曲面测量的长度，第二基本形式描述法向如何转动。此前我们使用 Gauss 和 Codazzi 方程限制曲面的主曲率，但满足这些方程的抽象数据是否一定来自某张实际曲面，还需证明。关键是把切空间和假想的单位法向放进一个共同向量丛，并规定它们怎样一起作环境平行搬运。Gauss–Codazzi 方程恰好使这套联络平坦；只要底空间单连通，就能将其积分为真实的空间坐标。

## 40.1 给定的内在与外在数据

设 $(M^n,g)$ 是连通单连通光滑黎曼流形，$n\ge2$，$\nabla$ 是 Levi-Civita 联络。记 $R^M(X,Y)Z=\nabla_X\nabla_Y Z-\nabla_Y\nabla_X Z-\nabla_{[X,Y]}Z$。给定光滑自伴场 $S:TM\to TM$，记 $h(X,Y)=\langle SX,Y\rangle$，并选定目标空间的常截面曲率 $c$。对实际的带单位法向 $\nu$ 的浸入，仍沿用[第三十八章](38_two_constant_principal_curvatures_and_product_classification.md)的形算子 $S=-\overline\nabla\nu$ 约定。

必要的 Gauss 与 Codazzi 条件分别为

$$
\begin{aligned}
R^M(X,Y)Z&=c(\langle Y,Z\rangle X-\langle X,Z\rangle Y)
+h(Y,Z)SX-h(X,Z)SY ,\\
(\nabla_X S)Y&=(\nabla_Y S)X .
\end{aligned}
\tag{40.1}
$$

对实际超曲面，可将环境导数分解为切向联络与法向 $h$ 两部分，计算环境曲率的切向及法向即得它们。本章的实质是反过来：只给抽象 $g,S$ 及这些恒等式，在没有实际环境的前提下构造浸入，并控制其唯一性。

## 40.2 欧氏情形：把法线放进一个扩张向量丛

先取 $c=0$。定义带正定度量的丛 $E=TM\oplus\underline{\mathbb R}$，后一因子的单位截面记作 $\nu_0=(0,1)$。规定联系切向和法向的联络

$$
\boxed{D_X(Y,a)=(\nabla_XY-aSX,\ X(a)+h(X,Y)).}
\tag{40.2}
$$

它是度量联络。确切地，第一分量的交叉项 $-a\langle SX,Z\rangle-b\langle SX,Y\rangle$，与第二分量在求两个截面 $(Y,a),(Z,b)$ 的内积导数时出现的 $a h(X,Z)+b h(X,Y)$ 相消，余下正是度量微分法则。

计算其曲率。对纯切截面 $(Z,0)$，

$$
\begin{aligned}
R^D(X,Y)(Z,0)_{\mathrm{tan}}
&=R^M(X,Y)Z-h(Y,Z)SX+h(X,Z)SY,\\
R^D(X,Y)(Z,0)_{\rm nor}
&=(\nabla_Xh)(Y,Z)-(\nabla_Yh)(X,Z).
\end{aligned}
\tag{40.3}
$$

第一式来自两次使用 (40.2)：一次导数的法向分量会在下一次导数中产生切向的 $-h(Y,Z)SX$；第二式将 $\nabla_XY-\nabla_YX-[X,Y]=0$ 代入后便是协变导数差。由于 $h$ 由自伴 $S$ 给出，第二式恰可用 Codazzi 条件消去。

对 $\nu_0$，由 $D_X\nu_0=(-SX,0)$，再计算可得切向曲率为 $-(\nabla_XS)Y+(\nabla_YS)X$，法向贡献 $-h(X,SY)+h(Y,SX)=0$（两项是同一个 $\langle SX,SY\rangle$）。故 $D$ 的平坦性与 $c=0$ 时 (40.1) 等价。这表明曲面存在性的两个兼容条件实际上合并成了一套联络的曲率为零。

## 40.3 平坦联络如何积分出真实坐标

假设 (40.1) 成立。单连通流形上的平坦向量丛联络具有与路径无关的平行搬运。为说明曲率零的作用，考虑固定端点的路径同伦 $\gamma(s,t)$，沿 $t$ 搬运截面 $V$ 使 $D_tV=0$。曲率恒等式给 $D_tD_sV-D_sD_tV=R^D(\partial_t\gamma,\partial_s\gamma)V=0$；若初端截面固定，则 $D_sV$ 初端零，故沿整条路径为零。终端固定时搬运结果因而不随同伦参数变化。单连通意味着任意两条同端点路径可同伦，取分段光滑同伦即可得到路径无关性。

因此以某一基点的正交标架为初值，平行搬运到所有点，得到平滑的全局平行等距平凡化

$$
\Psi:E\longrightarrow M\times\mathbb R^{n+1}.
$$

其平行性意味着对任意截面 $U$，$d(\Psi U)(X)=\Psi(D_XU)$。定义 $\mathbb R^{n+1}$ 值一形式 $\vartheta(X)=\Psi(X,0)$。它是闭的，因为

$$
d\vartheta(X,Y)
=\Psi\big(\nabla_XY-\nabla_YX-[X,Y],\ h(X,Y)-h(Y,X)\big)=0.
$$

单连通性再次保证这一闭一形式有全局原函数 $F:M\to\mathbb R^{n+1}$，例如选基点 $p_0$，沿任一路径积分 $\vartheta$ 得 $F(p)-F(p_0)$，路径独立。故

$$
dF(X)=\Psi(X,0),\qquad \nu=\Psi(\nu_0).
$$

第一式保证 $dF$ 等距地嵌入每个切空间，所以 $F$ 是等距浸入；第二式给光滑单位法向，且 $d\nu(X)=\Psi(-SX,0)=-dF(SX)$。因此 $F$ 的形算子正是给定 $S$。

若已有两个带指定单位法向的浸入且具相同 $g,S$，各自的环境平行标架给 (40.2) 的平行平凡化。任意两个平行等距平凡化只差一个固定正交矩阵（由连通性及平行标架的常系数可见），而原函数只差一个常向量。所以两个带法向的浸入只差刚性运动。这是带参数和指定法向的唯一性；并不表示浸入一定嵌入或具有全局单射性。

## 40.4 球面或双曲环境：加入位置方向

当 $c\ne0$，令 $k=\sqrt{|c|},\epsilon=\operatorname{sgn}c$，并记 $E=TM\oplus\underline{\mathbb R}\nu_0\oplus\underline{\mathbb R}\zeta_0$。赋丛度量

$$
\langle(Y,a,b),(Z,d,e)\rangle_E
=\langle Y,Z\rangle+ad+\epsilon be.
$$

当 $c>0$ 为正定，当 $c<0$ 为 Lorentz 型。定义

$$
\boxed{D_X(Y,a,b)=
(\nabla_XY-aSX+b kX,\ X(a)+h(X,Y),\ X(b)-\epsilon k\langle X,Y\rangle).}
\tag{40.4}
$$

这是度量联络：除了 (40.2) 已核对的切法向配对之外，位置分量产生的交叉项 $bk\langle X,Z\rangle$ 与 $\epsilon b(-\epsilon k\langle X,Z\rangle)$ 相消，同理对另一截面也相消。

按 (40.3) 的办法，曲率在纯切截面上的切向分量为

$$
R^M(X,Y)Z-h(Y,Z)SX+h(X,Z)SY
-c(\langle Y,Z\rangle X-\langle X,Z\rangle Y).
$$

新增的项来自一次导数中 $-\epsilon k\langle Y,Z\rangle\zeta_0$ 与下一次导数中 $D_X\zeta_0=kX$ 的配对，系数 $\epsilon k^2=c$。法向分量仍为 Codazzi 差；位置分量为零，由 $\nabla g=0$ 与无挠条件直接相消。对 $\nu_0$ 的曲率同样仅剩 Codazzi 的切向项（位置分量中的 $h(X,Y)-h(Y,X)$ 为零）；而 $D_X\zeta_0=k(X,0,0)$，故其曲率由切联络无挠、$h$ 与 $g$ 的对称性可知恒零。因此 $D$ 平坦当且仅当 (40.1) 成立。

利用平坦度量联络的平行等距平凡化 $\Psi$，将其映到恒定内积空间 $\mathbb R^{n+2}_\epsilon$；定义

$$
\boxed{F=\Psi(\zeta_0)/k,\qquad \nu=\Psi(\nu_0).}
\tag{40.5}
$$

此时不需要再对一形式作积分，因为位置方向自身已经提供原函数。由 $D_X\zeta_0=k(X,0,0)$ 得 $dF(X)=\Psi(X,0,0)$。又 $\langle F,F\rangle_\epsilon=\epsilon/k^2=1/c$。若 $c>0$，这表示半径 $1/\sqrt c$ 的球面；若 $c<0$，连通性确保像落在双曲面某一支，选择初始平凡化即可置于未来支。由 $dF$ 保内积，$F$ 是相应空间型 $Q_c^{n+1}$ 的等距浸入。单位 $\nu$ 与位置及切方向正交，且 $d\nu(X)=-dF(SX)$，于是球面或双曲空间之内的形算子仍为 $S$。唯一性同上：两个平行平凡化只差恒定内积等距线性变换，它在相应空间型内诱导等距映射。

## 40.5 为什么要区分局部与全局

以上证明给出超曲面基本定理：在连通单连通底空间，光滑自伴形算子和黎曼度量若满足对应 Gauss–Codazzi 方程，则存在带该法向的等距浸入至相应单连通常曲率空间，并且按刚性运动唯一。局部在足够小的单连通坐标域总可使用这一定理。

若底空间不单连通，在万能覆盖上仍能做上述构造，但平行平凡化可能出现非平凡 holonomy（绕闭路搬运的等距作用），或者欧氏情形的闭一形式存在非零周期，导致积分出的坐标无法下降。即使 $D$ 平坦，它也不保证全局原函数存在。例如平直环面配 $S=0$ 满足 $c=0$ 的所有方程。若有全局等距浸入欧氏 $(n+1)$ 维空间，则法向处处常量，像位于同一个仿射 $n$ 平面；浸入导数在该平面可逆，像因而为开集。紧环面的像却是非空紧集，不可能成为非空开紧的 $\mathbb R^n$ 子集。这表明全局周期问题不能被局部 Gauss–Codazzi 恒等式替代。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 在 $(\mathbb R^n,g_{\rm Eucl})$ 上取 $S=0,c=0$。直接写出平行平凡化和浸入，说明给定法向以及刚性运动唯一性。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 在平面坐标 $(u,v)$ 上取欧氏度量和常形算子 $S=\operatorname{diag}(-1/R,0)$，$R>0,c=0$。验证 Gauss–Codazzi，并写出一个具体的等距浸入、相应法向和形算子。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 对 $c\ne0$ 的扩张联络 (40.4)，独立计算 $D_X\zeta_0,D_X\nu_0$ 及 $R^D(X,Y)\zeta_0$，说明最后一项为何恒零而不需曲率假设。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 若 $S=\lambda I$ 为常数，求满足 (40.1) 时底空间的截面曲率；为什么任给任意不同常曲率的底空间都无法实现指定的 $S$？

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 对平直圆柱 $M=(\mathbb R/L\mathbb Z)\times\mathbb R$、度量 $du^2+dv^2$，取 $S=0,c=0$。在万能覆盖写出 (40.2) 的平凡化和浸入，说明虽然联络 holonomy 平凡，为什么该浸入仍不能下降。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
