# 第四十章　知道度量和形算子，何时真的能画出一张超曲面

超曲面基本定理刻画给定黎曼度量与自伴形算子可由实际等距浸入实现的条件。本章将切丛与抽象法向丛合并，在此向量丛上构造与环境微分相应的联络，证明 Gauss–Codazzi 方程等价于该联络的平坦性，并在单连通底流形上通过平行平凡化构造欧氏、球面及双曲空间中的浸入。

## 40.1 给定的内在与外在数据

设 $(M^n,g)$ 是连通单连通光滑无边界黎曼流形，$n\ge2$，$\nabla$ 是 Levi-Civita 联络。记 $R^M(X,Y)Z=\nabla_X\nabla_Y Z-\nabla_Y\nabla_X Z-\nabla_{[X,Y]}Z$。给定光滑自伴场 $S:TM\to TM$，记 $h(X,Y)=\langle SX,Y\rangle$，并选定目标空间的常截面曲率 $c$。对实际的带单位法向 $\nu$ 的浸入，仍沿用[第三十八章](38_two_constant_principal_curvatures_and_product_classification.md)的形算子 $S=-\overline\nabla\nu$ 约定。

必要的 Gauss 与 Codazzi 条件分别为

$$
\begin{aligned}
R^M(X,Y)Z&=c(\langle Y,Z\rangle X-\langle X,Z\rangle Y)
+h(Y,Z)SX-h(X,Z)SY ,\\
(\nabla_X S)Y&=(\nabla_Y S)X .
\end{aligned}
\tag{40.1}
$$

对于实际超曲面，将环境导数分解为切向联络及法向 $h$ 两部分，分别计算环境曲率的切向与法向分量，即可导出这两组方程。以下反向证明：仅由给定的抽象 $g,S$ 及上述恒等式即可构造浸入，并证明其在环境等距变换下的唯一性。

## 40.2 欧氏情形：把法线放进一个扩张向量丛

先取 $c=0$。定义带正定度量的丛 $E=TM\oplus\underline{\mathbb R}$，后一因子的单位截面记作 $\nu_0=(0,1)$。规定联系切向和法向的联络

$$
\boxed{D_X(Y,a)=(\nabla_XY-aSX,\ X(a)+h(X,Y)).}
\tag{40.2}
$$

式 (40.2) 对底方向函数线性、对截面满足 Leibniz 法则，故为联络，且是度量联络。确切地，第一分量的交叉项 $-a\langle SX,Z\rangle-b\langle SX,Y\rangle$，与第二分量在求两个截面 $(Y,a),(Z,b)$ 的内积导数时出现的 $a h(X,Z)+b h(X,Y)$ 相消，余下正是度量微分法则。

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

第一式由两次应用 (40.2) 得出：第一次导数的法向分量在第二次导数中产生切向项 $-h(Y,Z)SX$；第二式利用 $\nabla_XY-\nabla_YX-[X,Y]=0$ 整理为协变导数之差。由于 $h$ 由自伴算子 $S$ 确定，第二式在 Codazzi 条件下为零。

对于 $\nu_0$，由 $D_X\nu_0=(-SX,0)$ 可得其切向曲率分量为 $-(\nabla_XS)Y+(\nabla_YS)X$，法向分量为 $-h(X,SY)+h(Y,SX)=0$（两项均来自 $\langle SX,SY\rangle$）。故 $D$ 的平坦性等价于 $c=0$ 时的 (40.1)。因此浸入数据的两个相容条件可统一为扩张联络的曲率为零。

## 40.3 平坦联络如何积分出真实坐标

假设 (40.1) 成立。单连通流形上的平坦向量丛联络具有与路径无关的平行搬运。为说明曲率零的作用，考虑固定端点的路径同伦 $\gamma(s,t)$，沿 $t$ 搬运截面 $V$ 使 $D_tV=0$。曲率恒等式给 $D_tD_sV-D_sD_tV=R^D(\partial_t\gamma,\partial_s\gamma)V=0$；若初端截面固定，则 $D_sV$ 初端零，故沿整条路径为零。终端固定时搬运结果因而不随同伦参数变化。单连通意味着任意两条同端点的分段光滑路径可作固定端点同伦；这里用光滑流形上连续路径同伦可相对边界分段光滑逼近的标准结果，对每个光滑片应用上述计算并按边界连接，得路径无关性。

因此以某一基点的正交标架为初值，平行搬运到所有点。为见光滑性，在任一坐标小球先固定到其中心的路径，再沿坐标径向直线移动到邻域各点；平行移动方程系数及解对端点光滑依赖，且由路径无关性所得与全局定义一致，故得到光滑的全局平行等距平凡化

$$
\Psi:E\longrightarrow M\times\mathbb R^{n+1}.
$$

其平行性意味着对任意截面 $U$，$d(\Psi U)(X)=\Psi(D_XU)$。定义 $\mathbb R^{n+1}$ 值一形式 $\vartheta(X)=\Psi(X,0)$。它是闭的，因为

$$
d\vartheta(X,Y)
=\Psi\big(\nabla_XY-\nabla_YX-[X,Y],\ h(X,Y)-h(Y,X)\big)=0.
$$

单连通性再次保证这一闭一形式有全局原函数（逐环境坐标应用闭一形式沿固定端点同伦积分不变的 Stokes 公式） $F:M\to\mathbb R^{n+1}$，例如选基点 $p_0$，沿任一路径积分 $\vartheta$ 得 $F(p)-F(p_0)$，路径独立。故

$$
dF(X)=\Psi(X,0),\qquad \nu=\Psi(\nu_0).
$$

第一式保证 $dF$ 等距地嵌入每个切空间，所以 $F$ 是等距浸入；第二式给光滑单位法向，且 $d\nu(X)=\Psi(-SX,0)=-dF(SX)$。因此 $F$ 的形算子正是给定 $S$。

若已有两个带指定单位法向的浸入且具有相同的 $g,S$，各自的环境平行标架给出 (40.2) 的平行平凡化。任意两个平行等距平凡化相差一个固定正交矩阵（由连通性及平行标架间的常系数变换得到），设此固定正交矩阵为 $A$，则 $dF_2=A\,dF_1$，所以 $F_2-AF_1$ 为常向量；两指定法向亦有 $\nu_2=A\nu_1$。因此两个带法向的浸入相差一个刚性运动。这是固定底流形参数及指定法向的唯一性，并不要求或保证浸入为嵌入。

## 40.4 球面或双曲环境：加入位置方向

当 $c\ne0$，令 $k=\sqrt{|c|},\epsilon=\operatorname{sgn}c$，并记 $E=TM\oplus\underline{\mathbb R}\nu_0\oplus\underline{\mathbb R}\zeta_0$。赋丛度量

$$
\langle(Y,a,b),(Z,d,e)\rangle_E
=\langle Y,Z\rangle+ad+\epsilon be.
$$

当 $c>0$ 时该度量正定，当 $c<0$ 时为 Lorentz 型（恰有一个负平方方向）。定义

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

此时无须另行积分一形式，因为位置截面已经给出原函数。由 $D_X\zeta_0=k(X,0,0)$ 得 $dF(X)=\Psi(X,0,0)$。又 $\langle F,F\rangle_\epsilon=\epsilon/k^2=1/c$。若 $c>0$，所得位置位于半径 $1/\sqrt c$ 的球面；若 $c<0$，以一个负平方方向作为 Lorentz 时间坐标，则 $\langle F,F\rangle_\epsilon=-1/k^2$ 的双曲面分成两个由时间坐标符号区分的连通分支；由底空间连通性知像位于其中一支，选择初始平凡化可置于未来支。由于 $dF$ 保持内积，$F$ 为相应空间形 $Q_c^{n+1}$ 的等距浸入。单位法向 $\nu$ 与位置及切方向均正交，故它是目标球面或双曲空间内的单位法向。由 $d\nu(X)=-dF(SX)$ 知该环境导数已切于浸入像，投影到空间形的切空间后仍相同，故空间形内的形算子正是 $S$。唯一性论证同上：两个平行平凡化相差恒定的内积等距线性变换，它在相应空间形上诱导等距映射；负曲率时两浸入均位于选定的未来支，且恒定 Lorentz 等距线性变换把第一浸入的任意一点送到该支，故将整个连通分支送到自身。

## 40.5 为什么要区分局部与全局

以上给出超曲面基本定理：在连通单连通底空间上，若光滑自伴形算子与黎曼度量满足对应的 Gauss–Codazzi 方程，则存在具有该指定法向数据的等距浸入，其目标为相应的单连通常曲率空间，且在环境刚性运动下唯一。局部情形可在足够小的单连通坐标域上应用该定理。

若底空间非单连通，仍可在其万有覆盖上按上述步骤构造浸入，但平行平凡化可能有非平凡 holonomy（闭路平行移动作用），欧氏情形的闭一形式也可能具有非零周期，因此构造的浸入未必可下降。即使 $D$ 平坦，也不能由此保证全局原函数存在。例如平直环面配以 $S=0$，满足 $c=0$ 的全部相容方程。若存在全局等距浸入到欧氏 $(n+1)$ 维空间，则法向处处恒定，浸入像位于同一仿射 $n$ 平面。浸入的导数在该平面内可逆，故其像为开集；然而紧环面的像为非空紧集，而 $\mathbb R^n$ 中不存在非空开紧子集（紧集为闭集，由连通性若同时开闭且非空则为整个 $\mathbb R^n$，但后者非紧），矛盾。由此可见全局周期障碍不能由局部 Gauss–Codazzi 恒等式排除。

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

**练习 40.4。** 若 $S=\lambda I$ 为常数倍恒等映射，求满足 (40.1) 时底空间的截面曲率。说明为何不能在具有任意其他常截面曲率的底空间上实现指定的 $S$。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 对平直圆柱 $M=(\mathbb R/L\mathbb Z)\times\mathbb R$、度量 $du^2+dv^2$，取 $S=0,c=0$。在万有覆盖上写出 (40.2) 的平凡化及浸入，说明联络 holonomy 虽平凡，所得浸入为何仍不能下降。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
