# 第八十三章 模不变量 j 的微分关系、分歧与 Schwarzian 方程

模不变量 $j=E_4^3/\Delta$ 将上半平面的点转化为在整数模变换下不变的复数。本章用 Ramanujan 微分系统描述 $j$ 在两类对称点的局部行为，并在不依赖模曲线整体分类的前提下，推出一个只涉及 $j$ 与其导数的三阶微分方程。与直接对无穷乘积逐次求导相比，这条方程将三个模函数都消去，从而使局部反演成为二阶线性微分方程的问题。特别要留意临界点和局部逆分支的适用域。

## 83.1 一阶关系

沿用 $D=(2\pi i)^{-1}d/d\tau$、$P=E_2,Q=E_4,R=E_6$。第81章证明 $Q^3-R^2=1728\Delta$，因而

$$
j=\frac{Q^3}{\Delta},\qquad j-1728=\frac{R^2}{\Delta}.
$$

用 $DQ=(PQ-R)/3$、$D\Delta=P\Delta$ 求导，不需要除以可能消失的 $Q,R$，就得到

$$
Dj=-\frac{Q^2R}{\Delta},\qquad (Dj)^2=Q\,j(j-1728).
$$

因此当 $j\ne0,1728$ 时，$Dj\ne0$，且 $Q=(Dj)^2/[j(j-1728)]$。这两个特殊值对应的临界点确实存在，而不是公式中纯粹的代数候选。

## 83.2 两个对称点的局部展开

设 $\rho=e^{2\pi i/3}=-1/2+i\sqrt3/2$。整数模变换 $S:\tau\mapsto-1/\tau$ 固定 $i$，而 $ST:\tau\mapsto-1/(\tau+1)$ 固定 $\rho$。由权六变换 $R(i)=i^6R(i)=-R(i)$，知 $R(i)=0$；由权四变换 $Q(\rho)=(\rho+1)^4 Q(\rho)$，且乘数非1，得 $Q(\rho)=0$。因为 $\Delta$ 没有零点，判别式恒等式给出 $Q(i)\ne0,\ R(\rho)\ne0$。

实际上 $Q,R$ 此处的零点都是简单零点：

$$
DR(i)=-\frac{Q(i)^2}{2}\ne0,\qquad DQ(\rho)=-\frac{R(\rho)}3\ne0.
$$

令 $u=(2\pi i)(\tau-\tau_0)$，则 $D=d/du$。在 $i$ 附近，由 $j-1728=R^2/\Delta$ 与 $\Delta(i)=Q(i)^3/1728$ 得

$$
j=1728+432Q(i)u^2+O(u^3).
$$

在 $\rho$ 附近，由 $j=Q^3/\Delta$ 与 $\Delta(\rho)=-R(\rho)^2/1728$ 得

$$
j=64R(\rho)u^3+O(u^4).
$$

两个首个非零系数均非零，故局部分歧阶分别为二与三。事实上，任意 $j=1728$ 点必有 $R=0,Q\ne0$，同样证明二阶局部分歧；任意 $j=0$ 点必有 $Q=0,R\ne0$，同样证明三阶局部分歧。这里没有声称每种点只有一个模轨道；这样的整体分类需要另行证明。

## 83.3 Schwarzian 导数

设 $g$ 是某开集上的全纯函数，且 $Dg\ne0$。定义相对于 $D$ 的 Schwarzian 导数

$$
\mathscr S_D(g)=\frac{D^3g}{Dg}-\frac32\left(\frac{D^2g}{Dg}\right)^2.
$$

若记 $L_g=D^2g/Dg$，则 $\mathscr S_D(g)=DL_g-\tfrac12L_g^2$。相对于 $\tau$ 普通导数的 Schwarzian 是 $(2\pi i)^2\mathscr S_D(g)$。这个组合的一个特点是 Möbius 不变性：若 $M(z)=(az+b)/(cz+d)$，$ad-bc\ne0$，且分母不为零，则 $\mathscr S_D(M\circ g)=\mathscr S_D(g)$。确实，

$$
L_{M\circ g}=L_g-2V,\qquad V=\frac{cDg}{cg+d},\qquad DV=VL_g-V^2.
$$

代入 $DL-\tfrac12L^2$ 后所有额外项相消。

## 83.4 j 的三阶方程

**定理（模不变量的 Schwarzian 方程）。** 在 $j\ne0,1728$ 的开域上，

$$
\boxed{\mathscr S_D(j)+\frac{j^2-1968j+2654208}{2j^2(j-1728)^2}(Dj)^2=0.}
$$

**证明。** 由上一节可用 $L=D^2j/Dj$ 表示 Schwarzian。利用一阶关系 $Dj=-Q^2R/\Delta$，设 $A=R/Q,B=Q^2/R$（此处 $Q,R$ 均非零），则

$$
L=2\frac{DQ}{Q}+\frac{DR}{R}-P=\frac{P}{6}-\frac23 A-\frac12 B.
$$

由三个 Ramanujan 恒等式计算

$$
DA=A\left(\frac P6+\frac A3-\frac B2\right),\qquad
DB=B\left(\frac P6-\frac{2A}3+\frac B2\right),\qquad AB=Q.
$$

将这些导数以及 $DP=(P^2-Q)/12$ 代入 $DL-L^2/2$，其 $P^2,PA,PB$ 项恰好抵消，剩下

$$
\mathscr S_D(j)=\frac{23}{72}Q-\frac49 A^2-\frac38 B^2.
$$

根据 $j=Q^3/\Delta,j-1728=R^2/\Delta$，

$$
A^2=Q\,\frac{j-1728}{j},\qquad B^2=Q\,\frac j{j-1728}.
$$

因此除以 $(Dj)^2=Qj(j-1728)$ 后，

$$
\frac{\mathscr S_D(j)}{(Dj)^2}=
\frac{23}{72j(j-1728)}
-\frac4{9j^2}-\frac3{8(j-1728)^2}.
$$

通分便得到所述方程。

若 $j$ 在某局部开集上可逆，记反函数为 $\tau(z)$，并令 $\{h,z\}=h'''/h'-\tfrac32(h''/h')^2$（此处撇号为 $z$ 导数），则还可写出

$$
\{\tau,z\}=\frac{z^2-1968z+2654208}{2z^2(z-1728)^2}.
$$

确实，普通导数满足复合链式公式 $\{g\circ h,z\}=\{g,h(z)\}(h')^2+\{h,z\}$：先写 $(g\circ h)''/(g\circ h)'=(g''/g')(h)h'+h''/h'$，求导减去半平方即得。对 $j\circ\tau$ 为恒等映射应用此式，并注意 $D$ 与普通导数的比例同时出现在 Schwarzian 和一阶平方中，就得到反函数方程。它只描述局部逆分支；并未假设全局单值的 $\tau(z)$。

这一系数函数在 $z=0,1728$ 处的二阶极点分别为 $4/9,3/8$，与局部逆分支的三次根、平方根相吻合。在无穷远处它以 $1/(2z^2)$ 为首项，对应 $j=q^{-1}+O(1)$ 的对数逆分支行为。

## 习题

<div data-mb-exercise="ch83-ex01">

在 $j\ne0,1728$ 的区域内，用 $j,Dj$ 写出 $Q,R$ 的有理表达，并说明如何由 $Q,DQ,R$ 恢复 $P$。

</div>
<div data-mb-exercise="ch83-ex02">

分别核对 $j$ 在 $i,\rho$ 处局部展开的首个非零系数，并证明除了 $j=0,1728$ 的点以外不存在其他临界值。

</div>
<div data-mb-exercise="ch83-ex03">

从链式法则重新建立普通导数下的 Schwarzian 复合公式，再计算 $\{z^\alpha,z\}$（在不经过零点的一个固定全纯幂分支上，$\alpha\ne0$）。核对 $\alpha=1/3,1/2$ 的二阶极点系数。

</div>
<div data-mb-exercise="ch83-ex04">

详细展开 $DL-L^2/2$，验证 $P$ 的所有项确实抵消；并将所得关于 $A^2,B^2,Q$ 的关系通分为只含 $j,Dj$ 的方程。

</div>
<div data-mb-exercise="ch83-ex05">

设 $u_1,u_2$ 是 $u''+(K(z)/2)u=0$ 的两个线性无关全纯解，其中 $K(z)=(z^2-1968z+2654208)/(2z^2(z-1728)^2)$。在 $u_2\ne0$ 的局部开域证明 $\{u_1/u_2,z\}=K(z)$。反过来，若 $h'\ne0$ 且 $\{h,z\}=K(z)$，局部构造这两个解。

</div>

[本章习题解答](SOLUTIONS.md#第八十三章)
