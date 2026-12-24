# 第四十二章　共形类没有固定的长度单位，如何从整个曲线族读出确定的长度比

一张黎曼曲面可以选择不同的共形度量：曲线上每一点的速度和整面面积都可能随选择而改变。单独量取某条路径的长度，自然不能得到只由共形结构决定的数值。如果先在一个给定的同伦或连接曲线族中找最短路径，再把最短长度的平方与总面积之比在全部密度上最大化，就会得到一个既能测量长环带，也能辨别平坦环面不同斜率的共形不变量。本章从积分不等式出发，计算这两种基本曲面的精确极值长度；计算中的均匀度量在这里恰好能达到上界，但并非任何曲面都可先验认定均匀度量最优。

## 42.1 曲线族、共形密度与极值长度

在黎曼曲面 $S$ 上先选一个光滑正的背景共形度量 $g_0$，长度元 $ds_0$、面积元 $dA_0$。共形密度 $\rho$ 在本文指非负 Borel 函数，允许某些点为零，并要求 $0<\int_S\rho^2dA_0<\infty$。对分片 $C^1$ 曲线 $\gamma$（根据曲线族需要允许适当边界端点），定义加权长度

$$
L_\rho(\gamma)=\int_\gamma\rho\,ds_0,\quad
l_\rho(\mathcal C)=\inf_{\gamma\in\mathcal C}L_\rho(\gamma),\quad
A_\rho=\int_S\rho^2\,dA_0 .
$$

本章只用非空曲线族 $\mathcal C$。长度允许取无穷；每个结果在所给曲线族上都会由实际积分证明有限上界。**极值长度**定义为

$$
\boxed{\operatorname{Ext}_S(\mathcal C)
=\sup_{\rho:0<A_\rho<\infty}\frac{l_\rho(\mathcal C)^2}{A_\rho}.}
\tag{42.1}
$$

将 $\rho$ 乘正常数，长度平方与面积都乘同样常数的平方，所以比值不变。选择密度的目的不是把整个曲面一致放大，而是改变不同位置的相对权重。

这个定义不依赖背景度量的选择：若改用 $g'_0=\lambda^2g_0$，其中 $\lambda$ 光滑严格正，则把 $\rho$ 换成 $\rho/\lambda$，长度元和面积元的加权值完全一致，于是在两份背景度量下的可选密度一一对应。同理若 $f:S\to S'$ 是共形微分同胚，目标上的密度按 $f$ 的共形尺度拉回后，保持对应曲线的加权长度与总面积。这给

$$
\operatorname{Ext}_{S'}(f(\mathcal C))=\operatorname{Ext}_S(\mathcal C).
$$

若 $\mathcal C_1\subseteq\mathcal C_2$，则在同一个密度下 $l_\rho(\mathcal C_1)\ge l_\rho(\mathcal C_2)$，从而 $\operatorname{Ext}_S(\mathcal C_1)\ge\operatorname{Ext}_S(\mathcal C_2)$。曲线族越大，取最短的要求越强，极值长度反而可能越小。这一方向与仅比较单条曲线长度的直观不同。

## 42.2 平直环带中的两种曲线族

设平直圆柱 $C=(\mathbb R/L\mathbb Z)\times[0,H]$，其中 $L,H>0$，背景度量 $dx^2+dy^2$，共形密度的面积积分取内部。先考虑 $\mathcal C_{\mathrm{core}}$：在圆柱内绕横向圆恰一圈（正向或反向均可）的分片光滑闭曲线。每个水平圆都属于这一族。给定密度 $\rho$，记其最短曲线长度为 $l$。由 Fubini，几乎每个固定 $y$ 的截线积分 $\int_0^L\rho(x,y)dx$ 有限且不小于 $l$。对每个这样的截线用 Cauchy–Schwarz，

$$
l^2\le\left(\int_0^L\rho(x,y)\,dx\right)^2
\le L\int_0^L\rho(x,y)^2dx.
$$

再对 $0<y<H$ 积分，得到 $Hl^2\le LA_\rho$，亦即 $l^2/A_\rho\le L/H$。密度恒一时，任何绕一圈的曲线在圆柱覆盖带的提升端点横向位移为 $\pm L$，真实长度不少于 $L$，水平圆正好达到；总面积 $LH$。因此

$$
\boxed{\operatorname{Ext}(\mathcal C_{\mathrm{core}})=\frac LH.}
\tag{42.2}
$$

再取 $\mathcal C_{\mathrm{cross}}$，即从下边界到上边界的曲线（中间位于内部）。利用每条固定 $x$ 的竖直段，以相同的 Cauchy–Schwarz 和积分交换得到 $Ll^2\le HA_\rho$。密度恒一时，任何连接曲线的竖直坐标总变化至少 $H$，竖直段达到，故

$$
\boxed{\operatorname{Ext}(\mathcal C_{\mathrm{cross}})=\frac HL,\qquad
\operatorname{Ext}(\mathcal C_{\mathrm{core}})
\operatorname{Ext}(\mathcal C_{\mathrm{cross}})=1.}
\tag{42.3}
$$

两个极值长度互为倒数不是一般任意两曲线族都具有的性质，而是圆柱上这两种互相横向的特定族的精确结果。

## 42.3 圆环模数就是连接两境界的极值长度

对平面圆环 $A(r,R)=\{r<|z|<R\}$，$0<r<R<\infty$，对数坐标 $z=e^{y+i x}$ 给 $x\in\mathbb R/(2\pi\mathbb Z)$、$\log r<y<\log R$。这一对应是共形的，把开圆环的两个边界端也自然对应到圆柱端。因此圆柱周长 $L=2\pi$、高度 $H=\log(R/r)$。若像[第十六章](16_annulus_modulus_and_neck_energy.md)那样规定圆环模数

$$
\operatorname{mod}A=\frac1{2\pi}\log(R/r),
$$

则

$$
\boxed{
\operatorname{Ext}_{A}(\mathcal C_{\mathrm{cross}})=\operatorname{mod}A,\qquad
\operatorname{Ext}_{A}(\mathcal C_{\mathrm{core}})=\frac1{\operatorname{mod}A}.
}
\tag{42.4}
$$

由圆柱密度一拉回到圆环，达到极值的共形度量密度为 $\rho(z)=1/|z|$（以平面欧氏背景度量为基准）。可直接验证 $\int_A\rho^2dA=2\pi\log(R/r)$，绕圈最短加权长度 $2\pi$，横穿最短加权长度 $\log(R/r)$。这也说明第十六章的颈部调和能量与绕圈极值长度具相同的倒模数形式；一个从势函数的 Dirichlet 最小化出发，另一个从曲线族长度对面积的极大化出发，这两种计算在该模型上精确对应。

## 42.4 标记环面中一个本原斜率的极值长度

设 $T_\tau=\mathbb C/(\mathbb Z+\tau\mathbb Z)$，$\tau\in\mathbb H$（$\operatorname{Im}\tau>0$），取背景平直度量。其面积为 $A_0=\operatorname{Im}\tau$。对整数 $m,n$，$\gcd(m,n)=1$，令 $v=m+n\tau$。曲线族 $\mathcal C_v$ 由自由同伦于该本原斜率、不带基点的闭曲线组成（固定方向或允许反向，不改变长度结论）。任取这样一条曲线，在复平面的提升端点之差为 $v$ 或 $-v$，故平直长度至少为 $|v|$；直线段投影实现等号。

由 Bézout 恒等式，可选整数 $p,q$ 使 $mq-np=1$，记 $w=p+q\tau$。于是 $v,w$ 也是同一格的定向基，其张成的平行四边形面积仍为 $A_0$。用 $(t,s)\in[0,1]^2$ 参数化 $z=tv+sw$；对固定 $s$，$t$ 变化的线段投影属于 $\mathcal C_v$。因此几乎每个 $s$ 上，

$$
l_\rho^2
\le |v|^2\left(\int_0^1\rho(tv+sw)\,dt\right)^2
\le |v|^2\int_0^1\rho(tv+sw)^2\,dt.
$$

这里 $\rho$ 用其周期提升函数表示；有限面积保证几乎每条这样的线段积分有限。再对 $s$ 积分，平行四边形换元给 $A_0l_\rho^2\le |v|^2 A_\rho$。取 $\rho=1$ 又达到等号，于是

$$
\boxed{\operatorname{Ext}_{T_\tau}(m,n)=\frac{|m+n\tau|^2}{\operatorname{Im}\tau}.}
\tag{42.5}
$$

这给出一种直接读取标记共形形状的方式。记 $\tau=x+iy$，三个斜率 $(1,0),(0,1),(1,1)$ 的极值长度分别记 $E_1,E_2,E_3$，则

$$
y=1/E_1,\qquad
x=\frac y2(E_3-E_1-E_2).
$$

因为 $E_3-E_1-E_2=2x/y$。这说明带标记的环面可以由有方向含义的极值长度读数确定，不需要预先选一个平直面积绝对单位。当然若不带标记，格基允许整数可逆变换，三个读数所对应的斜率也会随之改变；不能将任意三条未标记曲线的读数直接代入这个公式。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 对平直圆柱 $L=6,H=2$，计算横向绕圈和纵向连接两族的极值长度。若将背景度量乘四，结果是否改变，为什么？

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 在圆环 $1<|z|<e^{4\pi}$ 上，计算模数、两族极值长度，直接核对 $\rho(z)=1/|z|$ 在两个问题中均达到极值。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 对矩形环面 $\tau=2i$，求斜率 $(1,0),(0,1),(1,1),(2,1)$ 的极值长度，辨认其中最短的本原斜率（证明任何非零整数斜率都不会更小）。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 某标记环面的三个极值长度读数为 $E_1=1/2,E_2=5/2,E_3=4$（斜率如正文）。重建 $\tau$，并检查这些读数是否相容。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 固定圆柱的 $\mathcal C_{\mathrm{core}}$，将曲线族限制到 $a<y<b$ 的子带（$0<a<b<H$）内的绕圈曲线，但密度面积继续积在整个圆柱。证明新极值长度恰为 $L/(b-a)$；给出达到极值的密度选择，并说明这为何不违背曲线族单调性。

</div>
