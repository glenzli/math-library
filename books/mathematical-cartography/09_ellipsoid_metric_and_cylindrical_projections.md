# 第九章　从球面到椭球：重算保角与正积圆柱图

把球面换成椭球，事情不只是替换一个半径。在同一纬度上，向北一小步与向东一小步，用到的是不同的长度因子。若还把球面的 Mercator 公式套上去，经纬网格仍然横直，却未必保角。本章从椭球的法线开始，求出这两个长度因子，然后分别重算保角与正积的纬向坐标。

设赤道半轴为 $a>0$、极半轴为 $0<b\le a$，令 $e=\sqrt{1-b^2/a^2}\in[0,1)$。经度和纬度均以弧度计，经度在一张去掉切缝的开图幅里单值；纬度取 $-\pi/2<\varphi<\pi/2$。$e=0$ 时等于半径 $a$ 的球面。

## 9.1　纬度由法线而非地心方向决定

椭球为
$$
\frac{X^2+Y^2}{a^2}+\frac{Z^2}{b^2}=1.
$$
设经度为 $\lambda$，则 $\rho=\sqrt{X^2+Y^2}>0$，且 $(X,Y)=\rho(\cos\lambda,\sin\lambda)$。本章的**大地纬度** $\varphi$ 是椭球外法线与赤道面的有符号夹角；**地心纬度** $\theta$ 则是从原点到该点的连线与赤道面的夹角。对球面法线沿半径，两者相同；对非球椭球，一般不同。

**命题 9.1（椭球的两个长度因子）。** 记
$$
W=\sqrt{1-e^2\sin^2\varphi},\qquad
N(\varphi)=\frac{a}{W},\qquad
M(\varphi)=\frac{a(1-e^2)}{W^3}.
$$
则大地经纬下的参数式与平方线元是
$$
p(\lambda,\varphi)=
\bigl(N\cos\varphi\cos\lambda,\ N\cos\varphi\sin\lambda,\ (1-e^2)N\sin\varphi\bigr),
\tag{9.1}
$$
$$
ds^2=(N\cos\varphi)^2\,d\lambda^2+M^2\,d\varphi^2,\qquad
dA=MN\cos\varphi\,d\lambda\,d\varphi .
\tag{9.2}
$$

**证明。** 在经线平面中，外法线方向为 $(\rho/a^2,Z/b^2)$，因为它平行于椭球方程的梯度。这个向量与 $(\cos\varphi,\sin\varphi)$ 同向，于是 $(\rho,Z)=C(a^2\cos\varphi,b^2\sin\varphi)$，其中 $C>0$。代入椭球方程得到 $C=1/(aW)$，故得 (9.1)。

为了取平方线元，首先 $p_\lambda$ 的长度是 $N\cos\varphi$，方向沿纬圈。直接对 $\varphi$ 求导得
$$
\frac{d}{d\varphi}(N\cos\varphi)=-M\sin\varphi,\qquad
\frac{d}{d\varphi}\bigl((1-e^2)N\sin\varphi\bigr)=M\cos\varphi .
$$
例如 $N'=a e^2\sin\varphi\cos\varphi/W^3$，第一式将 $N'\cos\varphi-N\sin\varphi$ 通分即可；第二式中通分后使用 $W^2+e^2\sin^2\varphi=1$。所以 $p_\varphi$ 位于经线平面内，长度为 $M$，且与纬圈方向正交。线元与相应面积元由两因子得出。

从 (9.1) 也可看出 $\tan\theta=Z/\rho=(1-e^2)\tan\varphi$。除赤道和极限的两极位置外，不能把一套纬度直接代进另一套纬度的尺度公式。

## 9.2　同一种圆柱图格式，两种不同的方程

仍采用经线匀排、纬线单独定高的形式
$$
x=c(\lambda-\lambda_0),\qquad y=f(\varphi),\qquad
c>0,\ f(0)=0,\ f'>0 .
$$
经线、纬线在曲面上正交，投影后仍正交；由式 (9.2) 将两个方向的图面速度分别除以实地速度，得到
$$
k_E=\frac{c}{N\cos\varphi},\qquad
k_N=\frac{f'(\varphi)}{M}.
\tag{9.3}
$$
与[第六章](06_tissot_indicatrix_and_distortion.md)相同，保角要求两个正尺度相等；正积则要求它们的乘积为 $1$。单看网格是否直角，无法区分两种条件。

**命题 9.2（椭球 Mercator）。** 在上述图幅，保角圆柱图的纬向函数唯一为
$$
f(\varphi)=c\,\psi(\varphi),\qquad
\psi(\varphi)=\operatorname{arctanh}(\sin\varphi)-
e\,\operatorname{arctanh}(e\sin\varphi).
\tag{9.4}
$$

**证明。** 令两尺度相等，得到
$$
\frac{f'(\varphi)}{c}=\frac{M}{N\cos\varphi}
=\frac{1-e^2}{W^2\cos\varphi}.
$$
式 (9.4) 中的两个反双曲正切求导后，读数是 $1/\cos\varphi-e^2\cos\varphi/W^2$；通分即为所需。再用零纬线的高度为零固定积分常数，故唯一。$e=0$ 时回到球面公式；$e>0$ 时不能省掉第二项。若省掉它，仍使用球面纬向读数 $y=c\operatorname{arctanh}(\sin\varphi)$，则
$$
\frac{k_N}{k_E}=\frac{N}{M}=\frac{1-e^2\sin^2\varphi}{1-e^2}>1
\qquad(-\pi/2<\varphi<\pi/2).
$$
因此在这个椭球的非极点上，该图不保角。这一差异也见 [Snyder 手册的椭球 Mercator](https://pubs.usgs.gov/pp/1395/report.pdf#page=58)。

保角图若要在给定纬度 $\varphi_0$ 的局部实际比例为 $1$，取 $c=N(\varphi_0)\cos\varphi_0$ 即可；因为这个式子只依赖 $|\varphi_0|$，其对称纬线也同时为真尺度。保角本身不需要找到某条真尺度线。

**命题 9.3（椭球正积圆柱图）。** 定义
$$
S(u)=\int_0^u \frac{1-e^2}{(1-e^2 t^2)^2}\,dt,\qquad -1\le u\le1 .
$$
对固定的 $c>0$，唯一的正积纬向函数是
$$
f(\varphi)=\frac{a^2}{c}S(\sin\varphi).
\tag{9.5}
$$
当 $e>0$ 时，可显式写成
$$
S(u)=\frac{1-e^2}{2}\left(\frac{u}{1-e^2u^2}+
\frac{\operatorname{arctanh}(eu)}{e}\right);
$$
当 $e=0$ 时 $S(u)=u$。

**证明。** 由 $k_E k_N=1$，有 $c f'=MN\cos\varphi$。把 $MN=a^2(1-e^2)/W^4$ 代入并令 $u=\sin\varphi$，结合 $f(0)=0$ 得 (9.5)。显式原函数可直接求导：括号内的两项分别给 $(1+e^2u^2)/(1-e^2u^2)^2$ 与 $1/(1-e^2u^2)$，相加正好是 $2/(1-e^2u^2)^2$。当 $e=0$ 时直接积分便得 $u$，也与显式式子的极限相合。

$S$ 严格增加，所以图幅内的纬向函数严格增加，经度也由横坐标唯一读出。由联合换元公式，正积是开图幅中每个区域的面积都保持，不只是某个小矩形边长相乘碰巧相合。如果把切缝两侧重叠画在一起，则需像[第二章](02_map_area_distortion.md)一样区分有无重叠。

## 9.3　等积球：保持面积的是哪一种纬度

定义半径 $R_A$ 与一个新纬度 $\beta$ 为
$$
R_A^2=a^2 S(1),\qquad
\sin\beta=\frac{S(\sin\varphi)}{S(1)},\qquad -\pi/2\le\beta\le\pi/2.
\tag{9.6}
$$
$S$ 是严格递增的奇函数，因此 $\varphi$ 从南到北时 $\beta$ 亦单调从南到北。若经度不变，半径 $R_A$ 的球面的面积元为
$$
R_A^2\cos\beta\,d\lambda\,d\beta
=a^2\,d\lambda\,dS(\sin\varphi)
=MN\cos\varphi\,d\lambda\,d\varphi.
$$
这样得到的球面称为**等积球**，$\beta$ 称为**等积纬度**。积分给出椭球总面积为 $4\pi a^2 S(1)=4\pi R_A^2$，与球面总面积相同；两者相等的原因是每段纬带的面积都对应，而不是只把总面积配平。若在这个球上用球面正积圆柱图，将比例选成横坐标系数为 $c$，纬向读数恰为 $(R_A^2/c)\sin\beta=(a^2/c)S(\sin\varphi)$，与 (9.5) 相合。对应写法可对读 [Snyder 手册中的等积纬度与半径](https://pubs.usgs.gov/pp/1395/report.pdf#page=28)。

等积球不承诺同时保持角度。由 (9.4) 重算保角所用的 $\psi$，和由 (9.6) 重算面积所用的 $\beta$，解决的是两套不同的方程。也正因为椭球并非任意空间转动下不变，不应仅凭上一章的球面直轴旋转就断言得到了椭球横轴投影。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 对 $0<\varphi<\pi/2$ 且 $a>b$，由 (9.1) 比较地心纬度 $\theta$ 与大地纬度 $\varphi$。若 $a=5,b=4,\varphi=\pi/4$，求地心纬度的正切，解释它为什么不是 $1$。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 对 $a=5,b=4$ 的椭球求赤道上的 $M,N$。若误用带系数 $c=5$ 的球面 Mercator 纬向读数，赤道上的东、北局部尺度各是多少？改用正确的椭球保角公式后怎样？

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 对 $a=5,b=4$ 选 $\varphi_0=\pi/6$ 作标准纬线，求椭球 Mercator 的横向系数 $c$、赤道的局部尺度，以及纬线 $-\pi/6$ 的局部尺度。解释「选一条」与「实际有两条」不矛盾。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 设一块区域是经度宽度为 $L>0$ 的经纬矩形，纬度范围为 $[-\varphi_0,\varphi_0]$、$0<\varphi_0<\pi/2$，不跨图幅切缝。用椭球面积元直接求区域面积，再用 (9.5) 从图上长和宽复算。在 $e=0,\ \varphi_0=\pi/6$ 时写出结果。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 当 $a>b$ 且 $0<\varphi<\pi/2$ 时，证明等积纬度 $\beta<\varphi$。提示：比较 $S(u)/u$ 与 $S(1)$（$0<u<1$）。再求全经度上 $\sin\beta$ 从 $1/4$ 到 $1/2$ 的纬带占椭球总面积的比例。

</div>
