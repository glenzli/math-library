# 第一百六十二章 椭圆曲线的有限子群商、格包含与 Vélu 求和公式

复环面上有限子群的商可通过扩张周期格表示。本章首先证明这一商映射的解析因子分解性质，再由椭圆函数周期性与 Laurent 系数推出商格的 Weierstrass 函数及不变量的有限求和恒等式，并讨论二阶子群的实例。

## 162.1 有限子群对应于一个扩张格

设 $\Lambda\subset\mathbb C$ 为格，$E=\mathbb C/\Lambda$，$K$ 为 $E$ 的有限子群，$N=|K|$。定义

$$
\Lambda_K=\{z\in\mathbb C:[z]_\Lambda\in K\}.
$$

由于 $K$ 为子群，$\Lambda_K$ 为含有 $\Lambda$ 的加法子群。它是有限个 $\Lambda$ 陪集的并，故离散：任意紧集只与各平移格相交于有限点。又因其包含两个实线性独立的格向量，故为满秩格。按陪集对应即得

$$
\Lambda_K/\Lambda\cong K,\qquad[\Lambda_K:\Lambda]=N .
$$

于是商同源是复环面的自然投影

$$
\varphi:E\to E_K=\mathbb C/\Lambda_K,\qquad
[z]_\Lambda\mapsto[z]_{\Lambda_K}.
$$

由第160章，它处处局部无分歧，次数 $N$，核恰为 $K$。也可直接看出它的每条纤维就是 $K$ 的平移陪集。

该构造满足商映射的因子分解性质。设 $\psi:E\to E'$ 为保原点全纯群同态且 $K\subset\ker\psi$，由第160章可写成 $\psi([z])=[cz]_{\Lambda'}$。由于对每个 $\lambda_K\in\Lambda_K$，有 $[\lambda_K]_\Lambda\in K$，故 $c\lambda_K\in\Lambda'$。因而映射 $\bar\psi:E_K\to E'$、$[z]_{\Lambda_K}\mapsto[cz]_{\Lambda'}$ 定义良好且全纯，并满足 $\psi=\bar\psi\varphi$。由 $\varphi$ 满射知此分解唯一。这就是有限子群商的泛性质。

严格而言，$\Lambda_K$ 包含满秩格 $\Lambda$ 且为离散加法子群。因为其模 $\Lambda$ 仅有有限个陪集，可在 $\mathbb R^2$ 中取紧基本域，并由离散性知它本身亦为满秩格。两种格的基本域面积满足 $\operatorname{area}(\mathbb C/\Lambda_K)=\operatorname{area}(\mathbb C/\Lambda)/N$；这是第160章面积指数公式在恒等线性映射下的特例。

## 162.2 商格的 Weierstrass 函数有限求和

记 $x(z)=\wp_\Lambda(z)$、$y(z)=\wp'_\Lambda(z)$。在 $K$ 中取每类的代表 $h$，零类取 0。则以下公式成立：

$$
\boxed{X(z):=\wp_{\Lambda_K}(z)
=x(z)+\sum_{h\in K\setminus\{0\}}\big(x(z+h)-x(h)\big).}
$$

证明：将右侧的平移项 $\sum_{h\in K}x(z+h)$ 中的自变量 $z$ 加上任意 $\lambda_K\in\Lambda_K$ 时，陪集集合仅重新排列，再由 $x$ 关于 $\Lambda$ 的周期性知和函数保持不变。减去常数不影响周期性。其极点恰在 $\Lambda_K$ 上，每个极点处恰有一项产生 Laurent 主部 $(z-z_0)^{-2}$，且无一阶主部项。由于 $\wp_{\Lambda_K}$ 与该函数具有相同周期格及极点主部，两者之差为双周期整函数，故为常数。

在 $z=0$ 处，$x(z)=z^{-2}+O(z^2)$，其他各项 $x(z+h)-x(h)$ 在零处消失。由 $\wp_{\Lambda_K}$ 在零处的 Laurent 常数项为零，知差常数为零。这里 $-x(h)$ 的归一化项确保求和函数恰为商格的 Weierstrass 函数。对等式求导得

$$
\boxed{Y(z):=\wp'_{\Lambda_K}(z)=\sum_{h\in K}y(z+h).}
$$

改变平移代表不影响结果，因为 $x,y$ 均以 $\Lambda$ 为周期。上述两式是复环面上的 Vélu 型坐标求和恒等式；商同源的仿射坐标由 $z$ 的这两个函数表示。对于核中的点，目标位于无穷远点，等式按亚纯意义理解。

在求和表达中，取 $h$ 与其相反格类 $-h$ 配对，并使用 $x$ 的偶性，知 $X$ 关于 $z$ 为偶函数；这也与其商格 Weierstrass 函数的识别一致。各常数项的减去只校正零点处的 Laurent 常数项，不改变极点集合或周期。

## 162.3 商格不变量的有限修正

设源和目标的 Weierstrass 三次方程分别为

$$
y^2=4x^3-g_2x-g_3,\qquad
Y^2=4X^3-G_2X-G_3.
$$

第59章给 $\wp$ 的 Laurent 展开 $x(z)=z^{-2}+(g_2/20)z^2+(g_3/28)z^4+O(z^6)$（商格同样成立）。若需要核对两个系数，可将 $z^{-2}+c_2z^2+c_4z^4+\cdots$ 代入 $(x')^2=4x^3-g_2x-g_3$，比较 $z^{-2}$ 与常数项，分别得到 $20c_2=g_2$、$28c_4=g_3$。由求和式及每个非零 $h$ 处的 Taylor 展开，

$$
G_2=g_2+10\sum_{h\ne0}x''(h),\qquad
G_3=g_3+\frac76\sum_{h\ne0}x^{(4)}(h).
$$

上式仅涉及偶次项，因为 $K$ 在取负运算下保持不变，奇次 Taylor 系数在对应点 $h,-h$ 之间抵消；二挠点处所有相应奇阶导数均为零。这也是左端 $X$ 的偶性的直接结果。

对 $x'=y$ 的三次方程微分得到

$$
x''=6x^2-\frac{g_2}2,\qquad
x'''=12xy .
$$

先在 $y\ne0$ 处微分并约去共同因子 $y$，再由亚纯恒等定理推广至全平面。继续微分得

$$
x^{(4)}=12(y^2+x x'')=120x^3-18g_2x-12g_3.
$$

所以商曲线系数可直接从有限个非零核点的 $x$ 坐标得到

$$
\begin{aligned}
G_2&=g_2+\sum_{h\ne0}\big(60x(h)^2-5g_2\big),\\
G_3&=g_3+\sum_{h\ne0}\big(140x(h)^3-21g_2x(h)-14g_3\big).
\end{aligned}
$$

这些公式采用 $y=\wp'$、三次右侧首项 $4x^3$ 的规范。若源、目标分别改用 $\widetilde y=y/2$、$\widetilde Y=Y/2$ 的 Weierstrass 方程，系数表达也应相应换算，不能直接混用。

特别地，若改用 $\widetilde y=y/2$、$\widetilde Y=Y/2$，两条曲线方程分别为 $\widetilde y^2=x^3-(g_2/4)x-g_3/4$ 与 $\widetilde Y^2=X^3-(G_2/4)X-G_3/4$。本文所有不变量仍指原 $y=\wp'$ 的规范，采用另一坐标时须同时按此进行系数换算。

## 162.4 商映射的有理表达与导数

对普通的 $z,h$，第59章的加法公式为

$$
x(z+h)=-x(z)-x(h)+\frac14
\left(\frac{y(z)-y(h)}{x(z)-x(h)}\right)^2 .
$$

因此第2节有限求和给出源三次曲线坐标 $x,y$ 的有理函数。由于 $K=-K$，求和结果 $X$ 为偶椭圆函数，故由第59章的椭圆函数域结论存在有理函数 $R$ 使 $X(z)=R(x(z))$。对 $z$ 微分得

$$
Y(z)=R'(x(z))y(z).
$$

特别

$$
R'(x)^2(4x^3-g_2x-g_3)=4R(x)^3-G_2R(x)-G_3
$$

该式是有理函数恒等式：先在普通 $z$ 处由目标 Weierstrass 微分方程导出，再由 $x(z)$ 的满射性和亚纯恒等定理知球面上恒等。故它可用于核对坐标函数与目标曲线方程的相容性。

因 $\wp_\Lambda:E\to\mathbb P^1$ 与 $\wp_{\Lambda_K}:E_K\to\mathbb P^1$ 的映射次数均为二，而商同源次数为 $N$，比较复合 $\wp_{\Lambda_K}\circ\varphi=R\circ\wp_\Lambda$ 的次数可知 $\deg R=N$。这指的是约去公共因子后有理映射的确切次数。尽管 $\varphi$ 在环面上无分歧，$R$ 作为球面映射仍可能分歧，因为两侧的 $\wp$ 均为二次分歧覆盖。

## 162.5 二阶核的完整公式

取 $K=\{0,h\}$，其中 $h$ 是非零二挠点。置 $e=x(h)$，则 $y(h)=0$，并且 $4e^3-g_2e-g_3=0$。源三次方程非奇异，所以 $e$ 为该三次多项式的简单根。设

$$
D=3e^2-g_2/4\ne0.
$$

由加法公式，

$$
X=x+x(z+h)-e=-2e+\frac{4x^3-g_2x-g_3}{4(x-e)^2}.
$$

用 $4e^3-g_2e-g_3=0$ 因式分解化简即得

$$
\boxed{R(x)=x+\frac{D}{x-e},\qquad
Y=y\left(1-\frac{D}{(x-e)^2}\right).}
$$

$D$ 非零保证分母无法约去，$R$ 度数二，与核点数一致。目标不变量为

$$
G_2=60e^2-4g_2,\qquad
G_3=140e^3-21g_2e-13g_3=88e^3-8g_2e.
$$

第二种 $G_3$ 表达是把 $g_3=4e^3-g_2e$ 代入。可用移位坐标 $t=x-e$ 再作核对。源式为 $y^2=4t(t^2+3et+D)$，$R=t+e+D/t$。目标式右侧可写成

$$
4(R-e)^3+12e(R-e)^2-16D(R-e)-48eD .
$$

将 $R-e=t+D/t$ 代入，所得式子与 $4t(t^2+3et+D)(1-D/t^2)^2$ 展开后完全相同，即等于 $Y^2$。比较关于 $R$ 的系数亦恢复 $G_2,G_3$ 的值，这不需重新计算 Laurent 级数即可验证相应三次方程。

对于方格 $\Lambda=\mathbb Z+i\mathbb Z$，乘 $i$ 保持格，从 $\wp(iz)=i^{-2}\wp(z)=-\wp(z)$ 及 $h=(1+i)/2$ 的类在乘 $i$ 后不变，可得 $e=0$。同理原不变量 $g_3=0$（格点六次幂求和在乘 $i$ 下变号）。于是 $R=x-g_2/(4x)$、$G_2=-4g_2,G_3=0$。目标格为 $(1+i)\Lambda/2$，面积为原格一半；由 Weierstrass 缩放 $g_2$ 的四次幂权重，其新值确为 $((1+i)/2)^{-4}g_2=-4g_2$，给出另一种独立的几何核对。

## 习题

<div data-mb-exercise="ch162-ex01">

证明有限子群的全体提升组成扩张格，计算商同源度数，并证明其因子分解唯一性。

</div>

<div data-mb-exercise="ch162-ex02">

证明商格 Weierstrass 有限求和及其导数公式；说明为什么归一化常数不能省略，为什么平移代表不影响结果。

</div>

<div data-mb-exercise="ch162-ex03">

从三次微分方程计算 Laurent 的二、四次项与四阶导数，并推导商格两个不变量的有限和表达。

</div>

<div data-mb-exercise="ch162-ex04">

证明坐标求和得到度数恰为核点数的有理函数 $R$，推导 $Y$ 的导数表达及其三次代数恒等式。

</div>

<div data-mb-exercise="ch162-ex05">

对二阶核推导映射 $R$ 与目标不变量，直接以移位坐标核对映射恒等式，并对方格二阶核验证缩放公式。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十二章)
