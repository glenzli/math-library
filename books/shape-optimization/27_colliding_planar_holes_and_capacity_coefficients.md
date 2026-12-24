# 第二十七章　两个小孔越靠越近，为什么振幅调整不能各算一份

两个小孔如果相隔固定距离，各自周围都可以留出一个固定半径的圆环，两个独立的对数代价会相加。但若距离也随孔缩小，离开它们之间的狭小区域以后，从远处看只剩一团。这里的尺度分配可以算清楚：每个孔到邻域边界先单独下降一段，再由共同的外圆环接到零。我们让中途的振幅自己选取最低能量，再用圆平均证明任何非径向布置也无法降低这个首项。

## 27.1 两层对数圆环之间怎样分配下降量

固定有界连通 Lipschitz 区域 $\Omega\subset\mathbb R^2$、内点 $x_0$ 和单位向量 $e$。以固定坐标单位计长度，取 $0<\alpha<1$，令

$$
d_\varepsilon=\varepsilon^\alpha,\qquad
x_\pm=x_0\pm\tfrac12 d_\varepsilon e,\qquad
K_\varepsilon=\overline{B(x_+,\varepsilon)}
\cup\overline{B(x_-,\varepsilon)} .
$$

当 $\varepsilon$ 足够小，两孔都在 $\Omega$ 内且互不相交。记 $L=|\log\varepsilon|$。这里以 $\int|\nabla v|^2$ 定义的相对容量取常值一于两孔内，外域边界取零。

**定理 27.1（临近双孔容量）。** 上述构型满足

$$
\lim_{\varepsilon\downarrow0} L\,\operatorname{cap}_\Omega(K_\varepsilon)
=\frac{4\pi}{1+\alpha}.
\tag{27.1}
$$

**证明。** 先求上界。固定 $R$ 使 $\overline{B(x_0,R)}\subset\Omega$。从每个孔边到以该孔为中心、半径 $d_\varepsilon/4$ 的外圈，令试函数从一按对数下降到 $t$。两只小环的外侧、$\partial B(x_0,2d_\varepsilon)$ 的内侧一律取 $t$。再经过共同的外环下降到 $\partial B(x_0,R)$ 上的零，外面继续取零。各交界的函数值一致，故这是可行的 $H_0^1$ 函数。令

$$
L_{\mathrm{i}}=\log\frac{d_\varepsilon}{4\varepsilon},
\qquad L_{\mathrm{o}}=\log\frac{R}{2d_\varepsilon}.
$$

能量由三个对数圆环给出。其关于 $t$ 的最小值是

$$
\min_{0\le t\le1}
\left\{\frac{4\pi(1-t)^2}{L_{\mathrm{i}}}
+\frac{2\pi t^2}{L_{\mathrm{o}}}\right\}
=\frac{4\pi}{L_{\mathrm{i}}+2L_{\mathrm{o}}},
\qquad t=\frac{2L_{\mathrm{o}}}{L_{\mathrm{i}}+2L_{\mathrm{o}}}.
\tag{27.2}
$$

注意 $L_{\mathrm{i}}=(1-\alpha)L+O(1)$，$L_{\mathrm{o}}=\alpha L+O(1)$。于是 $\limsup L\,\operatorname{cap}_\Omega(K_\varepsilon)\le 4\pi/(1+\alpha)$。

## 27.2 圆平均迫使能量不能绕过两层圆环

设 $v_\varepsilon$ 是容量极小函数，记 $C_\varepsilon=\int|\nabla v_\varepsilon|^2$。用截断可取 $0\le v_\varepsilon\le1$。令 $m_\pm$ 为两只小环外圈的函数平均值，$t_\varepsilon$ 为共同外环内圈的平均值。在两种圈之间取连接区域

$$
D_\varepsilon=B(x_0,2d_\varepsilon)
\setminus\big(\overline{B(x_+,d_\varepsilon/4)}\cup
\overline{B(x_-,d_\varepsilon/4)}\big).
$$

缩放 $x=x_0+d_\varepsilon y$ 后，此区域变成固定的连通 Lipschitz 区域 $D$，梯度能量在二维缩放下不变。把缩放后的函数减去其在 $D$ 的体积平均值。Poincaré 不等式控制得到的 $H^1(D)$ 范数，再用迹不等式控制每条固定边界上的平均值。减去的是同一个常数，因此

$$
|m_\pm-t_\varepsilon|\le A\sqrt{C_\varepsilon}=O(L^{-1/2}).
\tag{27.3}
$$

对任意内外半径是 $a,b$ 的圆环，设 $M(r)$ 是沿圆周的平均值。按角度使用 Jensen 不等式，能量至少为 $2\pi\int_a^b r|M'(r)|^2\,dr$；对 $M(b)-M(a)=\int_a^b M'(r)\,dr$ 加权 Cauchy–Schwarz，得到

$$
\int_{a<|x-c|<b}|\nabla v|^2
\ge \frac{2\pi|M(b)-M(a)|^2}{\log(b/a)}.
\tag{27.4}
$$

对三只分离的环使用 (27.4)。外环的大圆选固定 $R_+$ 满足 $\overline\Omega\subset B(x_0,R_+)$；$v_\varepsilon$ 零延拓到该圆盘，外圆平均值正是零，不额外引入能量。于是

$$
C_\varepsilon\ge
\frac{2\pi[(1-m_+)^2+(1-m_-)^2]}{L_{\mathrm{i}}}
+\frac{2\pi t_\varepsilon^2}{\log(R_+/(2d_\varepsilon))}.
$$

由 (27.3)，$m_\pm$ 换成 $t_\varepsilon$ 时，右边仅变动 $o(L^{-1})$：数值都在 $[0,1]$，两项分母的量级均是 $L$。再用 (27.2) 对新的两项取下界，只要将 $L_{\mathrm{o}}$ 换成 $\log(R_+/(2d_\varepsilon))$。上下界首项相同，证明了 (27.1)。

## 27.3 从容量换算成低频变化

记 $u$ 是原域的正归一化首振型，$K_\varepsilon$ 包含在半径 $d_\varepsilon$ 的邻域中，且 $d_\varepsilon=o(\sqrt{C_\varepsilon})$。直接代入[首频的容量首项](26_dirichlet_ground_state_and_small_hole_capacity.md)，得到

$$
\lim_{\varepsilon\downarrow0}L\,
\big(\lambda_1(\Omega\setminus K_\varepsilon)-\lambda_1(\Omega)\big)
=\frac{4\pi}{1+\alpha}\,u(x_0)^2 .
$$

当 $\alpha$ 从零向一增加，两个孔的相对距离更快缩小，共用的调整占比上升，系数从接近两倍单孔值降到接近单孔值。两个端点对应另外的尺度构型；不能只在证明里直接取 $\alpha=0$ 或一。下面的练习分别算这两个尺度为什么通向不同的极限。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 在圆环上证明 (27.4)，并给出达到等号、分别具有内外圆平均值 $A,B$ 的函数。何时非径向函数不可能达到等号？

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 只对 (27.2) 的单变量二次式配方，写出最小点和最小值。令 $\alpha=1/3$，求最优 $t$ 的极限和容量首项系数。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 两个孔的中心现在固定在两个不同内点，半径同为 $\varepsilon$。不使用 (27.1)，证明 $L\operatorname{cap}_\Omega(K_\varepsilon)\to4\pi$。提示：使用两只互不相交的固定外圈，并从全域能量估计这些外圈的平均值。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 若两孔距为 $c\varepsilon$、中点固定、常数 $c>2$，证明 $L\operatorname{cap}_\Omega(K_\varepsilon)\to2\pi$。只用圆盘的包含关系和单孔圆环公式。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 在方形 $(0,\pi)^2$ 中，以中心为双孔的中点，取 $\alpha=1/2$。求最低特征值上升的对数首项，并与方形中心单孔的首项比较。

</div>
