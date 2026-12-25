# 第一百一十二章　度量与复结构何时能够被同一套联络平行搬运

前面主要从实黎曼度量的内在曲率出发研究几何。如果切空间还具有一个能够将每个向量旋转九十度的复结构，就可以要求度量尊重这一结构。但仅仅让每个切空间成为 Hermitian 向量空间，并不意味着沿曲线平行搬运时仍保持复方向。Kähler 条件正好在这两种结构间建立了微分意义下的相容性，且在复坐标中表现为特别简单的联络公式。

## 112.1 三个相关但不能混淆的结构

设 $M^{2m}$ 为实偶维光滑流形。几乎复结构是光滑的实切丛自同态 $J:TM\to TM$，满足 $J^2=-I$。若黎曼度量 $g$ 满足 $g(JX,JY)=g(X,Y)$，称 $(g,J)$ 为几乎 Hermitian 结构。定义基本二形式
$$
 \omega(X,Y)=g(JX,Y).
 \tag{112.1}
$$
因为 $J$ 正交且 $J^{-1}=-J$，有 $g(JX,Y)=-g(X,JY)$，故 $\omega$ 反对称。又
$\omega(X,JX)=g(JX,JX)=g(X,X)$，说明它非退化。为了成为通常意义的辛形式，还需 $d\omega=0$；这不是由点态非退化自动推出的。

若 $M$ 具有复坐标图，坐标之间的转移是双全纯的，且 $J$ 在这些坐标中是标准的乘以 $i$，称该几乎复结构可积，$M$ 是复流形。对可积 $J$，若 $g$ 是 Hermitian 度量且基本形式闭合，称 $g$ 为 Kähler 度量。我们将在复坐标的已给定存在条件下证明
$$
 d\omega=0\quad\Longleftrightarrow\quad\nabla^gJ=0.
 \tag{112.2}
$$
如果从一开始只有一个抽象的几乎复结构，右侧也能推出其在复坐标中的可积性，但那一步需用可积性定理，下面将明确区分。

## 112.2 平行复结构为何给闭二形式

假设 $\nabla^g J=0$。利用 $\nabla^g g=0$，对 (112.1) 作协变导数，
$$
 (\nabla_X\omega)(Y,Z)=g((\nabla_X J)Y,Z)=0 .
$$
Levi-Civita 联络无挠，任意二形式的外微分均为协变导数的循环交替和，由此 $d\omega=0$。此外，对向量场 $X,Y$ 定义 Nijenhuis 张量
$$
 N_J(X,Y)=[JX,JY]-J[JX,Y]-J[X,JY]-[X,Y].
 \tag{112.3}
$$
在 $\nabla J=0$ 条件下，把 Lie 括号写为无挠联络的导数之差，例如
$$
 [JX,JY]=J\nabla_{JX}Y-J\nabla_{JY}X,\qquad
 [JX,Y]=\nabla_{JX}Y-J\nabla_YX.
$$
逐项代入 (112.3)，利用 $J^2=-I$，所有导数恰好抵消，得 $N_J=0$。对于光滑几乎复结构，Newlander–Nirenberg 定理给 $N_J=0$ 当且仅当存在使之成为标准乘 $i$ 的局部复坐标。若已有平行 $J$ 而未先给复坐标，可用这个经典可积性定理补齐坐标存在；本章不重证该非线性坐标构造定理。

平行性还给直接的几何含义：若 $V$ 沿任意曲线平行，则
$\nabla_{\dot\gamma}(JV)=J\nabla_{\dot\gamma}V=0$，所以平行搬运与 $J$ 交换。几乎 Hermitian 的点态条件只允许比较一个点上的两个长度；Kähler 的平行条件才把不同点之间的复线性结构接起来。

## 112.3 复坐标中的基本形式与 Hermitian 矩阵

现已给定可积复结构 $J$。在全纯坐标 $z^i=x^i+i y^i$ 下，对切空间和所有张量作复双线性延拓，令
$$
 \partial_i=\tfrac12(\partial_{x^i}-i\partial_{y^i}),\qquad
 \partial_{\bar i}=\tfrac12(\partial_{x^i}+i\partial_{y^i}).
$$
于是 $J\partial_i=i\partial_i$、$J\partial_{\bar i}=-i\partial_{\bar i}$。由 Hermitian 条件，
$g(\partial_i,\partial_j)=g(\partial_{\bar i},\partial_{\bar j})=0$。令 $h_{i\bar j}=g(\partial_i,\partial_{\bar j})$，则 $h_{j\bar i}=\overline{h_{i\bar j}}$，且它是正定 Hermitian 矩阵。用张量积而非省略的平方记号表示，
$$
 g=\sum_{i,j}h_{i\bar j}(dz^i\otimes d\bar z^j+d\bar z^j\otimes dz^i),
 \qquad
 \omega=i\sum_{i,j} h_{i\bar j}\,dz^i\wedge d\bar z^j.
 \tag{112.4}
$$
注意在这一规范下，标准实欧氏度量对应 $h_{i\bar j}=\tfrac12\delta_{ij}$，而不是 $\delta_{ij}$。

由于坐标一形式的外微分为零，基本形式的闭合条件等价于两种类型的系数分别对称：
$$
 \boxed{
 \partial_k h_{i\bar j}=\partial_i h_{k\bar j},\qquad
 \partial_{\bar l}h_{i\bar j}=\partial_{\bar j}h_{i\bar l}.
 }
 \tag{112.5}
$$
这两个条件是互为共轭的一对等式。它们正好补足一般 Hermitian 度量中不受限制的空间导数组合。

## 112.4 用 Koszul 公式证明闭合推出平行

因为这些复坐标向量场两两交换，复延拓的 Koszul 公式在坐标方向上简化为
$$
 2g(\nabla_XY,Z)=Xg(Y,Z)+Yg(Z,X)-Zg(X,Y).
$$
首先令 $X=\partial_i,Y=\partial_j,Z=\partial_k$，右边全为零，所以 $\nabla_i\partial_j$ 的反全纯分量为零：与所有全纯向量的配对仅能检测反全纯分量，而 $h$ 非退化。接下来取混合方向 $X=\partial_{\bar i},Y=\partial_j,Z=\partial_k$，
$$
 2g(\nabla_{\bar i}\partial_j,\partial_k)
                =\partial_jh_{k\bar i}-\partial_kh_{j\bar i}=0
$$
由 (112.5) 得到。再以 $Z=\partial_{\bar k}$ 配对，
$$
 2g(\nabla_{\bar i}\partial_j,\partial_{\bar k})
                =\partial_{\bar i}h_{j\bar k}-\partial_{\bar k}h_{j\bar i}=0 .
$$
故 $\nabla_{\bar i}\partial_j=0$，其共轭 $\nabla_i\partial_{\bar j}$ 也为零。类似地，两个反全纯方向的导数保持反全纯类型。由此 $\nabla$ 保持 $J$ 的两个特征空间，且 $J$ 在其上分别乘固定的 $i,-i$，推出 $\nabla^g J=0$。这完成 (112.2) 的逆方向。

更具体地，定义逆分量 $h^{k\bar\ell}$ 满足 $\sum_\ell h^{k\bar\ell}h_{j\bar\ell}=\delta^k_j$。再次由 Koszul 和 (112.5)，
$$
 2g(\nabla_i\partial_j,\partial_{\bar\ell})
         =\partial_i h_{j\bar\ell}+\partial_j h_{i\bar\ell}
         =2\partial_i h_{j\bar\ell}.
$$
于是 Kähler 联络的非零复坐标分量只有同类型的两组：
$$
 \boxed{\nabla_i\partial_j=\Gamma^k_{ij}\partial_k,\quad
 \Gamma^k_{ij}=\sum_\ell h^{k\bar\ell}\partial_i h_{j\bar\ell},\qquad
 \nabla_{\bar i}\partial_j=\nabla_i\partial_{\bar j}=0,}
 \tag{112.6}
$$
以及 $\nabla_{\bar i}\partial_{\bar j}$ 的共轭公式。后续曲率计算的大部分简化都来自这里消掉的混合连接项。

## 112.5 几个边界情形

Euclidean 复空间 $\mathbb C^m$ 的标准平直度量与标准 $J$ 给常系数 $\omega=\sum_i dx^i\wedge dy^i$，所以是 Kähler。两个 Kähler 流形上的积度量与积复结构也满足 $\nabla J=0$，因为积联络独立作用在两份切分布。

每个已定向的实二维黎曼流形可取 $J$ 为正向旋转 $90^\circ$。在正交定向标架下 Levi-Civita 连接矩阵反对称，且二维反对称矩阵与标准旋转矩阵交换，因此 $\nabla J=0$。由上述可积性关系（也可用等温坐标），它具有与度量相配的复结构；基本二形式就是有向面积形式，因维数二自动闭合。所以这一条件在二维不会额外限制度量的共形因子。

高维则不同。例如在 $\mathbb C^m$（$m\ge2$）上把标准度量乘 $e^{2u}$，保留标准 $J$，所得度量仍为 Hermitian，但
$$
 d\omega=2e^{2u}du\wedge\omega_0.
$$
当某点 $du\ne0$，选取 $e$ 为 $du$ 的对偶单位方向，再取与 $\operatorname{span}(e,Je)$ 正交的单位向量 $v$；于是 $du(v)=du(Jv)=0$、$\omega_0(v,Jv)=1$。将 $du\wedge\omega_0$ 作用于 $(e,v,Jv)$ 得 $du(e)\ne0$，故该点不满足 Kähler 条件。可见实四维及以上改变一个任意非恒定共形因子，虽然保留了同样的复方向与角度结构，却一般破坏闭基本形式。

## 习题

<div data-mb-exercise="ch112-ex01">

**练习 112.1。** 对任意几乎 Hermitian 结构，证明 (112.1) 的非退化性，并验证在每点可取正交标架 $e_1,Je_1,\ldots,e_m,Je_m$。推出 $\omega^m/m!$ 是与该复结构诱导的定向相容的黎曼体积形式。

</div>

<div data-mb-exercise="ch112-ex02">

**练习 112.2。** 在 $\nabla J=0$ 条件下，将 (112.3) 的四个 Lie 括号全部改写为协变导数，验证 Nijenhuis 张量逐项抵消为零。

</div>

<div data-mb-exercise="ch112-ex03">

**练习 112.3。** 在复坐标中由 (112.4) 展开 $d\omega$，证明它为零当且仅当 (112.5) 的两组偏导对称关系同时成立。解释为什么两组条件互为共轭。

</div>

<div data-mb-exercise="ch112-ex04">

**练习 112.4。** 在 $m=1$ 的复坐标中若 $g=e^{2u}(dx^2+dy^2)$，计算 $h_{1\bar1}$、$\omega$、$\Gamma^1_{11}$ 和混合连接分量，核对 (112.6) 的基本因子。

</div>

<div data-mb-exercise="ch112-ex05">

**练习 112.5。** 对 $m\ge2$ 的 Kähler 度量，若 $\widehat g=e^{2u}g$ 保持相同的可积复结构且仍为 Kähler，证明 $u$ 在每个连通分支上为常数。说明复维数一时何以没有这一限制。

</div>

[查看本章题解](SOLUTIONS.md#第一百一十二章)
