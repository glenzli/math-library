# 第一百三十二章　Beltrami 张量与复结构的可积性

复环面的周期矩阵变化不仅能改变极化，也会真正改变底层固定流形上的复结构。如何一般地描述这种变化？复结构可由复化切空间中 $(0,1)$ 型方向的选择刻画；接近已有复结构的变形，可以用一个线性映射的图像来表示。然而这样的方向场不一定来自全纯坐标。其可积性正好由一个包含一阶导数和二次 Lie 括号的方程描述。

## 132.1　接近原复结构的方向图像

给定复流形 $X$，原复结构 $J$ 的复化切丛分解为
$$
                  T_{\mathbb C}X=T^{1,0}X\oplus T^{0,1}X .
$$
用光滑张量 $\mu:T^{0,1}X\to T^{1,0}X$ 定义分布
$$
                   L_\mu=\{\bar v+\mu\bar v:\bar v\in T^{0,1}X\}.
\tag{132.1}
$$
这样的 $\mu$ 通常称为 Beltrami 张量，也可以写成 $T^{1,0}X$ 值 $(0,1)$ 形式。它的共轭 $\bar\mu$ 是反方向的张量。若 $L_\mu$ 与 $\overline{L_\mu}$ 相交，一个公共向量的原 $(1,0)$、$(0,1)$ 分量必须分别满足 $v=\mu\bar v,\ \bar v=\bar\mu v$（这里两个分量是独立复向量，不要求 $\bar v$ 为 $v$ 的复共轭）。故交为零等价于 $I-\mu\bar\mu$ 逐点可逆。特别地，相对于原 Hermitian 度量的算子范数若 $\|\mu\|<1$，以上等价条件成立，因为 $\|\mu\bar\mu\|\le\|\mu\|^2<1$。

在此条件下，$L_\mu$ 与其共轭直接和为复化切丛；规定新算子 $J_\mu$ 在 $L_\mu$ 上取特征值 $-i$、在共轭分布上取 $+i$。它与复共轭相容，故限制给实切丛的光滑算子且 $J_\mu^2=-I$，即一个殆复结构（almost complex structure）。反过来，足够接近原 $J$ 的新殆复结构，其 $(0,1)$ 特征丛对原 $T^{1,0}$ 横截，向原 $T^{0,1}$ 的投影为同构，故唯一写作 (132.1)。这一步只处理点态线性代数，并未解决局部复坐标存在性。

## 132.2　可积条件的坐标计算

取原复结构的全纯坐标 $z_1,\ldots,z_n$，写
$$
                \mu=\sum_{j,a}\mu^a_{\bar j}d\bar z_j\otimes\partial_{z_a},
                 \qquad D_{\bar j}=\partial_{\bar z_j}
                                  +\sum_a\mu^a_{\bar j}\partial_{z_a}.
$$
这些 $D_{\bar j}$ 是 $L_\mu$ 的局部框架。若殆复结构来自新全纯坐标，则 $(0,1)$ 分布在 Lie 括号下闭合，因为它由新反全纯坐标方向张成；闭合性与坐标选择无关。为使框架的括号属于 $L_\mu$，计算
$$
 [D_{\bar j},D_{\bar k}]
  =\sum_a\left(\partial_{\bar z_j}\mu^a_{\bar k}
        -\partial_{\bar z_k}\mu^a_{\bar j}
        +\sum_b(\mu^b_{\bar j}\partial_{z_b}\mu^a_{\bar k}
                 -\mu^b_{\bar k}\partial_{z_b}\mu^a_{\bar j})\right)\partial_{z_a}.
\tag{132.2}
$$
右侧原 $(0,1)$ 分量恒为零，但 $L_\mu$ 到原 $T^{0,1}$ 的投影为同构，所以它属于 $L_\mu$ 当且仅当全为零。任意局部 $L_\mu$ 截面是这些框架方向的光滑线性组合，由括号乘积公式，框架括号为零已足以使所有截面的括号留在 $L_\mu$ 中。

记 $\mu_{\bar j}=\sum_a\mu^a_{\bar j}\partial_{z_a}$，定义 $T^{1,0}$ 值 $(0,2)$ 形式
$$
           B(\mu)_{\bar j\bar k}=[\mu_{\bar j},\mu_{\bar k}]
                 =\sum_{a,b}(\mu^b_{\bar j}\partial_{z_b}\mu^a_{\bar k}
                      -\mu^b_{\bar k}\partial_{z_b}\mu^a_{\bar j})\partial_{z_a}.
$$
在原全纯坐标的换图中，反全纯形式的过渡系数只依赖反全纯变量，故括号中的 $\partial_{z_b}$ 不会对这些系数产生附加导数，$B(\mu)$ 确实全局定义。式 (132.2) 全局可写为
$$
                              \bar\partial\mu+B(\mu)=0 .
\tag{132.3}
$$
若采用变形理论的分次括号记号 $[\mu,\mu]=2B(\mu)$，这就是 Maurer–Cartan 方程 $\bar\partial\mu+\frac12[\mu,\mu]=0$。本文选择图像中的加号，因此二次项也为加号；使用另一种图像符号的书籍可能得到不同外观的公式。

对于光滑殆复结构，Newlander–Nirenberg 定理说明上述括号闭合条件不只是必要的，还是存在局部全纯坐标的充分条件。本章将该定理作为外部解析输入，不从普通实 Frobenius 定理简单推断它；后者直接处理实切空间分布，而这里涉及复分布和实性约束。因此在本章的非退化条件下，(132.3) 等价于新结构是可积复结构。

## 132.3　常系数变形和显式坐标

在 $\mathbb C^n$ 上设 $\mu^a_{\bar j}=M_{aj}$ 为常数矩阵且 $\|M\|<1$。方程 (132.3) 的两项均为零。更直接地令
$$
                                w=z-M\bar z .
\tag{132.4}
$$
由于 $\partial_{\bar z_j}w_a=-M_{aj}$，而 $\partial_{z_b}w_a=\delta_{ab}$，得 $D_{\bar j}w_a=0$。映射 $z\mapsto w$ 是实线性同构：若 $w=0$，则 $z=M\bar z$，从范数有 $\|z\|\le\|M\|\|z\|$，故 $z=0$；相同实维数下单射即同构。于是 $w$ 本身就是新全纯坐标，无需求解非线性偏微分方程。

若 $z$ 模一个固定格 $\Lambda$，常系数 $\mu$ 下降到原复环面。新坐标 (132.4) 中原平移格变为 $\Lambda_M=\{\lambda-M\bar\lambda:\lambda\in\Lambda\}$，它仍是满格，因为 (132.4) 为实同构；新复流形就是 $\mathbb C^n/\Lambda_M$。这使周期矩阵变形与 Beltrami 张量之间建立了可计算的联系。在复维一，$(0,2)$ 形式恒为零，故任何满足非退化条件的光滑 Beltrami 张量在上述外部定理下均可积；但当 $n\ge2$ 时方程通常是非平凡限制。

## 132.4　闭的一阶项不一定给可积结构

在 $\mathbb C^2$ 的单位球上取
$$
                  \mu_{\bar1}=\varepsilon z_1\partial_{z_1},
                   \qquad \mu_{\bar2}=\varepsilon\partial_{z_1},
$$
其中 $\varepsilon$ 为非零小实数，例如 $|\varepsilon|<1/\sqrt2$。算子范数至多为 $|\varepsilon|\sqrt{|z_1|^2+1}<1$，所以确实定义殆复结构。因为两系数是全纯函数，$\bar\partial\mu=0$；但是
$$
             B(\mu)_{\bar1\bar2}
                   =[\varepsilon z_1\partial_{z_1},
                                               \varepsilon\partial_{z_1}]
                   =-\varepsilon^2\partial_{z_1}\ne0.
$$
故 (132.3) 不成立，新结构不可积。这个例子显示仅满足线性条件 $\bar\partial\mu=0$ 并不足以得到真正的有限变形。下一章将以参数 $t$ 的一阶项和二阶项为对象，区分无穷小变形与延拓障碍。

## 习题

<div data-mb-exercise="ch132-ex01">

**练习 132.1。** 证明当逐点算子 $\|\mu\|<1$ 时，(132.1) 与其共轭无非零交向量，并证明定义的 $J_\mu$ 与实结构相容。

</div>

<div data-mb-exercise="ch132-ex02">

**练习 132.2。** 对 $\mu_{\bar1}=\varepsilon\bar z_2\partial_{z_1}$、$\mu_{\bar2}=0$（在有界坐标域上 $\varepsilon$ 充分小），计算 $\bar\partial\mu$ 和 $B(\mu)$，判断可积性。

</div>

<div data-mb-exercise="ch132-ex03">

**练习 132.3。** 对复维一的常数 Beltrami 参数 $\mu=a\,d\bar z\otimes\partial_z$、$|a|<1$，写出 (132.4) 的逆公式，并计算其作为实线性映射的行列式。

</div>

<div data-mb-exercise="ch132-ex04">

**练习 132.4。** 在椭圆环面 $\mathbb C/(\mathbb Z+i\mathbb Z)$ 上取常实参数 $a\in(-1,1)$。由 (132.4) 求新周期格及归一化的上半平面周期 $\tau_a$。

</div>

<div data-mb-exercise="ch132-ex05">

**练习 132.5。** 在 $\mathbb C^2$ 的小坐标邻域取 $\mu_{\bar1}=\varepsilon z_2\partial_{z_1}$、$\mu_{\bar2}=\varepsilon z_1\partial_{z_2}$。计算二次项并指出是否可积。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十二章)
