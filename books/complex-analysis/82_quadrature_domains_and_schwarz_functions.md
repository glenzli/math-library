# 第八十二章　面积求积域与 Schwarz 函数：用几个点读出整块区域

圆盘里全纯函数的面积平均等于圆心值。比这个事实更特别的是：有些边界并不圆的区域，也能把整块面积上的积分还原成有限个点的函数值与导数。要找这些点，不妨先用 Green 公式把面积积分变成边界积分。那里出现一个复共轭；若能把边界上的共轭替换成一个内部亚纯函数，所有二重积分便可由它的极点和留数决定。

## 82.1 把面积搬到边界

设 $\Omega\subset\mathbb C$ 有界，边界是正向的 $C^2$ Jordan 曲线，$f$ 在 $\overline\Omega$ 的邻域全纯。取 $dA=dx\,dy$。由于 $d\overline z\wedge dz=2i\,dx\wedge dy$，Green 公式给

$$
\int_\Omega f(z)\,dA(z)
=\frac1{2i}\oint_{\partial\Omega} f(z)\overline z\,dz.
$$

如果有一个在 $\Omega$ 内亚纯、除有限个极点外连续到边界的函数 $S$，满足 $S(z)=\overline z$（$z\in\partial\Omega$），就称其为这里的 Schwarz 函数。用 $S$ 代替共轭，并应用留数定理（连续边界可用内部靠近边界的曲线取极限）。若在 $a_j$ 的极部为 $\sum_{k=1}^{m_j}c_{j,k}(z-a_j)^{-k}$，则

$$
\int_\Omega f\,dA
=\pi\sum_j\sum_{k=1}^{m_j}
                   c_{j,k}\,\frac{f^{(k-1)}(a_j)}{(k-1)!}.
$$

形状复杂与否没有直接出现在这条公式里：决定积分的是极点位置、阶数与极部系数。有这种固定有限表达式的区域称为面积求积域。圆盘 $|z-a|<R$ 的 Schwarz 函数为 $S(z)=\overline a+R^2/(z-a)$，于是面积积分为 $\pi R^2 f(a)$。

## 82.2 从外部 Cauchy 变换看求积点

归一化面积 Cauchy 变换为

$$
C_\Omega(z)=\frac1\pi\int_\Omega \frac{dA(w)}{z-w}.
$$

对 $z\notin\overline\Omega$，$w\mapsto(z-w)^{-1}$ 是允许代入求积公式的全纯测试函数；其 $k-1$ 阶导数为 $(k-1)!(z-w)^{-k}$。因此外部变换恰为极部和

$$
C_\Omega(z)=Q(z),\qquad
Q(z)=\sum_j\sum_{k=1}^{m_j}\frac{c_{j,k}}{(z-a_j)^k}.
$$

反过来，若外部变换已知等于这样的有理式，取绕着 $\overline\Omega$ 的一条靠外曲线 $\Gamma$，仍留在 $f$ 的全纯邻域内。Cauchy 公式先给 $f(w)$，对面积积分并换序，便得到 $\int_\Omega f\,dA=(1/(2i))\oint_\Gamma f(z)C_\Omega(z)\,dz$，再求留数即恢复同一条求积公式。这里的 Jordan 边界假设确保可以沿外侧选这样一条曲线；有洞时，某个测试函数可能不允许把曲线包过那个洞。

## 82.3 为什么内部也能重建 Schwarz 函数

这个外部有理式还给出一个内部构造。面积变换在整个平面上连续：在靠近奇点的小球里，$1/|z-w|$ 的面积积分随半径线性变小；其余部分的分母与零有距离，可直接交换极限。令

$$
H(z)=\frac1{2\pi i}\oint_{\partial\Omega}
                      \frac{\overline w}{w-z}\,dw,\qquad z\in\Omega.
$$

把 Green 公式用于去掉 $z$ 周围小圆后的区域，小圆项趋向 $\overline z$，给出 $\overline z=H(z)+C_\Omega(z)$。因此 $H$ 连续延到边界，且令 $S=H+Q$，它在内部亚纯，并在边界满足 $S=\overline z$。其内部极部就是 $Q$ 的极部，$H$ 只补齐没有极点的部分。三种读法于是连成一条链：边界共轭的亚纯延拓、面积积分的有限求积、外部 Cauchy 变换的有理性。

## 82.4 习题

<div data-mb-exercise="ch82-ex01">

**1. 非原点圆盘。** 写出中心 $a$、半径 $R$ 的圆盘的 Schwarz 函数、面积求积公式和外部 Cauchy 变换。

</div>

<div data-mb-exercise="ch82-ex02">

**2. 一个简单极点告诉了什么？** 假设 Schwarz 函数在区域内仅有一个简单极点 $a$，留数为 $c$。从求积公式读出 $c$ 的符号和含义；再证明 $a$ 等于区域面积重心的复坐标。

</div>

<div data-mb-exercise="ch82-ex03">

**3. 外部变换的无穷远系数。** 将 $C_\Omega(z)$ 在无穷远展开，前两项分别对应什么面积矩？若 $Q(z)=c_1/(z-a)+c_2/(z-a)^2$，求这两个面积矩。

</div>

<div data-mb-exercise="ch82-ex04">

**4. 有洞时，测试函数的定义域很重要。** 对 $r<|z|<R$ 的同心圆环，求它在 $|z|>R$ 的面积 Cauchy 变换。但若 $f$ 只在圆环的邻域全纯，为什么不能写成常数乘 $f(0)$？

</div>

<div data-mb-exercise="ch82-ex05">

**5. 控制在面积内的移动奇点。** 给出 $C_\Omega(z)$ 在任意 $z_0$ 连续的直接估计，分别控制 $|w-z_0|$ 小于与大于一个固定小半径的部分。

</div>

[本章习题解答](SOLUTIONS.md#第八十二章)
