# 第八十二章　面积求积域、Schwarz 函数与 Cauchy 变换

面积求积域是全纯测试函数的面积积分可以由有限个节点处的函数值及有限阶导数表示的区域。由 Green 公式，面积积分可化为含边界共轭坐标的围道积分。若该共轭坐标可延拓为域内仅具有有限个极点的 Schwarz 函数，则留数定理将给出相应求积公式。本章还证明这种求积性质与域的外部面积 Cauchy 变换的有理表示之间的等价关系。

## 82.1 Green 公式与 Schwarz 函数的求积公式

设 $\Omega\subset\mathbb C$ 为有界 Jordan 域，边界是一条正向的正则 $C^2$ Jordan 曲线，$f$ 在 $\overline\Omega$ 的邻域全纯。取 $dA=dx\,dy$。由于 $d\overline z\wedge dz=2i\,dx\wedge dy$，Green 公式给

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

上述有限求积公式由 Schwarz 函数的极点位置、极点阶数及主部系数确定。具有某个固定有限求积表达式的区域称为面积求积域。例如圆盘 $|z-a|<R$ 的 Schwarz 函数为 $S(z)=\overline a+R^2/(z-a)$，故全纯函数的面积积分为 $\pi R^2 f(a)$。

## 82.2 外部 Cauchy 变换的有理表示

后续围道积分使用贴近边界的外侧曲线：由边界为嵌入的正则 $C^2$ 闭曲线，法线局部坐标在充分小的双侧管状邻域内有效；紧性可使邻域宽度统一选定，且内、外侧平行曲线均为单闭曲线。故可在闭区域的任意给定开邻域内选取贴近边界的外侧围道。归一化面积 Cauchy 变换定义为

$$
C_\Omega(z)=\frac1\pi\int_\Omega \frac{dA(w)}{z-w}.
$$

当 $z\notin\overline\Omega$ 时，$w\mapsto(z-w)^{-1}$ 在闭区域的邻域内全纯，可作为求积公式中的测试函数。其 $k-1$ 阶导数为 $(k-1)!(z-w)^{-k}$。因此外部面积 Cauchy 变换恰为相应的主部之和：

$$
C_\Omega(z)=Q(z),\qquad
Q(z)=\sum_j\sum_{k=1}^{m_j}\frac{c_{j,k}}{(z-a_j)^k}.
$$

反过来，若外部变换已知等于这样的有理式（所有 $a_j$ 均在 $\Omega$ 内，且 $Q$ 没有多项式部分），取绕着 $\overline\Omega$ 的一条靠外曲线 $\Gamma$，仍留在 $f$ 的全纯邻域内。Cauchy 公式先给 $f(w)$，对面积积分并换序，便得到 $\int_\Omega f\,dA=(1/(2i))\oint_\Gamma f(z)C_\Omega(z)\,dz$，再求留数即恢复同一条求积公式。这里的 Jordan 边界假设确保可以沿外侧选这样一条曲线；有洞时，某个测试函数可能不允许把曲线包过那个洞。

## 82.3 由外部变换构造 Schwarz 函数

外部有理式还可用于构造域内的 Schwarz 函数。面积 Cauchy 变换在整个复平面上连续：在移动奇点的适当小邻域内，$1/|z-w|$ 的面积积分由小圆盘半径的常数倍控制；在其余区域中，分母具有正下界，可由支配收敛定理取极限。定义

$$
H(z)=\frac1{2\pi i}\oint_{\partial\Omega}
                      \frac{\overline w}{w-z}\,dw,\qquad z\in\Omega.
$$

取小圆 $B(z,\varepsilon)\subset\Omega$，在挖去它的区域上应用 Green 公式（内圆在该区域的边界中取负向），得到

$$
H(z)-\frac1{2\pi i}\oint_{|w-z|=\varepsilon}\frac{\overline w}{w-z}\,dw
=\frac1\pi\int_{\Omega\setminus B(z,\varepsilon)}\frac{dA(w)}{w-z}.
$$

这里小圆积分按正向书写，代入 $w=z+\varepsilon e^{it}$ 即等于 $\overline z$；右边因核的局部绝对可积性，趋于 $-C_\Omega(z)$。因此 $\overline z=H(z)+C_\Omega(z)$。因此 $H$ 连续延到边界，且令 $S=H+Q$，它在内部亚纯，并在边界满足 $S=\overline z$。其内部极部就是 $Q$ 的极部，$H$ 只补齐没有极点的部分。三种读法于是连成一条链：边界共轭的亚纯延拓、面积积分的有限求积、外部 Cauchy 变换的有理性。

## 82.4 习题

<div data-mb-exercise="ch82-ex01">

**1. 非原点圆盘。** 写出中心 $a$、半径 $R$ 的圆盘的 Schwarz 函数、面积求积公式和外部 Cauchy 变换。

</div>

<div data-mb-exercise="ch82-ex02">

**2. 单简单极点的求积与面积重心。** 假设 Schwarz 函数在区域内仅有一个简单极点 $a$，留数为 $c$。由求积公式确定 $c$ 的符号及其几何意义，并证明 $a$ 等于区域面积重心的复坐标。

</div>

<div data-mb-exercise="ch82-ex03">

**3. 外部变换的无穷远系数。** 将 $C_\Omega(z)$ 在无穷远展开，前两项分别对应什么面积矩？若 $Q(z)=c_1/(z-a)+c_2/(z-a)^2$，求这两个面积矩。

</div>

<div data-mb-exercise="ch82-ex04">

**4. 多连通域中的测试函数限制。** 对同心圆环 $r<|z|<R$，求其在 $|z|>R$ 上的面积 Cauchy 变换。若 $f$ 只在圆环邻域全纯，说明为何一般不能将积分写成常数与 $f(0)$ 的乘积。

</div>

<div data-mb-exercise="ch82-ex05">

**5. 面积 Cauchy 变换的连续性。** 直接证明 $C_\Omega(z)$ 在任意 $z_0$ 处连续，分别估计 $|w-z_0|$ 小于和大于给定小半径的部分。

</div>

[本章习题解答](SOLUTIONS.md#第八十二章)
