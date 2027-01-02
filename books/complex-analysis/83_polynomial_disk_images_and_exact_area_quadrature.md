# 第八十三章　圆盘的单叶多项式像与精确面积求积

本章通过单位圆盘的单叶多项式像构造面积求积域。面积变量替换中的 Jacobian 为解析多项式导数与其共轭的乘积，而共轭多项式只含有限个角频率模式。因此利用圆盘上幂函数的正交性，可将面积积分归结为有限个 Taylor 系数，并确定所得 Schwarz 函数的极点位置及阶数。二次、三次多项式像提供了显式的求积公式。

## 83.1 面积换元与有限 Taylor 系数

设 $\phi(w)=a_0+a_1w+\cdots+a_m w^m$，$m\ge1$，在闭单位圆盘的一个邻域内单叶，且 $a_m\ne0$。令 $\Omega=\phi(\mathbb D)$。对 $f$ 在 $\overline\Omega$ 邻域全纯，记 $g(w)=f(\phi(w))\phi'(w)$。面积换元给

$$
\int_\Omega f(z)\,dA(z)
 =\int_{\mathbb D} f(\phi(w))|\phi'(w)|^2\,dA(w)
 =\int_{\mathbb D}g(w)\overline{\phi'(w)}\,dA(w).
$$

由于 $f$ 在 $\overline\Omega$ 的邻域全纯，且 $\phi$ 将闭单位圆盘映入该邻域，紧性和连续性保证 $g$ 在一个半径略大于一的圆盘上仍全纯。其 Taylor 级数在闭单位圆盘绝对一致收敛，故可以逐项进行下述积分。在单位圆盘上，幂函数 $w^k$ 的正交公式为 $\int w^j\overline w^{\,k}\,dA=\pi\delta_{jk}/(k+1)$。将 $\overline{\phi'}=\sum_{k=0}^{m-1}(k+1)\overline a_{k+1}\overline w^{\,k}$ 代入，正交范数消去系数 $k+1$，给出

$$
\int_\Omega f(z)\,dA(z)
=\pi\sum_{k=0}^{m-1}\overline a_{k+1}\,[w^k]\bigl(f(\phi(w))\phi'(w)\bigr).
$$

此处 $[w^k]$ 表示相应 Taylor 系数。由于 $\phi(w)-a_0=O(w)$，上述系数只依赖 $f$ 在 $a_0$ 处至多 $m-1$ 阶的导数。更高次 Taylor 项乘以 $\phi'$ 后的最低次数仍大于求积公式所取的最大次数，因而不产生贡献。

## 83.2 Schwarz 函数的唯一极点及其阶数

在单位圆上 $\overline w=w^{-1}$，故 $z=\phi(w)$ 的边界共轭为 $\overline{\phi(w)}=\sum_{j=0}^m\overline a_j w^{-j}$。由 $\phi$ 在闭单位圆盘的一个邻域单叶，且其导数处处非零，反函数 $w=\psi(z)$ 可全纯定义在包含 $\overline\Omega$ 的开邻域上；在目标边界上亦取相应的源圆周值。于是

$$
S(z)=\overline a_0+\sum_{j=1}^m\overline a_j\,\psi(z)^{-j}
$$

即为[上一章](82_quadrature_domains_and_schwarz_functions.md)定义的 Schwarz 函数。其唯一可能的极点由 $\psi(z)=0$ 确定，即 $z=a_0$。由于 $\psi(z)=(z-a_0)/a_1+O((z-a_0)^2)$ 且 $a_1\ne0$，最高阶主部系数为 $\overline a_m a_1^m$，该系数非零，故该点恰为 $m$ 阶极点。根据留数公式，$f^{(m-1)}(a_0)$ 的系数应为 $\pi\overline a_m a_1^m/(m-1)!$。另一方面，在面积求积公式中只有 $k=m-1$ 的项涉及该阶导数，并得到相同系数。

## 83.3 二次映射的例子

取 $\phi(w)=w+b w^2$，其中 $0<|b|<1/2$。若 $\phi(u)=\phi(v)$，因式分解成 $(u-v)(1+b(u+v))=0$。对 $u,v$ 在略大于单位圆的一个闭盘内，$|b(u+v)|<1$，故 $\phi$ 单叶。代入 $m=2$ 的公式，得到

$$
\int_\Omega f\,dA=\pi\left[(1+2|b|^2) f(0)+\overline b f'(0)\right].
$$

当 $b\ne0$ 时，该求积泛函不能写成面积与任一固定点的函数值的乘积。具体而言，它作用于 $z$ 所得的值为 $\pi\overline b$，作用于 $z^2$ 所得的值为零。若其等于非零面积乘固定点值，则由 $z^2$ 的测试知该节点必须为零，从而测试 $z$ 亦应得零，矛盾。因此，此例的求积节点为零，但面积重心一般不为零，说明高阶主部的求积信息并不等同于单点质量。

## 83.4 习题

<div data-mb-exercise="ch83-ex01">

**1. 仿射像的面积求积公式。** 对 $\phi(w)=a_0+a_1w$、$a_1\ne0$，利用公式计算其面积求积，并由 Schwarz 函数验证极点和留数。

</div>

<div data-mb-exercise="ch83-ex02">

**2. 二次像的面积、重心和外场。** 对正文的 $\phi(w)=w+bw^2$，求面积、面积重心的复坐标，以及外部 Cauchy 变换 $C_\Omega(z)$。

</div>

<div data-mb-exercise="ch83-ex03">

**3. 三次多项式像的求积公式。** 取 $\phi(w)=w+bw^3$，$0<|b|<1/3$。证明其在半径略大于一的圆盘内单叶，并求面积求积公式，说明一阶导数项不出现的原因。

</div>

<div data-mb-exercise="ch83-ex04">

**4. 最高阶导数的求积系数。** 在一般次数 $m$ 的条件下，直接利用 Taylor 系数公式确定 $f^{(m-1)}(a_0)$ 的系数，并指出保证该系数非零的条件。

</div>

<div data-mb-exercise="ch83-ex05">

**5. 二次多项式像的面积矩。** 对 $\phi(w)=w+b w^2$、$0<|b|<1/2$，计算所有非负整数 $k$ 对应的 $\int_\Omega z^k\,dA$。再利用无穷远幂级数核对外部面积 Cauchy 变换的两个非零系数。

</div>

[本章习题解答](SOLUTIONS.md#第八十三章)
