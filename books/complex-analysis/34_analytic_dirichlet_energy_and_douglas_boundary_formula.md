# 第三十四章　圆盘里积累的导数能量，为什么等于圆周上两两相减

在 Hardy 空间里，贴近圆周时主要问函数平方是否有有限平均。在解析 Dirichlet 空间里，多问一步：圆盘里所有导数的平方加起来是不是也有限？这不能靠在边界上测一遍函数大小来判断。真正对应的是把圆周上的点成对取出，比较两个点值之差，并按两点距离加权。这个额外的半阶正则性可以从一列几何级数直接算出来。

## 34.1 三种描述同一个空间

用 $\mathrm dA=\mathrm dx\,\mathrm dy/\pi$、$\mathrm dm=\mathrm d\theta/(2\pi)$ 分别归一圆盘面积和圆周长度。定义解析 Dirichlet 空间 $\mathcal D$ 为满足
$$
 \|f\|_{\mathcal D}^2=|f(0)|^2+\mathcal E(f)<\infty,\qquad
 \mathcal E(f)=\int_{\mathbb D}|f'(z)|^2\,\mathrm dA(z)
 \tag{34.1}
$$
的全纯函数。加上 $|f(0)|^2$ 只是让常数也有范数；半范数 $\mathcal E^{1/2}$ 只看变化。对 $f(z)=\sum_{n\ge0}a_nz^n$，圆周正交性与径向积分给
$$
 \mathcal E(f)=\sum_{n\ge1} n|a_n|^2 .
 \tag{34.2}
$$
确实，半径 $r$ 的圆盘上积分给 $\sum n r^{2n}|a_n|^2$，令 $r\uparrow1$ 即得。于是 $\mathcal D$ 是完备的加权系数 Hilbert 空间：从系数的 Cauchy–Schwarz 可见每个有限范数系数序列在盘内定义全纯函数，有限截断稠密。由权重 $n\ge1$，$\mathcal D$ 包含于[第二十章的 $H^2$](20_hardy_space_and_l2_boundary_values.md)，故有 $L^2$ 圆周迹 $F$。

**定理 34.1（Douglas 边界能量恒等式）。** 对 $f\in H^2$ 及其圆周迹 $F$，
$$
 \int_{\mathbb T}\int_{\mathbb T}
 \frac{|F(\zeta)-F(\eta)|^2}{|\zeta-\eta|^2}\,
       \mathrm dm(\zeta)\,\mathrm dm(\eta)
       =\mathcal E(f).
 \tag{34.3}
$$
允许等式两侧都为无穷。因而有限的成对边界振荡恰好刻画 $\mathcal D$，积分不依赖在零测集上怎样选迹。

**证明。** 写 $\zeta=e^{i(\theta+\tau)}$、$\eta=e^{i\theta}$。对固定 $\tau$ 使用圆周 Parseval，沿 $\theta$ 的差平方积分为 $\sum_{n\ge1}|a_n|^2|e^{in\tau}-1|^2$。除以 $|e^{i\tau}-1|^2$ 后，各项非负，可以用 Tonelli 交换和与 $\tau$ 的积分。另一方面
$$
 \frac{e^{in\tau}-1}{e^{i\tau}-1}
      =1+e^{i\tau}+\cdots+e^{i(n-1)\tau},
 \qquad \int_{\mathbb T}|1+\xi+\cdots+\xi^{n-1}|^2\,\mathrm dm(\xi)=n.
$$
故左侧为 (34.2)。$\square$

从边界频率看，$H^2$ 的权为一，(34.3) 的权为 $n$；因此它是解析圆周迹的半阶平方 Sobolev 半范数，而不是普通的一阶导数平方。证法也适用于含负频率的普通 $L^2$ 圆周函数，只需把权 $n$ 换成 $|n|$。

## 34.2 点值增长只有对数，但仍不能统一有界

取内积对第一个变量线性。由权重系数直接得再生核
$$
 K_w(z)=1+\sum_{n\ge1}\frac{(\bar w z)^n}{n}
       =1+\log\frac1{1-\bar w z}.
 \tag{34.4}
$$
这里对数取在 $z=0$ 为零的幂级数支。确有 $\langle f,K_w\rangle=f(w)$，且点值泛函的范数为
$$
 \|K_w\|_{\mathcal D}
 =\left(1+\log\frac1{1-|w|^2}\right)^{1/2}.
 \tag{34.5}
$$
上界来自 Cauchy–Schwarz，由归一化的 $K_w$ 达到。注意 (34.5) 只是说没有对所有 $w$ 一致的点值泛函上界；若要展示某个函数本身无界，可取 $a_n=1/[n\log(n+1)]$（$n\ge2$），此时 $\sum n|a_n|^2$ 收敛，但实半径上 $f(r)\uparrow\infty$，因为系数和发散。

## 34.3 两个自然的等距动作

第一个动作是取导数。在 $f(0)=0$ 的子空间上，$f\mapsto f'$ 是到[平方 Bergman 空间](32_bergman_projection_weighted_schur_and_lp_duality.md) $A^2(\mathbb D)$ 的等距满射；对任意 $g\in A^2$ 取以零为起点的全纯原函数即可反解。这会让[下一章](35_dirichlet_composition_and_bergman_counting_measures.md)的复合算子变成关于面积测度的嵌入问题。

第二个动作是盘内的 Möbius 自同构 $\varphi$。由链式法则和面积换元，
$$
 \mathcal E(f\circ\varphi)
     =\int_{\mathbb D}|f'(\varphi(z))|^2|\varphi'(z)|^2\,\mathrm dA(z)
     =\mathcal E(f).
 \tag{34.6}
$$
一般只保半范数，不一定保 $f(0)$。若以 $f(0)=0$ 固定常数，则 $f\mapsto f\circ\varphi-f(\varphi(0))$ 正是满的等距算子：用 $\varphi^{-1}$ 作同样的减常数动作就得到逆。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　一个峰值泛函正好取等。** 从系数式证明 (34.4)–(34.5)，再给出一个范数一的函数，使它在给定 $w$ 的点值达到 (34.5)。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　有限 Hilbert 范数并不阻止函数在盘边无界。** 用积分比较检验 $a_n=1/[n\log(n+1)]$ 的 Dirichlet 能量，并严格说明为什么 $r\uparrow1$ 时该幂级数的实半径值趋于无穷。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　半阶能量对混合频率如何计数。** 对普通圆周函数 $F(e^{i\theta})=a e^{-2i\theta}+b+c e^{3i\theta}$，求 (34.3) 左侧，说明各频率之间有没有交叉项。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　径向平滑怎样逼近原函数。** 对 $f\in\mathcal D$，定义 $f_r(z)=f(rz)$，$0<r<1$。证明 $\|f_r-f\|_{\mathcal D}\to0$，并用 (34.3) 说明两者边界迹之差的成对积分也趋零。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　减常数的自同构动作与不减的动作。** 证明已锚定的变换 $f\mapsto f\circ\varphi-f(\varphi(0))$ 的逆确实由 $\varphi^{-1}$ 给出。若 $\varphi(0)\ne0$，用 $f(z)=z$ 检查未经锚定的 $C_\varphi$ 是否保持全范数。

</div>
