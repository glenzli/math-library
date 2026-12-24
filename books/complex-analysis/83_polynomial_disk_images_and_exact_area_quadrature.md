# 第八十三章　圆盘的多项式像：一个弯边区域为何只需要一个求积点

上一章从一个亚纯函数的极点读出求积节点。现在反过来先造区域：把单位圆盘通过一个低次多项式单叶地送出去，得到边界弯曲的面积求积域。换元后，Jacobian 只是解析多项式与其共轭的乘积；共轭部分只有有限个模式，因此面积积分只抽出几个 Taylor 系数。这不仅给出一个可直接计算的公式，还能预言边界 Schwarz 函数在唯一节点上的极点阶数。

## 83.1 Jacobi 因子只读有限项

设 $\phi(w)=a_0+a_1w+\cdots+a_m w^m$，$m\ge1$，在闭单位圆盘的一个邻域内单叶，且 $a_m\ne0$。令 $\Omega=\phi(\mathbb D)$。对 $f$ 在 $\overline\Omega$ 邻域全纯，记 $g(w)=f(\phi(w))\phi'(w)$。面积换元给

$$
\int_\Omega f(z)\,dA(z)
 =\int_{\mathbb D} f(\phi(w))|\phi'(w)|^2\,dA(w)
 =\int_{\mathbb D}g(w)\overline{\phi'(w)}\,dA(w).
$$

在单位圆盘上，幂函数 $w^k$ 的正交公式为 $\int w^j\overline w^{\,k}\,dA=\pi\delta_{jk}/(k+1)$。将 $\overline{\phi'}=\sum_{k=0}^{m-1}(k+1)\overline a_{k+1}\overline w^{\,k}$ 代入，正交范数消去系数 $k+1$，给出

$$
\int_\Omega f(z)\,dA(z)
=\pi\sum_{k=0}^{m-1}\overline a_{k+1}\,[w^k]\bigl(f(\phi(w))\phi'(w)\bigr).
$$

这里 $[w^k]$ 表示 Taylor 系数。因为 $\phi(w)-a_0=O(w)$，这些系数只会用到 $f$ 在 $a_0$ 至多 $m-1$ 阶的导数。任意一个高阶 Taylor 项，乘上 $\phi'$ 后仍然太高，不能通过有限的角频率筛选。

## 83.2 看见同一个极点

在单位圆上 $\overline w=w^{-1}$，故 $z=\phi(w)$ 的边界共轭为 $\overline{\phi(w)}=\sum_{j=0}^m\overline a_j w^{-j}$。$\phi$ 在圆盘内的反函数 $w=\psi(z)$ 全纯，于是

$$
S(z)=\overline a_0+\sum_{j=1}^m\overline a_j\,\psi(z)^{-j}
$$

就是 [上一章](82_quadrature_domains_and_schwarz_functions.md) 所需的 Schwarz 函数。唯一可能的极点在 $\psi(z)=0$，即 $z=a_0$。因为 $\psi(z)=(z-a_0)/a_1+O((z-a_0)^2)$ 且 $a_1\ne0$，最高阶极部系数为 $\overline a_m a_1^m$，非零，所以正好是 $m$ 阶极点。按留数公式，它应产生一个乘在 $f^{(m-1)}(a_0)$ 上的系数 $\pi\overline a_m a_1^m/(m-1)!$。直接从面积公式看，也只有 $k=m-1$ 的那一项会包含该导数，所得系数一样。

## 83.3 二次映射的例子

取 $\phi(w)=w+b w^2$，其中 $0<|b|<1/2$。若 $\phi(u)=\phi(v)$，因式分解成 $(u-v)(1+b(u+v))=0$。对 $u,v$ 在略大于单位圆的一个闭盘内，$|b(u+v)|<1$，故 $\phi$ 单叶。代入 $m=2$ 的公式，得到

$$
\int_\Omega f\,dA=\pi\left[(1+2|b|^2) f(0)+\overline b f'(0)\right].
$$

当 $b\ne0$ 时，它不是简单地“取某一点乘以面积”：例如该线性泛函对 $z$ 的读数为 $\pi\overline b$，对 $z^2$ 的读数为零。一个非零面积乘固定点值若对 $z^2$ 为零，那么该点必须为零，对 $z$ 也只能为零。求积点是零，但面积重心一般不在零，这正是高阶极部与单个点质量的区别。

## 83.4 习题

<div data-mb-exercise="ch83-ex01">

**1. 多项式像何时是圆盘。** 对 $\phi(w)=a_0+a_1w$、$a_1\ne0$，用公式求其面积求积，并用 Schwarz 函数核对极点和留数。

</div>

<div data-mb-exercise="ch83-ex02">

**2. 二次像的面积、重心和外场。** 对正文的 $\phi(w)=w+bw^2$，求面积、面积重心的复坐标，以及外部 Cauchy 变换 $C_\Omega(z)$。

</div>

<div data-mb-exercise="ch83-ex03">

**3. 三次像为什么没有一阶导数项？** 取 $\phi(w)=w+bw^3$，$0<|b|<1/3$。证明它在稍大圆盘内单叶，并求对应求积公式，解释其中一阶导数项为何缺失。

</div>

<div data-mb-exercise="ch83-ex04">

**4. 最高阶导数不会自动消失。** 在一般次数 $m$ 的条件下，直接用角频率筛选公式，求 $f^{(m-1)}(a_0)$ 的系数。指出哪个系数条件保证它非零。

</div>

<div data-mb-exercise="ch83-ex05">

**5. 只测试二次像的幂。** 对 $\phi(w)=w+b w^2$、$0<|b|<1/2$，求所有非负整数 $k$ 的 $\int_\Omega z^k\,dA$。再用无穷远幂级数核对外部变换的两个非零系数。

</div>

[本章习题解答](SOLUTIONS.md#第八十三章)
