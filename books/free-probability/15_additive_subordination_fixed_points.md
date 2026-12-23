# 第十五章　两份谱相加，怎样在整个上半平面认出它

若只知道两份待相加的谱的 $R$ 变换，按第八章相加可以算出新谱的矩，却很难立刻读到某个区间里有多少质量。柯西变换更适合这个任务，但它的反函数只在无穷远附近由幂级数确定。随手把反函数搬到实轴附近，容易跳到另一条代数分支。本章不让反函数承担这一步：先从每一份原谱构造一个保持上半平面的反馈，再证明两个反馈交替更新只会找到一个答案。最后用已经确定的无穷远分支给这个答案验明身份。这种写法能复用上一轮的读数，也为下一章判断原子是否留下提供了边界方程。

## 15.1　从一份谱中拿出均值和剩余项

设 $\mu$ 是紧支撑实概率测度，用 $\mathbb H=\{z:\Im z>0\}$ 表示上半平面。沿用[第八章](08_r_transform_and_free_convolution.md)的柯西变换符号，记
$$
G_\mu(w)=\int\frac{d\mu(x)}{w-x},\qquad
F_\mu(w)=\frac{1}{G_\mu(w)},\qquad h_\mu(w)=F_\mu(w)-w .
$$
$G_\mu$ 在 $\mathbb H$ 内虚部严格为负，所以这些式子皆有定义。写 $m_\mu=\int x\,d\mu(x)$、$s_\mu^2=\int(x-m_\mu)^2\,d\mu(x)$。

**引理 15.1（倒数柯西变换的剩余项）。** 对 $w\in\mathbb H$，
$$
\Im h_\mu(w)\ge0,\qquad
|h_\mu(w)+m_\mu|\le \frac{s_\mu^2}{\Im w}.
\tag{15.1}
$$
若 $s_\mu^2>0$，虚部不等式是严格的。

**证明。** 在 $L^2(\mu)=\mathbb C1\oplus\{1\}^\perp$ 上，把乘以坐标的有界自伴算子写作块矩阵
$$
M_x=\begin{pmatrix}m_\mu&b^*\\ b&C\end{pmatrix},
\qquad b=x-m_\mu,\quad\|b\|^2=s_\mu^2.
$$
其中 $C$ 是对 $\{1\}^\perp$ 的自伴压缩，内积对第二变量线性。解 $(w-M_x)v=1$：若 $v_0$ 是常数分量，则另一分量为 $(w-C)^{-1}b v_0$，故
$$
G_\mu(w)=v_0=\frac{1}{w-m_\mu-\langle b,(w-C)^{-1}b\rangle}.
$$
取倒数得到 $h_\mu(w)=-m_\mu-\langle b,(w-C)^{-1}b\rangle$。自伴算子的预解范数不超过 $1/\Im w$；并且
$$
-\Im\langle b,(w-C)^{-1}b\rangle
=(\Im w)\|(w-C)^{-1}b\|^2,
$$
由预解式与其共轭相减即可得到。于是得 (15.1)，且 $b\ne0$ 时虚部为正。退化到点质量 $\delta_a$ 就是 $h_{\delta_a}=-a$。

**例 15.2（正虚部来自方差）。** 对 $\beta=(\delta_{-1}+\delta_1)/2$，有 $G_\beta(w)=w/(w^2-1)$ 和 $h_\beta(w)=-1/w$。其虚部是 $(\Im w)/|w|^2>0$，并不因为均值为零就消失。

## 15.2　固定点的唯一性如何不靠挑根

对第二份紧支撑实概率测度 $\nu$ 和 $z\in\mathbb H$，定义
$$
 f_z(w)=z+h_\nu\bigl(z+h_\mu(w)\bigr),\qquad w\in\mathbb H .
\tag{15.2}
$$
两种剩余项的虚部都非负，因此每次和 $z$ 相加后，新输入的虚部至少是 $\Im z$。更具体地，令 $y=\Im z$。整个像满足
$$
\Im f_z(w)\ge y,\qquad |f_z(w)-(z-m_\nu)|\le s_\nu^2/y .
\tag{15.3}
$$
所以当 $z$ 固定且 $y>0$ 时，像不只是落在 $\mathbb H$，还被限制在其中一个紧集。这个额外的余地正是收缩的来源。

**定理 15.3（全上半平面的双次从属）。** 对每个 $z\in\mathbb H$，(15.2) 在 $\mathbb H$ 中有唯一固定点 $\omega_\mu(z)$，从任意 $w_0\in\mathbb H$ 迭代都收敛到它。设 $\omega_\nu(z)=z+h_\mu(\omega_\mu(z))$，则两者均解析，且
$$
\begin{aligned}
\Im\omega_\mu(z),\,\Im\omega_\nu(z)&\ge\Im z,\\
F_{\mu\boxplus\nu}(z)&=F_\mu(\omega_\mu(z))
 =F_\nu(\omega_\nu(z))=\omega_\mu(z)+\omega_\nu(z)-z.
\end{aligned}
\tag{15.4}
$$

**证明。** 用 $w\mapsto(w-i)/(w+i)$ 把 $\mathbb H$ 共形映到单位圆盘。共轭后的自映射 $\phi$ 由 (15.3) 满足 $|\phi|\le r<1$，其中可选 $r>0$ 比其像的最大模更大。写 $\phi=r\psi$，$\psi$ 是圆盘的自映射。Schwarz–Pick 给双曲长度密度 $|d\zeta|/(1-|\zeta|^2)$ 下的导数界
$$
 \frac{|\phi'(\zeta)|(1-|\zeta|^2)}{1-|\phi(\zeta)|^2}
 \le r\,\frac{1-|\psi(\zeta)|^2}{1-r^2|\psi(\zeta)|^2}\le r .
$$
对路径积分再取下确界，得到同一收缩率。这个度量完备：到圆周的距离随半径趋于一而无界，且在任意内紧圆盘内与欧氏度量等价。由 Banach 不动点定理得唯一固定点和迭代收敛。特别地，固定点处 $|f_z'(\omega_\mu(z))|\le r<1$，因为共形变换的导数在固定点处相消。于是方程 $w-f_z(w)=0$ 对 $w$ 的导数不为零，解析隐函数定理和唯一性给出 $\omega_\mu$ 在全域解析。$\omega_\nu$ 由复合也解析。

固定点关系给 $\omega_\mu=z+h_\nu(\omega_\nu)$。两式相加可见 $F_\mu(\omega_\mu)$ 与 $F_\nu(\omega_\nu)$ 同为 $\mathcal F=\omega_\mu+\omega_\nu-z$，且 $\Im\mathcal F\ge y>0$。还需证明它确是卷积的变换。取 $z=iy$、$y\to\infty$，引理 15.1 给 $\omega_\mu=z-m_\nu+O(y^{-1})$、$\omega_\nu=z-m_\mu+O(y^{-1})$。令 $q=1/\mathcal F$，则 $q\to0$，两式 $G_\mu(\omega_\mu)=G_\nu(\omega_\nu)=q$ 可以用[第八章](08_r_transform_and_free_convolution.md)的无穷远反函数识别为 $\omega_\mu=K_\mu(q)$、$\omega_\nu=K_\nu(q)$。故
$$
z=K_\mu(q)+K_\nu(q)-1/q=K_{\mu\boxplus\nu}(q),
$$
最后一步是 $R$ 变换相加。应用 $G_{\mu\boxplus\nu}$ 得 $q=G_{\mu\boxplus\nu}(z)$ 对虚轴上充分高的点成立。两边在连通的 $\mathbb H$ 上均解析，恒等定理给出 (15.4)。

这个论证没有让 $K_\mu$ 走出其已经证明存在的局部区域。固定 $z$ 的收缩率也没有被说成对 $\Im z\downarrow0$ 一致；靠近实轴时，需要用相应的边界分析。

## 15.3　从一般方程找回熟悉的例子

若 $\nu=\delta_a$，则 $\omega_\mu(z)=z-a$，(15.4) 直接恢复谱的平移。若 $\nu=\sigma_{0,t}$，由半圆的 $R$ 变换可得 $h_\nu(w)=-tG_\nu(w)$：两边先在无穷远处相等，再延拓到 $\mathbb H$。于是 (15.4) 给 $\omega_\mu(z)=z-tG_{\mu\boxplus\nu}(z)$，正好是[第十章](10_semicircular_convolution_subordination.md)的固定点。一般情况下不能将 $\nu$ 的反馈换成同一个线性函数，这也是为什么记录两条次从属函数有用。

[下一章](16_free_convolution_atom_threshold.md)只读 $z$ 竖直逼近一个实点时的这些函数，从而确定哪些点质量能留下。关于用解析固定点建立次从属的理论，可参见 [Belinschi 与 Bercovici（2007）](https://link.springer.com/article/10.1007/s11854-007-0013-1)。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 取 $\mu=\tfrac34\delta_0+\tfrac14\delta_2$。直接求 $G_\mu,h_\mu$，再计算均值、方差及 $h_\mu(i)$。核对这些数满足 (15.1)。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 若 $\nu=\delta_a$，从固定点方程求 $\omega_\mu,\omega_\nu$。哪一个更新与初值无关？为什么即使 $\mu$ 不是点质量也成立？

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 若 $\nu=\sigma_{0,t}$，写 $q=G_{\mu\boxplus\nu}(z)$，求两条次从属函数关于 $z,q$ 的表达式；核对 $\omega_\nu$ 的那一式并不等于 $z-tq$（除非两式在该点碰巧一致）。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 令 $\mu=\nu=(\delta_{-1}+\delta_1)/2$。用唯一性推出 $\omega_\mu=\omega_\nu$，再用二次式求 $F_{\mu\boxplus\mu}$ 的正确分支；算出 $z=i$ 时的 $\omega_\mu(i)$ 与 $G_{\mu\boxplus\mu}(i)$。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 对两条次从属关系求导，求 $\omega_\mu'(z)$，并不依赖实轴可微性地说明其分母在 $\mathbb H$ 上不会消失。

</div>
