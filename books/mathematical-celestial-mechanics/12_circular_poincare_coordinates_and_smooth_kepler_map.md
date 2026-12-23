# 第十二章　圆轨道没有近心点，却可以有光滑的正则坐标

一条偏心率很小的椭圆仍有近心点，但若椭圆变成了圆，任何方向都一样，$g$ 便突然不能单独读出来。问题出在用角描述正在缩为零的量，不在轨道本身。把「偏离圆的多少」和「朝哪个方向偏」合成两个直角坐标，就能连续保留轨道的信息。本章推导这组换元，并给出即使在圆上也能从新坐标恢复位置与速度的公式。

## 12.1 将退化角配成平面坐标

沿用上一章的 $(\ell,\Lambda),(g,h)$，置
$$
\lambda=\ell+g,\qquad \Gamma=\Lambda-h,\qquad
Q=\sqrt{2\Gamma}\cos g,\qquad P=\sqrt{2\Gamma}\sin g.
\tag{12.1}
$$
$\lambda$ 是平均经度，$\Gamma=J_r$ 衡量偏离圆轨道的作用量。顺行有界状态满足 $\Lambda>0,\ 0\le\Gamma<\Lambda$；圆轨道对应 $Q=P=0$。

**命题 12.1（新坐标的辛符号）。** 在 $\Gamma>0$ 区域，$(\lambda,\Lambda),(Q,P)$ 是正则坐标，且
$$
\Lambda\,d\ell+h\,dg=\Lambda\,d\lambda+P\,dQ-d(QP/2).
\tag{12.2}
$$

**证明。** 左端是 $\Lambda\,d\lambda-\Gamma\,dg$。由 (12.1) 求微分，$Q\,dP-P\,dQ=2\Gamma\,dg$；因而 $P\,dQ-d(QP/2)=(P\,dQ-Q\,dP)/2=-\Gamma\,dg$。这就核对了负号。两边外微分相同，给出正则性。$\Gamma=0$ 时推导中用的 $g$ 已不存在，不能直接在那里套原图；下一节从物理状态检验新坐标确有光滑延拓。

## 12.2 不再单独找近心方向的 Kepler 方程

记 $e_x,e_y$ 为固定平面轴上偏心率向量的分量，并记 $\xi=e_x+i e_y$。在非圆轨道 $e_x=e\cos g,\ e_y=e\sin g$，而由 $e^2=1-(h/\Lambda)^2$ 及 (12.1)，有
$$
(e_x,e_y)=\sqrt{\frac{1+s}{2\Lambda}}\,(Q,P),\qquad
s=1-\frac{Q^2+P^2}{2\Lambda}=\frac h\Lambda.
\tag{12.3}
$$
这一式可直接延拓到圆。令 $\eta=\chi+g$，把旧的 Kepler 方程改写为
$$
\lambda=\eta-e_x\sin\eta+e_y\cos\eta,\qquad
W=1-e_x\cos\eta-e_y\sin\eta.
\tag{12.4}
$$

**定理 12.2（包含圆轨道的坐标与重构）。** 在所有有界顺行平面 Kepler 状态上（位置非零、能量负、$h>0$），(12.1) 延拓成光滑正则坐标。给定 $\Lambda>0,\ Q^2+P^2<2\Lambda$ 和圆周角 $\lambda$，(12.4) 有唯一的圆周解 $\eta$，且复位置 $z$ 与速度由
$$
\begin{aligned}
\frac z a&=A_0 e^{i\eta}+B_0 e^{-i\eta}-\xi,\qquad
a=\frac{\Lambda^2}{\kappa},\\
A_0&=\frac{1+s}{2},\qquad B_0=\frac{\xi^2}{2(1+s)},\\
\dot z&=\frac{\kappa^2}{\Lambda^3W}\,ia\bigl(A_0 e^{i\eta}-B_0 e^{-i\eta}\bigr)
\end{aligned}
\tag{12.5}
$$
光滑给出。

**证明。** (12.3) 给 $s>0$ 和 $e_x^2+e_y^2=1-s^2<1$，故 (12.4) 的右边对 $\eta$ 的导数 $W$ 至少为 $1-|\xi|>0$，且 $\eta$ 增加一圈时它也增加一圈。严格单调与隐函数定理分别给唯一性及光滑性。非圆时，$\lambda=\chi-e\sin\chi+g$ 立即给 (12.4)。从 $z/a=e^{ig}[\cos\chi-e+i s\sin\chi]$ 开始，把余弦和正弦拆成指数：$e^{ig}(\cos\chi+i s\sin\chi)=\tfrac12(1+s)e^{i\eta}+\tfrac12(1-s)e^{2ig}e^{-i\eta}$，而 $(1-s)e^{2ig}=\xi^2/(1+s)$。于是得到位置式。固定 $\Lambda,Q,P$ 时 $\dot\lambda=\kappa^2/\Lambda^3$，从 (12.4) 得 $\dot\eta=\kappa^2/(\Lambda^3W)$，求时间导数即是速度式。圆上直接代入 $\xi=0$、$s=1$、$\eta=\lambda$，给 $z=a e^{i\lambda}$ 及其标准圆周速度。这也在圆上重构相应的 Kepler 状态。

反向，从物理状态的能量和角动量求 $\Lambda,h,s$，从第九章的偏心率向量求 $e_x,e_y$，再由 (12.3) 还原 $Q,P$；即使圆上这些量也光滑。最后由位置式，$U=e^{i\eta}$ 满足 $z/a+\xi=A_0 U+B_0\overline U$。此实线性映射的行列式为 $A_0^2-|B_0|^2=s>0$，可由
$$
U=\frac{A_0(z/a+\xi)-B_0\overline{(z/a+\xi)}}{s}
$$
直接反解。在非圆状态它是公式中的单位复数；在圆状态它正是 $z/a$，同样在单位圆上。因而 (12.4) 给回光滑的圆周角 $\lambda$。有了包括圆在内的光滑逆，非圆部分上的辛等式 (12.2) 便由连续性延拓到圆上。

这个变换没有延拓到 $h=0$。在那里 $s=0$，反解位置的线性映射失去可逆性；近圆坐标的修补与第十章的碰撞正则化是两件不同的事。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 对 $\Lambda=5,h=4,g=\pi/2$ 的椭圆，给出 $\Gamma,Q,P,e_x,e_y,\lambda$（用 $\ell$ 表示最后一项）。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 令 $\lambda=0,e_y=0,|e_x|<1$，求 (12.4) 的 $\eta$。在这些点上求固定 $\lambda$ 时 $\eta$ 对 $e_x,e_y$ 的偏导，并解释圆上为何没有分母问题。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 固定 $\Lambda,\lambda$，令 $\xi=e_x+i e_y$ 趋于零。由 (12.4) 和 (12.5) 将 $z/a$ 展开到 $\xi,\bar\xi$ 的一次项，不为 $g$ 单独取极限。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 固定 $\Gamma>0$ 而让 $g$ 走正向一圈，直接算 $\oint P\,dQ$。用 (12.2) 中的全微分项核对符号。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 取 $\kappa=1,\ \Lambda=2,\ e_x=3/5,\ e_y=0,\ \lambda=0$。用 (12.4)–(12.5) 求复位置与速度，并从所得位置、速度重算 $h$ 和 $\Lambda$。

</div>

[本章习题解答](SOLUTIONS.md#第十二章)
