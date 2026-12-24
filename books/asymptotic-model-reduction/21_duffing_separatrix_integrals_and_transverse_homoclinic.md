# 第二十一章　Duffing 分界线上，阻尼和周期推力哪一项占上风

上一章把两条流形的分离量降成了一个沿旧轨道的积分。为了知道这种降阶法能算到什么程度，本章选双势阱 Duffing 方程：旧分界轨道、阻尼损耗和周期力的相位响应都能写成精确公式。这样可以分开一阶门槛、横截同宿的真正结论，以及小参数结论并未决定的较远行为。

## 21.1 找到未扰动的两条同宿环

考察
$$
\dot x=y,\qquad \dot y=x-x^3+\varepsilon[-\gamma y+A\cos(\omega t)],
\qquad \gamma>0,\ \omega>0,\ A\ge0 .
\tag{21.1}
$$
未扰动能量为 $H=y^2/2-x^2/2+x^4/4$。原点的线性特征值为 $\pm1$，是双曲鞍点；两条零能量同宿环由
$$
x_h^\pm(t)=\pm\sqrt2\,\operatorname{sech}t,\qquad
y_h^\pm(t)=\mp\sqrt2\,\operatorname{sech}t\,\tanh t
$$
参数化。直接求导得 $\ddot x_h^\pm=x_h^\pm-(x_h^\pm)^3$；在 $t=0$ 时 $H=0$，而 $t\to\pm\infty$ 两分量都指数趋零。于是上一章的一阶分离定理适用。

## 21.2 两个积分，一个恒负，一个随相位变号

由 $\nabla H\cdot(0,-\gamma y+A\cos(\omega t))=-\gamma y^2+Ay\cos(\omega t)$，阻尼项积分可令 $u=\tanh t$，得到
$$
\int_{\mathbb R}(y_h^\pm(t))^2\,dt=2\int_{-1}^1u^2\,du=\frac43 .
$$
正环上的外力项由奇偶性及分部积分化为
$$
A\omega\sin(\omega s)\int_{\mathbb R} x_h^+(t)\cos(\omega t)\,dt .
$$
余弦积分可以用一个短的围道计算核对。对 $e^{i\omega z}/\cosh z$ 取高为 $\pi$、宽为 $2R$ 的矩形围道。上边在反向积分时，由 $\cosh(z+i\pi)=-\cosh z$ 带来一次负号，合起来给下边积分的 $e^{-\pi\omega}$ 倍。两竖边因 $|\cosh(\pm R+iy)|^2=\sinh^2R+\cos^2 y$ 而趋零。围道内唯一极点是 $z=i\pi/2$，留数 $e^{-\pi\omega/2}/i$。令 $R\to\infty$，得
$$
\int_{\mathbb R}\frac{e^{i\omega t}}{\cosh t}\,dt
=\frac{2\pi e^{-\pi\omega/2}}{1+e^{-\pi\omega}}
=\frac{\pi}{\cosh(\pi\omega/2)} .
$$
故两支的 Melnikov 函数为
$$
M_\pm(s)=-\frac43\gamma
\ \pm\ A\frac{\sqrt2\,\pi\omega}{\cosh(\pi\omega/2)}\sin(\omega s).
\tag{21.2}
$$

## 21.3 一阶门槛说明什么，不说明什么

令
$$
A_{\rm crit}=\frac{4\gamma}{3\sqrt2\,\pi\omega}\cosh(\pi\omega/2).
\tag{21.3}
$$
若 $A>A_{\rm crit}$，每一支的 $M_\pm$ 在一圈相位上有两个简单根；定理 20.1 给充分小的 $\varepsilon>0$ 下的横截同宿交点。若 $A<A_{\rm crit}$，$M_\pm$ 一致为负，排除给定两条同宿环继续出的主截面分支的相交，不排除其他回返。若 $A=A_{\rm crit}$，一阶函数只擦到零，其导数也为零；不能据此断言有限 $\varepsilon$ 下的相交恰出现在这个分界上。

再用一个标准的动力系统结果来解释“横截”有什么用。**外部输入。** Smale–Birkhoff 同宿定理：周期时映射的双曲鞍不动点若有横截同宿点，则其某个正迭代在一个紧不变集合上有二符号马蹄动力学。这里是小 $\varepsilon$ 的真时映射满足假设，而并非把积分图上的零点本身直接等同于马蹄。它给出可验证的局部复杂性，不表示每条初始轨道都会进入一个混沌吸引子，也没有给出吸引域体积。

## 习题

<div data-mb-exercise="ch21-ex01">

**习题 21.1。** 直接从 $\frac d{dt}\operatorname{sech}t=-\operatorname{sech}t\tanh t$ 验证正环的二阶方程与能量，说明负环由什么对称性得到。

</div>

<div data-mb-exercise="ch21-ex02">

**习题 21.2。** 分别说明由正环换到负环时，阻尼积分和周期外力项怎样变。若 $A=0$，$M_\pm$ 的符号和截面结论是什么？

</div>

<div data-mb-exercise="ch21-ex03">

**习题 21.3。** 对固定 $\gamma>0$，求 $A_{\rm crit}$ 在 $\omega\downarrow0$ 和 $\omega\to\infty$ 时的主项。证明存在唯一一个使该门槛最小的频率，并给出它满足的标量方程。

</div>

<div data-mb-exercise="ch21-ex04">

**习题 21.4。** 把外力改为 $A\cos(\omega t+\varphi)$，且 $A=2A_{\rm crit}$。分别写出正、负环的零点相位（模一个周期），检查它们仍是简单零点。

</div>

<div data-mb-exercise="ch21-ex05">

**习题 21.5。** 形式上改取 $\gamma=0$、$A>0$。给出此时 $M_\pm$ 的零点和横截结论，并解释它不违反上一章“自治 Hamiltonian 扰动的一阶分离恒零”的结论。

</div>

[本章习题解答](SOLUTIONS.md#第二十一章)
