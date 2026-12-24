# 第二十二章　单摆周期的小振幅展开与分界对数渐近

一个理想单摆摆得很小时，来回摆动近似具有固定周期；把它拉到接近倒立位置时，回到起点所需的时间却越来越长。传统的小角近似很容易解释前一种现象，却完全不能说明后一种现象。二者来自同一个守恒的数学方程，只是在不同的能量区域中需要不同的近似尺度。这里保留整个周期积分，直接证明小振幅的幂级数和分界附近的对数主项，包括对数内部常数的来源。

## 22.1 由守恒能量得到周期积分

设理想单摆的角度为 $\theta(t)$，固定的线性小振幅频率为 $\omega>0$，满足

$$
\ddot\theta+\omega^2\sin\theta=0.
$$

初始条件为 $\theta(0)=A,\ \dot\theta(0)=0$，振幅 $0<A<\pi$。将方程乘以 $\dot\theta$，即可验证能量

$$
E=\tfrac12\dot\theta^2+\omega^2(1-\cos\theta)
=\omega^2(1-\cos A)
$$

沿运动恒定。记 $k=\sin(A/2)\in(0,1)$，则

$$
\dot\theta^2=4\omega^2\big(k^2-\sin^2(\theta/2)\big).
$$

从最大角度走到零点是四分之一周期；常微分方程的唯一性与势能的偶对称性给出其余三个四分之一周期。分离变量得到

$$
\frac{T(A)}4=\int_0^A\frac{d\theta}{2\omega\sqrt{k^2-\sin^2(\theta/2)}}.
$$

上端的平方根奇性可积，因为 $\sin^2(\theta/2)$ 在 $\theta=A\in(0,\pi)$ 处导数为正。作代换 $\sin(\theta/2)=k\sin\varphi$，得到第一类完全椭圆积分

$$
K(k)=\int_0^{\pi/2}\frac{d\varphi}{\sqrt{1-k^2\sin^2\varphi}},
\qquad T(A)=\frac4\omega K(k).
$$

**命题 22.1（周期严格增长）。** $T$ 在 $(0,\pi)$ 上严格递增，并且 $\lim_{A\to0}T(A)=2\pi/\omega$。

**证明。** $k$ 随 $A$ 严格递增；在 $\varphi\in(0,\pi/2)$ 上被积函数也随 $k$ 严格递增，因此其积分严格递增。当 $k\to0$ 时，被积函数收敛到 $1$，且在任意 $k\le k_0<1$ 的范围内由常数 $(1-k_0^2)^{-1/2}$ 控制。支配收敛给出 $K(0)=\pi/2$，于是得到周期极限。$\square$

这里的 $A=0$ 表示静止平衡，严格说没有由非平凡轨迹定义的最小正周期。$2\pi/\omega$ 是邻近非平凡振荡周期的极限。

## 22.2 小振幅展开及其余项

二项式展开和 Wallis 积分足以求出任意固定阶系数。写

$$
(1-z)^{-1/2}=\sum_{n=0}^{\infty}b_n z^n,\qquad
b_n=\frac{\binom{2n}{n}}{4^n}.
$$

系数 $b_n$ 为正，且 $b_n\le1$。对任意 $k\le k_0<1$，将 $z=k^2\sin^2\varphi$ 代入，级数由几何级数一致控制，可以逐项积分。令 $I_n=\int_0^{\pi/2}\sin^{2n}\varphi\,d\varphi$。分部积分得到 $I_n=(2n-1)I_{n-1}/(2n)$，起始值 $I_0=\pi/2$，因此 $I_n=(\pi/2)b_n$。

**定理 22.2（精确级数及截断界）。** 对 $0\le k<1$，

$$
K(k)=\frac\pi2\sum_{n=0}^\infty b_n^2 k^{2n}.
$$

保留 $n=0,\ldots,m$ 项后的归一化余项 $R_m$ 满足

$$
0\le R_m=\frac{2K(k)}\pi-\sum_{n=0}^m b_n^2 k^{2n}
\le\frac{k^{2m+2}}{1-k^2}.
$$

**证明。** 逐项积分代入 Wallis 结果即为精确级数；由于 $0<b_n\le1$，省去的正项逐项被 $k^{2n}$ 控制，几何级数求和给出余项上界。$\square$

前三项给出

$$
\frac{T(A)}{2\pi/\omega}=1+\frac{k^2}4+\frac{9k^4}{64}+O(k^6).
$$

振幅以弧度表示时，$k^2=A^2/4-A^4/48+O(A^6)$，$k^4=A^4/16+O(A^6)$，代入得到最常用的角度展开

$$
T(A)=\frac{2\pi}{\omega}\left(1+\frac{A^2}{16}
+\frac{11A^4}{3072}+O(A^6)\right),\qquad A\to0.
$$

这不仅说明首个误差为二阶，还说明周期修正的符号为正。随着 $k$ 接近 $1$，截断界的分母变小，提示这一局部幂级数不适合固定项数地逼近分界轨道。

## 22.3 分界附近为何出现对数

记 $\delta=\sqrt{1-k^2}=\cos(A/2)$，当 $A\to\pi^-$ 时 $\delta\to0^+$。作 $u=\cos\varphi$ 的代换：

$$
K(k)=\int_0^1
\frac{du}{\sqrt{1-u^2}\sqrt{\delta^2+(1-\delta^2)u^2}}.
$$

奇性在 $u=0$ 附近。仅用 $1/\sqrt{\delta^2+u^2}$ 逼近已经能看出对数，但若要确定对数中的常数，必须保留从整个积分区间积累的有限修正。

**定理 22.3（分界对数主项）。** 当 $\delta\to0^+$ 时，

$$
K(k)=\log\frac4\delta+o(1).
$$

**证明。** 记 $D=\delta^2+(1-\delta^2)u^2$，$D_0=\delta^2+u^2$；分解

$$
\begin{aligned}
K(k)-\int_0^1\frac{du}{\sqrt{D_0}}
={}&\int_0^1\frac{(1-u^2)^{-1/2}-1}{\sqrt D}\,du\\
&+\int_0^1\left(\frac1{\sqrt D}-\frac1{\sqrt{D_0}}\right)du.
\end{aligned}
$$

对第一项，$D\ge u^2$，故被积函数被

$$
\frac{(1-u^2)^{-1/2}-1}{u}
$$

控制；它在零点附近为 $O(u)$，在 $1$ 附近至多有可积平方根奇性。支配收敛给出第一项极限等于该控制函数的积分。令 $u=\sin v$，可算出

$$
\int_0^1\frac{(1-u^2)^{-1/2}-1}{u}\,du
=\int_0^{\pi/2}\frac{1-\cos v}{\sin v}\,dv
=\int_0^{\pi/2}\tan(v/2)\,dv=\log2.
$$

第二项利用 $D=D_0(1-\delta^2 u^2/D_0)$。当 $\delta\le1/2$ 时，括号内的相对修正属于 $[0,\delta^2]$，由均值定理，

$$
0\le D^{-1/2}-D_0^{-1/2}
\le C\delta^2 D_0^{-1/2}
$$

其中 $C$ 与 $\delta,u$ 无关。基准积分恰为

$$
\int_0^1\frac{du}{\sqrt{\delta^2+u^2}}
=\operatorname{arsinh}(1/\delta)
=\log\frac{1+\sqrt{1+\delta^2}}{\delta}
=\log(2/\delta)+o(1).
$$

第二项因此为 $O(\delta^2\log(1/\delta))=o(1)$。加上第一项的极限 $\log2$，得到所需公式。$\square$

由 $\delta=\sin((\pi-A)/2)$ 及 $\sin z/z\to1$，周期最终满足

$$
T(A)=\frac4\omega\left[\log\frac8{\pi-A}+o(1)\right],\qquad A\to\pi^-.
$$

也可使用能量缺口 $\Delta=2\omega^2-E=2\omega^2\delta^2$ 表示：

$$
T(A)=\frac4\omega\left[\log\frac{4\sqrt2\,\omega}{\sqrt\Delta}+o(1)\right].
$$

相同的对数变长可以从极值附近的局部运动看出来，但对数中的有限常数来自全区间积分。到达 $A=\pi$ 时，摆恰在不稳定平衡处由零速度出发，运动就是恒定的；上述结论描述的是 $A<\pi$ 的周期趋于无穷，而不是给静止轨道赋予无穷周期。

## 22.4 近似选择

对于小振幅，可以设定允许的相对误差，用正项级数的明确尾界选择所需项数；对于非常靠近分界的振幅，应直接使用对数渐近或数值积分。无论采用哪种表示，所讨论的都是同一条能量曲线上的周回时间。下一章把固定频率换成缓慢变化的频率，并区分能量的变化与更合适的慢量——作用量。

## 习题

<div data-mb-exercise="ch22-ex01">

令 $\omega=2$，振幅满足 $k=\sin(A/2)=1/2$。求到 $k^4$ 的周期近似及定理给出的绝对误差上界。

</div>

<div data-mb-exercise="ch22-ex02">

独立用分部积分计算 $\int_0^{\pi/2}\sin^6\varphi\,d\varphi$ 和 $\int_0^{\pi/2}\sin^8\varphi\,d\varphi$，给出 $2K(k)/\pi$ 中 $k^6,k^8$ 的系数。

</div>

<div data-mb-exercise="ch22-ex03">

用 $k=\sin(A/2)$ 的 Taylor 展开独立推导周期角度展开中的 $A^2,A^4$ 系数。说明把 $k$ 直接换成 $A/2$ 时哪一项首先出错。

</div>

<div data-mb-exercise="ch22-ex04">

用代换 $u=\sin v$ 验算积分 $\int_0^1((1-u^2)^{-1/2}-1)\,du/u$ 的确切值。若只保留基准积分 $\operatorname{arsinh}(1/\delta)$，周期的绝对误差趋向什么？

</div>

<div data-mb-exercise="ch22-ex05">

固定 $\omega$，设两次振荡距分界的能量缺口分别为 $\Delta$ 与 $\Delta/16$。当 $\Delta\to0^+$ 时，后者的周期比前者长多少？若小振幅频率改为 $2\omega$ 且保持同一角振幅，整个周期怎样变化？

</div>
