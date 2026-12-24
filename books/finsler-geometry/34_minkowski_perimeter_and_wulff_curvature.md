# 第三十四章　把走路的尺换掉，等面积的最优轮廓为什么也要换

在欧氏平面里，一圈边界可以按每段的欧氏长度直接相加。如果向东走和向北走的代价不同，固定欧氏面积后，圆周就未必是周长的一阶驻点；若来回代价还不相同，绕行方向本身也可能影响总长。本章把沿切向计费改写成按外法向计费，用支撑函数分别算出长度和面积的一阶变化，从方程里直接读出应当出现的 Wulff 形状。

## 34.1 切向速度的尺子变成法向权

设 $F$ 是平移不变的 Minkowski 范数：正齐次、凸，在非零速度上正且光滑，不一定满足 $F(v)=F(-v)$。令 $B^*=\{p:p\cdot v\le F(v)\ \forall v\}$ 是它的对偶单位球，令 $J$ 表示逆时针转 $\pi/2$。把平面凸曲线按逆时针绕行时，单位切向为 $J\nu$，其中 $\nu$ 是外法向。因 $F$ 是 $B^*$ 的支撑函数（在非零 $v$ 处也可用支撑向量 $dF(v)$ 直接证等号），有
$$
\varphi(\nu)=F(J\nu)=h_{J^{\mathsf T}B^*}(\nu),\qquad
P_\varphi(K)=\int_{\partial K}\varphi(\nu)\,ds.
\tag{34.1}
$$
记 $W=J^{\mathsf T}B^*$ 为 Wulff 体，这里所说的面积一律是环境平面的欧氏面积。以 $\nu=(\cos\theta,\sin\theta)$ 把权函数写为 $\varphi(\theta)$。以下假设 $\varphi+\varphi''>0$，即 $W$ 是带光滑正曲率边界的凸体。

加入一个常值线性代价 $\ell(v)$，只要新的 $F+\ell$ 仍为正，闭路的总长不变：$\int\ell(\dot\gamma)dt=\ell(\gamma(1)-\gamma(0))=0$。在 (34.1) 中，这相当于为 $\varphi$ 加第一个 Fourier 谐波，故只平移 Wulff 体。一般的方向不对称却不能消除；改变绕行方向会把 $\varphi(\nu)$ 换成 $\varphi(-\nu)$。

## 34.2 支撑坐标就是一套法向变分坐标

令光滑严格凸体 $K$ 具有正曲率，并记它的支撑函数为 $h(\theta)$。设 $\tau=J\nu$，以外法向参数化边界时，
$$
x(\theta)=h\nu+h'\tau,\qquad
x'(\theta)=(h+h'')\tau,\qquad ds=(h+h'')\,d\theta .
\tag{34.2}
$$
第一式来自 $x\cdot\nu=h$ 与 $x'\cdot\nu=0$；求导就得第二式。$h+h''$ 为曲率半径且严格为正。反过来，任给周期函数 $h$ 满足 $h+h''>0$，按 (34.2) 造出闭曲线。固定 $\theta_0$，$x(\theta)\cdot\nu(\theta_0)$ 的导数是 $-(h+h'')\sin(\theta-\theta_0)$，在前半周严格减、后半周严格增，故它只在 $\theta_0$ 取最大值 $h(\theta_0)$。这说明曲线没有自交、各方向支撑值正是 $h$，也保证小的支撑函数扰动仍对应凸边界。

面积由 Green 公式、周长由 (34.1)，分别为
$$
A(h)=\frac12\int_0^{2\pi} h(h+h'')\,d\theta,\qquad
P_\varphi(h)=\int_0^{2\pi}\varphi(h+h'')\,d\theta .
\tag{34.3}
$$
让 $h_t=h+t f$，在小 $t$ 范围内仍有正曲率半径，且边界的初始法向速度正是 $f$，因为切向分量 $f'\tau$ 不改变这个速度。两式求导并分部积分得
$$
\dot A=\int_0^{2\pi} f(h+h'')\,d\theta,\qquad
\dot P_\varphi=\int_0^{2\pi} f(\varphi+\varphi'')\,d\theta.
\tag{34.4}
$$
用同一弧长写，面积导数为 $\int f\,ds$，周长导数为 $\int f\kappa_\varphi\,ds$，其中
$$
\kappa_\varphi=\frac{\varphi+\varphi''}{h+h''}.
$$
这里的曲率量来自长度变分，而非用 Minkowski 范数改一下欧氏曲率的分母就能得到。

## 34.3 等面积的驻点是什么样子

**定理 34.1。** 在光滑正曲率平面凸体中，$P_\varphi$ 的等面积驻点恰是 Wulff 体的平移和正位似。

**证明。** 对任意满足 $\int f\,ds=0$ 的光滑 $f$，可在 $h+t f$ 后乘 $\sqrt{A(h)/A(h+t f)}$ 精确恢复面积；因为第一阶面积为零，这一步不改初始速度。因此驻点的充要条件是对所有此类 $f$ 有 $\int f\kappa_\varphi\,ds=0$，也就是 $\kappa_\varphi$ 恒定。必要性可取 $f=\kappa_\varphi$ 减边界弧长平均，此时积分变成平方偏差。由于分子、分母都正，常数写成 $1/\lambda$、$\lambda>0$。于是
$$
(h-\lambda\varphi)+(h-\lambda\varphi)''=0.
$$
所有周期解都是 $a\cos\theta+b\sin\theta$，正是平移支撑函数的增量。故 $h$ 对应平移后的 $\lambda W$，而这类形状显然具有常各向异性曲率。

这一步只讲第一阶驻点。接下来用 Fourier 形式证明全局下界，并把长度超额转为支撑函数的距离。

## 习题

[查看本章题解](SOLUTIONS.md#第三十四章)

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 若 $F$ 是欧氏范数，写出 $\varphi,W,\kappa_\varphi$。在半径为 $R$ 的圆上验证 (34.4) 给出的两项一阶导数。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 取 $\varphi=1+\varepsilon\cos 2\theta$，其中 $|\varepsilon|<1/3$。算出 Wulff 体的曲率半径和面积，并求支撑函数 $h=\lambda\varphi$ 的各向异性曲率。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 取 $\varphi=1+\varepsilon\cos3\theta$、$h=1+t\cos3\theta$，其中 $|\varepsilon|,|t|<1/8$。算出逆时针与顺时针周长之差。为何这不是加入常线性代价的情形？

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 对练习 34.2 中 $\varepsilon\ne0$ 的权，证明欧氏圆不是等面积驻点，并写一个确实降低各向异性周长的一阶法向速度。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 令 $f$ 满足 $\int f(h+h'')=0$。直接把 $A(h+tf)$ 展开到二阶，算出恢复面积所需的缩放因子的二阶项。

</div>
