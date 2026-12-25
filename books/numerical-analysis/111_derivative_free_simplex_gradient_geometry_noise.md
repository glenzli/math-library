# 第一百一十一章 无导数单纯形插值梯度的几何条件与噪声证书

完整方向轮询在函数值下降失败时给出梯度界。如果希望进一步重建一个近似梯度，使下降方向利用各试探值的联合信息，则可建立通过若干采样点的仿射模型。关键在于采样点的几何分布：点数够多不意味着插值模型稳定。本章推导普通单纯形与中心正单纯形的梯度误差及整个局部模型的可验证误差界。

## 111.1 以当前点为顶点的仿射插值

设 $f:\mathbb R^n\to\mathbb R$ 连续可微，梯度为 $L$-Lipschitz，$L>0$。固定中心 $x$、采样尺度 $\Delta>0$，选 $n$ 个线性独立向量 $v_1,\ldots,v_n$，满足 $\|v_i\|\le1$，令 $V$ 为以 $v_i^T$ 作行的可逆矩阵。在 $x$ 与 $x+\Delta v_i$ 共 $n+1$ 个点求函数值，返回 $y_0,y_i$，各有确定性绝对误差 $\le\eta$。令仿射模型
$$
m(x+s)=y_0+g^Ts,\qquad
d_i=\frac{y_i-y_0}{\Delta},\quad Vg=d .
$$
插值方程有唯一解；但其误差随 $V$ 的最小奇异值改变。

由 Lipschitz 梯度的积分形式，对每个 $v_i$，
$$
f(x+\Delta v_i)-f(x)=\Delta v_i^T\nabla f(x)+r_i,\quad
|r_i|\le\frac L2\Delta^2\|v_i\|^2 .
$$
若 $e_i=y_i-f(x+\Delta v_i)$、$e_0=y_0-f(x)$，则
$$
V(g-\nabla f(x))=\frac{(r_i+e_i-e_0)_{i=1}^n}{\Delta}.
$$
因此
$$
\boxed{\|g-\nabla f(x)\|\le
\|V^{-1}\|_2\left(\frac{L\Delta}{2}
\left(\sum_i\|v_i\|^4\right)^{1/2}+\frac{2\eta\sqrt n}{\Delta}\right).}
$$
右边的 $\|V^{-1}\|_2$ 表示几何放大，本质是 $V$ 的最小奇异值倒数，不是由采样半径单独决定。若令 $\|V^{-1}\|_2\le K$，利用 $\|v_i\|\le1$，可简写为
$$
\|g-\nabla f(x)\|\le K\sqrt n(L\Delta/2+2\eta/\Delta).
$$
若只持有一个近似逆矩阵或近似插值解 $\widetilde g$，还可加入 $K\|V\widetilde g-d\|$ 的线性方程残差项；本章以下先对精确插值解阐述，以免把线性求解误差隐含混入数据误差。

## 111.2 误差不会只停留在采样点

拼接中心 Taylor 展开
$$
|f(x+s)-f(x)-\nabla f(x)^Ts|\le L\|s\|^2/2
$$
与 $m(x+s)=y_0+g^Ts$，得对 $\|s\|\le\Delta$ 的统一模型界
$$
|f(x+s)-m(x+s)|\le\eta+\Delta\,\|g-\nabla f(x)\|+L\Delta^2/2 .
$$
又模型梯度恒为 $g$，
$$
\|\nabla f(x+s)-g\|\le L\Delta+\|g-\nabla f(x)\|.
$$
若评价误差能控制为 $\eta\le\gamma\Delta^2$（$\gamma\ge0$）且几何常数 $K$ 固定，令 $A=K\sqrt n(L/2+2\gamma)$，则
$$
\sup_{\|s\|\le\Delta}|f(x+s)-m(x+s)|
\le(\gamma+A+L/2)\Delta^2,\quad
\sup_{\|s\|\le\Delta}\|\nabla f(x+s)-g\|
\le(L+A)\Delta .
$$
这类函数值误差二阶、梯度误差一阶的模型通常称 fully linear 模型，其性质覆盖整个采样球，而不仅仅是有限个插值点误差小。对于固定 $\eta>0$，中心误差简化界 $K\sqrt n(L\Delta/2+2\eta/\Delta)$ 在 $\Delta=2\sqrt{\eta/L}$ 最小，最小值 $2K\sqrt{nL\eta}$；当更严的局部几何或不同误差模型已知时，还可据此选更合适的尺度。

几何常数确实重要。取二维 $x=0$，$v_1=(1,0)$、$v_2=(\cos\theta,\sin\theta)$，$0<\theta<\pi/2$。真实函数恒零，返回 $y_0=0,y_1=\eta,y_2=-\eta$，则插值满足 $g_1=\eta/\Delta$、
$$
g_2=-\frac{\eta(1+\cos\theta)}{\Delta\sin\theta} .
$$
固定噪声和步长时，$\theta\downarrow0$ 使梯度误差无界。采样点虽然全在规定半径内，也确实仿射独立，却因几乎共线导致信息病态。因此缩小采样半径而不改善几何无法消除这种放大。

## 111.3 中心正单纯形的显式等距构造

与以中心为顶点不同，还可把 $n+1$ 个采样点放在以 $x$ 为中心的正单纯形顶点。我们构造单位向量 $w_0,\ldots,w_n\in\mathbb R^n$，满足
$$
\sum_{i=0}^n w_i=0,\qquad
w_i^Tw_j=-1/n\ (i\ne j),\qquad
\sum_{i=0}^n w_i w_i^T=\frac{n+1}{n}I .
$$
取 $\mathbb R^{n+1}$ 中 $\mathbf1^\perp$ 超平面上的向量 $\sqrt{(n+1)/n}\,(e_i-\mathbf1/(n+1))$，其范数为一、两两内积为 $-1/n$。在该超平面选等距坐标映射至 $\mathbb R^n$ 就得到上述向量。最后一式来自
$$
\sum_i(e_i-\mathbf1/(n+1))(e_i-\mathbf1/(n+1))^T
=I-\mathbf1\mathbf1^T/(n+1),
$$
即超平面的正交投影。

在 $x+\Delta w_i$ 求返回值 $y_i$，每项绝对误差 $\le\eta$，建立仿射模型 $m(x+s)=a+g^Ts$。两个精确插值系数可直接写为
$$
\boxed{a=\frac1{n+1}\sum_i y_i,\qquad
g=\frac n{(n+1)\Delta}\sum_i y_iw_i.}
$$
证明：若 $y_i=a+\Delta g^Tw_i$，两边求和及乘 $w_i$ 求和得到这两式；反过来用两两内积，
$$
\Delta g^Tw_j=\frac n{n+1}\left(y_j-\frac1n\sum_{i\ne j}y_i\right)=y_j-a,
$$
故它确实插过每个点，而且表示唯一。中心不必另求函数值，也不必求逆一个任意形状的 $n$ 阶矩阵。

## 111.4 对称几何下的误差界与仿射响应

 Taylor 余项给
$$
y_i=f(x)+\Delta\nabla f(x)^Tw_i+r_i+e_i,\qquad
|r_i+e_i|\le L\Delta^2/2+\eta=:B_\Delta .
$$
令矩阵 $W$ 的列为 $w_i$；由 $WW^T=(n+1)I/n$，有 $\|W\|_2=\sqrt{(n+1)/n}$。利用 $\sum_i w_i=0$，
$$
|a-f(x)|\le B_\Delta,\qquad
\begin{aligned}
\|g-\nabla f(x)\|
&=\frac n{(n+1)\Delta}\left\|\sum_i(r_i+e_i)w_i\right\|\\
&\le\frac n{(n+1)\Delta}\sqrt{\frac{n+1}{n}}\sqrt{n+1}\,B_\Delta
=\sqrt n(L\Delta/2+\eta/\Delta).
\end{aligned}
$$
因此
$$
\boxed{\|g-\nabla f(x)\|\le\sqrt n(L\Delta/2+\eta/\Delta).}
$$
相较以中心为顶点的坐标方向插值，正单纯形没有共同基点误差在差分上重复出现的 $2\eta$，且其方向框架为各向同性。两法都只需 $n+1$ 次评价。若数据仿射且精确（$r_i=e_i=0$），则 $a=f(x),g=\nabla f(x)$，严格恢复所有仿射函数。若精确求值的目标为球对称二次型 $f(x)=a_0+b^Tx+\frac L2\|x\|^2$，每个余项都相同为 $L\Delta^2/2$，向量和为零，因此梯度也精确恢复，截距却偏移 $L\Delta^2/2$。这说明理论误差是对任意 Lipschitz 梯度函数的上界，而非每个函数都实际达到该阶。

对于固定绝对误差 $\eta>0$，中心正单纯形的上式在 $\Delta=\sqrt{2\eta/L}$ 取得 $\sqrt{2nL\eta}$ 的最小界。若 $\eta\le\gamma\Delta^2$，则梯度误差 $\le\sqrt n(L/2+\gamma)\Delta$、截距误差 $\le(L/2+\gamma)\Delta^2$。由第2节同样的 Taylor 拼接可得球内统一的 fully linear 模型，只需把截距误差从 $\eta$ 改为 $B_\Delta$。

## 习题

<div data-mb-exercise="ch111-ex01">

推导一顶点单纯形的插值梯度误差证书及带线性求解残差的补偿项，说明最小奇异值的重要性。

</div>
<div data-mb-exercise="ch111-ex02">

证明球内统一的函数值和梯度误差界，并给出固定噪声最优尺度及二维近共线采样的误差爆发反例。

</div>
<div data-mb-exercise="ch111-ex03">

通过 $\mathbf1^\perp$ 构造中心正单纯形方向，证明其框架恒等式及仿射插值截距和梯度的显式公式。

</div>
<div data-mb-exercise="ch111-ex04">

证明中心正单纯形的梯度/截距误差界，比较固定噪声最优尺度以及可调精度下的 fully linear 条件。

</div>
<div data-mb-exercise="ch111-ex05">

验证正单纯形模型对精确仿射及球对称二次型的梯度响应；对 $n=1$ 写出该方法与中心差分的一致性及截距误差。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十一章)
