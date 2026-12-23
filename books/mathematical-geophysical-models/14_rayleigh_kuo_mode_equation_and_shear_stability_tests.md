# 第十四章　剪切流能不能把微扰放大：位涡梯度的三道检验

第十三章的精确行波是在没有背景剪切的情形下得到的。现在让基本流沿一个方向向前，但在不同横向位置采用不同速度。一个正弦扰动可被剪散，也可能从平均流取得能量。我们不试图数出所有的模式，而是直接证明：如果有指数增长的模式，背景位涡梯度必须具有怎样的符号分布，并在哪些波数范围内才可能通过检验。

## 14.1 通道的模式方程

把模型改到 $2\pi$ 周期的纵向坐标 $x$ 和横向区间 $0\le y\le L$。壁面不允许横穿，故 $\psi_x=0$ 在 $y=0,L$；背景流函数 $\psi_0(y)$ 自动满足。定义背景速度与总位涡梯度
$$
U(y)=-\psi_0'(y),\qquad
G(y)=\beta-U''(y)+\lambda U(y).
$$
这里沿用 $\lambda\ge0$ 的含义，假设实值 $U\in C^2([0,L])$。背景场只依赖 $y$，因此是稳态。对流函数扰动 $\varphi$，记扰动位涡为 $r=(\Delta-\lambda)\varphi$；保留一阶项得到
$$
(\partial_t+U\partial_x)r+G\,\partial_x\varphi=0 .
$$
事实上 $J(\psi_0,r)=U r_x$，$J(\varphi,(\Delta-\lambda)\psi_0)=(-U''+\lambda U)\varphi_x$，再加 $\beta\varphi_x$ 即是上式。

取纵向波数 $k\in\mathbb Z_{>0}$ 和形状函数 $\phi\in C^2([0,L];\mathbb C)$，扰动为 $\operatorname{Re}[\phi(y)e^{ik(x-ct)}]$。物理增长率是 $k\,\operatorname{Im}c$。因为 $k\ne0$，壁面条件给 $\phi(0)=\phi(L)=0$。令 $\nu=k^2+\lambda$，消去 $r$ 后有 Rayleigh–Kuo 方程
$$
(U-c)(\phi''-\nu\phi)+G\phi=0 .
\tag{14.1}
$$
下文只检验 $\operatorname{Im}c>0$ 的模式。此时 $U-c$ 从不为零；对实 $c$ 不能照搬除法，因可能出现 $U(y)=c$ 的临界层。

## 14.2 为什么位涡梯度要变号

**两个必要符号条件。** 若存在非零增长模式，那么 $G$ 必须在通道内有正值也有负值。进一步，对任何实数 $U_*$，必须有某处满足 $(U-U_*)G>0$。

**证明。** 写 $c=c_r+ic_i$，$D=|U-c|^2$，并令
$$
\mathcal K=\int_0^L (|\phi'|^2+\nu|\phi|^2)\,dy>0 .
$$
将 (14.1) 除以 $U-c$，乘 $\bar\phi$ 积分，两端齐次条件消去边界项，从而
$\mathcal K=\int_0^L G|\phi|^2/(U-c)\,dy$。分别取虚部和实部，并用 $c_i>0$，得到
$$
0=\int_0^L\frac{G|\phi|^2}{D}\,dy,\qquad
\mathcal K=\int_0^L\frac{(U-c_r)G|\phi|^2}{D}\,dy .
\tag{14.2}
$$
若 $G$ 同号且不恒为零，第一式迫使 $\phi$ 在 $G$ 严格非零的一段开区间恒为零。除去 $U-c$ 后方程系数连续，二阶常微分方程的初值唯一性迫使 $\phi\equiv0$。若 $G\equiv0$，第二式即给 $\mathcal K=0$，也不可能。因此 $G$ 必变号。将第一式乘实数 $c_r-U_*$ 后加到第二式，允许把第二式的 $c_r$ 换成 $U_*$；右边积分必须为正，所以 $(U-U_*)G$ 不可能处处非正。

例如取 $[0,L]$ 上 $U=\cosh y$、$\lambda=0$、$1<\beta<\cosh L$。此时 $G=\beta-\cosh y$ 确实变号，但选择 $U_*=\beta$ 后，$(U-U_*)G=-(U-\beta)^2\le0$，没有指数增长的模式。可见只满足第一道条件远不足以下结论。

## 14.3 某类剪切还能排除短波

**成比例梯度的波数限制。** 若 $G=\gamma(U-U_0)$，其中 $\gamma>0$ 与 $U_0\in\mathbb R$ 都是常数，则增长模式还要求
$$
k^2+\lambda+\left(\frac{\pi}{L}\right)^2<\gamma .
\tag{14.3}
$$

**证明。** 第一式 (14.2) 除以 $\gamma$ 后给出 $\int (U-U_0)|\phi|^2/D=0$。记 $d=c_r-U_0$，则 $\int (U-c_r)|\phi|^2/D=-d\int|\phi|^2/D$。用这项约束展开第二式，有
$$
\begin{aligned}
\mathcal K/\gamma
 &=\int_0^L\frac{(U-c_r)^2+d(U-c_r)}{D}|\phi|^2\,dy\\
 &=\int_0^L|\phi|^2\,dy
 -(c_i^2+d^2)\int_0^L\frac{|\phi|^2}{D}\,dy
 <\int_0^L|\phi|^2\,dy .
\end{aligned}
$$
最后，零壁值函数可作正弦展开，每个正弦的平方横向波数至少是 $(\pi/L)^2$，故
$\int|\phi'|^2\ge(\pi/L)^2\int|\phi|^2$。代入 $\mathcal K$ 完成证明。

这个排除条件没有断言剩下的波数一定不稳定，也没有证明任意扰动在所有时刻都小。它只排除给定形式的指数增长；短时放大、连续谱和非线性演化是不同问题。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 背景速度是常数 $U_b$。对 $G_b=\beta+\lambda U_b\ne0$，求满足壁面条件的模式与相速度。若 $G_b=0$ 又怎样？

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 取 $U=A\cos(\pi y/L)$、$A>0$，求 $G$ 通过变号必要条件的准确 $\beta$ 范围。特别说明等号两端是否通过。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 在 $0\le y\le L$ 取 $U=1+y^3$、$\lambda=0$ 和 $0<\beta<6L$。检查两个符号条件，并确定能否直接排除指数增长。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 取线性速度 $U(y)=y$、$\beta=-b$，其中 $b>0$。固定 $L>0$，改变 $\lambda\ge0$ 时，何时变号条件能排除增长？其余情形的两个符号条件如何？

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 取 $\beta=0$ 与 $U=A\cos(n\pi y/L)$，其中 $A\ne0$，$n$ 是正整数。证明 $n=1$ 时所有 $k>0$ 都被排除；$n>1$ 时写出仍可能出现增长的 $k$ 范围。

</div>

[本章习题解答](SOLUTIONS.md#第十四章)
