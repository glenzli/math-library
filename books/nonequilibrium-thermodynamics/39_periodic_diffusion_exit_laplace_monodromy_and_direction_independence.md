# 第三十九章　一维连续周期扩散沿正向或反向完成一圈时，所需的随机时间是否同分布

第三十四章在离散周期跳跃过程中研究了首次完成正、反绕行的时间；第三十五至三十八章转向连续周期扩散，给出了定常流、修正坐标和长时间方差。现在回到一次完成绕行的停时问题，直接在连续扩散上证明一个更细的方向对称性：虽然正反两种完成方向的概率由总驱动决定，但条件于两个方向后，完成时间的概率法完全一致。本章借二阶常微分方程的周期传递矩阵精确给出 Laplace 变换，并将平均完成时间连接到已经得到的定常归一化积分。

## 39.1　完成一圈定义为首次到达相距一个周期的位置

沿用 (35.1)，设 $D>0$、周期 $L>0$、$b\in C^1(\mathbb R)$ 为实 $L$ 周期漂移，
$$
 dX_t=b(X_t)dt+\sqrt{2D}\,dW_t .
$$
不要求初始相位定常；固定任意实数 $x_0$ 作起点 $X_0=x_0$。定义
$$
 \tau=\inf\{t\ge0:\ X_t-x_0\in\{-L,L\}\},\qquad
 J=(X_\tau-x_0)/L\in\{-1,1\}.
 \tag{39.1}
$$
$\tau$ 是完成从起点相位出发的一整个有符号绕行的首次时间。连续轨迹保证退出区间时恰到两个边界之一。它并不是穿过固定截面的每一次计数，途中可以多次反向和回到起点。

记 $B=\|b\|_\infty$。对任何固定 $h>0$，由任一仍处于开区间 $(x_0-L,x_0+L)$ 的位置出发，若未来 $h$ 时间的 Brownian 增量超过 $(2L+Bh)/\sqrt{2D}$，则到时位置必在上边界以上，从连续性知这段时间内已退出。该事件的概率 $\varepsilon_h>0$ 与当前区间内位置无关；对每个长度 $h$ 的时间块使用 Markov 性，
$$
 \mathbb P(\tau>kh)\le(1-\varepsilon_h)^k,\qquad k\ge0 .
 \tag{39.2}
$$
因此 $\tau$ 几乎必然有限，且有某个正指数矩、从而所有非负整数阶矩有限；由连续性和起点离边界正距离，$\tau>0$ 几乎必然。

记周期亲和积分 $\mathcal A=D^{-1}\int_0^L b(x)dx$，它与起点无关。为简洁把坐标平移至 $x_0=0$，并将平移后的漂移仍记为 $b$、其从零起的累积积分记为 $\Phi(x)=D^{-1}\int_0^x b(y)dy$。此变换不改变 $\mathcal A$。

## 39.2　两个 Laplace 变换解同一个二阶边值问题

对 $s\ge0$，设
$$
 H_+(s)=\mathbb Ee^{-s\tau}\mathbf1_{\{J=1\}},\qquad
 H_-(s)=\mathbb Ee^{-s\tau}\mathbf1_{\{J=-1\}}.
 \tag{39.3}
$$
令 $f_+(x),f_-(x)$ 为从任意位置 $x\in[-L,L]$ 出发、以 $-L,L$ 为固定吸收边界的同类 Laplace 变换。注意这里的边界固定，并不因中途起点参数 $x$ 改变。则 $H_\pm(s)=f_\pm(0)$，$f_\pm$ 满足
$$
 Df''+bf'=s f,\quad
 (f_+(-L),f_+(L))=(0,1),\qquad
 (f_-(-L),f_-(L))=(1,0).
 \tag{39.4}
$$
可不依赖一般 PDE 定理而直接验证：线性二阶 ODE 可由初值确定解。对零边值的齐次边值问题，乘方程 $f''+\Phi'f'=(s/D)f$ 的加权积分因子 $e^\Phi$，再乘 $f$ 积分并分部积分，得到
$$
 \int_{-L}^L e^\Phi[(f')^2+(s/D)f^2]dx=0 .
$$
故唯一零边值解为零（$s=0$ 时也为零），因此由初值解的二维线性空间到两端边值的线性映射可逆，每组边值存在唯一 $C^2$ 解。对该解使用停止在 $\tau$ 的 Itô 公式，$e^{-s(t\wedge\tau)}f(X_{t\wedge\tau})$ 是鞅；由于停前 $X$ 在紧区间、$f,f'$ 有界，有限时间用鞅等式取期望，再由 $\tau$ 有限及有界收敛令 $t\to\infty$，即得边值解等于相应的概率变换。因此 (39.4) 成立。

## 39.3　周期传递矩阵的行列式决定两个完成方向之比

将 ODE 写为列向量 $y=(f,f')^{\mathsf T}$ 的一阶系统
$$
 y'=B_s(x)y,\qquad
 B_s(x)=\begin{pmatrix}0&1\\s/D&-b(x)/D\end{pmatrix}.
$$
令 $M_s$ 为从 $x=0$ 到 $x=L$ 的传递矩阵，即初始向量乘 $M_s$ 后得到周期末向量。由于系数周期，从 $-L$ 到 $0$ 的传递矩阵也恰为 $M_s$，所以两圈是 $M_s^2$。由基本解矩阵行列式的 Jacobi 微分公式，或两个 ODE 解的 Wronskian 方程，得
$$
 \det M_s=\exp\left(\int_0^L\operatorname{tr}B_s(x)dx\right)
                 =e^{-\mathcal A},
 \tag{39.5}
$$
与 Laplace 参数 $s$ 无关。

**定理39.1（双向完成绕行 Laplace 公式）。** 对任意实 $s\ge0$，
$$
 H_+(s)=\frac1{\operatorname{tr}M_s},\qquad
 H_-(s)=\frac{e^{-\mathcal A}}{\operatorname{tr}M_s},\qquad
 \mathbb Ee^{-s\tau}=\frac{1+e^{-\mathcal A}}{\operatorname{tr}M_s}.
 \tag{39.6}
$$
特别地 $\operatorname{tr}M_s>0$。

**证明。** 二维矩阵的 Cayley–Hamilton 恒等式 $M_s^2-(\operatorname{tr}M_s)M_s+(\det M_s)I=0$，应用于初始向量 $y(-L)$，取第一分量即得对于任意 ODE 解
$$
 f(L)=(\operatorname{tr}M_s)f(0)-(\det M_s)f(-L).
$$
对 $f_+$ 代边值 $(0,1)$，知 $(\operatorname{tr}M_s) f_+(0)=1$。$f_+$ 是非负的概率变换，且不可能为零（由该恒等式），所以迹严格正。对 $f_-$ 代边值 $(1,0)$，知 $(\operatorname{tr}M_s)f_-(0)=\det M_s$。结合 (39.5)，得到 (39.6)。证毕。

这个证明的核心是跨越两个相邻周期的传递矩阵相同；若正反方向跨越的两段漂移不具有此周期关系，第一分量的同一 Cayley–Hamilton 方程便不能直接使用。

## 39.4　时间与完成方向的独立性

**定理39.2（精确方向概率及时间独立性）。** 对任意起点相位，(39.1) 的完成方向满足
$$
 p_+=\mathbb P(J=1)=\frac1{1+e^{-\mathcal A}},\qquad
 p_-=\mathbb P(J=-1)=\frac{e^{-\mathcal A}}{1+e^{-\mathcal A}}.
 \tag{39.7}
$$
而 $\tau$ 与 $J$ 独立；具体来说，
$$
 \mathbb E(e^{-s\tau}\mid J=1)
 =\mathbb E(e^{-s\tau}\mid J=-1)
 =\mathbb Ee^{-s\tau}\quad(s\ge0).
 \tag{39.8}
$$

**证明。** $\tau$ 有限，所以 $H_+(0)+H_-(0)=1$；由 (39.6) 的比值恒为 $e^{\mathcal A}$，立即得 (39.7) 且两概率严格正。用 (39.6) 的前两个式分别除以 $p_+,p_-$，均得到其末式，即 (39.8)。非负有限随机变量的 Laplace 变换唯一决定其概率法，因此两个方向的条件时间分布均等于无条件时间分布；$J$ 只有两个取值，故 $\tau,J$ 独立。证毕。

独立性并不表示实际的局部漂移没有方向偏好；非零亲和积分时两个方向的概率明显不同。它只说明按“相距一个周期”的两端首次达到的特定停时，完成所需时间与最终方向这一二值标签恰好独立。若改为两个不同距离的边界，或者只研究一个周期内任意不对称小区间，这个证明不成立。

## 39.5　平均完成时间和定常归一化积分的严格联系

现在从 (39.6) 求均值。记
$$
 I(x)=\int_0^x e^{-\Phi(y)}dy,\qquad
 Z=\int_0^L e^{\Phi(x)}\int_x^{x+L}e^{-\Phi(y)}dy\,dx .
$$
这是 (35.4) 中的 $Z$（从任一相位作为零点不改变其对完整周期的积分）。

**定理39.3（平均完成时间）。**
$$
 \mathbb E\tau=\frac{Z}{D(1+e^{-\mathcal A})}.
 \tag{39.9}
$$

**证明。** 在 $s=0$，ODE 等价于 $(e^\Phi f')'=0$，故从零出发的基本解矩阵为
$$
 F_0(x)=\begin{pmatrix}1&I(x)\\0&e^{-\Phi(x)}\end{pmatrix},\qquad
 M_0=F_0(L).
$$
若 $F_s(0)=I_2,\ F_s'(x)=B_s(x)F_s(x)$，对参数 $s$ 求导并解变参数方程（系数连续且关于 $s$ 线性，基本解对参数光滑），得到
$$
 \left.\partial_s M_s\right|_{s=0}
 =M_0\int_0^L F_0(x)^{-1}
       \begin{pmatrix}0&0\\1/D&0\end{pmatrix}F_0(x)\,dx .
$$
直接相乘，取迹的被积项为
$$
 \frac{e^{\Phi(x)}}D
       \big[I(L)-(1-e^{-\mathcal A})I(x)\big]
 =\frac{e^{\Phi(x)}}D\int_x^{x+L}e^{-\Phi(y)}dy .
$$
末式使用周期扩展 $\Phi(L+y)=\mathcal A+\Phi(y)$，将积分分为 $[x,L]$ 及 $[L,x+L]$。故 $\partial_s\operatorname{tr}M_s|_0=Z/D$，且 $\operatorname{tr}M_0=1+e^{-\mathcal A}$。由 (39.2) 的有限均值，可对 $\mathbb Ee^{-s\tau}$ 于零处从右侧求导，负导数为 $\mathbb E\tau$；将 (39.6) 的最后一式求导，得到 (39.9)。证毕。

这条式在 $\mathcal A=0$ 时依然成立，不需要除以净流或将平衡下的零流与零方向偏置作不合法的比值。比如 $b\equiv0$ 时 $Z=L^2$，所以平均从零退出 $(-L,L)$ 的时间为 $L^2/(2D)$，与 Brownian 运动的经典二次停时公式一致。下一章将把一次完成绕行的方向、持续时间对推广成独立重复的更新过程，连接平均速度与有效扩散。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 证明从零至出界时间 $\tau$ 存在正指数矩：用 (39.2) 对几何尾界积分，写出一个足够小的允许指数参数范围。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 对 $b(x)\equiv B_0$ 为常数，求 $B_s$ 的两个特征值，证明 $\operatorname{tr}M_s=2e^{-\mathcal A/2}\cosh(L\sqrt{B_0^2+4Ds}/(2D))$，并求 $\tau$ 的 Laplace 变换。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 在 $b=0$ 的情形用上一题或直接解边值问题，求 $\tau$ 的 Laplace 变换，并计算 $\mathbb E\tau$ 与 $\operatorname{Var}\tau$。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 从 (39.7) 求 $\mathbb EJ$、$\operatorname{Var}J$，并利用 (39.8) 说明在两方向条件下完成时间的均值、方差为何恰相同。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 独立验证定理39.3中基本矩阵求导后取迹的被积公式。特别说明 $\mathcal A=0$ 时为什么平均完成时间仍是 $Z/(2D)$。

</div>
