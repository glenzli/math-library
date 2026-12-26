# 第二章　符号接触单位圆周时，哪些复合算子仍然紧

如果所有取样点都落在一个更小的圆盘里，输入的高次 Taylor 项对输出几乎没有影响，可以用有限项逼近整个复合算子。如果取样点接触单位圆周，情况还取决于接近的速度和角度范围。先用再生核检测一列移向边界的取样点能否保留足够大的输出，再用圆周积分衡量所有高次项的总贡献。两种计算会给出两个符号，都接触圆周，却分别产生非紧和紧的算子。

## 2.1 再生核能检测移动的取样点

沿用[第一章](01_hardy_space_and_bounded_composition.md)的 $H^2$ 和内积约定。由 $K_w(z)=1/(1-\bar wz)$ 的 Taylor 系数，直接得到

$$
\langle f,K_w\rangle_{H^2}=f(w),\qquad \|K_w\|_{H^2}=(1-|w|^2)^{-1/2}.
$$

这称为再生公式。因为 $C_\varphi$ 有界，其 Hilbert 伴随满足

$$
\langle f,C_\varphi^*K_w\rangle_{H^2}
=\langle C_\varphi f,K_w\rangle_{H^2}=f(\varphi(w))
=\langle f,K_{\varphi(w)}\rangle_{H^2}.
$$

所以 $C_\varphi^*K_w=K_{\varphi(w)}$。

**命题 2.1（一个紧性必要条件）。** 若 $C_\varphi$ 紧，则

$$
\frac{1-|w|^2}{1-|\varphi(w)|^2}\longrightarrow0
\qquad\text{当 }|w|\to1.
$$

**证明。** 定义归一化再生核 $e_w=\sqrt{1-|w|^2}\,K_w$，它的范数为一。当 $|w|\to1$，对每个多项式 $p$，$\langle p,e_w\rangle=\sqrt{1-|w|^2}\,p(w)\to0$，因为 $p$ 在闭盘有界。用多项式逼近任意 $f\in H^2$，且 $\|e_w\|=1$，便知 $e_w$ 弱趋于零。若 $C_\varphi$ 紧，单位球的像可以用有限个任意小半径的范数球覆盖。对各球的中心，同一弱收敛保证与 $e_w$ 配对趋零，再用 $\|e_w\|=1$ 控制每个覆盖球中的配对误差。因此

$$
\|C_\varphi^*e_w\|
=\sup_{\|f\|\leq1}|\langle C_\varphi f,e_w\rangle|\longrightarrow0 .
$$

由伴随公式与再生核范数，左侧的平方恰等于命题中的比值，结论成立。

例如取 $\varphi(z)=(1+z)/2$，并令 $w=r$ 沿实轴趋于 $1$。此时比值等于 $4(1+r)/(3+r)$，趋于 $2$。所以这个解析自映射给出有界但非紧的复合算子。

## 2.2 高次项集体变小时，有限秩算子可以逼近

记 $Q_N f=\sum_{n=0}^N a_nz^n$ 为 Taylor 截断。这里 $\varphi^n$ 表示逐点的 $n$ 次幂，迭代复合则记作 $\varphi^{\circ n}$。

**定理 2.2（两个紧性充分条件）。** 若 $\rho=\sup_{\mathbb D}|\varphi|<1$，则

$$
\|C_\varphi-C_\varphi Q_N\|\leq
\frac{\rho^{N+1}}{\sqrt{1-\rho^2}},
$$

因而 $C_\varphi$ 紧。更一般地，若 $\sum_{n\geq0}\|\varphi^n\|_{H^2}^2$ 有限，也有 $C_\varphi$ 紧，并且

$$
\|C_\varphi-C_\varphi Q_N\|
\leq\left(\sum_{n>N}\|\varphi^n\|_{H^2}^2\right)^{1/2}.
$$

**证明。** $C_\varphi Q_N$ 的像包含在 $1,\varphi,\ldots,\varphi^N$ 的线性张成中，所以是有限秩算子。对第一条，当 $\rho<1$，点态 Cauchy–Schwarz 给

$$
\left|\sum_{n>N}a_n\varphi(z)^n\right|
\leq\|f\|_{H^2}\left(\sum_{n>N}\rho^{2n}\right)^{1/2}.
$$

在每个半径的圆周积分平方，再取上确界即可。对第二条，先取有限尾和，在 $H^2$ 范数中用三角不等式再用 Cauchy–Schwarz。因为 $C_\varphi$ 有界，Taylor 截断的像在 $H^2$ 中收敛到 $C_\varphi f$，故可令尾和终点趋于无穷，从而

$$
\|(C_\varphi-C_\varphi Q_N)f\|_{H^2}
\leq\|f\|_{H^2}\left(\sum_{n>N}\|\varphi^n\|_{H^2}^2\right)^{1/2}.
$$

任一情形下上界趋零。有限秩算子的单位球像在有限维空间里有任意精度的有限覆盖，算子范数逼近将此性质传给 $C_\varphi$ 的单位球像。$H^2$ 完备，所以该像有紧闭包。

## 2.3 一个接触圆周但给出紧算子的符号

定义 $\varphi(z)=1-\sqrt{1-z}$，平方根取右半平面上实部为正的解析分支。记 $u=1-z$、$v=\sqrt u$。在闭盘上 $\operatorname{Re}u\geq0$，并且该平方根可连续延到 $u=0$。由 $v^2=u$ 得

$$
\operatorname{Re}v=\sqrt{\frac{|u|+\operatorname{Re}u}{2}},
\qquad
1-|\varphi(z)|^2=2\operatorname{Re}v-|u|.
$$

若 $z$ 在闭盘中且不同于 $1,-1$，则 $0<|u|<2$，故 $2\operatorname{Re}v\geq\sqrt{2|u|}>|u|$。在 $z=-1$，差为 $2\sqrt2-2>0$。所以 $\varphi$ 将开盘映入自身，其闭盘连续延拓只在 $z=1$ 处取到模一，且 $\varphi(1)=1$。

在圆周写 $z=e^{it}$，$-\pi\leq t\leq\pi$。当 $0<|t|\leq\pi/3$，有 $|u|=2|\sin(t/2)|\leq1$。正弦函数在 $[0,\pi/2]$ 上的凹性给出 $|u|\geq2|t|/\pi$。由上式，

$$
1-|\varphi(e^{it})|^2
\geq(\sqrt2-1)\sqrt{|u|}
\geq(\sqrt2-1)\sqrt{2|t|/\pi}.
$$

因此在零角附近，倒数至多为常数乘 $|t|^{-1/2}$，而 $\int_0^{\pi/3}t^{-1/2}\,dt$ 有限。其余闭圆弧上，分母连续且严格为正，倒数有界。对每个 $n$，由于 $\varphi^n$ 在闭盘连续，圆周积分是径向平方平均的极限，给出其 $H^2$ 范数平方。再由非负项的单调求和，

$$
\sum_{n\geq0}\|\varphi^n\|_{H^2}^2
=\int_{\mathbb T}\frac{d\sigma(\zeta)}{1-|\varphi(\zeta)|^2}<\infty .
$$

单点 $\zeta=1$ 不影响积分。故定理 2.2 给出 $C_\varphi$ 紧，同时 $\sup_{\mathbb D}|\varphi|=1$。这里使用了高次项平方可和的充分条件。命题 2.1 给出的边界核条件则是由紧性推出的必要条件。

## 习题

<div data-mb-exercise="hardy-composition-02-01">

**2.1** 若 $\varphi(z)=a$ 为常值，求对任意 $g\in H^2$ 的 $C_\varphi^*g$。说明该伴随的像空间，并计算它的范数。

</div>

<div data-mb-exercise="hardy-composition-02-02">

**2.2** 对 $\varphi(z)=bz$，其中 $0<|b|<1$，证明 $\|C_\varphi-C_\varphi Q_N\|=|b|^{N+1}$，并给出取等向量。

</div>

<div data-mb-exercise="hardy-composition-02-03">

**2.3** 设 $0<a<1$、$\varphi_a(z)=a+(1-a)z$。证明 $\varphi_a$ 将开盘映入自身。用沿半径 $w=r\uparrow1$ 的归一化再生核，求 $\lim_{r\uparrow1}\|C_{\varphi_a}^*e_r\|^2$，并推出非紧性。

</div>

<div data-mb-exercise="hardy-composition-02-04">

**2.4** 设解析自映射 $\varphi$ 连续延到闭盘，在圆周上仅有限个点满足 $|\varphi|=1$。若在每个接触角 $t_j$ 附近有 $1-|\varphi(e^{it})|^2\geq c_j|t-t_j|^{\alpha_j}$，其中 $c_j>0$、$0<\alpha_j<1$，证明 $C_\varphi$ 紧。角度可在每个接触点附近单独选取。

</div>

<div data-mb-exercise="hardy-composition-02-05">

**2.5** 对第 2.3 节的平方根符号，沿实轴计算 $(1-r^2)/(1-|\varphi(r)|^2)$ 并求其极限。再用 $\varphi(r)$ 的极限核对 $\sup_{\mathbb D}|\varphi|$。

</div>
