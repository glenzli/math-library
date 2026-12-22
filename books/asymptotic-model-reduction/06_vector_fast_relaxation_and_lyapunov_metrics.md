# 第六章　快变化不止一个方向，怎样保证它们都跟得上

两个快变量可以同时衰减，也可以先把一个方向上的偏差转到另一个方向。后一种情形下，即使最终会回到原点，眼前的欧氏距离也可能先增大。因此，第四章对一个标量回复率的估计不能只把标量换成矩阵。我们要找一把适合这些快方向的尺：用它来估计跟踪误差，再把短暂的快偏差累积成慢变量的误差。

## 6.1 用一把共同的尺量快偏差

设 $x\in\mathbb R^d$、$y\in\mathbb R^m$，考虑
$$
\dot x=f(x,y),\qquad
\varepsilon\dot y=-A(x)(y-h(x)),\qquad
(x(0),y(0))=(x_0,y_0),\qquad \varepsilon>0.
\tag{6.1}
$$
$x$ 用欧氏范数。给定一个对称正定矩阵 $P$，对 $y$ 空间定义 $\langle u,v\rangle_P=u^{\mathsf T}Pv$、$\|u\|_P=\sqrt{u^{\mathsf T}Pu}$。下面在输入或输出属于 $y$ 空间时，都用相应的 $P$ 范数定义算子范数。假定 $f$ 有界 $\|f\|\le M$，且分别关于 $x,y$ 全局 Lipschitz，常数为 $L_x,L_y$；$h$ 为 $C^1$，且 $\|Dh\|\le H$；$A$ 有界、局部 Lipschitz。给定 $\varepsilon$ 后完整方程局部适定；任意有限时段内 $x$ 的位移至多是 $Mt$，从而 $A(x(t)),h(x(t))$ 有界，快方程是有界系数的非齐次线性方程，故不存在有限时爆破。

**定义 6.1（共同收缩条件）。** 若存在同一个 $P$ 和 $\alpha>0$，使所有 $x$ 的矩阵均满足
$$
A(x)^{\mathsf T}P+PA(x)\succeq 2\alpha P,
\tag{6.2}
$$
则称它们在 $P$ 尺度下共同收缩。符号 $\succeq$ 表示二次型之差非负。注意快方程中真正的线性部是 $-A(x)$，所以这里 $A(x)$ 的对称部分要有**正**下界。

**引理 6.2（沿任意路径都可估计）。** 假设式（6.2）成立。给定任一连续路径 $t\mapsto x(t)$，设 $\Phi(t,s)$ 把线性方程 $\dot u=-A(x(t))u/\varepsilon$ 在时刻 $s$ 的初值送到时刻 $t$。对于 $t\ge s$，
$$
\|\Phi(t,s)\|_{P\to P}\le e^{-\alpha(t-s)/\varepsilon}.
$$

**证明。** 对任意解 $u$，直接求导得
$$
\frac{d}{dt}\|u\|_P^2
=-\varepsilon^{-1}u^{\mathsf T}(A(x(t))^{\mathsf T}P+PA(x(t)))u
\le-2\alpha\varepsilon^{-1}\|u\|_P^2.
$$
乘上积分因子后积分并开平方即可。没有把不同时间的矩阵当作可交换，也没用 $\exp(-\int A/\varepsilon)$ 作为演化矩阵。

## 6.2 从快变量的跟踪界到慢变量的误差

定义 $f_0(x)=f(x,h(x))$。约化方程 $\dot z=f_0(z)$、$z(0)=x_0$ 全局适定，因为 $f_0$ 的 Lipschitz 常数至多是 $L_0=L_x+L_y H$。它没有保留 $y_0$，故必须另行解释快变量初值的影响。

**定理 6.3（多维追踪与慢误差）。** 在式（6.1）–（6.2）的条件下，令 $w(t)=y(t)-h(x(t))$。则对所有 $t\ge0$，
$$
\begin{aligned}
\|w(t)\|_P
&\le e^{-\alpha t/\varepsilon}\|w(0)\|_P
+\frac{\varepsilon HM}{\alpha}(1-e^{-\alpha t/\varepsilon}),\\
\|x(t)-z(t)\|
&\le \frac{\varepsilon L_y}{\alpha} e^{L_0 t}
  \bigl(\|w(0)\|_P+HM t\bigr).
\end{aligned}
\tag{6.3}
$$

**证明。** 因为要追的点 $h(x(t))$ 在移动，对 $w$ 求导得到
$$
\dot w=-A(x(t))w/\varepsilon-Dh(x(t))f(x(t),y(t)).
$$
用变常数公式，齐次项为 $\Phi(t,0)w(0)$，非齐次项是 $-\int_0^t\Phi(t,s)Dh(x(s))f(x(s),y(s))\,ds$。引理 6.2 与 $\|Dh f\|_P\le HM$ 给第一条。另一方面，
$$
\|f(x,y)-f_0(z)\|\le L_y\|w\|_P+L_0\|x-z\|.
$$
两条慢轨迹初值相同，Gronwall 积分估计给 $\|x(t)-z(t)\|\le L_y\int_0^t e^{L_0(t-s)}\|w(s)\|_P\,ds$。用第一条估计积分：初始层贡献至多 $\varepsilon\|w(0)\|_P/\alpha$，目标移动的贡献至多 $\varepsilon HM t/\alpha$，便得第二条。

快误差与慢误差不可混用。快变量若从远离慢图处出发，在 $t=0$ 的误差可以是常数量级；慢变量受它推动的时间大约只有 $\varepsilon$，所以就固定时间窗而言，慢误差仍只有一阶。式（6.3）含有 $e^{L_0t}$，本身不保证任意长时间窗内的均匀逼近。

## 6.3 固定稳定矩阵可以构造这把尺

**命题 6.4（固定矩阵的二次型）。** 若一个实矩阵 $A$ 的全部特征值有正实部，则
$$
P=\int_0^\infty e^{-A^{\mathsf T}s}e^{-As}\,ds
$$
存在、对称正定，并满足 $A^{\mathsf T}P+PA=I$。因此在式（6.2）中可取 $\alpha=1/(2\lambda_{\max}(P))$。

**证明。** 写出复 Jordan 块，$e^{-As}$ 的各项至多是一个固定多项式乘以 $e^{-\delta s}$，其中 $\delta$ 是全部特征值实部的最小值，正且不依赖 $s$；这可由每块的幂零部分使指数级数截断得到。于是积分绝对收敛。任一非零实向量 $u$ 给出 $\int_0^\infty\|e^{-As}u\|^2 ds>0$，因为被积函数在 $s=0$ 处严格为正。对积分核求导，其负值就是左右分别乘 $A^{\mathsf T}$、$A$ 后的和。由于积分核在 $s=0$ 为 $I$、无穷远为零，积分求导得到所求矩阵方程。最后 $I\succeq P/\lambda_{\max}(P)$，给出 $\alpha$。

**例题 6.5（欧氏尺度会先变大）。** 取
$$
A=\begin{pmatrix}1&-3\\0&1\end{pmatrix},\qquad
P=\begin{pmatrix}1/2&3/4\\3/4&11/4\end{pmatrix}.
$$
这里 $P$ 的首项与行列式 $13/16$ 均为正，直接乘出 $A^{\mathsf T}P+PA=I$，可保守取 $\alpha=1/(2\operatorname{tr}P)=2/13$。在以快时间 $s$ 计的系统 $u'=-Au$ 中，从 $u(0)=(1,1)^{\mathsf T}$ 出发，欧氏范数平方导数在 $s=0$ 为 $-2u(0)^{\mathsf T}Au(0)=2$，确实先增大。精确解是 $e^{-s}(1+3s,1)^{\mathsf T}$，最后仍衰减。正定尺的用途是让每一小段时间都能用同一个估计，而不是让所有欧氏分量都单调减小。

对一般变矩阵族，不能仅因每个固定 $A(x)$ 都有一个 $P_x$，就断言找到了共同的 $P$。若把变化的 $P_{x(t)}$ 直接用于求导，还会出现 $\dot P_{x(t)}$；若根本没有对变化速度作限制，两个各自稳定的矩阵交替作用也可能带来增长，见练习 6.3。这里证明的是共同正定度量下可直接使用的有限时估计，不是任意慢快系统的一般不变流形定理。关于更广的奇异摄动设定，可参阅 [Verhulst 的慢快动力学论文](https://doi.org/10.1007/s11071-007-9236-z)。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　令 $A=\begin{pmatrix}2&0\\-5&2\end{pmatrix}$。直接求解 $A^{\mathsf T}P+PA=I$ 的对称解，证明它正定，给一个可用的 $\alpha$。再看从 $(1,1)^{\mathsf T}$ 出发时欧氏范数的初始变化。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　取标量 $x$、二维 $y=(y_1,y_2)$，令 $A(x)=\operatorname{diag}(2,4)+\sin x\begin{pmatrix}0&-1\\1&0\end{pmatrix}$、$h(x)=(\cos x,\sin x)^{\mathsf T}$、$f(x,y)=\sin x+\tanh y_1$。用 $P=I$ 写出式（6.3）的具体估计。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　在快时间中，先用 $A_1=\begin{pmatrix}1&-c\\0&1\end{pmatrix}$ 作用一单位时间，再用 $A_2=A_1^{\mathsf T}$ 作用一单位时间，如此反复；方程总是 $u'=-A_i u$，其中 $c>0$。求使一周期演化矩阵有模大于 $1$ 的特征值的 $c$ 范围。这个例子为何不能推出式（6.2）对变矩阵无效？

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　单独考虑线性模型 $\dot x=b^{\mathsf T} y,\ \varepsilon\dot y=-Ay$，其中 $A$ 为命题 6.4 的固定矩阵，$b,y_0\in\mathbb R^m$。不直接套用有界 $f$ 的定理，求精确 $x(t)$，并说明在什么条件下对固定 $t>0$，相对于 $\dot z=0$ 的慢误差确实是一阶。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　令 $\dot x=1$、$\varepsilon\dot y=-\min\{x^2,1\}y$、$x(0)=0$、$y(0)=1$。当 $0<\varepsilon\le1/3$ 时，求快误差首次降到 $e^{-1}$ 的时间，并解释它为何不是 $\varepsilon$ 量级。这与定理 6.3 的哪个条件有关？

</div>
