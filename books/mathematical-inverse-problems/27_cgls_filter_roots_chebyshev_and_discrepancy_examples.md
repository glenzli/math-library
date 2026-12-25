# 第二十七章　残差越小为什么不一定越接近真解，迭代停止保护了哪些谱点

上一章说明共轭梯度最小二乘不断减小读数残差，并给出了残差多项式的正根。但是反问题真正关心的是重建误差；把不可分辨的小奇异值方向也拟合得很准，可能是将噪声误认成了信号。本章先给正根构成的滤波公式，再区分降低残差的谱间隔估计与控制重建误差的噪声条件。最后只用两个坐标，就能把为什么要停下来这件事算到每个分量。

## 1　根没有靠近零时，小谱点的倒数没有被立刻放大

沿用[上一章](26_krylov_least_squares_and_residual_orthogonal_polynomials.md)。设 $A$ 的正奇异值是 $\sqrt{t_i}$，左右单位奇异向量为 $u_i,v_i$，满足 $Av_i=\sqrt{t_i}u_i$。写 $y_i=\langle y,u_i\rangle$。第 $m$ 步解的第 $i$ 个坐标为
$$
 \langle x_m,v_i\rangle=\frac{1-p_m(t_i)}{\sqrt{t_i}}\,y_i,\qquad
 \|x_m\|^2=\sum_i\frac{(1-p_m(t_i))^2}{t_i}|y_i|^2. \tag{27.1}
$$
这来自 $x_m=q_{m-1}(B)A^\top y$ 与 $tq_{m-1}(t)=1-p_m(t)$。若输入中恰不含该方向（$y_i=0$），它并不会因这种表示而凭空出现。

**命题 27.1（小谱点的条件滤波界）。** 写 $p_m(t)=\prod_{j=1}^m(1-t/\theta_j)$，根均正。则
$$
 q_{m-1}(0)=\sum_{j=1}^m\theta_j^{-1},\qquad
 0\le\frac{1-p_m(t)}{\sqrt t}
     \le \sqrt t\sum_{j=1}^m\theta_j^{-1}
     \quad(0<t\le\min_j\theta_j). \tag{27.2}
$$

**证明。** 第一式由 $q_{m-1}(0)=-p_m'(0)$ 对有限乘积求导。第二式中 $u_j=t/\theta_j$ 都在 $[0,1]$，且 $0\le1-\prod(1-u_j)\le\sum u_j$（可以逐项展开 $1-\prod$ 的望远镜式，或用归纳）。再除以 $\sqrt t$ 即可。$\square$

因而在根保持远离零时，极小谱点的系数可比直接伪逆的 $1/\sqrt t$ 小很多。但这个结论有两个限定：只控制位于所有根下方的谱点；并且根本身是**当前数据**选出来的。若根已经非常小，右端也可能很大。对噪声数据重新运行算法，不能把旧数据的滤波多项式拿来做固定线性算子范数估计。

## 2　在已经分离出来的正谱上，可以界定残差下降速度

设所有被 $y$ 看见的正本征值落在 $[a,b]$、$0<a<b$。零谱分量 $y_0$ 单独扣掉，记 $y_\perp=y-y_0$、$r_m^\perp=r_m-y_0$。

**命题 27.2（可见正谱上 Chebyshev 残差界）。** 对第 $m$ 步解，
$$
 \|r_m^\perp\|
 \le2\left(\frac{\sqrt b-\sqrt a}{\sqrt b+\sqrt a}\right)^m\|y_\perp\|. \tag{27.3}
$$
且 $x_m$ 到当前数据的伪逆解 $A^\dagger y$ 的距离不超过 $a^{-1/2}\|r_m^\perp\|$。

**证明。** 取 Chebyshev 多项式 $T_m$，它在 $[-1,1]$ 上绝对值至多一。试用候选
$$
 p(t)=\frac{T_m((b+a-2t)/(b-a))}{T_m((b+a)/(b-a))},
$$
满足 $p(0)=1$。设 $\zeta=(b+a)/(b-a)>1$，则
$$
 T_m(\zeta)=\frac12[(\zeta+\sqrt{\zeta^2-1})^m+(\zeta-\sqrt{\zeta^2-1})^m].
$$
因为 $\zeta-\sqrt{\zeta^2-1}=(\sqrt b-\sqrt a)/(\sqrt b+\sqrt a)<1$，取较大项给出 $|p(t)|$ 在 $[a,b]$ 的上界，代入最小残差原则即得 (27.3)。若已终止，正谱残差为零，也满足此界。最后由 (27.1)，$x_m-A^\dagger y$ 的第 $i$ 项为 $-p_m(t_i)y_i/\sqrt{t_i}$；$y_i\ne0$ 时 $t_i\ge a$，因此平方求和得到给定距离界。$\square$

这个估计回答的是“离拟合当前读数还有多远”。如果数据含噪，逼近 $A^\dagger y$ 越快未必越好。特别是当微小的噪声打开一个极小的正谱点，$a$ 也随之改变；上式不能用真信号的谱范围替代当前数据的谱范围。

## 3　两个坐标足以看见半收敛

取
$$
 A=\operatorname{diag}(1,\eta),\quad
 x^\dagger=(1,0),\quad
 y=(1,\delta),\quad 0<\eta<1,\quad0<\delta\le1 .
$$
噪声全落在弱方向，范数为 $\delta$。第一步 $x_1=\alpha A^\top y$，由最小残差得
$$
 \alpha=\frac{1+\eta^2\delta^2}{1+\eta^4\delta^2},\qquad
 x_1=(\alpha,\alpha\eta\delta),\qquad
 \|r_1\|^2=\frac{\delta^2(1-\eta^2)^2}{1+\eta^4\delta^2}.
$$
因此 $\|r_1\|\le\delta$，并且 $\|x_1-x^\dagger\|\le\sqrt5\,\eta\delta$：首分量误差 $\alpha-1\le\eta^2\delta^2\le\eta\delta$，第二分量至多 $2\eta\delta$。第二步已经完全拟合这两个数据方向，$x_2=(1,\delta/\eta)$，残差为零，但真解误差等于 $\delta/\eta$。例如取固定小 $\delta$ 而让 $\eta$ 很小，两步的真解误差可以差许多数量级。

若知道噪声水平，在第一次出现 $\|r_m\|\le\tau\delta$（$\tau\ge1$）时停，并取 $\tau\delta<1$，这个例子会从零走一步就停下；第二步只是把已经在噪声预算内的数据继续拟合。反过来若输入只有弱方向纯噪声 $y=(0,\delta)$，算法不停止而走一步，就会直接得到 $(0,\delta/\eta)$；有正确的噪声门槛时零步已满足停止条件。这说明单靠“这是早期的一步”没有统一保护。对于一般算子，要证明某个停止规则的误差收敛率，还需对真解或谱等给出条件，本章不从这个例子外推出无条件的最优率。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　小谱点滤波刚起步时有多陡。** 对两根的 $p_2$，明算 $q_1(0)$。如果一个根趋零而另一个固定为正，(27.2) 的保护常数怎样变化？

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　用一个线性多项式检查 Chebyshev 界。** 对谱落在 $[a,b]$ 且 $a<b$ 的情形，写出 $m=1$ 所用候选并算它的区间最大绝对值。它是否必然等于由当前数据选择的 $p_1$？

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　手算二阶半收敛。** 独立核对例中的 $\|r_1\|^2$，再选 $\eta=0.1,\delta=0.02,\tau=2$。判断何时停止，并计算若硬走到第二步的误差。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　用加法检验第一步不是线性滤波。** 对 $A=\operatorname{diag}(1,\eta)$、$0<\eta<1$，分别给数据 $e_1,e_2,e_1+e_2$，算出三个第一步解并检验可加性。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　零谱噪声带来的残差下限。** 若 $y=A x^\dagger+e$，$\|e\|\le\delta$，证明 $\|y_0\|\le\delta$。在有限维精确算术中第一次满足 $\|r_m\|\le\tau\delta$ 的步数是否存在？若把 $\tau$ 取小于一，给出不能保证存在的例子。

</div>

[查看习题解答](SOLUTIONS.md#第二十七章)
