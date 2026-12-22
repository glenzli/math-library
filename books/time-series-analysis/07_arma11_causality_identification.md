# 第七章　自回归和移动平均混在一起时，怎样认出模型

两台传感器每一刻都受到新的扰动。第一台把上一期读数的一部分带进今天；第二台还会直接读到上一期扰动的一点残留。光看两台读数的初始变化，很难判断是哪一种记忆在起作用。好在两种影响的时间尺度不同：直接残留只进方程一次，读数的记忆却会把它往后传许多次。本章用最小的混合模型 ARMA(1,1) 分开这两个作用，说明何时能由完整的自协方差认出参数，何时两种作用恰好抵消，任何长短的观测都认不出来。

## 7.1 从一次扰动到整个因果序列

令 $(\varepsilon_t)_{t\in\mathbb Z}$ 为实值、零均值的二阶白噪声，各期互不相关，方差为 $v>0$。本章的模型是
$$
X_t-\phi X_{t-1}=\varepsilon_t+\theta\varepsilon_{t-1},
\qquad \phi,\theta\in\mathbb R.
\tag{7.1}
$$
用滞后记号 $BX_t=X_{t-1}$，这是 $(1-\phi B)X_t=(1+\theta B)\varepsilon_t$。左、右分别是自回归和移动平均的多项式。所谓**因果解**，是每一期读数只用当期和往期的扰动表示；在本章，这表示为这些扰动的均方收敛线性组合。扰动可从当前和过去的读数线性恢复时，称这种表示**可逆**。因果性决定读数由哪侧的扰动生成；可逆性决定知道读数以后，能否按同一时间方向找到扰动。

**命题 7.1（因果表示与唯一性）。** 若 $|\phi|<1$，式（7.1）在满足 $\sup_t\|X_t\|_2<\infty$ 的序列中有唯一解。记 $c=\phi+\theta$，这个解是
$$
X_t=\sum_{j=0}^\infty\psi_j\varepsilon_{t-j},\qquad
\psi_0=1,\qquad \psi_j=c\phi^{j-1}\quad(j\ge1).
\tag{7.2}
$$
它是均值零的二阶平稳序列。若 $\phi=0$，这里及下文的零次幂取 $1$。

**证明。** 因为 $\sum_j\psi_j^2<\infty$，白噪声的正交性使有限和成为 $L^2$ Cauchy 列。对相邻两期做差得到 $\psi_1-\phi\psi_0=\theta$，并且 $\psi_j-\phi\psi_{j-1}=0$（$j\ge2$），所以极限解满足式（7.1）。通过有限和取极限，均值为零且协方差只依赖时差。若 $X$、$Y$ 是两个均方有界解，差 $D_t=X_t-Y_t$ 满足 $D_t=\phi^nD_{t-n}$。取 $L^2$ 范数并令 $n$ 趋于无穷，即得 $D_t=0$。

这里 $|\phi|<1$ 对应 $1-\phi z$ 在闭单位圆盘内无零点。$|\phi|>1$ 时不能把同一个递推不加检查地当作过去扰动的级数；练习 7.4 给出一个反向时间的平稳解。若多项式存在公因子，还要先看它是否已经抵消。

## 7.2 自协方差先给出拖尾，再给出残留

写 $\gamma(k)=\operatorname{Cov}(X_t,X_{t+k})$。由式（7.2）及白噪声的正交性，
$$
\begin{aligned}
\gamma(0)&=v\left(1+\frac{c^2}{1-\phi^2}\right),\\
\gamma(1)&=v\left(c+\frac{c^2\phi}{1-\phi^2}\right)
=\frac{v(\phi+\theta)(1+\phi\theta)}{1-\phi^2},\\
\gamma(k)&=\phi^{k-1}\gamma(1)\qquad(k\ge1).
\end{aligned}
\tag{7.3}
$$
例如，对于 $k\ge1$，对齐两个级数的噪声下标，得到 $\gamma(k)=v\sum_{j\ge0}\psi_j\psi_{j+k}$；首项为 $vc\phi^{k-1}$，其余项之和为 $vc^2\phi^k/(1-\phi^2)$。也可直接把式（7.1）的第 $t+k$ 期方程和 $X_t$ 取内积：当 $k\ge2$ 时，右边两个时点的噪声都和 $X_t$ 正交，所以从第二阶协方差开始只剩 $\phi$ 的递推。

**命题 7.2（严格可逆范围内的参数识别）。** 限定 $|\phi|<1$、$|\theta|<1$、$v>0$。若 $\gamma(1)\ne0$，则 $\gamma(0),\gamma(1),\gamma(2)$ 唯一决定 $(\phi,\theta,v)$，恢复步骤为：

1. 取 $\phi=\gamma(2)/\gamma(1)$。
2. 令 $U_t=X_t-\phi X_{t-1}$，计算 $a=\operatorname{Var}(U_t)$、$b=\operatorname{Cov}(U_t,U_{t-1})$：
   $$
   a=(1+\phi^2)\gamma(0)-2\phi\gamma(1),\qquad
   b=(1+\phi^2)\gamma(1)-\phi\bigl(\gamma(0)+\gamma(2)\bigr).
   $$
3. 取 $v=(a+\sqrt{a^2-4b^2})/2$、$\theta=b/v$。

**证明。** 第一步由式（7.3）得出。第二步展开乘积并用平稳性。由式（7.1），$U_t=\varepsilon_t+\theta\varepsilon_{t-1}$，故 $a=v(1+\theta^2)$、$b=v\theta$。因此 $\sqrt{a^2-4b^2}=v(1-\theta^2)>0$，上述根恰为 $v$，也涵盖 $b=0$ 时的 $\theta=0$。去掉严格可逆限制，第四章的 MA(1) 倒数配方也会出现在这一识别步骤中。

若 $\gamma(1)=0$，因为 $1+\phi\theta>0$，必有 $\theta=-\phi$。式（7.2）便只剩 $X_t=\varepsilon_t$。这不只是协方差公式偶然失灵：对于同一条噪声过程，任取 $|\phi|<1$ 配上 $\theta=-\phi$，给出的读数本身就是完全相同的过程。比如 $\phi=1/2$、$\theta=-1/2$ 与 $\phi=\theta=0$ 都生成原来的白噪声。

**例 7.3（从三个协方差数值中还原模型）。** 取 $(\gamma(0),\gamma(1),\gamma(2))=(13/3,7/6,7/12)$。先认出 $\phi=1/2$，得到 $(a,b)=(17/4,-1)$。判别式开平方得 $15/4$，故 $v=4$、$\theta=-1/4$。若只根据相邻协方差拟合 AR(1)，会得到 $\gamma(1)/\gamma(0)=7/26$，不同于拖尾中真正的自回归系数 $1/2$。

## 7.3 恢复噪声以后，才知道它是不是创新

若再设 $|\theta|<1$，式（7.1）给出
$$
\varepsilon_t=\sum_{j=0}^\infty(-\theta)^j
             (X_{t-j}-\phi X_{t-j-1})
\quad\text{于 } L^2 .
\tag{7.4}
$$
事实上，右边从 $j=0$ 到 $n$ 的有限和恰为 $\varepsilon_t-(-\theta)^{n+1}\varepsilon_{t-n-1}$，尾项的均方范数趋于零。特别地，这个论证无须把 $U_t$ 错当成各期互不相关的序列。可逆性的零点条件是 $1+\theta z$ 在闭单位圆盘内无零点。

仍用第六章记号 $M_t=\overline{\operatorname{span}}\{X_s:s\le t\}$。因果表示式（7.2）和反演式（7.4）给出
$$
M_t=\overline{\operatorname{span}}\{\varepsilon_s:s\le t\}.
$$
两边的包含关系都由有限和取闭包可得。因此 $\varepsilon_t$ 垂直于 $M_{t-1}$，而 $X_t-\varepsilon_t=\phi X_{t-1}+\theta\varepsilon_{t-1}$ 属于 $M_{t-1}$。这证明了 $\varepsilon_t$ 是第六章定义的一步线性创新，而不只是恰巧出现在方程右边的白噪声。

**推论 7.4（多步线性预测）。** 对每个整数 $h\ge1$，基于截至 $t$ 的全部读数，
$$
P_{M_t}X_{t+h}=\phi^{h-1}(\phi X_t+\theta\varepsilon_t),\qquad
\mathbb E[(X_{t+h}-P_{M_t}X_{t+h})^2]
=v\left(1+c^2\sum_{j=0}^{h-2}\phi^{2j}\right).
\tag{7.5}
$$
$h=1$ 时求和为空。

**证明。** 把第 $t+h$ 期的式（7.2）按扰动的下标分开：下标 $\le t$ 的部分属于 $M_t$，其余项垂直于它。后一部分恰为 $\sum_{j=0}^{h-1}\psi_j\varepsilon_{t+h-j}$，由正交性得到误差方差。对预测本身，把式（7.1）逐期投影：第一个新时点留下 $\theta\varepsilon_t$，之后每多预测一期只再乘一个 $\phi$。此处没有把线性投影升级为一般的条件期望；第六章已有两者不同的例子。

## 习题

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 设 $\phi=-1/2$、$\theta=1/4$、$v=3$。从递推直接求 $\psi_0,\ldots,\psi_4$，并计算 $\gamma(0),\gamma(1),\gamma(2),\gamma(3)$。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 已知某严格因果、严格可逆的 ARMA(1,1) 模型有 $(\gamma(0),\gamma(1),\gamma(2))=(33/4,-5/4,-5/12)$。求 $(\phi,\theta,v)$，并求 $\gamma(3)$；用得到的参数代回核对。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 若一条均值零的白噪声方差是 $2$，列出在同一条驱动噪声上生成它的全部满足 $|\phi|<1$、$|\theta|<1$ 的式（7.1）配方。进一步说明，若只要求模型与该白噪声的自协方差相同，方差参数能否换成别的值。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 设 $X_t=2X_{t-1}+\varepsilon_t$，噪声方差为 $v>0$。在均方有界的序列中向未来迭代，求唯一解，证明它平稳但不是只用当期和过去噪声的因果解，并给出 $\operatorname{Var}(X_t)$。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 取例 7.3 的参数。从截至 $t$ 的观测恢复出 $X_t=2$、$\varepsilon_t=-1$。计算一步、三步的最佳线性预测及误差方差；解释为什么三步误差方差不必是一步的三倍。

</div>

[查看本章题解](SOLUTIONS.md#第七章)
