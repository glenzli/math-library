# 第一章　时变有界扰动怎样生成演化族

一条轨道原先由同一个半群推进。现在每个实际时刻都施加一个线性作用，早些时候施加的作用会被随后的演化继续传递。因此，把两次作用的实际顺序换掉，最后状态也可能改变。用积分逐次记录这些作用，可以把第几次作用和具体时刻一起保留下来。积分区域的大小给出一个阶乘分母，允许我们在整个有限时间区间内把各次作用相加，并核对演化能否在任一点接起来。

## 1.1 温和方程与时序项

令 $X$ 为实或复 Banach 空间，$\mathcal B(X)$ 为它的有界线性算子空间，$\|\cdot\|$ 同时表示向量范数和诱导的算子范数。设 $(T(t))_{t\ge0}$ 是强连续半群，即 $T(0)=I$、$T(t+r)=T(t)T(r)$，且对每个 $x\in X$，$t\mapsto T(t)x$ 连续。假定存在 $M\ge1$、$\omega\in\mathbb R$，使 $\|T(t)\|\le M e^{\omega t}$ 对所有 $t\ge0$ 成立。

固定时段 $[0,L]$，其中 $L>0$。设 $B:[0,L]\to\mathcal B(X)$ 强连续，即每条 $t\mapsto B(t)x$ 连续，并假定 $\|B(t)\|\le b<\infty$ 对所有 $t\in[0,L]$ 成立。对给定时刻 $0\le s\le L$ 和初态 $x\in X$，求满足

$$
u(t)=T(t-s)x+\int_s^t T(t-r)B(r)u(r)\,dr
\qquad(s\le t\le L)
\tag{1.1}
$$

的连续轨道，称为温和解。这里积分在 $X$ 中逐向量取 Bochner 积分。对连续的 $u$，被积函数在有限区间范数连续，故这个积分也可用 Riemann 和在完备空间 $X$ 中的极限定义。

<a id="nonautonomous-bounded-perturbation-series"></a>

**定理 1.1（演化族的时序级数）。** 在上述假设下，每个 $(s,x)$ 的温和解唯一存在，且可写作 $u(t)=U(t,s)x$。$U$ 对 $(t,s)$ 联合强连续，并满足

$$
U(s,s)=I,\qquad U(t,r)U(r,s)=U(t,s)\quad(s\le r\le t),
\qquad \|U(t,s)\|\le M e^{(\omega+Mb)(t-s)}.
\tag{1.2}
$$

构造为 $U(t,s)=\sum_{j\ge0}W_j(t,s)$，其中

$$
\begin{aligned}
W_0(t,s)&=T(t-s),\\
W_{j+1}(t,s)x&=\int_s^t T(t-r)B(r)W_j(r,s)x\,dr,\\
\|W_j(t,s)\|&\le M^{j+1}b^j e^{\omega(t-s)}
                     \frac{(t-s)^j}{j!}.
\end{aligned}
\tag{1.3}
$$

第零阶的因子 $b^0$ 和 $(t-s)^0$ 均取一。

**证明。** $W_0$ 联合强连续。若 $W_j$ 有此性质，则在 $s\le r\le t$ 时，$T(t-r)B(r)W_j(r,s)x$ 对参数联合连续。检验这个结论时，先把变化的向量与固定的向量之差用局部有界的算子范数控制，再用对固定向量的强连续性处理剩余项。把积分变量写为 $r=s+(t-s)z$、$0\le z\le1$，可在固定紧区间上积分连续的参数族，得 $W_{j+1}$ 联合强连续。逐向量积分保持线性。对范数估计，用 $T$ 与 $B$ 的界及归纳假设，得到

$$
\|W_{j+1}(t,s)\|
\le \frac{M^{j+2}b^{j+1}e^{\omega(t-s)}}{j!}
\int_s^t (r-s)^j\,dr
=M^{j+2}b^{j+1}e^{\omega(t-s)}
                     \frac{(t-s)^{j+1}}{(j+1)!}.
$$

第零项也满足初始估计，因此级数在时间三角上按算子范数一致收敛。其和对每个固定向量联合连续，且范数不超过式 (1.2) 中的指数界。逐项带回 (1.1) 时，由有界算子因子和一致收敛可交换求和与积分，所以它给出温和解。

若两个解的差为 $d(t)$，令 $D(t)=e^{-\omega(t-s)}\|d(t)\|$。由 (1.1) 有 $D(t)\le Mb\int_s^t D(r)\,dr$。迭代 $j$ 次得到 $D(t)\le\|D\|_\infty (Mb)^j(t-s)^j/j!$。令 $j$ 趋于无穷，得两解相同。

最后，对温和解在 $s\le r\le t$ 处分开历史，把 $T(t-r)u(r)$ 用 (1.1) 展开，利用半群关系可得

$$
u(t)=T(t-r)u(r)+\int_r^t T(t-v)B(v)u(v)\,dv .
$$

由从 $r$ 出发的唯一性，$u(t)=U(t,r)u(r)$，故有演化合成律。取 $t=s$ 给 $U(s,s)=I$。$\square$

当 $B$ 不随时间变化时，在 (1.1) 中平移积分变量，所求算子只依赖于 $t-s$。一般的时变 $B$ 可以留下对起点 $s$ 的依赖，即使各个 $B(r)$ 两两可交换。例如 $T(t)=I$ 且 $B(r)=rI$ 时，$U(t,s)=e^{(t^2-s^2)/2}I$。

## 1.2 两次线性作用为何要按真实顺序相乘

取 $X=\mathbb R^2$、$T(t)=I$。记 $E_{ij}$ 为仅第 $(i,j)$ 个元为 $1$ 的 $2\times2$ 矩阵。设 $b_1,b_2$ 是连续函数，各自支撑在 $(0,1)$ 与 $(1,2)$ 内，且各自的积分都是一。取 $B(t)=b_1(t)E_{12}+b_2(t)E_{21}$。

第一段只出现 $E_{12}$，且 $E_{12}^2=0$，所以 (1.3) 给 $U(1,0)=I+E_{12}$。第二段同理得 $U(2,1)=I+E_{21}$。于是

$$
U(2,0)=(I+E_{21})(I+E_{12})
=\begin{pmatrix}1&1\\1&2\end{pmatrix}.
$$

若交换两个作用出现的先后，总积分 $\int_0^2B(t)\,dt$ 保持不变，演化算子的乘积却会改变。时序级数的高阶项正好保存了这份先后信息。

## 习题

<div data-mb-exercise="nae-01-scalar-time-shift">

**1.1** 取 $T(t)=I$、$B(t)=tI$。由积分方程验证 $U(t,s)=e^{(t^2-s^2)/2}I$，并比较 $U(2,1)$ 与 $U(1,0)$。

</div>

<div data-mb-exercise="nae-01-triangular-forcing">

**1.2** 在 $\mathbb R^2$ 上取 $T(t)=\operatorname{diag}(e^{-t},e^{-2t})$、$B(t)=\beta(t)E_{21}$，其中 $\beta$ 连续。写出从 $(x_1,x_2)$ 出发的两分量公式，并证明 $W_2(t,s)=0$。

</div>

<div data-mb-exercise="nae-01-order-reversal">

**1.3** 在正文例子中交换两个作用出现的时段。求新的 $U(2,0)$，并计算两种顺序作用于 $(1,0)^{\mathsf T}$ 后的差。

</div>

<div data-mb-exercise="nae-01-operator-perturbation">

**1.4** 设 $B$ 与 $\widetilde B$ 满足相同常数 $b>0$ 的算子范数界，且 $\|B(t)-\widetilde B(t)\|\le\delta$。分别按式 (1.3) 作级数，证明

$$
\|U(t,s)-\widetilde U(t,s)\|
\le M^2\delta (t-s)e^{(\omega+Mb)(t-s)}.
$$

提示可对两个同阶时序项作差并归纳估计。

</div>

<div data-mb-exercise="nae-01-series-truncation">

**1.5** 令 $\beta=Mb(t-s)$，证明对整数 $J\ge0$，

$$
\left\|U(t,s)-\sum_{j=0}^J W_j(t,s)\right\|
\le
M e^{\omega(t-s)+\beta}\frac{\beta^{J+1}}{(J+1)!}.
$$

</div>
