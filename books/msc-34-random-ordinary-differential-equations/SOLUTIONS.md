# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 在第一段，$X_t=3e^{-t}$，故 $X_1=3/e$。第二段以此为初值，得到 $X_t=(3/e)e^{2(t-1)}$，其中 $1\le t\le3$，所以 $X_3=3e^3$。两个公式在 $1$ 的值都是 $3/e$。左导数为 $-3/e$，右导数为 $6/e$。解连续，切换改变了导数。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 记 $A(t)=\int_0^t a_{J_s}\,ds$。由公式，两轨道的距离为 $|x-y|e^{A(t)}$。因为 $a_{\min}t\le A(t)\le a_{\max}t$，故

$$
e^{a_{\min}t}|x-y|\le|X_t^x-X_t^y|\le e^{a_{\max}t}|x-y|.
$$

非零初值始终只乘严格正的数 $e^{A(t)}$，故符号保持不变。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 由 (1.1)，$\pi_0=1/3$、$\pi_1=2/3$。因此指数为 $(-3)/3+2/3=-1/3$。按访问次数等权平均两个系数，会得到 $(-3+1)/2=-1$。两态每轮访问一次，但从环境 $0$ 离开的等待率为另一个状态的两倍，平均停留长度只有另一个状态的一半，所以应按实际占用时间加权。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 因 $\mathbb P(H_{i,k}/r>s)=e^{-r\lambda_i s}$，独立的 $H_{i,k}/r$ 正是新等待时间。新跳时是旧跳时除以 $r$，故在同一概率空间有 $J^{(r)}_t=J_{rt}$。令 $A(t)=\int_0^t a_{J_s}\,ds$，则新解为

$$
X_t^{(r)}=x_0\exp\left(\int_0^t a_{J_{rs}}\,ds\right)
=x_0\exp\left(\frac{A(rt)}r\right).
$$

对非零 $x_0$，归一对数为 $A(rt)/(rt)$，当 $t\to\infty$ 时趋于原路径指数 $\gamma$。切换速度虽变，两个平均停留长度却按同一比例改变，所以长期比例与路径指数不变。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 第一次切换发生在时刻 $s\in[0,t]$ 的密度为 $\lambda_0 e^{-\lambda_0s}$。到了状态 $1$，因下一等待时间独立，要在余下的 $t-s$ 内不再切换的概率为 $e^{-\lambda_1(t-s)}$。因此所求为

$$
\int_0^t\lambda_0 e^{-\lambda_0 s}e^{-\lambda_1(t-s)}\,ds
=\begin{cases}
\dfrac{\lambda_0}{\lambda_0-\lambda_1}\bigl(e^{-\lambda_1 t}-e^{-\lambda_0 t}\bigr),&\lambda_0\ne\lambda_1,\\[6pt]
\lambda_0 t e^{-\lambda_0 t},&\lambda_0=\lambda_1.
\end{cases}
$$

等率时被积函数在整个积分区间恒为 $\lambda_0 e^{-\lambda_0t}$，直接给出后一式。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 此时 $K_p=\begin{pmatrix}-2p-1&1\\1&p-1\end{pmatrix}$，迹为 $-p-2$，行列式为 $p(1-2p)$。根为实数。若 $0<p<1/2$，行列式正且迹负，两根均负，故指数矩稳定。$p=1/2$ 时一个根为零，另一个为负，增长指数为零。$p>1/2$ 时行列式为负，两根异号，所以较大的根为正。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 当 $a_0=a_1=a$ 时，$A(t)=at$，于是 $X_t=x_0e^{at}$，$\mathbb E|X_t|^p=|x_0|^pe^{pat}$。在 (2.3) 中，$b_0+b_1=2pa-\lambda_0-\lambda_1$，平方根为

$$
\sqrt{(\lambda_1-\lambda_0)^2+4\lambda_0\lambda_1}=\lambda_0+\lambda_1.
$$

因此 $\Lambda(p)=pa$，与直接计算一致。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 由 $m(0)=(|x_0|^p,0)^{\mathsf T}$，乘上 $K_p$ 得

$$
m_0'(0+)=(p a_0-\lambda_0)|x_0|^p,\qquad
m_1'(0+)=\lambda_0|x_0|^p.
$$

因此总矩的右导数为 $p a_0|x_0|^p$。在无穷小时间内，原环境损失的矩质量按速率 $\lambda_0$ 转到另一环境，新环境中的振幅变化还要再乘一个小时间量，故一阶式中只有这一进一出相消。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 令 $L=\lambda_0+\lambda_1>0$。当 $p=0$，(2.3) 的和项为 $-L$，平方根为 $L$，故 $\Lambda(0)=0$。平方根的被开方数在零处严格为正，所以可求导，得到

$$
\Lambda'(0)=\frac12\left(a_0+a_1+
\frac{(\lambda_1-\lambda_0)(a_0-a_1)}{\lambda_0+\lambda_1}\right)
=\frac{\lambda_1a_0+\lambda_0a_1}{\lambda_0+\lambda_1}=\gamma.
$$

因此若 $\gamma<0$，由 $\Lambda(p)/p\to\gamma$ 当 $p\downarrow0$，对充分小的正 $p$ 有 $\Lambda(p)<0$，指数矩稳定。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 若启动于状态 $i$，无切换到 $t$ 的概率是 $e^{-\lambda_i t}$。在这个事件上 $|X_t|^p=|x_0|^p e^{pa_i t}$，所以

$$
\mathbb E_i|X_t|^p\ge |x_0|^p e^{(pa_i-\lambda_i)t}.
$$

若 $p\ge\lambda_i/a_i$，则 $b_i=pa_i-\lambda_i\ge0$。公式 (2.3) 和两个切换率严格为正给出 $\Lambda(p)>b_i$，故即使在这个门槛的等号处，也有正矩增长指数。无切换下界从状态 $i$ 出发计算；定理 2.2 的双侧界则表明，非零初值从任一环境出发的指数都等于这个 $\Lambda(p)$。

</div>
