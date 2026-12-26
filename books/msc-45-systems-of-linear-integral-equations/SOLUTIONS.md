# 习题解答

## 第一章　矩阵 Volterra 核怎样记录传递顺序

<div data-mb-solution="integral-systems-01-01-answer" data-mb-for="integral-systems-01-01">

**1.1** 由行和范数有 $\|V_K\|\le3$。取常向量 $f=(0,1)^{\mathsf T}$，则 $(V_Kf)(t)=(3t,0)^{\mathsf T}$，在 $t=1$ 取得范数 $3$，故算子范数正是 $3$。所有 $V_Ku$ 的第二分量恒为零，而 $E_{12}$ 只从第二分量取输入，所以 $V_K^2=0$。从 $u=f+V_K f$ 得

$$
u(t)=\binom{3t}{1}.
$$

将此式代回，积分项仍是 $(3t,0)^{\mathsf T}$。

</div>

<div data-mb-solution="integral-systems-01-02-answer" data-mb-for="integral-systems-01-02">

**1.2** 由 $K_1=A$ 和递推式可归纳得到 $K_n(t,s)=A^n(t-s)^{n-1}/(n-1)!$。因此

$$
R(t,s)=\sum_{n=1}^{\infty}A^n\frac{(t-s)^{n-1}}{(n-1)!}
=A\exp((t-s)A),
$$

其中矩阵指数由范数收敛的幂级数定义。若 $A^2=0$，则 $R=A$，解为 $u(t)=f(t)+A\int_0^t f(s)\,ds$。代入右端的积分项时，含双重积分的一项带有 $A^2$ 因子，所以仅留下 $A\int_0^t f(s)\,ds$，两边相等。

</div>

<div data-mb-solution="integral-systems-01-03-answer" data-mb-for="integral-systems-01-03">

**1.3** 令 $w=u_f-u_g$，则 $w=(f-g)+V_Kw$。在 $[0,t]$ 内对第 $n$ 次迭代应用定理证明中的积分界，得

$$
\|(V_K^n(f-g))(t)\|\le\frac{(Mt)^n}{n!}\max_{0\le s\le t}\|f(s)-g(s)\|
$$

对 $n\ge1$ 成立，$n=0$ 的界由最大值定义直接得到。求和即为 $e^{Mt}$ 的估计。若 $d=1$、$K=M>0$，取 $f=1$、$g=0$，得到 $u_f(t)=e^{Mt}$、$u_g(t)=0$，每个 $t$ 都达到等号。

</div>

<div data-mb-solution="integral-systems-01-04-answer" data-mb-for="integral-systems-01-04">

**1.4** 矩阵单位满足 $E_{12}E_{21}=E_{11}$、$E_{21}E_{12}=E_{22}$，故

$$
(K\diamond L)(t,s)=(t-s)E_{11},\qquad
(L\diamond K)(t,s)=(t-s)E_{22}.
$$

在 $e_1$ 上，$E_{11}e_1=e_1$、$E_{22}e_1=0$，再对 $s$ 从 $0$ 积到 $t$，得到 $V_KV_L e_1(t)=t^2e_1/2$，而 $V_LV_K e_1(t)=0$。

</div>

<div data-mb-solution="integral-systems-01-05-answer" data-mb-for="integral-systems-01-05">

**1.5** 把 $\alpha$ 和 $\beta$ 分别乘 $a$ 与 $b$，可取得所给的积分。逐段积分时，每段只有一个分量变化，所以两种次序的终点矩阵是

$$
\begin{aligned}
(I+bE_{21})(I+aE_{12})&=I+aE_{12}+bE_{21}+abE_{22},\\
(I+aE_{12})(I+bE_{21})&=I+aE_{12}+bE_{21}+abE_{11}.
\end{aligned}
$$

它们对每个初值产生相同终点恰当矩阵相等。因为 $E_{22}-E_{11}$ 非零，此条件恰为 $ab=0$。

</div>

## 第二章　块 Fredholm 方程怎样消去一个未知量

<div data-mb-solution="integral-systems-02-01-answer" data-mb-for="integral-systems-02-01">

**2.1** 由 $P^2=P$ 有 $(I-P/2)(I+P)=I$；反序乘积也相同，故 $E=I+P$。再算 $BEC=(P/2)(I+P)P=P$ 以及 $BE=P$，得到 $S=I-P$、$h=f+Pg=t-1/2$。它的平均为零，所以所有解为 $u(t)=t-1/2+\kappa$，其中 $\kappa$ 为复常数。由 $Cu=\kappa$，还原出

$$
v=E(g+\kappa),\qquad v(t)=-t-\tfrac12+2\kappa.
$$

这些 $v$ 全由定理 2.1 的对应式给出，因而穷尽所有解。

</div>

<div data-mb-solution="integral-systems-02-02-answer" data-mb-for="integral-systems-02-02">

**2.2** 非零常函数在 $I-P$ 的核中，因此 $I-D$ 不可逆。对原方程

$$
u=f+Pv,\qquad v=g+Pu+Pv
$$

分别取平均，得到 $\bar u=\bar f+\bar v$ 与 $0=\bar g+\bar u$。所以 $\bar u=-\bar g$、$\bar v=-\bar f-\bar g$ 唯一确定。代回即得

$$
u(t)=f(t)-\bar f-\bar g,\qquad
v(t)=g(t)-\bar f-2\bar g.
$$

这两个函数的平均分别为 $-\bar g$ 和 $-\bar f-\bar g$，正是代入时使用的常数。因此它们是解，而每个解都必须有相同平均并服从这两个公式，故解唯一。

</div>

<div data-mb-solution="integral-systems-02-03-answer" data-mb-for="integral-systems-02-03">

**2.3** 由 $(I-P/2)^{-1}=I+P$，对 $c_s(r)=2r(1-s)$ 有 $(I+P)c_s(r)=(2r+1)(1-s)$。因此定理中的复合核为

$$
k(t,s)=t(1-s)\int_0^1(1+r)(2r+1)\,dr
=\tfrac{19}{6}t(1-s),
$$

因为被积多项式为 $1+3r+2r^2$。

</div>

<div data-mb-solution="integral-systems-02-04-answer" data-mb-for="integral-systems-02-04">

**2.4** 各矩阵元由 $q_i(s)^*p_j(s)$ 在 $[0,1]$ 的积分得到，故

$$
M=\begin{pmatrix}1&0\\1&1/2\end{pmatrix},\qquad
I_2-M=\begin{pmatrix}0&0\\-1&1/2\end{pmatrix},\qquad
Vf=\binom{\int_0^1 f_1(s)\,ds}{\int_0^1(f_1(s)+f_2(s))\,ds}.
$$

第一行要求 $\int_0^1 f_1(s)\,ds=0$，第二行的非零系数保证此条件也充分。对给定 $f$，右端为 $(0,1)^{\mathsf T}$，所以 $z_1=\kappa$、$z_2=2+2\kappa$。由 $x=f+Uz$ 得所有解

$$
x(t)=\binom{2t-1+\kappa}{1+2(1+\kappa)t}.
$$

</div>

<div data-mb-solution="integral-systems-02-05-answer" data-mb-for="integral-systems-02-05">

**2.5** 第二分量无积分项，对两个右端都恒为零。设第一分量的平均为 $m$，则 $x_1(t)=f_1(t)+\lambda m$ 与 $(1-\lambda)m=\int_0^1 f_1(s)\,ds$。对 $f_1(t)=t$，当 $\lambda<1$ 得 $x_1(t)=t+\lambda/[2(1-\lambda)]$，其范数趋于无穷。在 $\lambda=1$ 时平均方程成为 $0=1/2$，所以无解。

对 $f_1(t)=2t-1$，平均为零，当 $\lambda<1$ 得 $x_1(t)=2t-1$，与 $\lambda$ 无关。在 $\lambda=1$ 时平均方程允许任意 $m$，故所有解是 $x_1(t)=2t-1+m$，前面的极限是其中 $m=0$ 的解。

</div>
