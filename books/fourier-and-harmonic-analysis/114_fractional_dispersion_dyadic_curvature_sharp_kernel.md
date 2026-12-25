# 第一百一十四章 幂色散的二进曲率估计与全频核的临界差异

上一章利用固定权重得到全时间极大函数估计。这里改为研究两个时间之间的传播核。即使所有幂次都具有相似的局部振荡几何，曲率在高频随尺度变大还是变小，却决定了全频一致衰减是否存在。环带化允许把相位的二阶变化量固定在同一数量级；全频估计则要检查不同尺度上的常数能否统一。

## 114.1 环带传播核

采用酉 Fourier 规范，固定 $\beta>1$ 和相位

$$
\phi(\xi)=|\xi|^\beta\quad\text{或}\quad
\phi(\xi)=\operatorname{sgn}(\xi)|\xi|^\beta,
\qquad
\widehat{U(t)f}(\xi)=e^{it\phi(\xi)}\widehat f(\xi).
$$

它们都是正尺度 $\beta$ 次齐次相位，且在正频率上共同等于 $\xi^\beta$。在负频率环带，二阶导数绝对值与正频率一样。取固定 $\chi\in C_c^\infty(\{\eta:1/2<|\eta|<2\})$，定义 $P_N$ 的乘子为 $\chi(\xi/N)$，其中 $N>0$。卷积核为

$$
K_N(t,x)=\frac1{2\pi}\int_{\mathbb R}e^{i(x\xi+t\phi(\xi))}\chi(\xi/N)\,d\xi.
$$

**定理（环带曲率界）。** 存在只依赖于 $\beta,\chi$ 的常数 $C$，使任意 $x,N,t$ 满足

$$
|K_N(t,x)|\le C\min\left(N,|t|^{-1/2}N^{(2-\beta)/2}\right).
$$

$t=0$ 时右侧第二项理解为无穷。

**证明。** 第一项来自振幅绝对积分 $N\|\chi\|_1$。当 $t\ne0$，相位 $\Phi=x\xi+t\phi(\xi)$ 在正、负环带上的二阶导数绝对值均不小于 $c_\beta |t|N^{\beta-2}$，且在各半轴符号不变。第36章二阶振荡积分估计先控制不带权区间积分；对光滑权重再作 Stieltjes 分部积分，常数乘上权的上确界与总变差之和。此和对 $\chi(\xi/N)$ 与 $N$ 无关。两半轴分别应用得到第二项。亦可换元 $\xi=N\eta$，形式上为 $N\min(1,(|t|N^\beta)^{-1/2})$，同一个尺度。

若 $\chi$ 实值非负且在正半轴某开邻域严格为正，该上界的尺度不能改善。为证明匹配的下界，选 $\eta_0\in(1/2,2)$ 且 $\chi(\eta_0)>0$，取 $\xi_0=N\eta_0$、$w=\kappa\min(N,|t|^{-1/2}N^{(2-\beta)/2})$，其中 $\kappa>0$ 足够小，使 $|\xi-\xi_0|\le w$ 处 $\chi(\xi/N)\ge c_0>0$。令非负非零 $\psi\in C_c^\infty(-1,1)$，$\widehat f(\xi)=\psi((\xi-\xi_0)/w)$。由频移与缩放，$\|f\|_1=\|\check\psi\|_1$ 与 $w,N$ 无关（$\check\psi$ 是酉逆变换）。在 $x=-t\phi'(\xi_0)$，消去线性相位后余项的绝对值至多

$$
\frac12 |t|\sup_{|\xi-\xi_0|\le w}|\phi''(\xi)|w^2
\le C_\beta |t|N^{\beta-2}w^2\le C_\beta\kappa^2.
$$

选 $\kappa$ 令此值不超过 $\pi/3$，提去常数相位后取实部，有 $|U(t)P_Nf(x)|\ge c w$。由卷积上界 $|U(t)P_N f(x)|\le\|K_N(t,\cdot)\|_\infty\|f\|_1$，得到相同尺度的核下界。这个证明不需引入更强的驻相渐近展开。

## 114.2 曲率非减时的全频核

设 $\beta>2$，取一族平滑二进环带分割 $\sum_{j\in\mathbb Z}\chi(2^{-j}\xi)=1$（$\xi\ne0$），$\chi$ 可选非负。对 $t\ne0$，设 $R=|t|^{-1/\beta}$。将环带 $N=2^j$ 按是否超过 $R$ 分开：

$$
\begin{aligned}
\sum_{N\le R}\|K_N(t,\cdot)\|_\infty&\le C\sum_{N\le R}N\le C'R,\\
\sum_{N>R}\|K_N(t,\cdot)\|_\infty
&\le C|t|^{-1/2}\sum_{N>R}N^{(2-\beta)/2}
\le C'|t|^{-1/2}R^{(2-\beta)/2}=C'R .
\end{aligned}
$$

高频级数收敛恰需要 $\beta>2$。核的二进和对 $x$ 绝对一致收敛，当作有界连续函数定义 $K(t,x)$；有限部分的乘子收敛到 $e^{it\phi}$ 于有界乘子意义下，测试 Schwartz 函数可由支配收敛识别极限为传播的分布核。因而

$$
\|U(t)f\|_\infty\le C_\beta |t|^{-1/\beta}\|f\|_1.
$$

$\beta=2$ 时上述高频几何求和失效，但结论仍成立。直接对正负半轴各自的有限截断区间使用二阶导数估计，曲率常数为 $2|t|$，得到与截断长度无关的 $C|t|^{-1/2}$ 界。乘子截断收敛于分布，取对 $L^1$ 测试的均匀界可识别出有界函数核；因此对两种二次相位都成立。偶相位还可使用已得到的 Gaussian 核显式公式。

衰减幂的必要性由齐次缩放给出。对任意非零 $\widehat f$ 光滑紧支撑，使 $U(1)f$ 非零，定义 $f_\lambda(x)=\lambda f(\lambda x)$，则 $\|f_\lambda\|_1=\|f\|_1$ 且 $U(t)f_\lambda(x)=\lambda (U(\lambda^\beta t)f)(\lambda x)$。任取 $\lambda=|t|^{-1/\beta}$，并按 $t$ 的正负选定 $U(\pm1)f$，即给出算子范数的相应下界。故若要求对所有非零时间成立的纯幂衰减，幂必须为 $1/\beta$。

## 114.3 低于二次时的实际障碍

若 $1<\beta<2$，高频曲率按 $N^{\beta-2}$ 衰减。不能仅因上一节几何级数失败，就断言全频估计不存在；需要一个真正的反例。固定 $t=1$，取正频中心 $N$、宽度 $w=\kappa N^{(2-\beta)/2}$。当 $N\to\infty$，有 $w\to\infty$、$w/N\to0$。定义

$$
\widehat f_N(\xi)=\psi((\xi-N)/w),
$$

其中 $\psi$ 如第1节。输入 $L^1$ 范数固定。在 $x_N=-\phi'(N)$，常数与线性相位消去后，Taylor 余项上界为 $C_\beta N^{\beta-2}w^2=C_\beta\kappa^2$。取足够小固定 $\kappa$，余项不超过 $\pi/3$，所以 $|U(1)f_N(x_N)|\ge c w\to\infty$。每个 $f_N$ 都是 Schwartz 函数。这严格排除了任意有限常数的 $L^1\to L^\infty$ 全频传播界，尽管每个频带内仍有有效色散。

高频包正是曲率减弱的可见后果：频率中心快速平移，包内不同频率的相位却几乎不分散。下一章将使用此机制给出混合范数估计中必要的导数代价。

## 习题

<div data-mb-exercise="ch114-ex01">

写出环带核的精确缩放关系，说明为什么二进界中的过渡时间为 $|t|\asymp N^{-\beta}$。

</div>

<div data-mb-exercise="ch114-ex02">

当 $\beta=4$ 时，明确计算第2节低、高频级数的尺度，得到全频色散界。

</div>

<div data-mb-exercise="ch114-ex03">

设 $1<\beta<2$。若将第3节波包宽度改为 $w=N^\gamma$，求使 Taylor 余项趋零而振幅趋无穷的 $\gamma$ 范围。

</div>

<div data-mb-exercise="ch114-ex04">

对任意固定 $s\ge0$，考虑加权传播 $U(1)|D|^{-s}$ 在 Fourier 支集远离零的 Schwartz 函数上是否可能有 $L^1\to L^\infty$ 一致界。用第3节波包证明 $s\ge(2-\beta)/2$ 对 $1<\beta<2$ 是必要条件。

</div>

<div data-mb-exercise="ch114-ex05">

利用 $L^2$ 酉性和全频色散，在 $\beta\ge2$ 时对任意 $2\le r\le\infty$ 导出 $L^{r'}\to L^r$ 界，并由缩放验证时间幂。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十四章)
