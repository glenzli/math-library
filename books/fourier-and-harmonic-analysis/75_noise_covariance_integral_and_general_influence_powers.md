# 第七十五章　噪声协方差微分、影响度幂次与频率插值

上一章沿半群积分估计总方差，得到带对数除数的影响度不等式。若只关心固定相关参数下的噪声协方差，则可以在有限相关区间而非整个时间轴积分，得到直接依赖影响度幂次的定量上界。本章由完整超收缩证明这一估计，并通过频谱上的幂插值把某一相关参数处的控制传到其他参数，从而推广第65章的噪声敏感性充分条件。

## 75.1 协方差的微分公式

在布尔立方体上令 $f:\Omega_n\to\mathbb R$。定义中心化噪声协方差

$$
C_f(\rho)=\langle f,T_\rho f\rangle-(\mathbb Ef)^2
=\sum_{S\ne\varnothing}\rho^{|S|}|\widehat f(S)|^2
\quad(0\le\rho\le1).
$$

它是非负系数多项式，在此区间非负、非减，且 $C_f(0)=0,C_f(1)=\operatorname{Var}(f)$。对 $D_if=x_i g_i(x_{\widehat i})$，$g_i$ 的 Fourier 系数为 $\widehat f(S)$ 对应 $S$ 去掉 $i$ 的索引。于是

$$
\|T_{\sqrt\rho}^{\widehat i}g_i\|_2^2=
\sum_{S\ni i}\rho^{|S|-1}|\widehat f(S)|^2 .
$$

对全部 $i$ 求和，因为每个 $S$ 出现 $|S|$ 次，恰得到

$$
C_f'(\rho)=\sum_i\|T_{\sqrt\rho}^{\widehat i}g_i\|_2^2.
$$

在 $\rho=0$ 时右侧为 $\sum_i(\mathbb Eg_i)^2=\sum_i|\widehat f(\{i\})|^2$，对应一阶 Fourier 能量。在 $\rho=1$ 时右侧为 $\sum_i\|D_if\|_2^2$，对应总 Dirichlet 能量。

## 75.2 完整超收缩给出的协方差上界

第70章在输入指数 $1+t$、输出指数 $2$ 的最优噪声参数为 $\sqrt t$，故当 $0<t\le1$ 时

$$
C_f'(t)\le\sum_i\|g_i\|_{1+t}^2
=\sum_i\|D_i f\|_{1+t}^2.
$$

在 $t\downarrow0$ 的极限同样成立，或直接用 $\lvert\mathbb Eg_i\rvert\le\|g_i\|_1$。积分即得

$$
C_f(\rho)\le\sum_i\int_0^\rho\|D_i f\|_{1+t}^2\,dt.
$$

当 $\rho=1$，这正是上一章的积分方差界。对布尔函数 $f:\Omega_n\to\{-1,1\}$，$|D_i f|\in\{0,1\}$，从而

$$
\|D_if\|_{1+t}^2=I_i(f)^{2/(1+t)}.
$$

因 $0\le I_i\le1$，这些表达式随 $t$ 非减，故

$$
\boxed{C_f(\rho)\le
\int_0^\rho\sum_i I_i^{2/(1+t)}dt
\le \rho\sum_i I_i^{2/(1+\rho)}.}
$$

这个界没有显式的 $n$ 因子，且对每一个固定的 $0<\rho<1$ 给出不同的影响度幂次。

若还需要每个极小影响度的额外对数因子，可以用上章插值。直接针对布尔函数，当 $I_i\in(0,1)$，令 $a_i=\log(1/I_i)>0$，对 $0\le t\le\rho$，

$$
\frac{2}{1+t}-\frac{2}{1+\rho}
=\frac{2(\rho-t)}{(1+t)(1+\rho)}
\ge\frac{2(\rho-t)}{(1+\rho)^2}.
$$

所以

$$
\int_0^\rho I_i^{2/(1+t)}dt
\le I_i^{2/(1+\rho)}
\frac{1-e^{-2a_i\rho/(1+\rho)^2}}{2a_i/(1+\rho)^2}
\le I_i^{2/(1+\rho)}
\min\left(\rho,\frac{(1+\rho)^2}{2a_i}\right).
$$

当 $I_i=1$，积分恰为 $\rho$；$I_i=0$ 时为零。这个稍精细的估计同时保留了影响度大小和噪声参数。

## 75.3 不同相关参数之间的频谱插值

对任意实函数，令 $V=\operatorname{Var}(f)$。若 $V=0$，协方差恒零。若 $V>0$，且 $0<\sigma<\rho<1$，写 $\gamma=\log\rho/\log\sigma\in(0,1)$。非零 Fourier 能量归一成概率权重 $|\widehat f(S)|^2/V$，因函数 $x^\gamma$ 在 $[0,1]$ 凹，由 Jensen，

$$
\begin{aligned}
C_f(\rho)
&=V\sum_{S\ne\varnothing}\frac{|\widehat f(S)|^2}V(\sigma^{|S|})^\gamma\\
&\le V\left(\frac{C_f(\sigma)}V\right)^\gamma
=V^{1-\gamma}C_f(\sigma)^\gamma .
\end{aligned}
$$

若 $0\le\rho\le\sigma$，则单调性直接给 $C_f(\rho)\le C_f(\sigma)$。因此对于一列维数可能变化的布尔函数 $f_n$（$V_n\le1$），若在某个固定 $0<\sigma<1$ 时 $C_{f_n}(\sigma)\to0$，就必然在每个固定 $0\le\rho<1$ 时也趋于零。也就是说，固定相关参数下的噪声敏感性只需要在一个真正介于零和一的参数上检验。

## 75.4 广义影响度幂次判据

取任意固定 $\epsilon\in(0,1)$，并设

$$
A_\epsilon(f)=\sum_i I_i(f)^{1+\epsilon}.
$$

令 $\sigma=(1-\epsilon)/(1+\epsilon)$，则 $0<\sigma<1$ 且 $2/(1+\sigma)=1+\epsilon$。本章 75.2 的协方差估计给

$$
C_f(\sigma)\le\sigma A_\epsilon(f).
$$

因此如果 $A_\epsilon(f_n)\to0$ 对任意某一固定 $0<\epsilon<1$ 成立，上一节的频谱插值便给所有固定 $\rho<1$ 的中心化协方差趋零。更具体地，

$$
C_f(\rho)\le
\begin{cases}
\sigma A_\epsilon(f),&0\le\rho\le\sigma,\\
V^{1-\gamma}(\sigma A_\epsilon(f))^\gamma,
&\sigma<\rho<1,\quad\gamma=\log\rho/\log\sigma .
\end{cases}
$$

它是第65章的 $3/2$ 幂次充分条件的一般化。若 $\epsilon$ 推到一，则对应 $\sigma=0$，这一证明失去传递到正相关参数的起点，不能借此直接得到平方影响度的完整充分性定理。后者需要额外论证。

另一方面，对于单调递增的 $\{-1,1\}$ 值布尔函数，$g_i(x_{\widehat i})=(f(1,x_{\widehat i})-f(-1,x_{\widehat i}))/2$ 取值为零或一，故 $\widehat f(\{i\})=\mathbb E g_i=I_i$。因此

$$
C_f(\rho)\ge\rho\sum_i I_i^2
$$

对任一 $\rho>0$ 成立。对于单调函数序列，若固定噪声下中心化协方差趋零，则平方影响度和必须趋零。该必要性与上面的充分条件并不等价，不能在未证明额外结论时将它们合并。

## 75.5 习题

<div data-mb-exercise="ch75-ex01">

从 Fourier 系数证明协方差微分公式，并核对 $\rho=0,1$ 的两个导数端点。

</div>

<div data-mb-exercise="ch75-ex02">

利用完整超收缩推导 75.2 的积分上界及影响度幂次估计，再证明带每个影响度单独对数因子的较细上界。

</div>

<div data-mb-exercise="ch75-ex03">

利用非空频率归一化权重和 Jensen 证明不同相关参数间的幂插值，解释为什么一处固定正相关处的协方差消失足以保证所有固定 $\rho<1$ 处消失。

</div>

<div data-mb-exercise="ch75-ex04">

取任意固定 $0<\epsilon<1$，证明 $A_\epsilon(f_n)\to0$ 是噪声敏感性的充分条件。对 $\epsilon=2/3$，写出该方法在相关参数 $\rho=1/2$ 时的具体幂插值指数。

</div>

<div data-mb-exercise="ch75-ex05">

证明单调递增函数的一阶系数恰等于影响度，并推出噪声敏感性蕴含平方影响度和趋零。对奇偶函数 $f_n(x)=\prod_{i=1}^n x_i$ 检验噪声敏感性和影响度平方和，说明单调性为何重要。

</div>

[本章习题解答](SOLUTIONS.md#第七十五章)
