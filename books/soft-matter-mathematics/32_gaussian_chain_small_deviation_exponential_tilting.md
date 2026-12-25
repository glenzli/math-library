# 第三十二章　很小的 Gaussian 链回转半径怎样出现：指数倾斜与小偏差率

上一章证明环链的回转半径在分布意义下小于开链，但两个模型的谱都含有无穷多个独立平方 Gaussian 模式。若要求整条链压缩到很小的均方空间范围，只估计前几个模式是否足够？本章证明两种链虽有不同的均值和整个分布，却共享一个精确的对数小偏差率。证明的关键是把原概率转成指数加权概率，在新测度下把小尺度事件变成集中事件。

## 32.1　统一平方和及其 Laplace 变换

固定正整数空间维数 $d$ 与 $Q=qL>0$。第三十、三十一章得到两种非负随机变量
$$
 A=\frac{Q}{\pi^2}\sum_{n\ge1}\frac{U_n}{n^2},
 \qquad C=\frac{Q}{4\pi^2}\sum_{n\ge1}\frac{V_n}{n^2},
 \tag{32.1}
$$
分别是开链和闭环的平方回转半径的分布表示。这里 $U_n$ 独立且服从 $\chi_d^2$ 分布，$V_n$ 独立且服从 $\chi_{2d}^2$，即指定数目独立标准正态的平方和。等式只用于各模型的边缘分布，不要求两组变量共享同一概率空间。

对 $X=A$ 或 $C$，统一写
$$
 L_X(\lambda)=\mathbb E e^{-\lambda X}
 =\left(\frac{\sinh(c\sqrt\lambda)}{c\sqrt\lambda}\right)^{-b},
 \quad
 (b,c)=
 \begin{cases}
 (d/2,\sqrt{2Q}), &X=A,\\
 (d,\sqrt{2Q}/2), &X=C .
 \end{cases}
 \tag{32.2}
$$
设 $\ell(\lambda)=\log L_X(\lambda)$，$a=bc=d\sqrt{2Q}/2$。利用 $\sinh y=e^y(1-e^{-2y})/2$，有
$$
 \ell(\lambda)=-a\sqrt\lambda
 + b\log(2c\sqrt\lambda)
 -b\log(1-e^{-2c\sqrt\lambda}).
 \tag{32.3}
$$
特别地，当 $\lambda\to\infty$，
$$
 \ell(\lambda)=-a\sqrt\lambda+O(\log\lambda).
 \tag{32.4}
$$

尽管两种分布严格不同，乘积中的模式频率底数翻倍与模式二重性正好在本式的主项抵消，而次级 $\log\lambda$ 项不同。这个现象不是仅匹配均值能够察觉的。

## 32.2　指数倾斜构造及其集中性

对 $\lambda>0$，定义新的概率测度
$$
 d\mathbb P_\lambda
 =\frac{e^{-\lambda X}}{L_X(\lambda)}\,d\mathbb P.
 \tag{32.5}
$$
因为分子严格为正且期望为 $L_X(\lambda)>0$，这是与原测度等价的概率测度。其概率密度偏重小 $X$；不是对事件 $X\le\varepsilon$ 直接条件化。

**引理 32.1（倾斜测度的矩）。** 对 (32.2) 的任一种分布，
$$
 \begin{aligned}
 m_\lambda&=\mathbb E_\lambda X=-\ell'(\lambda)
 =\frac{bc}{2\sqrt\lambda}\coth(c\sqrt\lambda)
 -\frac b{2\lambda},\\
 v_\lambda&=\operatorname{Var}_\lambda X=\ell''(\lambda)\\
 &=\frac{bc}{4\lambda^{3/2}}\coth(c\sqrt\lambda)
 +\frac{bc^2}{4\lambda}\frac1{\sinh^2(c\sqrt\lambda)}
 -\frac b{2\lambda^2}.
 \end{aligned}
 \tag{32.6}
$$
因此 $m_\lambda\sim a/(2\sqrt\lambda)$、$v_\lambda\sim a/(4\lambda^{3/2})$，且 $v_\lambda/m_\lambda^2\to0$。

**证明。** 在任意固定 $\lambda>0$ 的小邻域中，$X^j e^{-\lambda X}$（$j=1,2$）由有界函数控制，故可将一、二阶导数移入期望。于是 $\ell'=L_X'/L_X=-\mathbb E_\lambda X$，
$\ell''=L_X''/L_X-(L_X'/L_X)^2=\operatorname{Var}_\lambda X$。直接对 (32.3) 或 (32.2) 求导给出 (32.6)。当 $\lambda\to\infty$，$\coth(c\sqrt\lambda)\to1$，$1/\sinh^2(c\sqrt\lambda)$ 指数趋零，其余低阶项不改变等价式。相除得 $v_\lambda/m_\lambda^2\sim1/(a\sqrt\lambda)$，因此对任意 $\eta>0$，Chebyshev 不等式给
$$
 \mathbb P_\lambda(|X-m_\lambda|>\eta m_\lambda)
 \le \frac{v_\lambda}{\eta^2m_\lambda^2}\longrightarrow0.
 \tag{32.7}
$$
证毕。

## 32.3　小偏差的精确对数率

**定理 32.2（平方回转半径的小偏差律）。** 固定 $Q>0$ 与 $d\ge1$，对 $X=A,C$ 分别有
$$
 \lim_{\varepsilon\downarrow0}
 \varepsilon\log\mathbb P(X\le\varepsilon)
 =-\frac{a^2}{4}=-\frac{d^2Q}{8}.
 \tag{32.8}
$$
等价地，对回转半径本身，
$$
 \lim_{r\downarrow0}
 r^2\log\mathbb P(R_g\le r)=-\frac{d^2qL}{8}.
 \tag{32.9}
$$

**证明。** 第一步给上界。事件 $X\le\varepsilon$ 蕴含 $e^{-\lambda X}\ge e^{-\lambda\varepsilon}$，因此
$$
 \mathbb P(X\le\varepsilon)
 \le e^{\lambda\varepsilon}L_X(\lambda).
$$
令 $\lambda=(a/(2\varepsilon))^2$。代入 (32.4)，并乘 $\varepsilon$，
$$
 \varepsilon \log\mathbb P(X\le\varepsilon)
 \le \varepsilon\lambda\varepsilon
       -\varepsilon a\sqrt\lambda
       +O(\varepsilon\log(1/\varepsilon))
 \longrightarrow -a^2/4
$$
（右边趋于该数，故给出上极限）。

第二步给匹配下界，而不仅是构造一种可能压缩的路径。固定 $0<\delta<1/2$，选择
$$
 \lambda_\varepsilon=\left(\frac a{2(1-\delta)\varepsilon}\right)^2 .
$$
由引理32.1，$m_{\lambda_\varepsilon}/\varepsilon\to1-\delta$，且 $v_{\lambda_\varepsilon}/\varepsilon^2=O(\varepsilon)$。充分小 $\varepsilon$ 时，$m_{\lambda_\varepsilon}$ 距离区间
$I_\varepsilon=[(1-2\delta)\varepsilon,\varepsilon]$
的两个端点都至少为 $\delta\varepsilon/2$。所以
$$
 \mathbb P_{\lambda_\varepsilon}(X\in I_\varepsilon)
 \ge 1-\frac{4v_{\lambda_\varepsilon}}{\delta^2\varepsilon^2}
 \longrightarrow1.
$$
反解 (32.5)，在此区间内 $e^{\lambda_\varepsilon X}\ge e^{\lambda_\varepsilon(1-2\delta)\varepsilon}$，故
$$
 \mathbb P(X\le\varepsilon)
 \ge L_X(\lambda_\varepsilon)
 e^{\lambda_\varepsilon(1-2\delta)\varepsilon}
 \mathbb P_{\lambda_\varepsilon}(X\in I_\varepsilon).
$$
取对数乘 $\varepsilon$ 并利用 (32.4)，得到
$$
 \liminf_{\varepsilon\downarrow0}\varepsilon\log\mathbb P(X\le\varepsilon)
 \ge -\frac{a^2}{2(1-\delta)}
      +\frac{a^2(1-2\delta)}{4(1-\delta)^2}
 =-\frac{a^2}{4(1-\delta)^2}.
$$
让 $\delta\downarrow0$，与上界合并即得 (32.8)。置 $\varepsilon=r^2$ 给 (32.9)。证毕。

这是固定 $d,Q$ 的极限；不涉及 $d$ 或 $Q$ 与 $\varepsilon$ 联动增长的估计，也不是概率与 $\exp(-d^2Q/(8\varepsilon))$ 的比值趋一。主对数率相同允许次级项有很大差别。

## 32.4　为何不能用有限模式近似极端小尺度概率

令 $X_N=\gamma\sum_{n=1}^N n^{-2}\chi_{\nu,n}^2$，固定 $\gamma>0$、$\nu,N$ 为正整数。它的平方和系数均在 $[\gamma/N^2,\gamma]$，所以在同组独立正态的构造中
$$
 \frac{\gamma}{N^2}S \le X_N\le\gamma S,\qquad
 S\sim\chi^2_{\nu N}.
$$
$\chi^2_m$ 的密度为 $t^{m/2-1}e^{-t/2}/(2^{m/2}\Gamma(m/2))$。在原点附近 $e^{-t/2}$ 由两个正数夹住，积分得 $\mathbb P(S\le u)$ 与 $u^{m/2}$ 同阶。因此，对每个固定 $N$，
$$
 \mathbb P(X_N\le\varepsilon)
 =\Theta(\varepsilon^{\nu N/2}),
 \qquad
 \varepsilon\log\mathbb P(X_N\le\varepsilon)\longrightarrow0.
 \tag{32.10}
$$
这里 $\Theta$ 表示在充分小的正 $\varepsilon$ 下比值有严格正的上下界，常数可依赖 $\gamma,\nu,N$。这与完整无穷模式的负常数 (32.8) 不同；均方收敛的截断可能适于均值等常规目标，不能交换两个极限 $N\to\infty$ 与 $\varepsilon\downarrow0$ 来得到小偏差率。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　对比两种尺度。** 取 $d=3,Q=2$，分别写出两种模型的 $b,c$ 与 $a$，求平方回转半径的小偏差对数率。均值是否相同？

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　变换下的相对集中。** 用 (32.6) 求倾斜测度中标准差与均值之比的渐近等价式。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　选取倾斜参数。** 将 $\lambda=k^2/\varepsilon^2$ 代入指数 Markov 上界，$k>0$。求所得上极限的最小值及最优 $k$。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　归一化后的小偏差。** 分别求 $Y_A=A/\mathbb EA$ 与 $Y_C=C/\mathbb EC$ 的 $\lim_{s\downarrow0}s\log\mathbb P(Y\le s)$。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　单一模式的原点概率。** 设 $X=\gamma\chi_\nu^2$。直接由密度求 $\mathbb P(X\le\varepsilon)$ 的原点渐近，包括常数，并比较 (32.8) 的无穷模式结果。

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
